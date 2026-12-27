import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683678) (lf 57349) (lf 57349)) (lf 132503030849681) (lf 1728595) (lf 1153060609606779068)) (node (node (lf 96216999387271) (lf 1597547) (lf 96216999387271) (lf 96216999387271)) (lf 16845889723) (lf 14832738461) (lf 3375385)) (node (lf 119859250954395) (lf 140200686117039) (lf 136355549880548) (lf 3260747)) (node (lf 1333091880531165192) (lf 1695949) (lf 1657386792527724592) (lf 3506557))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (lf 12550856883) (lf 120960373522580) (lf 9445881521099734106302)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 23623114832) (lf 3457321)) (node (lf 157234323775514) (lf 12953559217) (lf 68726792429645) (lf 3293533)) (node (lf 1053944579064430754) (lf 14027432133) (lf 1666398938913718322) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 1499191) (lf 1843353) (lf 141304224751841)) (node (node (lf 12147925139) (lf 139653278580836) (lf 12147925139) (lf 12147925139)) (lf 106115557073053) (lf 1603336999258325028) (lf 3506485)) (node (lf 1351717) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 3539301)) (node (lf 8707709976289488437388) (lf 12322920481182758518798) (lf 17114783927) (lf 131951596797976))) (node (node (node (lf 139273) (lf 125357211287616) (lf 139273) (lf 139273)) (lf 12953493657) (lf 68725718605853) (lf 3252619)) (node (node (lf 18790686740) (lf 138554572243056) (lf 18790686740) (lf 18790686740)) (lf 35738356146207) (lf 1612345298024710182) (lf 3473729)) (node (lf 3691372583) (lf 963883583311200390) (lf 140203907735727) (lf 3441009)) (node (lf 16040583343) (lf 62128917192781) (lf 17114816731) (lf 131951865233436)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (lf 132504104607889) (lf 1794259) (lf 69827243663423)) (node (node (lf 113261375774854) (lf 2031811) (lf 113261375774854) (lf 113261375774854)) (lf 1548349) (lf 140202833862875) (lf 3490073)) (node (lf 51129237069845) (lf 1144019871287689398) (lf 1007723) (lf 3440975)) (node (lf 162730942431240) (lf 1695939) (lf 9445818464107210014928) (lf 3408255))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 188022327492678) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570745373) (lf 17248821457) (lf 3195179)) (node (lf 106113677893777) (lf 565315) (lf 110016824868412175078228012) (lf 3440993)) (node (lf 4094009381) (lf 14832738501) (lf 2023603) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 125356540198966) (lf 13355901063) (lf 13355901063)) (lf 170428463505446) (lf 1794139) (lf 141304224555201)) (node (node (lf 99516339626117) (lf 16644882534) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971885) (lf 125909316706469) (lf 3424567)) (node (lf 6778429477) (lf 15369543813) (lf 62129856897071) (lf 3506535)) (node (lf 3288719375) (lf 14027448463) (lf 17249018089) (lf 10469228572))) (node (node (node (lf 83572548509830) (lf 131954281152576) (lf 83572548509830) (lf 83572548509830)) (lf 105565331554456) (lf 68725718491165) (lf 3350935)) (node (node (lf 1319065) (lf 139654889193596) (lf 1319065) (lf 1319065)) (lf 69823216705591) (lf 131407143297191) (lf 3178821)) (node (lf 6912532487) (lf 5436399625) (lf 131407143362735) (lf 3539313)) (node (lf 4362477615) (lf 62128917192721) (lf 2072701) (lf 12080021534)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 3691421747) (lf 14698569875) (lf 210015244632126)) (node (node (lf 7674566190327676371080) (lf 17047249022) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33539064504349) (lf 140202699579599) (lf 3522847)) (node (lf 103914654638235) (lf 1441187619047702576) (lf 2056427) (lf 3473751)) (node (lf 1417379) (lf 1925339) (lf 9445818464106941382832) (lf 3539327))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 1387137825643986964) (lf 16577650887) (lf 141304359002305)) (node (node (lf 29139004465171) (lf 138553498501216) (lf 29139004465171) (lf 29139004465171)) (lf 106115557187741) (lf 6913040483) (lf 3326251)) (node (lf 1008911880453062808) (lf 1614019) (lf 139104396091597) (lf 3539297)) (node (lf 12685025453) (lf 15906480269) (lf 1859795) (lf 10201096216))) (node (node (node (lf 1677795335) (lf 131953610063926) (lf 1677795335) (lf 1677795335)) (lf 12282290327) (lf 14967087323) (lf 141303419248833)) (node (node (lf 6641530511650192507012) (lf 16108052592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9298023808194401632412) (lf 1062977070778040484) (lf 3440955)) (node (lf 125906229502117) (lf 6912860231) (lf 69826438291503) (lf 3342701)) (node (lf 7449600047) (lf 14966972559) (lf 8523849851) (lf 105563585773596))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 1531963) (lf 16980353243) (lf 3514795)) (node (lf 32437673631771) (lf 69823216672799) (lf 9076843046387410583718) (lf 3408201)) (node (lf 127005875364007) (lf 180325276221448) (lf 1974385) (lf 3449251)) (node (lf 7583703085) (lf 123709085556881) (lf 1711436586065559612) (lf 15033171998)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 3691405331) (lf 14161584277) (lf 140204578824415)) (node (node (lf 7674638256168252833928) (lf 14362173526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738221977629) (lf 193520556802128) (lf 3326247)) (node (lf 8117414157133615939732) (lf 175926223011888) (lf 62129722662957) (lf 3391835)) (node (lf 1532079) (lf 6241787981) (lf 1007667) (lf 100065222246416))) (node (node (node (lf 2617368583) (lf 131953475846196) (lf 2617368583) (lf 2617368583)) (lf 12685058197) (lf 1761433) (lf 141304358904033)) (node (node (lf 29139004465157) (lf 15772450916) (lf 29139004465157) (lf 29139004465157)) (lf 139100906021021) (lf 1876069) (lf 3375413)) (node (lf 1351843) (lf 1613893) (lf 139104127590573) (lf 3391845)) (node (lf 15906218149) (lf 7449747535) (lf 17114800375) (lf 125354526933016))) (node (node (node (lf 1677795333) (lf 12885450816) (lf 1677795333) (lf 1677795333)) (lf 16711606453) (lf 16846119067) (lf 3162371)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 69823350956091) (lf 1892455) (lf 3350935)) (node (lf 1026919682631049378) (lf 47834057990151) (lf 140203907735783) (lf 3309935)) (node (lf 12819226791) (lf 7583965263) (lf 8523833403) (lf 125354795368476))) (node (node (node (lf 918828892453707908) (lf 15301640259) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819341499) (lf 16980386013) (lf 3293455)) (node (lf 102814874558611) (lf 106115691405495) (lf 136904835916005) (lf 3539273)) (node (lf 1035923583015338118) (lf 647235) (lf 1657386792662171696) (lf 3391869)) (node (lf 7583703057) (lf 1008921229322190992) (lf 139105067180221) (lf 1925150))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751766673) (lf 6107619411) (lf 1139548160517701820)) (node (node (lf 113809185431687) (lf 16107044931) (lf 113809185431687) (lf 113809185431687)) (lf 12550824091) (lf 16980353181) (lf 3408153)) (node (lf 119859250946194) (lf 140200551866551) (lf 893035) (lf 3293515)) (node (lf 162730942447652) (lf 1679555) (lf 132507192107185) (lf 3539325))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 12282388627) (lf 1761367) (lf 9445881521099733975230)) (node (node (lf 14161191059) (lf 139652339056726) (lf 14161191059) (lf 14161191059)) (lf 33538661785629) (lf 193520556802128) (lf 3506473)) (node (lf 157234323775502) (lf 17248559293) (lf 68726792429613) (lf 3318163)) (node (lf 3288703013) (lf 14832771277) (lf 2056439) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 1396149973036711974) (lf 2039961) (lf 141304224751809)) (node (node (lf 86321931657349) (lf 15435915366) (lf 86321931657349) (lf 86321931657349)) (lf 139101174472877) (lf 1603340847750348836) (lf 3522869)) (node (lf 3557138469) (lf 15369609413) (lf 1957999) (lf 3359079)) (node (lf 1433647) (lf 14027448519) (lf 16577781975) (lf 16644243480))) (node (node (node (lf 204809) (lf 126456722931776) (lf 204809) (lf 204809)) (lf 16711688373) (lf 68725987057741) (lf 3260675)) (node (node (lf 153933305774088) (lf 139654083887216) (lf 153933305774088) (lf 153933305774088)) (lf 69823350956079) (lf 131407277777095) (lf 3506497)) (node (lf 6912598055) (lf 1035941177349128326) (lf 132507191861423) (lf 3457393)) (node (lf 16040452239) (lf 7584096337) (lf 17114816699) (lf 16644276252)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 864788446912544912) (lf 1728659) (lf 210015244730478)) (node (node (lf 10035389090457605734408) (lf 16912449603) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35738222026805) (lf 140202833862871) (lf 3522841)) (node (lf 51131384569883) (lf 1144019871287656622) (lf 1941739) (lf 3359063)) (node (lf 385069) (lf 1794255) (lf 9445818464107210014896) (lf 3441023))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 33538661720085) (lf 22951944262) (lf 141304359002361)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 95507501207548606221221916) (lf 15101206689) (lf 3244331)) (node (lf 123705863938193) (lf 581699) (lf 139104396091621) (lf 3473761)) (node (lf 7315234853) (lf 15906480325) (lf 2056419) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 12282388647) (lf 6241869907) (lf 141303956250849)) (node (node (lf 10537312389) (lf 138553901154406) (lf 10537312389) (lf 10537312389)) (lf 139100905971869) (lf 128108474179749) (lf 3473719)) (node (lf 6778298373) (lf 1026932878448541828) (lf 69826572574799) (lf 3539303)) (node (lf 7449485359) (lf 14966972615) (lf 2105593) (lf 10940022812))) (node (node (node (lf 83572548509828) (lf 16644571200) (lf 83572548509828) (lf 83572548509828)) (lf 136351657132184) (lf 12839366271999406604316) (lf 3416479)) (node (lf 1253513) (lf 69823216705567) (lf 9076870068535266394310) (lf 3227973)) (node (lf 56628540203047) (lf 180325276237892) (lf 8855513644349823500462) (lf 3359091)) (node (lf 7583703087) (lf 132506252353743) (lf 68726792364093) (lf 12214255646)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 1810643) (lf 1720444884832075838)) (node (node (lf 7674638247921714299016) (lf 123159664394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860085) (lf 1008928926708973774) (lf 3309861)) (node (lf 103914386186381) (lf 175926223028284) (lf 1941613) (lf 3490135)) (node (lf 1532077) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 83572547584016))) (node (node (node (lf 1006706695) (lf 126455917625396) (lf 1006706695) (lf 1006706695)) (lf 1387141674136010772) (lf 9076798001593970114710) (lf 141304358969585)) (node (node (lf 15944596496389) (lf 139653010145376) (lf 15944596496389) (lf 15944596496389)) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 303139) (lf 1630403) (lf 139104396091565) (lf 3228003)) (node (lf 15906250925) (lf 8707854109071898083468) (lf 1859763) (lf 13087473688))) (node (node (node (lf 1677795335) (lf 16644489270) (lf 1677795335) (lf 1677795335)) (lf 9076653868811560468630) (lf 14832853203) (lf 9482770506746634698944)) (node (node (lf 100615582834835) (lf 2031723) (lf 100615582834835) (lf 100615582834835)) (lf 1564735) (lf 1044961022799544484) (lf 3178813)) (node (lf 125905692565637) (lf 6912925767) (lf 110620845065368920025317422) (lf 3211631)) (node (lf 7449468943) (lf 16040714383) (lf 8389615707) (lf 13087506460))) (node (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 4228358203) (lf 14832853149) (lf 3547567)) (node (lf 50029859676187) (lf 69823216607263) (lf 9076870068535266164902) (lf 3424585)) (node (lf 127005338427527) (lf 647245) (lf 62129856946257) (lf 3187075)) (node (lf 62126769446957) (lf 132505178579089) (lf 14020088513050138345532) (lf 15301640222)))) (node (node (node (node (lf 2483101701) (lf 16107462768) (lf 2483101701) (lf 2483101701)) (lf 12282405043) (lf 1810629) (lf 140204578824383)) (node (node (lf 1204243) (lf 15772336214) (lf 1204243) (lf 1204243)) (lf 68723839311925) (lf 193520556802128) (lf 3375401)) (node (lf 8117414157133615939724) (lf 12953575613) (lf 68727060930637) (lf 3178845)) (node (lf 1925295) (lf 6241755205) (lf 811091) (lf 126453501706256))) (node (node (node (lf 4764852231) (lf 16644472884) (lf 4764852231) (lf 4764852231)) (lf 12148056213) (lf 16711950551) (lf 141304358904001)) (node (node (lf 10182728842672787832836) (lf 131956697071716) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115557138605) (lf 59930162274341) (lf 3391797)) (node (lf 1368227) (lf 6778626117) (lf 130307497500845) (lf 3424613)) (node (lf 12684992653) (lf 7449731143) (lf 16712130791) (lf 126454038577176))) (node (node (node (lf 73733) (lf 13087801408) (lf 73733) (lf 73733)) (lf 12953510041) (lf 1810525) (lf 3187075)) (node (node (lf 963853893275631750) (lf 17046683755) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738356211759) (lf 61029808136231) (lf 3375425)) (node (lf 1026915284114751620) (lf 127008023109831) (lf 132507192058063) (lf 3342703)) (node (lf 11745419407) (lf 62128917192783) (lf 17114833147) (lf 126454307012636))) (node (node (node (lf 1171471) (lf 15302418532) (lf 1171471) (lf 1171471)) (lf 12685107379) (lf 15101304989) (lf 3490065)) (node (lf 120407060603027) (lf 140200686117051) (lf 136905372803303) (lf 3162443)) (node (lf 3288653861) (lf 745551) (lf 13577312605488510795824) (lf 3416479)) (node (lf 91882494649641645491191824) (lf 1080978823360118928) (lf 139104127525053) (lf 16107044894))))) (node (node (node (node (node (lf 1106053) (lf 12215148598) (lf 1106053) (lf 1106053)) (lf 132504104607917) (lf 5839151123) (lf 1153060608667254972)) (node (node (lf 113811198713999) (lf 16107724912) (lf 113811198713999) (lf 113811198713999)) (lf 16845856923) (lf 139103053652125) (lf 3424537)) (node (lf 1286173) (lf 140200551833775) (lf 909419) (lf 3342667)) (node (lf 162730271342600) (lf 1794253) (lf 141303419363561) (lf 3359103))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 12550824083) (lf 188022327492678) (lf 9445881521099197104318)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 68723570810925) (lf 15101321425) (lf 3522857)) (node (lf 88521223381137) (lf 17248559281) (lf 110016382146554406048989228) (lf 3375457)) (node (lf 4094042157) (lf 15906513101) (lf 2023651) (lf 10200793112))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 170428463505458) (lf 16711950489) (lf 141304224686305)) (node (node (lf 10537345173) (lf 15772467302) (lf 10537345173) (lf 10537345173)) (lf 139101174472861) (lf 128108474425541) (lf 3359031)) (node (lf 6778363941) (lf 13758931077) (lf 69826572574823) (lf 3424615)) (node (lf 3288719399) (lf 14966989007) (lf 16577781943) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 12885778496) (lf 84122371432583) (lf 84122371432583)) (lf 16711590041) (lf 53332555702301) (lf 3293443)) (node (node (lf 18790686728) (lf 16913465468) (lf 18790686728) (lf 18790686728)) (lf 69823350956063) (lf 128108608413863) (lf 3522881)) (node (lf 3691307015) (lf 5436399685) (lf 140203773452495) (lf 3482023)) (node (lf 8781505959783715618958) (lf 6510223377) (lf 16846119099) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 1080969475564880044) (lf 14698602707) (lf 1720444884832075838)) (node (node (lf 114909770817679) (lf 16913031292) (lf 114909770817679) (lf 114909770817679)) (lf 35738222026781) (lf 140202833862863) (lf 3359007)) (node (lf 33537050976269) (lf 1581121) (lf 1958123) (lf 3408215)) (node (lf 10994736881380318609442) (lf 1925327) (lf 8892402629997261095088) (lf 3473791))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 1387141674136125476) (lf 14967038151) (lf 141304359002353)) (node (node (lf 15944596496403) (lf 131956428636256) (lf 15944596496403) (lf 15944596496403)) (lf 95509714816837451367415836) (lf 9445746397716005126304) (lf 3260715)) (node (lf 123708011454621) (lf 680003) (lf 132507057823949) (lf 3490145)) (node (lf 7315365933) (lf 13758931085) (lf 2056403) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 12214689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819292327) (lf 6241869851) (lf 141303956250817)) (node (node (lf 12147990677) (lf 139653412798566) (lf 12147990677) (lf 12147990677)) (lf 139100905906333) (lf 130307497435301) (lf 3506487)) (node (lf 55528894275589) (lf 1630279) (lf 69826572574767) (lf 3178861)) (node (lf 4228243495) (lf 16040714439) (lf 2040041) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (lf 136352328237208) (lf 12839492372788972978204) (lf 3449251)) (node (lf 1269787) (lf 34638307647519) (lf 9076870068535266394278) (lf 3293509)) (node (lf 88859811120685952352403462) (lf 180324605132808) (lf 9372026984762365821102) (lf 3391859)) (node (lf 62126769446959) (lf 132505178595473) (lf 1711436586065690716) (lf 12885426206)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 3557187603) (lf 1728709) (lf 141304358887647)) (node (node (lf 7674638256168252850316) (lf 125358687682646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860061) (lf 1144037465621479630) (lf 3211559)) (node (lf 121508719763613) (lf 1441187619047702576) (lf 68727060930661) (lf 3539287)) (node (lf 1925293) (lf 1679437) (lf 1007715) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 103915996995749) (lf 1843415) (lf 141304358969569)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 103916399665309) (lf 15504023779) (lf 3211569)) (node (lf 319523) (lf 1728707) (lf 132507057627309) (lf 3309923)) (node (lf 12684992677) (lf 1695823) (lf 1728691) (lf 117657945423896))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 12953510069) (lf 16846135515) (lf 9482770504547611443392)) (node (node (lf 100615582834823) (lf 2031851) (lf 100615582834823) (lf 100615582834823)) (lf 35738356244535) (lf 1062975421309026468) (lf 3277117)) (node (lf 125906229436549) (lf 5839052807) (lf 110621361578709332567638062) (lf 3244399)) (node (lf 11879702695) (lf 1712209) (lf 8389615675) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 4094124059) (lf 139103053766813) (lf 3383707)) (node (lf 50029725442067) (lf 96114251527134608856825886) (lf 9076870067985174806694) (lf 3457353)) (node (lf 127005875298439) (lf 630851) (lf 62129856716849) (lf 3219847)) (node (lf 4362477585) (lf 132506252353681) (lf 1711436585126035516) (lf 15435874334)))) (node (node (node (node (lf 2483200005) (lf 2031651) (lf 2483200005) (lf 2483200005)) (lf 12550840499) (lf 1810581) (lf 140203773386943)) (node (node (lf 1812111379) (lf 131955757547606) (lf 1812111379) (lf 1812111379)) (lf 35738221912093) (lf 23623114844) (lf 3408169)) (node (lf 8117414155484147122316) (lf 12953575601) (lf 68727060930605) (lf 3244381)) (node (lf 1532067) (lf 7315497029) (lf 811059) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (lf 103915996881045) (lf 16711868569) (lf 141304358772929)) (node (node (lf 10182836931262867980292) (lf 16644866148) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115557138589) (lf 1603340847750594628) (lf 3424565)) (node (lf 1466531) (lf 5167947781) (lf 8855504637150434525356) (lf 3457381)) (node (lf 15906349229) (lf 5302181903) (lf 17114783975) (lf 10201423896))) (node (node (node (lf 1677860873) (lf 117660629778496) (lf 1677860873) (lf 1677860873)) (lf 16711688375) (lf 68725987057755) (lf 3195139)) (node (node (lf 1253401) (lf 17047576702) (lf 1253401) (lf 1253401)) (lf 35738356211743) (lf 1612349146651181126) (lf 3408193)) (node (lf 1026919682161262724) (lf 127007486173319) (lf 132507192058031) (lf 3375473)) (node (lf 16040452263) (lf 6510223437) (lf 16980599003) (lf 10469859356))) (node (node (node (lf 43433863536647) (lf 15435874371) (lf 43433863536647) (lf 43433863536647)) (lf 12685107355) (lf 139103322218653) (lf 3178773)) (node (lf 120409073885339) (lf 106115691372719) (lf 136905372803301) (lf 3195211)) (node (lf 3288653833) (lf 745539) (lf 13577312605488510795824) (lf 3441021)) (node (lf 106114751783057) (lf 1080987069898670224) (lf 1153060609606910172) (lf 2031646))))) (node (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (lf 132503030833297) (lf 1761491) (lf 2089087)) (node (node (lf 113261375783055) (lf 2031683) (lf 113261375783055) (lf 113261375783055)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3473689)) (node (lf 33537051025429) (lf 864796144299327662) (lf 876643) (lf 3359055)) (node (lf 162730942447624) (lf 1925325) (lf 132507057856689) (lf 3383707))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 6863008549520194945170) (lf 22951944274) (lf 9445881518900173848766)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 68723570810909) (lf 15101321377) (lf 3162411)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 110016824881924623630434348) (lf 3408225)) (node (lf 7315267629) (lf 14027432077) (lf 2023635) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 170427993702438) (lf 136354475983000) (lf 141304224686273)) (node (node (lf 12147957909) (lf 131956831289446) (lf 12147957909) (lf 12147957909)) (lf 103915996946589) (lf 130307497681093) (lf 3408183)) (node (lf 3557072901) (lf 125907840311429) (lf 62129856897103) (lf 3457383)) (node (lf 4228259887) (lf 16040730831) (lf 16577650871) (lf 139648178307096))) (node (node (node (lf 83572078723204) (lf 15772155968) (lf 83572078723204) (lf 83572078723204)) (lf 16711688345) (lf 68725987057693) (lf 3326211)) (node (node (lf 153933305774088) (lf 17047683198) (lf 153933305774088) (lf 153933305774088)) (lf 34638576148511) (lf 127008828350631) (lf 3547567)) (node (lf 6912663591) (lf 4765294601) (lf 140203773452463) (lf 3506545)) (node (lf 1450033) (lf 7583965201) (lf 9372081034554964132026) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 14430134419) (lf 210015244730430)) (node (node (lf 6493974569610265067656) (lf 17046683715) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723839311931) (lf 140202699612375) (lf 3490079)) (node (lf 51131384569877) (lf 1441187619047702576) (lf 1925347) (lf 3424599)) (node (lf 1433773) (lf 1794243) (lf 9445818464107209818288) (lf 3506559))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 1387141674136125460) (lf 14967038103) (lf 141304359002337)) (node (node (lf 29138736029715) (lf 16644833376) (lf 29138736029715) (lf 29138736029715)) (lf 106115557187765) (lf 1859683) (lf 3309867)) (node (lf 123708011454609) (lf 811075) (lf 132507057823917) (lf 3514795)) (node (lf 11879686309) (lf 15906611405) (lf 2056371) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 15772074038) (lf 1122313) (lf 1122313)) (lf 12819292311) (lf 12765696388745191374874) (lf 141303956119745)) (node (node (lf 12147925125) (lf 16107044971) (lf 12147925125) (lf 12147925125)) (lf 7084401006900703232156) (lf 1062977070778040516) (lf 3522871)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 69826438291535) (lf 3309933)) (node (lf 7449468967) (lf 16040845519) (lf 2056315) (lf 100066027552796))) (node (node (node (lf 86321394720901) (lf 139650862661696) (lf 86321394720901) (lf 86321394720901)) (lf 136352328220824) (lf 139103322218715) (lf 3482023)) (node (lf 17044376608787) (lf 69823216672815) (lf 8781695141208057757862) (lf 3375433)) (node (lf 100617059360903) (lf 180325276237832) (lf 9372022478413690945710) (lf 3252619)) (node (lf 4362477613) (lf 132506252353741) (lf 1711436586065690684) (lf 14362001438)))) (node (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959873587) (lf 1728661) (lf 141304358756543)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738221977645) (lf 1843297) (lf 3227943)) (node (lf 8117288054694580748428) (lf 175926223028272) (lf 62129722662989) (lf 3359067)) (node (lf 1433763) (lf 5436448837) (lf 1007699) (lf 9663922192))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 12685058213) (lf 2040023) (lf 141304358969537)) (node (node (lf 29138736029701) (lf 15301697636) (lf 29138736029701) (lf 29138736029701)) (lf 139100906021045) (lf 8634112179769926238370) (lf 3309873)) (node (lf 811043) (lf 1859779) (lf 139104127590605) (lf 3375461)) (node (lf 11611185293) (lf 5436465223) (lf 1126035161941164210) (lf 123155503644696))) (node (node (node (lf 1677795333) (lf 139650191573046) (lf 1677795333) (lf 1677795333)) (lf 12282405017) (lf 14967070875) (lf 9482761497348356702400)) (node (node (lf 118209782145171) (lf 16912449643) (lf 118209782145171) (lf 118209782145171)) (lf 35738356244511) (lf 1062977070777794724) (lf 3277119)) (node (lf 810742502000967812) (lf 6912794631) (lf 110621361574202983892762670) (lf 3285391)) (node (lf 12819243183) (lf 6510223439) (lf 8523833435) (lf 123155772080156))) (node (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 94905178124558541550665754) (lf 15101305037) (lf 3211535)) (node (lf 50031738740763) (lf 96114251522628260181950494) (lf 132506789404901) (lf 3490121)) (node (lf 819750800901554310) (lf 745549) (lf 1657386792662171728) (lf 3375485)) (node (lf 7583834161) (lf 1080987069898670284) (lf 139105067180253) (lf 876574)))) (node (node (node (node (lf 4630683653) (lf 2031779) (lf 4630683653) (lf 4630683653)) (lf 12148170899) (lf 1613973) (lf 9445881521099734106334)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 68723839311917) (lf 193520556802128) (lf 3424553)) (node (lf 8117414157133615890572) (lf 12953575585) (lf 62129722466349) (lf 3277149)) (node (lf 1925307) (lf 7315628109) (lf 679987) (lf 16644177936))) (node (node (node (lf 9597689991) (lf 139650057355316) (lf 9597689991) (lf 9597689991)) (lf 846776247694688404) (lf 2040033) (lf 141304224751857)) (node (node (lf 10537312403) (lf 138553766936676) (lf 10537312403) (lf 10537312403)) (lf 139101174472885) (lf 1603340847750594596) (lf 3473717)) (node (lf 1859747) (lf 6778560517) (lf 9298240007368015970476) (lf 3506533)) (node (lf 15906218125) (lf 7449731087) (lf 17114783959) (lf 15771828248))) (node (node (node (lf 1677860873) (lf 123158187999296) (lf 1677860873) (lf 1677860873)) (lf 16711606425) (lf 53332555816989) (lf 3227907)) (node (node (lf 153933305774088) (lf 16644964464) (lf 153933305774088) (lf 153933305774088)) (lf 69823350956087) (lf 1612349146651181094) (lf 3440961)) (node (lf 1368103) (lf 127008023044231) (lf 140203907735759) (lf 3408241)) (node (lf 12819226767) (lf 7583965261) (lf 16980598971) (lf 15771861020))) (node (node (node (lf 9961593105863934074886) (lf 15436636262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819325083) (lf 16980353229) (lf 3277077)) (node (lf 119857237680274) (lf 140200686117047) (lf 136355549880550) (lf 3244363)) (node (lf 3288637449) (lf 12175328519692063703106) (lf 1657386792661942320) (lf 3473789)) (node (lf 132504104607919) (lf 1080987069898653840) (lf 1153060609606910140) (lf 16912449566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1092475c2dd0625 0x120c3f148ed86a6 0xa2414c860311df 0x23ce204849291e3) (w 0x23d634287710e51 0x174430748f7893a 0x68247dc2f111f3 0x183a17dc2fb0602)) (q (w 0x1dec39c48fd8b2e 0x10aa47fc75f0e73 0x1a04480c6750e16 0x1da482c0e51207) (w 0x1e1c3854907875a 0x242e21586ef1213 0x1b34270859d048d 0x1c4c33786710e8e))) (q (q (w 0x24360b3842b0e22 0x1e1c362490f86a6 0x914489c6811223 0x1de248ac21101c2) (w 0x246639389178ef6 0x247624e891b8bda 0xa48fc52108c6 0x90a490c05100ae)) (q (w 0x1aac0c682ef02c2 0x248e001865f0cc2 0x45c08f827d0205 0x109c484868084fb) (w 0x249e02f80e5124b 0x24a630785990489 0x19b4338878b0d9a 0x109a495c70f0e26)))) (q (q (q (w 0x844122492d8b3e 0x24c62ed85fc925f 0x1ddc499c7870f09 0x24d62e885f10c1e) (w 0x17b449bc9170ebd 0x2d411749398aee 0x24f62cf82991277 0x180249fc62b1261)) (q (w 0x1b724a0c5db0c62 0x18ac43649438ef6 0x190c43749458c6e 0x1bf24a2c94511d2) (w 0xdfc33b89478eea 0x252e2ed86009293 0x1e144a6c7870e49 0x16824a8c4a1129f))) (q (q (w 0x1af23b5c6750ed6 0x18c443546bd8ee2 0x254e4a288e511ce 0x25563a387650e21) (w 0x13024abc9110d71 0x253438549598b36 0x1cb24aec42512b7 0x257e371872d8e5e)) (q (w 0x250c35d49618942 0x25962cb860a92c7 0x176c2ff4967884a 0x25ae16f860e92d3) (w 0x252a4b6c7870db5 0x244436d496f8c5e 0x1b7c35e823292e3 0x1b141214973861e))))) (q (q (q (q (w 0x116c289860292eb 0x84c30582f692ef 0x1e1c3ae49798b32 0x20ea4bec74312f7) (w 0x14ac302497f818e 0x260e47f85809303 0x1c0a4c2c7250941 0x6341bf86af0e46)) (q (w 0x26260608016930f 0xefe1de83bf12cd 0x18024b3c2bf0c01 0x19a4358498b8512) (w 0x23f421246b1831a 0x263e2ce84c0931b 0x6824c8c2cb0c01 0xb4c18b49938bbe))) (q (q (w 0x12844af8316932b 0x26660d781a0932f 0x5a4cdc77b0d75 0x1812444c81f1112) (w 0x682242c4850a62 0x25b43c2499d8606 0x267e4b1831892db 0x1d0a4d0c5130c09)) (q (w 0x269639b89a38f0e 0x16224d3c5d70c1d 0x1abc0c649a98a56 0x26ae23c896e8d5f) (w 0x15fc4bdc97b0f09 0x26be47e8426935b 0xc4a4d8c1b90b15 0x1b1412349b392e2)))) (q (q (q (w 0x1af43be49b58cea 0x262606789888d7b 0x5240fb899f0465 0x26de23385f0933f) (w 0x1eac4dcc2590f59 0x97c13288249377 0x1b6c18949bb9376 0x26fe26887b8937b)) (q (w 0xc4c4a1c9430ef1 0x1aec3bd869c9383 0x1a7c3b886de9387 0x16da4e3c319138b) (w 0x272e20489c98bca 0x251e1bf89470ea5 0x273e17189cd8aa6 0x19c43c587131319))) (q (q (w 0x90c36486cd0cda 0x1dc4387498d85be 0x10944e8c78b0e1f 0x16642cf896b13a7) (w 0xb9418b498d931a 0x1e924ebc7a513ab 0x1e1421288fd05ca 0x275c36d86750e16)) (q (w 0x26fa4ecc59103ce 0x16040a081490a26 0x19bc34f87630306 0x19be36f86e10cda) (w 0x1ca44dfc7710de5 0x12844eec36f13b7 0x7dc33789d693bf 0x26ec4ec87c107c6)))))) (q (q (q (q (q (w 0x5da337c15f131a 0x275e313824d03b2 0x4ec2dd866f0f8e 0x27662ed861e8cdf) (w 0x27863c587710d91 0x1f041f189b51309 0x1eb40ea82110b22 0x98c12e81770f56)) (q (w 0x4ec2e5866f0f5e 0x1843c9466f82be 0x1aac3b7865e93c7 0xf8c4c249e58006) (w 0x134c0dc853e93cf 0xb240d049e9899e 0x1a7e3b8869e93d7 0xadc4f549ed8ec2))) (q (q (w 0x19b439484a093d7 0x1cb4250466d8de6 0x246e48d849893df 0x27c633587790be1) (w 0x128c4f9c9190be1 0x1b164a686c493eb 0x8b24a6c34913d1 0x165425f49f78422)) (q (w 0xf0c1e5866e93f3 0xccc21b87b506c2 0x13a4272804b069a 0x14dc268466f89ce) (w 0x27f6108824293f7 0xae615c82cd0341 0x183a4ffc1490981 0xb942508a01929e)))) (q (q (q (w 0x199e33486669407 0x16da334c21f0151 0x1cbc3894a058442 0x60a503c6cd0e27) (w 0x17742db4a098292 0x28361f184a09417 0xc4a507c9190945 0x1272508c49d12be)) (q (w 0x27042f8495d92ba 0x258e4b183129383 0xf8c2514a13845e 0xf0c29a8392942b) (w 0x285e19985910b16 0x16224f9c9f30939 0x127250cc5910366 0x275a50dc42b12b6))) (q (q (w 0x4ec19983610796 0x10aa4ebc4370096 0x16ec4eb4a1d940e 0x28642a049d789d2) (w 0x7540bb4a1f8b12 0x288e2f181a09443 0xc64512c9430bdd 0x21744168a278536)) (q (w 0x144c0bb825d04b2 0x4ec2c8858903ce 0x28ae09d81769453 0x7dc14d89c7030d) (w 0x96442e882d00c6 0x28a444e8a2b04ba 0x20b2514c5d102be 0x134413188950292))))) (q (q (q (q (w 0x6140fb814110ba 0x1bdc33886a3030e 0x14fc03183e306de 0x63c0ea8591113a) (w 0xd841c083c31452 0xd3419988a31136 0x139c274804b02be 0xdba338c4e50bd2)) (q (w 0xf8c031890b9216 0x281c1234a29869a 0x20e4108842b145b 0x26344344a2f90a2) (w 0xd841e1859110a2 0x28a4518c34d0666 0x57c09d817703aa 0x18c4824a338096))) (q (q (w 0x19c451bc34d146b 0x1bde39786f68ce3 0x61c1b78a398d46 0x238a51dc1f707c6) (w 0x19cc3454a319462 0x19c251ec0e70d17 0x14545134671886e 0x19c43374a3f83ee)) (q (w 0xfa4250467193ae 0x198432f80029483 0x19d633a89749487 0x16224bac68301cd) (w 0x23dc0734a4587f2 0x291e22c80a891ef 0x162c2c883a50a81 0x28ee0318a3a9493)))) (q (q (q (w 0x2722525c05d01c9 0x18c1b64a4d881a 0x2946358875a949f 0x1a92529c3d50b19) (w 0x19cc36746a58ce6 0x29561f1836e8d9f 0x19cc3614a5780c6 0x27964f2818c8d87)) (q (w 0x63252cc9db0945 0x165425e46ab8d56 0x1bfe37f837e94b7 0x682157c2af0341) (w 0x17d252ec2c7056a 0x1d943b14a5f9286 0x1604530c72b0ec7 0x2952532c4a314c7))) (q (q (w 0x2382533c3e314b2 0x238a534c62b0c66 0x29a653488e90c7e 0x6840bb85df1409) (w 0x4ec2c88a1903aa 0x1aec3bd868294d7 0x29be39c86f094db 0x1da2538c1f71411)) (q (w 0x19ce37285810ce6 0x1a1c37ac7650de9 0x29e053822694e7 0x25aa53aca7301cd) (w 0x1bc08f4a778b32 0x29ee36f831694f3 0x29d60318a7514a9 0x29f607388f50945))))))) (q (q (q (q (q (q (w 0x197e330865f1241 0x183a330c53909a1 0x244c07249218b32 0x196c32c800294ff) (w 0x196e17882488cb3 0x1a82540c6dd0631 0x2a163438a838eca 0x288a543ca2d0851)) (q (w 0x1dc43424a238a22 0xa1a544c6df0d0b 0xb741244a8b8442 0x2a3e2ed8620951b) (w 0x2112510c13b1441 0x2172548c85d04ba 0x28ce43784371466 0x2272549c33306c1))) (q (q (w 0xf0c1ad85911476 0x10dc5494a95869a 0x12c0af8a95152f 0x2a6633784e509d2) (w 0x28c40af834d1475 0x108c1b083c30b22 0x5c45478a331532 0x57c19981d903aa)) (q (w 0x16ec33784e90096 0xb6452841d589ca 0x182c30781d10aa6 0x28ce51b866e9463) (w 0x29460738a6d0461 0x2dc54cc05901cd 0xf8c3368a549537 0x25ce05a8972953b)))) (q (q (q (w 0xccc2c883c306c1 0xd841a68a2e86c3 0x24043924a2f8846 0x2272550c4a1153f) (w 0xb944b9436186c2 0xae40a487ef0faa 0x14ac30088950512 0x29ac2c485ad0826)) (q (w 0x2a5451d81e7113a 0x226c41688a30786 0x2a3c21b885d1526 0x28cc0bb8259049a) (w 0x57c09d834d03aa 0x19bc27384e90096 0xd820bbc4e50b76 0x26d437741d5945e))) (q (q (w 0x20b4108806314aa 0x8441234361908a 0x754514836089cf 0x974510834d086e) (w 0x12c0af817704c6 0x5de33784e909ca 0x12820eac10f0939 0x10dc45143618aea)) (q (w 0x5de2e5817689cb 0x134a4b9c7250939 0x167c2144a298692 0x28ce03180e4945f) (w 0x2a240724a3b8d02 0x18c54ac31914d7 0x2a964e281809547 0x612553c0b701cd))))) (q (q (q (q (w 0xd342154aa98292 0x2ab62cc85f09557 0x19ac35d8779045e 0x1aee0ed80888cd7) (w 0x3923bcc43710b9 0x4743e44aaf94e6 0x2ace17288f89563 0x2aa255ac06301cd)) (q (w 0x1a0c0704ab780c6 0x102c11185b69573 0x19c451a88a09577 0x19bc1a6835b0b96) (w 0x28f4398417782ee 0x12c0bb8a968cdf 0x257c25141778886 0x23c1d383f68ce3))) (q (q (w 0x1e1c34d43a7812e 0x2af631f8590947b 0x17b24b1c9630459 0xa0c2db4abf8a2a) (w 0xa942f74ac1850a 0x256c24c4ac38a3a 0x2b1e0fa8318958b 0xaba564c3e30ff5)) (q (w 0x25ec2bc42af8576 0xaee2a681eb0c16 0x22c2565c43f1159 0x255c1174acd887e) (w 0xc5c4b88248959f 0x2b4621f88b292e3 0x13424ebc17713ae 0x144c2bc4ad38756)))) (q (q (q (w 0x2b460bb8ad095ab 0x1d9456bc68701c9 0x2b660c386a18d42 0x18dc42f81f700c6) (w 0x110c3db8633115a 0x2b4431a817702be 0x1e1c39b49d793ae 0x2b6e172860e95a3)) (q (w 0x8c456ec59d097d 0x16441d2858a95bf 0x29fe53f824895c3 0x61c571ca8501cd) (w 0x18c0c34ae580c6 0x4c00780da95cf 0x2ba61a9842a81b7 0x182a06fc0ab01bd))) (q (q (w 0x2b443c24aeb8a8a 0x26b64d6860a8f0b 0x16ec27c84b509e1 0x2bbe038811e95db) (w 0x2222578c5670341 0x23641574af381ae 0xb040d04af5857e 0xce426a4af78562)) (q (w 0x2bee1e6856c95f3 0x47a57eca6f06d9 0x15444c34aff836e 0x166c2704b018a9e) (w 0x262619989889607 0x1d82582c4b509d9 0x1d142bc8b078ee2 0x2c2e3ae857e9613)))))) (q (q (q (q (q (w 0x1372584cb0909bd 0x1dc439d4b0d8b2a 0x1b243b886d08e77 0x144c2ff427784ee) (w 0x1b462e889ac8d93 0x1d0a3a3c7650e8d 0x14542f74743947a 0x28f61a684f4935b)) (q (w 0x1bca39ec7650e79 0xdc42c086f3960e 0x2c1e03083e70ecb 0x2c3e0af834d09e1) (w 0x1302588c4790c09 0x14ac2ff4b138672 0x2c5e1a9889c962b 0x2662385cad10e15))) (q (q (w 0x16ac310499983ae 0x2c662de84f515a3 0xdc258dc33906e1 0x199c0014b1d87ce) (w 0x2c7e2de84ec8ccf 0xdc2590c1b309a9 0xb9449a4b2380c2 0x2676182899c926b)) (q (w 0x1842592c19905a1 0x1bcc1b74b2792da 0xf9c2a2857f0de7 0x2cae25884de9653) (w 0x2cb60fb81f50f39 0xc54372c6e70dc9 0x2cbe014811e862b 0x1382598c4a50c3d)))) (q (q (q (w 0x109a599c3530962 0x2cd62e88adb13a2 0x188259bc1af0419 0x1140474b399446) (w 0x1dc43a240418082 0x1dc61f387928e8b 0x1e4e16182b30341 0x22f259dc4b509d5)) (q (w 0x1b9c3484b3d896a 0x215415087ce8d23 0x188c2b08a228dcf 0x16ac26a4b3f8c4e) (w 0x189a5a1c5fd1683 0x56a312c6250b46 0x241a313c029036e 0x11435d49078056))) (q (q (w 0x189e09c8626808b 0x179a113c13d044d 0x14342b745e78a22 0x15ae286856a8adf) (w 0x12da1b1c33306c5 0xcc41a544b7866e 0x5e609d81788697 0x14f22b6c50d0ad9)) (q (w 0x142c29f453d8a16 0x150628585408a7f 0x55a0adc13902b5 0x4e40ae41578272) (w 0x56609c815882bb 0x2662053c283014d 0x143457d42838272 0x14a628185288d77))))) (q (q (q (q (w 0x1492293c5030a4d 0x4d40b645258a06 0xca6194834082db 0x155a1a0c5050aa9) (w 0x14142a945558a0a 0x12ce28384b28aa7 0x285a0a7c133029d 0x7e45834557832a)) (q (w 0x285e2828b009333 0x248a4bcc21112f1 0x199400149238266 0x197632e80028ccb) (w 0x632001c6630005 0x1aa40c646638d4e 0x636356818c8d4f 0xdfa354c6fb06fd))) (q (q (w 0x1c041bf46ad8dfa 0x1bf6381837e8df7 0xf021bfc70506fd 0x1c241e047018e0e) (w 0x1c0e38b844e8783 0x12ca227c719089d 0x1cd425947058e66 0x16863b685a08967)) (q (w 0x1c02346c7870d19 0x1e1c38147018f0e 0x113e3bd844e8e07 0x19ea2d0c77b0b41) (w 0x1cbc344467b8e5e 0x1a3e397868e8d13 0x1aa2331c7730cc5 0x1dd432e46a98ee6)))) (q (q (q (w 0x1a9e3ba86a68cbb 0x1a5a356c7750d59 0x1dbc37546978ede 0x1c163b787048dd7) (w 0x632001c7570005 0x1d5c37d418d8eae 0x19e639186788df7 0x1c82376c7230dd9)) (q (w 0x1c8c33247078e46 0x1bf639186fc8ccb 0x5a34cc6d90d31 0xcd400b43898712) (w 0xcc61988016866b 0x5a36cc881002d 0xcdc00b43338666 0xe0e1c18016866f))) (q (q (w 0x5a1c7c38f002d 0x216c00b470990f6 0x1c6644680168e2f 0x5a390c891002d) (w 0x21cc00b4723910a 0x1cce42180168e5f 0x5a39ac87f002d 0x21dc00b47578f66)) (q (w 0x1dbe41580168edb 0xe4a00bc7d3002d 0x202c1c94015802a 0x2e00583928ee7) (w 0x1dca008c0110725 0x4fc25b43939032 0x29e09e80a6896f 0xcda36cc8170db1)))))))) (q (q (q (q (q (q (q (w 0x4dc2594337827e 0x4de09b87048967 0x1c5a382c8130e11 0x208438c4709900e) (w 0x1c6641187208e2f 0x1cba390c81b0e45 0x20143994723901e 0x1cce40a87348e5f)) (q (w 0x1db239ac7a90ead 0x200c3b747579022 0x5e3e580168edb 0x130a3b7c14915bd) (w 0x263c11647738292 0xa6c3f247758292 0x84c4f2477b8532 0x8cc1178147042a))) (q (q (w 0x266c39c87748f0f 0x4400a88888eeb 0x12fa3d9c8d50016 0x165436e87d38e72) (w 0x52428a8a3f0632 0x35406988888fcb 0x206656e822c9017 0x1e0c3be86c30e76)) (q (w 0x20ae0a485150bde 0x13c2421c2dd0489 0x1b3c122485b8b8a 0x6f430048738f22) (w 0x261a43dc53d10ef 0x130428181a7073a 0x784183439d897e 0x21fe2ed89d90c46)))) (q (q (q (w 0x10ac20283551485 0x21ec2fe4881884e 0x844567892e90f7 0x6244f68580910b) (w 0x22360fc805d07d2 0x165435f873d097d 0x14540a4882b045a 0x28fe24186049123)) (q (w 0x1082567c4830c01 0xa6c3f24add8672 0x166444847e583ee 0xa2418c482b9056) (w 0x75c0ef808e9123 0x12fc2ca85ec95bf 0xdc257dc739122e 0x29641b84b0187c6))) (q (q (w 0x12ec352818894b3 0x285452c8a650e62 0x2c1e1f1806303ee 0x181430081b31325) (w 0x58c0b489e49327 0x2d162ed862293cb 0x6825a3c5430af1 0x137a5a4c20303fa)) (q (w 0x2d2e258854502ce 0xf861ed83e106fd 0x180a5a6c5d70c15 0x1cc11f853d0b5e) (w 0x2d3e08f862700e2 0x2d462ba8b4d07c1 0xf8430685d90d61 0x39a2bac9a70aea))))) (q (q (q (q (w 0x59c5954b538166 0x128c4bb85809657 0x2d560fb831892ef 0x2d5e28185050af1) (w 0x1e7a5acc68b0ed1 0x2d6e40f88d51692 0x12825aec68b01c9 0x4a43e74b5f8e62)) (q (w 0x1d3c2944b618f32 0x14433345298dfa 0x85c1224b6380ae 0x61c0a281610d62) (w 0x8641224b658312 0x2d9c5b18b6496cf 0x2d962df8b4496c7 0xf3c5b4c48f0f65))) (q (q (w 0x2dae2df8a8f16ca 0x8fa5b6c59f0489 0x18025b7c0ab0282 0x63436a4b718bbe) (w 0x2dbc0c442ad855a 0x1b5634f868501ce 0x10845a781bf120d 0x120c0668603023e)) (q (w 0x47c313823e969f 0x2d3a5b7c483019a 0x19fa5a7cb6f0b5e 0x117c24e40038006) (w 0x2dbe1d680788cff 0xd2a5b9c0ab01c1 0x16bc1d5823f005e 0x33430086050842)))) (q (q (q (w 0x3825bac4070906 0x197c3554b77815a 0x59c270465f96ba 0x1b3c3528b6296f3) (w 0x2dee17887fc96c7 0xdfa32fc2e90cbd 0x2ddc32f89a716c6 0x1cc4392868b1266)) (q (w 0x145c2a6854b0942 0x20742c0857f0a32 0x197e45e888711a6 0x1d9a5b1c06316b9) (w 0xf8c32f8b7793de 0x1e7c1f483708cbf 0x18c5ae81290df2 0x108419c8571169e))) (q (q (w 0x101c3f18483019a 0x197c3f18b750caa 0xfa62b8849711ce 0x2dac32fc3af0c01) (w 0x1eca5b5c5db12d2 0x25a430083af08e2 0x1da44bb4b758bb6 0x18c1f18b5d0e62)) (q (w 0x1ff21f4c3e90bb6 0x27544354b7d85ca 0x128439886e504aa 0x214c47383e30ffa) (w 0x25da5bfc89f07d2 0xf8c36a87290ec2 0x86c5bf85db00c6 0xfa644f83e910a6)))))) (q (q (q (q (q (w 0x13724bbc0ad0cc9 0x1c225bfc4b10a8a 0x1c260058011002a 0xdc40c484bb0b01) (w 0x22f45c0c06307c6 0x1b8434f89bf0ec6 0xafc43583190dbe 0x91a1f4c3e90512)) (q (w 0x4438c4b8382ca 0x183a5c2c8dd0016 0xba435842eb85d6 0x1e5a2bacb510aea) (w 0x5f407247978252 0x85c174824302fb 0x1e4435886cf0d16 0x7c40f5857507c2))) (q (q (w 0x234c40e867f0942 0x5f432d4575910e 0x1cc4367868b0ffa 0xafc0948b4e82fb) (w 0x5f60be8574969f 0x183c2bac9330d01 0x1e44348812096a3 0x1b3c4998928970f)) (q (w 0x214a494c7310e4a 0x2d3c3f1825502fa 0x7e43cf889f080e 0x15c41f481f710d6) (w 0xf4c18f809482fb 0x12440df89d9078e 0x2dac5ba847f0a7a 0x254c2df894112d2)))) (q (q (q (w 0x1e7c15f817d11ce 0x7e40fb889f10d6 0x15c42f483e903ce 0xaae36982aa82fb) (w 0x9cc17a818d0dad 0xeb4015834a85eb 0x33408f83e98842 0x2d3e2ea85f08da7)) (q (w 0x101c3694295852a 0x5fc0724b89857a 0x1cc4393868b15f6 0x239445e8515093a) (w 0x4a45c44b8b82fa 0x2e2c22d84670fc6 0x7e40fb879f10d6 0x2e260be88e5113e))) (q (q (w 0x2bca5c5c3e314c9 0x14545c54af381b2 0x2e240be88e5117a 0x18c1f187649717) (w 0x101c06684210672 0x2e2c22d84670fc6 0x227c47285151712 0x18320bec17d117a)) (q (w 0x25a23b2c1c70396 0x86c1364b898c62 0x1d342934b8b847e 0x1d360d385030d52) (w 0x1ace0fd86630d65 0x149a5c6c01f0985 0x18b44ec4527834e 0x2e4628384be971f))))) (q (q (q (q (w 0x90a5b2c62d16c9 0x4cc0c24243838e 0x6942fa4133826a 0x2d3e1478b4e826b) (w 0x14841cb8a5b0bd9 0xe00180bc94b7 0x2ad205ec1411715 0x52c5c64b938006)) (q (w 0x2e561eb86fe971b 0x2e5e11f85af0c01 0x1ac43a84b99857e 0x182a293c5030a4e) (w 0x183a284c5090a0a 0x48a3a8c2d90bb2 0x12f25cdc1c70392 0x15643124b9d873e))) (q (q (w 0x2e862038420973f 0xdba5d1c5130bf9 0xee43054ba580c6 0x140c5c84ba78942) (w 0x148c0d285ee9723 0x2eae16c83129753 0xcc25d6c3d706dd 0xb5c1894baf805e)) (q (w 0x27e45d44bb1851e 0x14407249f98a46 0x2ed600e81849767 0x2c00a80110e09) (w 0x4d60d38134976f 0x2ee60738a850311 0x2bd615f882115e9 0x2f25ddc595174d)))) (q (q (q (w 0x2f607381890156 0x2ef620380cd0841 0x2f209cc139175d 0x2f606e868b0d4a) (w 0x154a384c8670e11 0x176430647558eaa 0x2efe2af89d8975f 0xb245e0c53312d1)) (q (w 0x2f16316894a9787 0x149637e874f0a49 0x3923a7c75b0aa5 0x2f2624e8bc791ea) (w 0x2eaa5e5c56113d5 0x7bc3574bab851e 0x5c42764bcd83d2 0x18b45e14bcf8aba))) (q (q (w 0x2c008872297a3 0x24a5e9c89b002a 0x40c00680670112 0x6bc1c083850f3e) (w 0xf541f2818f0326 0xdc408e815b0696 0x2e2c5578627005e 0x18c5de833901ba)) (q (w 0x116c23387e3019a 0x276c1b84bd5913e 0x29ac5d849db8942 0x20740f789870ffa) (w 0x2f5e44388d30386 0x21ac5eb83d713b5 0x2ef419c845d08c6 0x116c23387e300c6))))))) (q (q (q (q (q (q (w 0x1b945d54bd7913e 0x1b6c499860e97b3 0x29745eb8a9497b7 0x1f8c0318bd50512) (w 0x21ac46a881f08ce 0x2f5e5b1873097ab 0x1b5c17b4bdd8946 0x2f7e5eb849c85ef)) (q (w 0x2f8618b89c5030d 0x2f825eacbd517bd 0x1e425f1c16105b6 0x2f96031896b16ba) (w 0xc4a5f3c5ab0c51 0x224405e4be98dca 0x101c21940bd8dca 0x27764ee84a297d7))) (q (q (w 0xb64171829d0d5d 0x2daa5f6c3170632 0x2f0c4ce8a8f1796 0x239446a881f0c5a) (w 0x2f6c1894bcb8b8e 0x9d41564bef851a 0x1b7c09083130216 0x1a0434282e50d1a)) (q (w 0x234c40e80e50ffa 0x1a2c06f8ba08217 0x12844ed87310672 0x7a40f7810a81bf) (w 0x18c46f8bcb11ce 0x2fb2085c22910d6 0x1bf438d846d14d6 0x29ea13ac0630d52)))) (q (q (q (w 0xb2c3fe86d505ca 0x207413a845f0fc6 0x18c472888711a6 0x1cc4250839907ae) (w 0x86c031810b017a 0x21ac46f8bcb11ce 0x42e3a88986817b 0x227c42980bd17bd)) (q (w 0xc4a05ecbd502fa 0x9b236ac6850dbe 0x2f606e80bd0482 0x18423a8ca8901cd) (w 0x2c9c18b4a7b9266 0x2c9e2ef86029513 0x91233bc67700fd 0x29de488893314ee))) (q (q (w 0x2f2e31d82fb167d 0x2cac5eac743030d 0x150c2ac88c902ce 0x1a1c37a837097db) (w 0x2fce07283e517e3 0x1b4c19c81290f3e 0x1f8c20382bd177a 0x17ca5fac45b08ce)) (q (w 0x68c0d284bf0b2a 0x17ce48b8739034e 0x1ad409080f70d59 0x17cc35981fb05ce) (w 0x126c1f283d707ba 0x1a1434687291736 0x1ff407286830d02 0x221c469881d17ea))))) (q (q (q (q (w 0x214c03188bd061a 0xbec59c40f784aa 0x17ce31d820503fe 0x1ecc35ac35b09e9) (w 0x187c29a85ab0bc2 0x16fc46a881f1796 0x10b458c4b398c76 0x12443d9853505f6)) (q (w 0x23242c78b39091e 0x126c0af816707aa 0x1a145418729030e 0x2fb42f9863b0d0e) (w 0x39440f88d50b7e 0x18c45e80f717ea 0x3de46f825510a6 0xafc5e182fb16d5))) (q (q (w 0x239c31d80f711ca 0x237c44f88d5103e 0xdb207bc0bd02fa 0x2fd45e44b39867e) (w 0x2dae03180bd113e 0x3925e1c47f0f65 0x173c3fe82f116a2 0x191c031845b0c02)) (q (w 0x2f260b3818496a3 0x184c33c87590aa5 0x59c0b0859900fe 0x48c32d82450072) (w 0x1a0434689111266 0xf5c3fe82f101ca 0x214c5a88bdd07ca 0x2dac47282bf04aa)))) (q (q (q (w 0x5f446f806301ee 0x2a0c0c44039817a 0x3de0d384be817b 0x196a0bec5430c15) (w 0x6823acc0e51226 0x177c27884eb03ba 0x181430085330b56 0x59c3ac87fc96a3)) (q (w 0x2f764f088fa96d7 0x2d9a5f6c5df0bfd 0x10dc01c4bf59226 0x2fe619c836c97ef) (w 0x4e25fdc5d113e5 0x2c1a54bfd8022 0x187c2d584ec97ff 0x300627d86330ab2))) (q (q (w 0x5dc30f85ab09d5 0x18cc27d8c010ab2 0x300e367874a9803 0x270623382a11381) (w 0x2f8a512ca250625 0xb7c53f4be383d2 0x290c5fa80e4980b 0x39c0ea8b9297eb)) (q (w 0x1a2c396831316ce 0x1e443c786e50d9e 0xeec1eb89de96cf 0x2d9c4d386110dfe) (w 0xb7c19f833b17ea 0x261c33f82ac96cf 0x6843c782710e5a 0x14cc2a1855d0c22)))))) (q (q (q (q (q (w 0x6940f385930b22 0x2e120d2c313062e 0x1c92156c8dd002a 0xb7453f4a7b94f6) (w 0x2e4e4af849c970b 0x12c40b38bd509c1 0x2fd6315896897ab 0x15e2603ca6b062d)) (q (w 0x14542c04c098aaa 0x26fc3b18b809817 0x2e0636f86e10d3e 0x1282606c45b0939) (w 0x119c24e4c0f978e 0x8140ff81a09823 0x305647a84a09827 0x33c00b4c1781ce))) (q (q (w 0x24441224c19819a 0x298424f4c1b8db6 0x29862e985ec893f 0xc6252fca5f0631) (w 0x30460c49439286 0x29de16f8a769833 0x13c427581dd1455 0x12de28784b6983b)) (q (w 0xb7c53b86db062d 0x15ae0f0856a983f 0x25c2610c65f17e9 0xa243644c2385ba) (w 0x12744a7860a8d93 0x309e2e8860a984b 0xf74224894900fd 0xdbc24983e507ae)))) (q (q (q (w 0x13cc091834d0796 0x1bd444b8c010ab2 0x59c0b081650d1a 0x29fc340868702be) (w 0x125c3f782dd01ca 0x16e4031889910e2 0x30a6039811e9293 0x30ae298847f1261)) (q (w 0x217412c89491089 0x1da24a4cbf70072 0x2d7628a858116ba 0x2274607c3e3181d) (w 0x2fdc0318949185b 0xf8c0fb8b5c9293 0x18cc315889d1142 0x96401c4c2f80c6))) (q (q (w 0x30ce5c287ee9863 0x18c618884502ce 0xe427d889710ba 0x2d724a4cbf71292) (w 0x2d760fb83e300c6 0xa245ae894b1141 0x2c1c5c0845b0632 0x30bc4a4889d03ee)) (q (w 0x2fdc44a885d0072 0x21142e88be49293 0x21744a488a31862 0x7bc13a4b0797ee) (w 0x1cb44d3810b093a 0x69436d86e31266 0x276c1ea83d707ba 0x59c0b2889716ce))))) (q (q (q (q (w 0x2034407889b180a 0x2f8c450889910e2 0x211416f889500c6 0x2c1c450863f04b2) (w 0x252445180390452 0x21120d2cbf710ba 0x9d65fb803904b2 0x225c13a81671809)) (q (w 0x18c01c81a509f6 0x2fdc42e89491146 0x6965fb8063185a 0x8fa13ac2e51511) (w 0x2852406c6270b6a 0x2c1e0318949978e 0xe601c82630349 0x69619d85210979))) (q (q (w 0x48a290c3ab0695 0xedc26e4b5d85ba 0xd025b3c4a10772 0x8c04a4b818ea6) (w 0x275c2764be3812e 0x16e430384eb13af 0x2fde14d85ee97cb 0x1282602c0a50205)) (q (w 0x13342104c2d87ca 0x25c0118078899b 0x6641854023812a 0x170454740798612) (w 0xc2e32285fc8613 0x15fa617c52b0bf9 0x15642f94c318ec6 0xd4c5944c358b7a)))) (q (q (q (w 0x30de1a989de9653 0x109a61cc597084d 0x27ca61dc49d12b6 0x18c45474c3d8b2e) (w 0x151c1a884dc987f 0x310e24f857e9883 0x27cc622c5971875 0x283e50785f4988f)) (q (w 0x1342581cb0311d9 0x25a624c52f02a2 0x5dc2764c4b87aa 0x12d42684c4d89d6) (w 0x31464848426989f 0x314e27c84b5099d 0x5d45764c558a26 0x1c942cb8c5098af))) (q (q (w 0x163a62cc4a11406 0x120c4a04c5b87aa 0x79c2bc4c5d858a 0x2806500849c98bf) (w 0x16ec27c84b51899 0x318e2a5860a98c3 0x1c02632c8810dfd 0x24242a5834f077e)) (q (w 0x255426e43bf9266 0x15da633c42b0e03 0x16e45a2497b92f6 0x2ca602f8b2898d3) (w 0x12fa635c6ef06dd 0x100c61d4c6d8962 0x17d2638c45d18df 0x118c28d8a151232))))))))) (q (q (q (q (q (q (q (q (w 0x4d609a83189233 0x382639c4b50b6d 0xb7c4954c75816a 0x31e62a18c6098ef) (w 0x31ee196832b0851 0x187a63ec3f50959 0x189263fc5bd0ab2 0x320e2af8c81891a)) (q (w 0x1812642c1b902ad 0x159427a4c87858a 0x322e16286009913 0x17fa646c4830c05) (w 0x323e29c85db0586 0x1272648c43710e1 0x325616e8c939252 0x221a634c62b18d1))) (q (q (w 0x1cf42604c978886 0x306c1894c998d7e 0xa1413f86229837 0x32762e8896a9937) (w 0x24ba64fc6f506d9 0x4b42564ca185e2 0x329622b81029947 0x1b32653c2dd062d)) (q (w 0xb740908ca98d1e 0x14ac2684cab9086 0x32be03189de995b 0x1c52658c53b02ad) (w 0x110c3d8842516c6 0x10dc438832d0656 0x32d611b84d09967 0x16e430f856b0c45)))) (q (q (q (w 0x32de108822e8ad7 0x91265cc5131919 0x221a65dc1211952 0xaf408c4cb39966) (w 0x14ac5f64cbd825a 0x32fe0eb858e97db 0x259a660c1bf0a7d 0x16b42fe4cc38c92)) (q (w 0x84416f8244998b 0x33260de853e998f 0xdaa665c1f70afd 0x25443084ccd937e) (w 0x33460b3898c999f 0x94a669c0730131 0x32142674cd585a6 0x33662d88cd789a6))) (q (q (w 0x260266dc6e50631 0x171c1294cdd8c8a 0x14ac31685fc99bf 0x18bc4984ce18bb6) (w 0x2efe2468bbe99c7 0x55a672c69702d9 0x3ec0544ce7836e 0xa6c1894ce98822)) (q (w 0x33b6496824699d7 0x2812677c5bd09d5 0x16f42794cf18b8a 0xbbc4c34cf38ab2) (w 0xbc0ab4cf585d2 0x33e626781b519ef 0x26042fe85ab09a2 0x309267dc63f0a56))))) (q (q (q (q (w 0x191c3024cfd8ba2 0xae45934cff858a 0x5439a4b278342 0x34063df800b0022) (w 0x340e20580c10cd1 0x912184c99d0611 0x34164848911125a 0x17f40de82790341)) (q (w 0xa9c4db4d078c02 0x14ec26a49b78ba2 0x342e16f89ae9a13 0x2632686c515097d) (w 0x2554215498d86a6 0x4ca687c3531666 0x18c07286871506 0x119c15089f28267))) (q (q (w 0x1b5636a80e09a23 0x18c689c3531209 0x345e58984209a2b 0x2c1268cc93311f9) (w 0x144c25f4b0582e2 0x25964b284269a37 0x198268ec4790bf9 0x1a245194d1f82a2)) (q (w 0x348e12386cd1a43 0x34962ac85bd151d 0x15fa693c6cf048d 0x119c2514d2987c6) (w 0x34b61f289de9a57 0x13b4697c3cd1525 0x34ce2a185769a63 0x2f1e02f8bc71859)))) (q (q (q (w 0x2f9269ac9b50d35 0x1b0c1164d378ab2 0x268614489a09a73 0x34ee1d881bf0a79) (w 0x1e9a69ec41b18a5 0x1082099c4430266 0x15843c947a78b5a 0x350617283129a7f)) (q (w 0x10926a1c39908d9 0x35165d383b70b2e 0x1282582c5c51609 0x4cc40e4d4787aa) (w 0x170417f8c3e8267 0x34de27d8d36903b 0x162c2c983c70add 0x121616284848adf))) (q (q (w 0x1ec2529c54314a5 0xcbc25947b1992e 0x4de19781368967 0x323a197c3b11981) (w 0x18b46924c8f8c62 0x12163238484992f 0x3132600c5bd1801 0x16ec6394c4d8b76)) (q (w 0x30862ed8c209983 0x27e2294c5030a51 0x1403549f98346 0xe041fe406980d2) (w 0x1694279406b87fe 0x18ac61043fd89de 0x13be27e8cfa87ff 0xefa279c39914b5)))))) (q (q (q (q (q (w 0x12c44ff43bf87b2 0xa4c15286b294b7 0x2cc4bb4c218266 0x16b426649778266) (w 0x120c3008605172e 0x2ff2266c0cd0596 0xbc2904bfd802a 0x2e5c30285ad0842)) (q (w 0x120c06682cb1322 0x278e03189e29323 0x18145cbcd3b023d 0x59c1088d2699f7) (w 0x59c1088d349a4b 0x1d041b384c09a4f 0x349c1b3c1851a4a 0x524258816709c2))) (q (q (w 0x59c1b384e09a4b 0x53411843678962 0x5a402881849a6b 0x352e31789d89a93) (w 0x181263ec63918f9 0x344c3bc4d4d8756 0x1ebc03184fb10c6 0x11c43844d4f8886)) (q (w 0x156c4f58b5108fe 0x33b40af83fd0aba 0x1a042dd89111212 0x24140728863069a) (w 0x219c4038063121e 0x964420843710ba 0x33b26a7c63f1a9e 0x1eba676c9111212)))) (q (q (q (w 0x10a26a7c4431a9e 0x8c26a8c353080a 0xd4c26e4c999932 0x2eda6a9c4b109bb) (w 0x17042db4bb79172 0xb243024d558bb6 0x145c25e42c98a66 0x10ca6abc59b0676)) (q (w 0x91a6acc5bf081a 0x68c0a74d5b8432 0x357617889ae829f 0x16f427a850d15e1) (w 0x357e31589d895e3 0x35860e281cf0afd 0x1dba631c59718c5 0x69c2944d638e72))) (q (q (w 0x2baa294c5770afe 0xc543c14d6592a2 0x16c62d88420862b 0x359e25083990939) (w 0x285a518c1331461 0x4cc3c34a178266 0x279609989e48f0f 0x19621cec1330739)) (q (w 0x4cc32e46598266 0x199e09986668cbb 0x1992521c1331485 0x4cc35746658266) (w 0x1ac609986b08d5f 0x198a355c1330d55 0x4cc35346638266 0x636099818c8d4f))))) (q (q (q (q (w 0x42a440c1331101 0x4cc4c3410b8266 0x2f360998bcc930f 0xa359c1330d65) (w 0x4cc29340038266 0xbd609982f48a4f 0x33d2632c13318c9 0x114424941338266)) (q (w 0x35a61eb898699eb 0x35ae3e18439113d 0x35b621b84430f69 0xcec25e4d6f9ad6) (w 0x110c3e04d71930e 0xb944908a129ae7 0x1bee37d871e9aeb 0x424090471f9a86))) (q (q (w 0xee4354871b1a86 0x141424e84a11ace 0x1b8c39686db0d1a 0x184418988870213) (w 0x35d417289a711f2 0x242463d8c909a87 0x350c18986db0212 0x184447c89a71aea)) (q (w 0x52444a410985ca 0x2fa65f487909923 0x472084c2e50212 0x16e46af4d438206) (w 0x16e42dd88cc9abf 0x2c00887569aeb 0xdfa3abc8ab002a 0xb545e64d778cce)))) (q (q (q (w 0xc9a6bcc3130632 0x98c3e14d7b8252 0xbfc49787ac9afb 0xea46a64d7f85a6) (w 0x35360a482308753 0x34fc61f4d818422 0x1dc63b887c09a7f 0x360e0df81bd023d)) (q (w 0x11aa57ecafd0979 0x135a6c2c6a90e36 0x664167415382a6 0x72c2a94d87831e) (w 0x28f60af8a3c9b13 0x362e28585110bfd 0x13b26c6c0431525 0x5240c44d8f89ee))) (q (q (w 0x13b402584ea9b23 0x23626c9c50f0a1a 0x59c4fe4d959b16 0x14341048a4493fb) (w 0x2916285838d070e 0x2f4a6cbc1670491 0x24441244d99886e 0x22aa6cdcae70d36)) (q (w 0x10fc522443b8876 0x2be2522c64d09fa 0x291446a4af98282 0x17262e488d4948b) (w 0x36760f383e30da1 0x36726cfc51d130d 0x22e452288d10a8a 0x367421f88aa9b3b))))))) (q (q (q (q (q (q (w 0x142c68e4d9d91aa 0xf8c24f4d1d8a22 0xe1c3ab849f9a52 0x347422d8391071a) (w 0x144428585fd0a8a 0x23440f38d9d11b2 0x291645c8325148a 0x347646e85b90c41)) (q (w 0x144419288d5148a 0x60a18ec31d0a1a 0x20dc0b381491a4e 0x79c12e8263109e) (w 0xe446cc431d863a 0x362a1c3c387071a 0x29160cd88d915ea 0x235257ac68918e9))) (q (q (w 0x11e4455431d863a 0x6244e1822c9a4f 0x2a4a4e1c1490422 0x13ac6c98c4d0876) (w 0x143c1c6850d0b9a 0xc7618e88c50b76 0x2c6a21dc5bd0c41 0x2aac27a4d9980c6)) (q (w 0xc7446a4d9d8b8a 0x134467b84ce863b 0x143c28581951b43 0x369620285a09b47) (w 0x13526d3c1370b41 0x16f461f4da98692 0x192c1fa8588987f 0x142c2868c4d1156)))) (q (q (q (w 0x368c45c464b8a1e 0x1b944ea87f89b57 0x82c32588d48ff3 0x66c18e8195041a) (w 0xa2414d8d948c97 0x192c27d88d49b2b 0xc740cd8195041a 0x2db65b684288c97)) (q (w 0x6a60d481ad097d 0x1ac20d6c43f11a9 0x23b26d6c28b052e 0x36be484893311fa) (w 0x36c6109821513c9 0x36ce0c489ef0d45 0x368c03188b90292 0x97c12c87bf106e))) (q (q (w 0x18c5f04db583ce 0x10f44c6889a97c3 0x59c16f8be10f7e 0xfd44558db5109e) (w 0x14342e5858907aa 0x231443381e70a16 0x654106820b0c96 0x8b24c6c19b063a)) (q (w 0xa7c4c34db5828e 0x26364c688d49b6f 0x16226dcc5510d55 0x142c28683f50c72) (w 0x67c0cd83069b77 0xd4c5814dbd863a 0xb4c1ea89969607 0x16e431986210b12))))) (q (q (q (q (w 0x23746dd88ab11aa 0x654105820d131a 0x142c0cd850d0a22 0x82e18e886703ce) (w 0xe441c6843d0925 0x143428885b90c3e 0x96441b438d892e 0x36f434f81890292)) (q (w 0x18c45c81e70dbe 0xc7443381e7062e 0xe343df439185a6 0x16e427e86210722) (w 0x834105850d0a22 0x23540cd831d032a 0x22aa0cac20b0b92 0x1c520cac195035a))) (q (q (w 0xd4c0f3842b0ff2 0x192c462819511ba 0x6561c3831d10ce 0x23520d6c0630311) (w 0x268c5814195832a 0x1ac43ad420b9212 0xc762a48986841b 0xc621c6c22b0631)) (q (w 0x7dc54186e11b2a 0x14340ca858b11a2 0x23440fb81ad0a16 0x142c28681950b16) (w 0x20dc12e88670292 0x36ac12f87bf04b2 0xc6c183439184b2 0x67c0cd85b90c42)))) (q (q (q (w 0x14446c583910a1a 0x13b46c98a2a833f 0x2d2c46285898b76 0x52411986b91346) (w 0x1efc3ef88b9016a 0x99c16288371b46 0x2344287819b148a 0x142c28681950b16)) (q (w 0x362c1448391109e 0x172646c819f11ba 0x6542c58a1511a1 0x1cb4693850b0a1a) (w 0x362c14483130dc6 0x144428585fd08b6 0x213c2e4886705be 0x23640cf88dd0722))) (q (q (w 0x31b44d28d24833f 0x14342c445c98292 0x17220cdc50f0336 0x16266d188b90a2a) (w 0x98c41b819b118a 0x26cc497464b909e 0xb4c16f8d1c8fbf 0x20da288c50d0a22)) (q (w 0x7dc5f045898b12 0x59c2c482650f7e 0x219c288819b118a 0xe44427819f0c96) (w 0x14340ca858b11a2 0x116c508419b8a16 0x1e3c3968a0c833f 0x190c46c8545184e)))))) (q (q (q (q (q (w 0x3134462863711ba 0x1934468850f0a1a 0x9960cd864f1156 0x1c942ca89a309b9) (w 0x15141f184a11aca 0x24b443986108723 0x2312288c2df18ee 0x143c2868c4d0722)) (q (w 0x18ac46e863f11a2 0xe1c0cd86411156 0x16261a98aa0870f 0x10dc44d864b87c6) (w 0x143c2868be5118a 0x18cc46886351156 0xf542c446358336 0x226c626858d118a))) (q (q (w 0x10fc21b88ab0ca6 0x654287850b0a1a 0x18d41c382650336 0x1b0434480e0832b) (w 0x8ca132c22f0337 0x166c26e43878282 0x25f426e450b91da 0x143e5c983188a1b)) (q (w 0x261a2b5c4930ad5 0xc6228cc5190a2e 0x24b443945898ea2 0x3274327c92b0c6b) (w 0x274c57547bf85be 0x166c3a284dc8ff3 0x151457587f90f16 0x255c116474586a6)))) (q (q (q (w 0x6562e681948ff3 0x62241bc1490459 0x2852427c319138a 0x524686466f8cde) (w 0xb40ab48678962 0x226e109822c90e7 0x182a455cc210d66 0x100c21248b98a9e)) (q (w 0x7bc0c448c586a6 0xe6c25148d1828a 0x128a46cc3dd06e2 0x23761ee833b173a) (w 0x261a4abc2d9175d 0x18c1b842a98552 0x1aac0b28a4292fb 0x128422e83e0931b))) (q (q (w 0xa4c2f74997893a 0x27164c389b38baa 0x15da522c54d0d55 0x1a9c34a4b03873e) (w 0xb8c16c86ae9697 0x6560ca88d49727 0x82a46ac59509bd 0x24b4421420b82ce)) (q (w 0x196433e80ba973b 0x308622d84a2975f 0x309a64ec05101c5 0x17ba686c4250776) (w 0x7140b64d1d8a46 0x612692c1850312 0x17542f74d27807a 0x364e2bb88ce9b17))))) (q (q (q (q (w 0x53e0c2814f030d 0x1aba68ec29f1a39 0xa3c6c54d95842e 0x36ae67286aa9b47) (w 0x13c26becd7d0f55 0x645da4dbb82ea 0x6400e8188976b 0x36fe34a8d249b7b)) (q (w 0x37061db83bb0aed 0x370e0a182970465 0xdfa175c5d905d5 0x50c4914dc58bae) (w 0x73c2bd49238422 0x33ba2bdc1eb030e 0x33be27b8559096a 0x21026e3c5c104a5))) (q (q (w 0x26726e4c7cf058a 0x372e0ca82ff100e 0x37360f881eb0d55 0x226a6e7cdcb1b8d) (w 0xb84355489b8526 0x1a640b64dd185ae 0x374e1a7835306fe 0x260414483871685)) (q (w 0xdc69343878a56 0xa467340378852 0x50c15182328853 0x349e2ac843a99cf) (w 0x16f425a85591b1d 0x170417f86229b1f 0xd5402a836c9bab 0x37662d584ce9baf)))) (q (q (q (w 0x352e2de85671a95 0x55a6edc4f7099d 0x43c1894ddd8a72 0x376e25a8dda9bbf) (w 0x68217dc19505f5 0x6544a641a1832a 0x29260ca8a48929b 0x297215cc1950571)) (q (w 0x6544f44a5d832a 0xabe0ca82ae93d3 0x287a57bc19515ed 0x6541414a1f832a) (w 0x26760ca899c8507 0x27aa3c9c1950f25 0x65400549eb832a 0x264e0ca89928017))) (q (q (w 0x425a4c1951691 0x65400a4011832a 0x2d460ca8b50802b 0x2f2a2f9c1950be5) (w 0x6545ff4bcb832a 0x304e0ca8c1297ff 0x341a61ac1951869 0x6541844d07832a)) (q (w 0x2c9e0ca8b268613 0x34fa5fec19517f9 0x85c3b54195832a 0x15540f585809a7f) (w 0x175469f4de18aee 0x378e005876c9a7f 0x1aba6f2c1f70b01 0x198c1554de785b6)))))))) (q (q (q (q (q (q (q (w 0x2c00a872e8557 0x37ae2d5861e9bd3 0x378a155c5d50555 0x21fa6f1c0150022) (w 0x188a2d4c5a9043a 0x8b26e5c5c11b96 0xa5c3574ded8b32 0x37b42f84def8516)) (q (w 0x37c62b089ea9bdb 0x252a6f9c75b0aa9 0x1eba6fac62f0572 0xf3c2494d7d9afa) (w 0x5a6fbcb45151e 0x5e00580150022 0x18026fcc1b50c09 0x174c2274dfb93d6))) (q (q (w 0x37a60088de8889f 0xbf617e82f90341 0x8b257ec51315f9 0xfac25641ab8356) (w 0x15342bc4dfd8c8a 0x37662958dd89bff 0x13b2698cd3109e1 0xc146834e018d76)) (q (w 0x6400f8b009c07 0x252e315894a9c0b 0x2bac3058c791065 0x31e602f879e95d7) (w 0x163a703c55d09d9 0xd3c6354e098ac6 0x19146174c6b877e 0x383629c81a09c17)))) (q (q (q (w 0x383e26883ab0a7d 0x354a708c6e50ed1 0x1d946ff495592aa 0x218c31b88cc9bff) (w 0x367e28d8d9e9c27 0x15e270ace11062d 0x3921dcc5810772 0x12343d94bf197e2)) (q (w 0x1584524448d8912 0xff270bcaf70582 0xd4c5bf4e198a86 0x38761aa8d769c37) (w 0xbd24aac95511d9 0xbd64978247039a 0x2b161f18ac511d9 0x31562bb833918a9))) (q (q (w 0xd4c47685950e01 0xc4a380c5450e8a 0xd3470c47518ea2 0xc4633983109c33) (w 0x387e2a184af09d9 0x37d26f3c2d51bcd 0x1aec630447d88fa 0x1b1636284989beb)) (q (w 0x15da710c2b90c01 0x5f46264e2396ee 0x248e0a389229c4b 0x3402516ca2d084d) (w 0x2a4a713c1a10ad2 0x18458e4e29808e 0x323e64782fa963b 0xb144a04e2b8c46))))) (q (q (q (q (w 0x18841e78b449c5b 0x34bc60e4e2f8bb6 0x38c63b18d289a5f 0x38ce1a6815f15d9) (w 0x34940c486971b99 0x38de14482329c6b 0x38e6131825d1049 0x1dba71dc5431899)) (q (w 0x8c24d0c2331342 0x14cc17d4e3d9246 0x390653680e29c7f 0x209a721c1b502ad) (w 0x38fc4b44e459a9e 0x11443d94e47992e 0x25a44a083af1c93 0x30fc71785670f26))) (q (q (w 0x37742694b45968a 0x38fc2c54ddd899e 0x38fe61a8559192e 0x13c261fc567187d) (w 0xbec61f4e019c02 0x8ca61fc7930586 0x2fb46094e4b94da 0x393e23a86009c9b)) (q (w 0x15742ad83930341 0x16ac2ee85df189a 0xab2728c5310a66 0x682729c5590ab6) (w 0x2f3c3028e558a66 0x395e30085ab0bbe 0x396629981b10b15 0xc2272dc9210461)))) (q (q (q (w 0xae41668e5d8ac2 0x398639e8c6c9cbf 0x188a731c96d1241 0xc244ce855f1c92) (w 0x25a430085330a62 0x170431685db103e 0x399600281569c93 0x399e6d081af09a1)) (q (w 0x11d62ee84750c05 0x313270cc15f1c31 0xd4c6684e699ca6 0x39b60af83fc9cd7) (w 0x16ac2ef8bcf0341 0x313e27b8c4e9cdf 0x38962d585cf1c49 0xc22738c24d07f9))) (q (q (w 0x1e145c84e738ace 0x1c3401b47858a12 0x177c7064e758d3a 0x39de37e8b929c1b) (w 0x39e62fe85ab1b41 0x20c273dca07084d 0x305a73ec54318c2 0x38343024c1780c6)) (q (w 0x305a706c2b90c02 0x144c6f24e7f87c6 0x262e2e7898a9d03 0x19822c4c0630b11) (w 0x230a330c5391bf2 0x14142838b570a1a 0x143647f8de48a0f 0xf641df854b1615)))))) (q (q (q (q (q (w 0x2c2e19c8ddc91ff 0x1a025abc1ed1bdd 0x25844ea4df99a0a 0x28e651c8b009d07) (w 0x2c12742c0191b7a 0x33946e84e878ace 0x151c18e4ce585c2 0xa5c01a8ce4863b)) (q (w 0xc6418b8a710312 0x5240fb86e50d4a 0x25864b0831899cb 0x29e2744c1430459) (w 0x398c50940c38186 0x29e60158b6e9427 0x2efa5b7c48f1ab1 0x17145e74bbf8c5e))) (q (q (w 0x69e0d38526979f 0x38fa293c403084d 0x13ec7284d598c76 0x39463168e5e9c7f) (w 0x367a2d4c21b0b51 0x140c28c4d9f8a06 0xc76282831c8a33 0xd9a635c3d918d5)) (q (w 0xd546e943678292 0x385e31d8e169ba7 0x2642518c5091461 0xcac6e944cd899a) (w 0x374e1628e169323 0x341270bc0631771 0x298c2504e5f85a6 0x14ac65a8b1494c7)))) (q (q (q (w 0x18142ef8e549cc7 0x3a2e15c8e558c02 0xd9a730ce610d7d 0x94a746c9a31506) (w 0x13822d1c5a30b5e 0x37c418444e19806 0x2f44316881f1c92 0x197e32f89689807)) (q (w 0x15524dac9b50d01 0x266c72d4df1841a 0x339436e87911cb7 0x52417281f7062e) (w 0x3a460a382309d1f 0x1b6c36e89331cb5 0x284e50983129cb7 0x602749c7750d39))) (q (q (w 0x28e40c44181979a 0x325c0ec8d8e9473 0x13e42b28be49d2b 0x39ec32d4e97896a) (w 0xc5c68286da9cf7 0x7cc0f686b09d33 0x14cc72c85fe83db 0x18b464b8559133a)) (q (w 0x33e46274e598bb6 0x2dc40d04cf9896a 0x156458f4b7193d6 0x2c7e09d813f1046) (w 0x4400a800b066d 0x3a762d586009d37 0x3a7e2e284831cad 0x69a492c92501c1))))) (q (q (q (q (w 0x1dbc46c8ea18516 0x1ce437a87310466 0x1a1c34581e91336 0x5240738bb90d06) (w 0x230441f876f80c6 0x8cc62886b89d47 0x120c72b82891d4b 0x1a2c55a4ea78b8a)) (q (w 0x182c5d389ce9d53 0x1e446b3850911fa 0x273e19685970e62 0x136449284031d52) (w 0x17a42b88e591d46 0x3aa621f88e69d47 0x84c6d54eab9166 0x2a0c1188aa9006e))) (q (q (w 0x7a40f7899b1212 0x2ee434186810d0e 0x22a4031814901ce 0x266c71b4ead914a) (w 0x22f43418e570292 0x171421f8ab508f2 0x395e26c8ead1c6f 0x20ec756c43f105d)) (q (w 0x294272bce571d5f 0x3ac60318a518292 0x20ea759c8a5105e 0x167c759843f1c6e) (w 0x19144574e379cae 0x38de7518e370c7e 0x5244cd87391341 0x11e472bcab91343)))) (q (q (q (w 0x1dbc45786451d47 0x38dc27d883b117a 0x204271bc5710bd2 0x204c401843f0ede) (w 0x15c42f48e37103e 0x1e8c14c8ea49c6f 0x3a960a487a91d4e 0x100c11886c3139d)) (q (w 0x15c426c8ea50b3e 0x39643db87c70292 0x1ea427d863f087e 0x38dc3e187ab0f72) (w 0x389271bc30d04d2 0x3a964d086010f12 0x8c272dce5b062d 0x3ace10a8ea78336))) (q (q (w 0x166475acba71461 0x24cc3988dc30462 0x1a0c340868b1336 0x2e4c72d4eb78292) (w 0x5241458297179a 0x266c5e68a809d73 0x3ae4509823305b2 0x39c64e80570cca)) (q (w 0x3acc44188cf1d6e 0xa642364a138292 0xcb41ba837d12ba 0x15c38386650656) (w 0x1e145dc8eb900a2 0x3acc50981f7133e 0x2492196c5e90292 0x27543f94375880a))))))) (q (q (q (q (q (q (w 0x3821bec6890dc6 0x266c6b147859206 0x1fa617287e89207 0x7dc03181491771) (w 0x284e47188c113ab 0x39fc540c76f1175 0x150c6184c9d8bd2 0x39c0af83fd0d0e)) (q (w 0x18c1f18ae5069a 0x327441c81f714ea 0x2b2c46f4c319c6e 0x22f421f88a49ac7) (w 0x3adc4ea8d629d6f 0x275671b8c311d5e 0x3274618ce7f1071 0x22b43208ea2993b))) (q (q (w 0x7dc70b4ea39176 0x39a70bc1491d46 0x22444b7437d86fa 0x1a2450988918dc6) (w 0x11e403180e706fa 0x3a8c0fb8e17114a 0xc5a1becc9d0a02 0x39c34486e30fd2)) (q (w 0x20fa3f4c06303ee 0x39c3f486891122 0x20bc0fb847900c6 0x275464e837d1072) (w 0xd40b6437d9c6e 0x8c42b989788fd3 0x266c481893316be 0x52434e869b0d4a)))) (q (q (q (w 0x29c43f481889123 0x1a9c36b86951122 0xa5c72d82e3031a 0x5244cf8e8f0516) (w 0x252c3e3469583ee 0xa643d184830d2a 0x13643de899f0512 0x1b5c21f87b68daf)) (q (w 0x1f0c3d587b90f82 0x13ba1bece3706fa 0x39da36bc52b1a7a 0x305c3088d6707ae) (w 0x1cc43408933169a 0x224603180e70d16 0x162413881e9130d 0x1f8414481a108be))) (q (q (w 0x116c70686010cc2 0x305c24e8d6707ae 0x29a447185db1d0e 0x266c3988dc31122) (w 0x18c07386830d16 0x220c467881b10a2 0x150c27c84b50bd2 0x38cc572458998c2)) (q (w 0x16244bcc1f714ea 0xd345fc45898dae 0x1bd457684d313ab 0x2ee4343815f0282) (w 0x13e425a80e715ca 0x1b5c6b181f700c6 0x305a2c4c37d0b12 0x399c473889114a6))))) (q (q (q (q (w 0x12d427b852b1cb2 0x224640f888711a6 0x2244509ce7f11bd 0x39c341899b1b86) (w 0x3372448c85300c6 0x294e27b852b19f2 0x7345fcc8810d55 0x1b8c18c83170516)) (q (w 0x1a240a181471212 0x2ad45728bb90d02 0x7dc031888711a6 0x22bc23c8a5311be) (w 0x16261be85891122 0x1b5c41789791071 0xdf42c4883b087e 0x22465bb857e8b13))) (q (q (w 0x7dc1f189798a86 0x1edc3e08c9d98c2 0x16243e1843f0dae 0x1cc4606437d86fa) (w 0x39c341868b1342 0x2184031863f0b13 0x18c2c44d3d90d2 0x34f4321825d1092)) (q (w 0x97441345899cfe 0x38ba2c4c589104a 0xdf42c44d3d85fe 0x385e12e885e8b13) (w 0x38de21f8e33908e 0x211a72dc43f10bd 0x162471b4e77887e 0x39fc434458986fa)))) (q (q (q (w 0x39fc4284e8f9c6e 0x38dc36b8e8f04ba 0x321a2c4c37d0b12 0x30fc4a04c878906) (w 0x3a8e12e87ae9d1f 0xdf42c48eaf8f5a 0x3ae621184468b13 0x3af62c48ebb892e)) (q (w 0x294c72bce571179 0x294e32484791076 0x264a75fc9a11179 0x2d0a4c9c32703fa) (w 0x160419c81410a26 0x7e41f38b1d1772 0xa244c94b1d80c6 0x109c47e822f05a6))) (q (q (w 0x2c743cf812f125a 0x266c40f8e8f11ce 0x1bd434089331212 0x1a0c75f86870ec6) (w 0x22bc23c886b0c92 0x20ec52988df01c2 0x1f0c75e886b115e 0x24c21bec37d0b12)) (q (w 0x1f2a2c4c5db10ee 0x351425048778906 0x2b3e56787a294a7 0x340258ec1710341) (w 0x34f46a2c47108fe 0xc4c5ab83169d7b 0x51c6924b579726 0x1bc065811e9d83)))))) (q (q (q (q (q (w 0x3b161e280969d87 0x3b1e29b834309a9 0x239a764cc3915b5 0x63417b4ecb935e) (w 0xbde2388bc2831b 0x2f0e117859f1249 0x1802766c1d70341 0xf8c4e74e3f9c7e)) (q (w 0x1cc421384a10806 0x3b3e340868b1212 0x384341899b1785 0x173c56d88e69787) (w 0x3b4623c860112de 0x1a02769c3df0aed 0xb9407089251a32 0x214a76ac7fd1a33))) (q (q (w 0x11fc00b4ed7887e 0x7cc5c94ed988e2 0x150c55583fc9db7 0x242462885970c16) (w 0x16247394aab9266 0x11f623c862f08fa 0x1aba089c113011d 0xc62628c28d053a)) (q (w 0x3b4a76dc3131db6 0x3b4e5a6837f0a2e 0x3b7614882a30d5d 0x53469a833f131d) (w 0x100c6ab86fe829b 0xefc4c7c4271102 0x62c6f74edf9212 0x19945abcb571db6)))) (q (q (q (w 0x3b86109822e9db7 0x10ac6768e1912c9 0x183a70cc9091266 0x1ff2771c6cf0f22) (w 0x1a0448489331aba 0xb743ef4ee581c2 0x244442187f09dcf 0x3bae12082689dd3)) (q (w 0x101471e4eed86fa 0x59465982e9084e 0x2d1271ec211048e 0x38f44a988e70b7a) (w 0x2444484892f05a6 0x17a434186811336 0x38440f88d3061a 0x28525a2ceed06fa))) (q (q (w 0x1458548f591ea 0xd341e68a9306da 0x12d427c8aed09da 0x2fe2585c5bb114a) (w 0x9cc0a18147116e 0xd34117823115da 0x91c0af81cd0856 0x24444848d4d125e)) (q (w 0x2ad434186811336 0x2d141be82111966 0x2c0419f8ede84e7 0x32cc70c84fb1072) (w 0x325c6184b45906a 0x2bb44188b45107e 0x10ac169815f069a 0x10fc4178d0519da))))) (q (q (q (q (w 0x1a1c39c89090dea 0x2ad403186830d02 0x9ce1be82731076 0x2d1636788430f49) (w 0x35fc7478e2f1a89 0x351613987c29863 0x2b3e1448299159d 0x331c36687131a15)) (q (w 0x3bbc5a287909ddf 0xdf43d587af0422 0x106c2694b4584e6 0x8c414481410c02) (w 0x12d427c8e25045e 0x3262777cd4d0f72 0x109c76f859b067e 0x1afc39e86b91212))) (q (q (w 0x32660a482111966 0x157425f84af1899 0x3a942fe87930a26 0x303427d81490c86) (w 0x32643e084fb1c4a 0x1afc39e87bd0f52 0x190c77786c10e5a 0x2c0c294473d8422)) (q (w 0x2d341f183bf142a 0x318436b85430f82 0x1ae465985e90f72 0x1b0439686bf0ec6) (w 0x1edc5a286431dde 0x1eac1088d45087e 0x1edc39e837d04e6 0x2d143d5837d087e)))) (q (q (q (w 0x39e2294c2731a8a 0x116c289873d8cc2 0x1f041f18a150aee 0x13e463086d70a86) (w 0x1cb46a687b9096a 0x1e343c786c30ec6 0x2d1432185290f22 0x10fc3db87ab0422)) (q (w 0xdf6139837d1a8a 0x1c9a294c4831c41 0x3a5c24c87b91206 0x1f04680851307c6) (w 0x116c238847f0bfe 0x3bb47478c3f1c8e 0xdf43e385db0c56 0x1ea46a2843f0f6e))) (q (q (w 0x13d2139c2730f56 0x5f46ce437d8ad2 0x242449985ab0b9e 0x2c0e05a87e282fb) (w 0x6225a2c1491031 0x1a840c44b4d83ea 0x4400a8330981b 0x32661a483430726)) (q (w 0x2ffc00a83350841 0x2ffe1c980110016 0x3b6a6a2c1711d15 0x388605780b700a2) (w 0x38726a2c13b1a89 0x38761b8836f0676 0x259444083bb0ea9 0x1ce44c747558856)))))))))) (q (q (q (q (q (q (w 0xd544824e259212 0x24cc7644e7980a6 0xd241984ea59212 0x10841ef8d989db7) (w 0x220420084030dfe 0x19746df4d99884e 0x241c17e89929b7f 0x241e162811f1b06)) (q (w 0x1084483812d088d 0x120c64386010b5a 0x214c40f87e3058a 0x9cc05a80ab0846) (w 0x1ba4194490784de 0x241c32484469ddb 0x23f2483c42304de 0x1d544b2842703a2))) (q (q (w 0x241e483883a9ddf 0x3b2a778cec90ff9 0x24bc49586cf0f22 0x20ec4838b7b0c0e) (w 0x2dee76487f0920f 0x1b8c1c6c38d0311 0x39434386891506 0x242421f8b7a9d93)) (q (w 0x5245854b7b9266 0x3884573818902be 0x2dec36d869b0dde 0x22a4456885f03ee) (w 0x9cc211843f10ea 0xce457e4b0b920e 0x12bc2d885fd069a 0x15745e78e6f07fa)))) (q (q (q (w 0x3a2c75b8d45031e 0x204436b80630906 0x13ec21f82690fae 0x16ec0558b0b0c7e) (w 0x2bf613980b5120e 0x273c71081f71d91 0x28cc344868b0dc6 0x10ac19589330a12)) (q (w 0x2c2e48484270806 0x120c6cc8a6f131d 0x2c2c3e8886910c2 0x142405b80b50156) (w 0x24cc4b283bb0656 0x150c63089090856 0x24cc48484d912ca 0x12825bdca3b1617))) (q (q (w 0x2dec1394ac99592 0x3bba57ecafd120e 0x1364484893318f6 0x2bf42b88a3b016e) (w 0x9744234afd84e6 0x3b7a710c43f16f7 0x21242418d9914de 0x142463d825d0f9e)) (q (w 0x150c630842b0776 0x3884499890912ca 0x259447e81d10eaa 0x31ec49984d9084e) (w 0x2ac05a80b71212 0x142612e88508777 0xeee71083bb13ce 0x120c3aace3f19fd))))) (q (q (q (q (w 0x97471b87cf1b92 0x2bf418686430776 0xeee13980b5120e 0x2aac0b882b91d3d) (w 0xae648384fb0c7e 0x341449586ef1b31 0x18c63587f105e2 0x22a465980b70156)) (q (w 0xeec05a87d70906 0x241c21f88ad04e6 0x31dc4f089ae94df 0x6224f0c2df198e) (w 0x1b3c17489231b9a 0x366452187151256 0x295c6358afd86aa 0x120c34d86ef00c6))) (q (q (w 0x21943e888691616 0x2bc05b80b50156 0x295a585c9e11966 0x32cc34d86ef15fa) (w 0x28ca57ec06318d6 0x2bf44848d9914e6 0x18c63587dd1966 0x3b7c27c87d894e7)) (q (w 0x1c9c39287391c32 0x1f74539845b142a 0x1e5c67d4a739966 0x38646ae899909f2) (w 0xb1432189091266 0x16b42108339130a 0xb1464386010a26 0x2ac1f18a730906)))) (q (q (q (w 0x190c05780b7016a 0x24cc77747979616 0x1a0407249999212 0x18c57ec99914e7) (w 0x2dc26c87971617 0x9cc4838a6f1966 0xb143aa47978776 0x28ea3aac63f0906)) (q (w 0x1e5c27d8a6f9c32 0xa1ddc3bb120e 0x109c1aa84051c0a 0x1c9448488291542) (w 0xf8c2508729137e 0x25923cbc43f105e 0x20a441a8edf1cfa 0x1c9439c89331212))) (q (q (w 0x2cc1f184a10e4e 0x1e5e21f882f0f2e 0x16c41a68339149d 0x15745e786ef07fa) (w 0x3a2c13482b902e2 0x20bc40184830eaa 0x13ec31f80ab087e 0x241c13987971072)) (q (w 0xb645e642b98776 0x2c2a4b2c3190626 0x2cc3cb84d91052 0x9cc48382b90f9a) (w 0x11f447342b98776 0xae43f188af103e 0xeee4298273016a 0xeee1dd824104d5)))))) (q (q (q (w 0x14a223ec1d115a9 0x176c24185891ce6 0xeee75d83ba8f2f 0xe3637286a50719) (w 0x18c1f181f716be 0x2b565eb84a0920f 0x3a2c100855d1579 0x29a447187a109f6)) (q (w 0x2b541ea83e307ca 0xeec21f88b30bd2 0xae43f384831046 0x9a255ec273016a) (w 0x241c40d4b0b8eaa 0x201e62e8797100e 0x1e5e3eb88110f2d 0x1f845afc063181d))) (w 0x201e05a880717af 0x201c27d8b1f1cb1 0x18ac21f80b50f2e 0xf2f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(17,515044718053547161499015979150),(27,12618906059741294002183),(28,1026920227353051161),(32,6494006103054195196039),(34,13825794191),(52,10201727113),(53,131956429430928),(60,139650863194294),(83,100067639189659),(94,233649442422792),(97,66497856775238581711151237),(109,117658684162199),(111,8117535719683770228744),(123,13134536697922923634724),(132,4685909879624235917343),(133,63473212927219888730776961222961381420),(137,467994533489602041545992814728),(153,2576128490155799620174094440783916),(154,114859759342597481028878381),(155,218259904036963),(156,108312969494662),(166,13135468944695324999685),(167,89471284000410157895974916),(169,8707908163811694452869),(171,98967590576260),(172,125356406571173),(173,125355869642884),(174,125356406513796),(182,10847144912193109417990),(187,1121523314164293729),(188,126455515504774),(190,124830852181167594860961879),(192,1000345016164241254168012292104),(198,311992928758686608703401328670),(202,631425893670518123384773517474),(205,20736843796),(207,995348848325410876),(208,102266259734690),(210,1603350193599430733),(211,37480832969660160073408558),(212,1603336999258267693),(213,11363685274753373192237),(214,162730942431257),(234,1585320399242240021),(246,15089945617330784911409),(261,227056064061495),(262,1652879341253935148),(275,837769598330101906),(289,11437229051170506792998),(306,270245118056013844),(313,9335092931777203462164),(314,572017630178050079),(315,93998483759847569669636122),(318,66498963579883003948712076),(321,105015844151461),(330,1711436584052023325),(340,20771337592410081520240228794521468957),(341,2535605765745018684318307206922268),(342,1144034165945630846),(343,869298644079460514),(348,76473081297118853446950937),(349,572024230469533743),(356,9445872508950931742893),(373,210015244214303),(378,51510140682738183577860897397419638814),(379,139104865722574),(381,1148524020670759074),(382,869299743725289634),(388,77380661434355418943291554),(389,9335178533710866424028),(392,34156139261156903927382064),(394,1715907196317302832),(398,279808000370424893023302664236),(404,1459221259950268420),(406,344405634739981862461854583818729755451412),(407,138554573168781),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(416,13503584177088541343790),(421,125358017388676),(432,1585329198691262513),(433,126457663250566),(435,13209201878897367900213),(442,47830433693715),(446,74357461319989076585472166),(447,15053020595190753755202),(449,923326993851793540),(451,6247616059698279057990599152410644),(452,932334193106534532),(454,15975173130948530315272),(455,986377388634980484),(456,572019281996030039),(457,119860593524899),(462,59152694578462176571797440854736879652),(467,594278926303732231058777817224),(468,1153060606586691772),(476,1657386792527716400),(477,626472621802425019663250792473),(479,1860056472676393039),(480,15495760461860801396750),(496,123314603042287727034376258),(500,1026941675413602445),(510,1071984270166769830),(511,1148557009912176828),(532,12080947341),(541,9445881521099197178046),(551,15385147558010829815834),(570,1139540462795194525),(574,13577871053488552017967),(578,1139543210634780829),(582,1148554259522642124),(591,508967237542707248),(601,222108194734179),(603,15436906723),(614,140754468380829),(622,1612349146651181143),(624,1400676115538296870),(626,139654687866966),(627,170427993727014),(631,9335174030110769250484),(633,14021128846212858519629),(643,1035890043883544624),(644,1121528261563514934),(645,1612476690469806167),(646,1607847196626649153),(647,436899745752383536),(648,572017631654584375),(652,279807395833728110513388732462),(656,130307430326404),(658,2271899778577775274351287710793772),(659,22951977047),(660,9445872513895646904477),(670,1080994217999302828),(671,1135039063399170220),(672,1135037413527748780),(681,13503521126143398363182),(682,13503584176538181550126),(683,633898146676441616215547707565),(693,42540468498611523239314187048550318286),(694,1144046262788145326),(695,633902075796053850299794063534),(698,3137817),(701,111232096386003657017384968),(708,1153061709319733421),(720,1878068121400131634),(721,1130507972356915350),(724,77380661434346623454322867),(728,124809335308436),(740,486445391383289909),(755,1144052860663316666),(761,77078097884015240020369570),(786,1153061708313116862),(787,15302172813),(794,1725066679610228791),(805,62129319977047),(807,1724948482110242871),(812,1751936540138848260),(813,1396185707164516383),(814,1769950938648330244),(815,9445881522749269713084),(816,77380587552798587014054061),(817,1751958533056086060),(818,1823994134176776196),(819,1842008532686258180),(820,7748447747163028619411),(821,15385147558008749203476),(822,22079610960),(823,4169401060401426366472),(824,176478126571600),(825,1445717610041311280),(826,1860020734655873062),(827,14462598659849064669190),(828,3318031),(829,3514641),(831,193520556793885),(834,3449113),(836,3514649),(837,3547417),(838,3383583),(839,3514655),(840,3547423),(842,21103786607844871784685822234851713044),(843,3252519),(844,3350823),(847,3449129),(848,19931537416),(850,3547433),(851,1769972931565568044),(852,14352044320389790793794),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(857,277330607695589446404865884176),(858,74357719596934553157623974),(861,1144046262788087982),(862,3121461),(865,3547445),(866,170980568432720),(868,1153060609605869629),(871,3547447),(872,4686036006805437022256),(873,68916889231285583149793437),(874,292768064666279956),(875,9335174030110903541940),(876,80273342496875),(882,3547457),(883,9297978754048064987190),(885,3252549),(886,3318085),(889,202865264607240),(890,3481929),(891,3514697),(893,12876304794493026664514),(894,14942340130748496445506),(895,14610298737421724516418),(896,572019281995948114),(897,15237560094622271291418),(898,1026900988382969956),(899,3318109),(900,981897982156210240),(901,2924887),(903,3449175),(905,3514711),(907,1134987379439861884),(908,1143994578694602878),(911,2515281262251981717995589676318748),(912,1080944183911415920),(913,963850593599782998),(918,3514721),(919,819735405523927094),(921,1035908187637710950),(922,684627416702812184),(924,3416421),(925,3449189),(926,633901773380113489857359872180),(929,2941225),(930,572024230469492823),(931,3481959),(934,307042983687519092713074475057),(935,15053047628335000698926),(936,2398355985746165399560),(938,76473745654668519399465057),(939,1008926177124515936),(940,4685720713594532995080),(945,3481969),(946,1720444884831576111),(949,1860053722890649650),(950,810728206269186100),(951,307042983392402705582743822356),(952,1080947483116970008),(953,1603340847750348853),(954,1878056574514593845),(956,136902083264576),(957,1134992872366907445),(962,47833453633556),(963,6247244621162532862840330510303238),(969,1139516821281816738),(971,5172640921855209851526372571422741),(979,138003474841748),(984,548888),(985,136354073264332),(991,572025877991792695),(1001,1878060425020194852),(1007,292768064666525749),(1010,563012082606809141),(1012,10847144912193109417993),(1020,1400652473018236964),(1029,1116993323170717828),(1030,8412665660499171639437),(1036,107605761626495690752827428),(1038,1148557009173881015),(1045,563012082606768181),(1051,1387164214594281522),(1057,1396151622304153631),(1063,292766964349435912),(1069,8560329705973257527462),(1075,13134644792563942072373),(1081,98967590576277),(1083,139103053307932),(1085,77380587633869427754893516),(1087,633902378470275642222282490038),(1088,1788117074393448452),(1090,279256165937225748),(1092,136349240836228),(1094,4169450602746844749841),(1096,508967237542608944),(1101,1387177408666705956),(1109,419248647505922664539475915849179544715280),(1116,1720444884832018511),(1122,188023401308247),(1128,1333121019401314312),(1130,1612356293946564646),(1132,1585447395251560456),(1134,13135667103081949831245),(1141,1441187618913443871),(1142,188023401275474),(1143,139104865722396),(1144,76473782579684604398510133),(1145,1008928926440513742),(1146,154488967798876),(1147,436899743067701256),(1148,210015244755006),(1149,1720444885032951839),(1150,210015244410942),(1151,572019280922140720),(1152,27716673606),(1153,1878060425019826196),(1154,47833453633544),(1155,4169401045559898480661),(1156,3383639),(1157,47834125090824),(1158,56630687875127),(1159,6912925751),(1160,3383607),(1161,2547993),(1162,279253417023709204),(1163,3416445),(1164,563012082338471996),(1165,4612235516962065317968),(1166,563017030879158364),(1167,563017030409396301),(1168,210015244238899),(1169,51510160965148391581760664216128339974),(1170,47834258939924),(1171,47834258939921),(1172,194072325636151),(1173,188574767497271),(1174,22951944243),(1175,170428463505461),(1176,1153061709319864540),(1177,3383679),(1178,4686035995257544867871),(1179,3121521),(1180,37783433377478385121067088),(1181,11363464594523139842073),(1182,11363568183911840456729),(1183,1148557009912430812),(1184,1148557007965921468),(1185,209461327659056),(1186,1157562001888608320),(1187,13540387581146570522690),(1188,508960090381033480),(1189,1148557009912299708),(1190,76171182117838041390874757),(1191,3137889),(1192,25703489616),(1193,141295700901952),(1194,495452590638293074),(1195,1720444884026400827),(1196,1603336998251692068),(1197,2892119),(1198,436899747228958790),(1199,2892097),(1200,436893148682616880),(1201,2398355985748044693540),(1202,14906410433264178700348),(1203,9445872513898734166197),(1204,1153061709319864508),(1205,1720444884831707191),(1206,3137857),(1207,1148557008301686972),(1208,292768064330924070),(1209,27649646684),(1210,228700096462856),(1211,14942159953224739758086),(1212,1076422439858733104),(1213,1724940787072729168),(1214,180325276221465),(1215,136349710721076),(1216,9445872508951536042172),(1217,1607847196626649136),(1218,27649646672),(1219,262470492037476332793191841836),(1220,896315842521899142),(1221,1153060607592718397),(1222,2150098843603716468584701136879620),(1223,7221384604042931439801549424443396),(1224,262470492369517728868474404903),(1225,5192923322692747408753945948192913),(1226,175934678769712),(1227,123323420671532150286983234),(1228,124826276852664423712047108),(1229,3416373),(1230,1148522920622260386),(1231,4169419059958877954068),(1232,126039962567322489535766548),(1233,3383655),(1234,2941285),(1235,210015244476478),(1236,77380587593335931865440464),(1237,140204712927420),(1238,14020088513050473963580),(1239,1720563082667417662),(1240,77380144857964061660651685),(1241,1711436585125765173),(1242,154485075099686),(1243,14020097521897922011165),(1244,1121495823218556952),(1245,136892821962776),(1246,226503757905980),(1247,3449161),(1248,4612235510912603635741),(1249,3726512549107098583048),(1250,517249969098023311461261407400700556984364),(1251,163281839292464),(1252,9076816018191502762162),(1253,1108009767845454002),(1254,2271904730338006202848682145497134),(1255,1069618581469871414994426028097),(1256,3137879),(1257,210562315862086),(1258,180333263233032),(1259,616568497283720817802066059390),(1260,9445881522749001547998),(1261,53331683213320),(1262,436899746759098376),(1263,53331683229704),(1264,572004985794388021),(1265,10201726985),(1266,262474420603587145679784525828),(1267,27649777761),(1268,76171182117838041390874820),(1269,1139514621721690274),(1270,3023145),(1271,28790497360),(1272,1878069772278267964),(1273,563017030140919868),(1274,4612235510914415722556),(1275,1387141674270367780),(1276,14021128846212858257453),(1277,9335097462319832735908),(1278,1396172513494884405),(1279,1603336999258325045),(1280,572024229395660862),(1281,4686022487208448499743),(1282,9224480046622017282231),(1283,2810167),(1284,1333121018596032550),(1285,9335160511064878760114),(1286,23623245921),(1287,4612172460519632535612),(1288,436899745752399932),(1289,1117024655492980756),(1290,193521630584924),(1291,314470321470415540720478142508),(1292,9445818464106941382829),(1293,53332488675398),(1294,20871569478),(1295,633901471333153050184327495884),(1296,100067437764742),(1297,1148555905367113890),(1298,4612235516959917588540),(1299,4612235516959917514800),(1300,1044961022799282309),(1301,100067236438150),(1302,391858251249369126),(1303,188022327394355),(1304,945824577910313307722951958572),(1305,2293785),(1306,5839044633),(1307,13355376665),(1308,4169401047208830468104),(1309,3375129),(1310,9076870067985173766183),(1311,1153060608666992797),(1312,193521630584849),(1313,1787965337157812228),(1314,119688342123810798424244268),(1315,75868175800576053846638739),(1316,633901471333153050184327233708),(1317,18790686737),(1318,9076816018191838306482),(1319,180324605132825),(1320,3726481021159048642568),(1321,115465403821325875768123471),(1322,1477242806694625288),(1323,1477242806694625305),(1324,436899746759081992),(1325,1603338098971279413),(1326,851279847053607069),(1327,4612172457769041362992),(1328,1711436585126035547),(1329,508966138030981168),(1330,4169450602750603296816),(1331,508960090381402120),(1332,1157562001888608368),(1333,21542150152),(1334,2531609),(1335,8560329651539981819929),(1336,10920981453923647135782),(1337,27649056776),(1338,508960088904638484),(1339,227057674494007),(1340,108313439338637),(1341,194072326029374),(1342,3579082725447514095624),(1343,279253416017076232),(1344,4868342843015147950763611204558868),(1345,3481897),(1346,2433305),(1347,3210102802481504731174),(1348,572017630178164784),(1349,9224227824150620070042),(1350,1396151622304055327),(1351,9445881522749001547966),(1352,1121513960731312182),(1353,117661570228358),(1354,292766964349345800),(1355,136903023714438),(1356,153933305774085),(1357,153935184863237),(1358,62128917102600),(1359,23690141766),(1360,53332153073734),(1361,35738154827801),(1362,1445681871215427592),(1363,1261037034399662085),(1364,1333121018595950600),(1365,15238055567002373709911),(1366,1711436584052031539),(1367,22079021064),(1368,66497856748212035271245852),(1369,1720444885033033759),(1370,18790686740),(1371,1333121018595950617),(1372,27917492244),(1373,1126035161940942995),(1374,628950013038270298499517423641),(1375,14020088513050473963612),(1376,1108009767241474203),(1377,14020088513050473570349),(1378,4169428084752466501714),(1379,175926223011857),(1380,193530153410590),(1381,136905304703072),(1382,138555176222816),(1383,633901773896261945780009869336),(1384,9445881518900173889726),(1385,8560320698774472663204),(1386,6510215193),(1387,28454363144),(1388,26390829408264),(1389,1720444884831707167),(1390,120960373129285),(1391,7047444454062500708488),(1392,9445818464106941358256),(1393,163279154610184),(1394,26390829408276),(1395,162730942447641),(1396,22952075351),(1397,7748497031952146794153035915075636),(1398,1121523316177813670),(1399,66497856833787026402869393),(1400,631419243840446821342454792354),(1401,1117010917370028164),(1402,235848801165337),(1403,869298643609600157),(1404,1062975421307985957),(1405,15385147566807594008612),(1406,314470623664963439931160592388),(1407,66497856833789775383339156),(1408,1477242806694608904),(1409,1116978473051824149),(1410,8781695141208258961583),(1411,62128917282841),(1412,34156213174254881468710950),(1413,5132066196709740583933114693386337),(1414,1612356293946564678),(1415,9076843046387409543207),(1416,1153060608667295932),(1417,1603389776018030628),(1418,9445872513900143747260),(1419,1080981565830127687),(1420,77380661366797577248817318),(1421,180333128056840),(1422,8523233532201361793186),(1423,1085495069048594558),(1424,8449626707038779580580),(1425,180325276221457),(1426,9298023808193663434908),(1427,76473265944715673285705885),(1428,38387564200843728251985937),(1429,1612349146651205687),(1430,131951059542065),(1431,66497856797758229383905413),(1432,77380661420849021799112913),(1433,1612345298226176038),(1434,4686035992509906690079),(1435,1080969475564880037),(1436,1477236207812411397),(1437,9076870068535266418886),(1438,136354945851492),(1439,633902378211998707192077582498),(1440,1130533264211607716),(1441,77380587570812985120686244),(1442,13135468948546837250101),(1443,1657456062096048176),(1444,869296994543485073),(1445,1328620168083259436),(1446,1333101226245627912),(1447,1711436584052072507),(1448,42540427923886377474907663916414238882),(1449,1261023840260128773),(1450,175929444278332),(1451,122113314269304002955452469),(1452,3023129),(1453,1116998822943662096),(1454,1288065231247106062),(1455,7584096281),(1456,7121262956098378498064),(1457,3547161),(1458,9408979020803647135934),(1459,13209454080476299665487),(1460,9408956492909435797708),(1461,9150157074341153677320),(1462,12618969110135272095799),(1463,1148538315932745878),(1464,77380587498728999716487330),(1465,18791702553),(1466,9445881522749135503548),(1467,24763965520),(1468,1612345298024710199),(1469,1121519465470361654),(1470,136347965202495),(1471,13208440776058035019846),(1472,14462814868921438027822),(1473,170427993702407),(1474,2398324448454548594696),(1475,210560637722650),(1476,1148557009039663292),(1477,74960485212607560054669460),(1478,1603340847749963781),(1479,9408979023553701462238),(1480,195720251220004),(1481,14905541226988472623148),(1482,119687567288490562035482690),(1483,594282856124500891624589729940),(1484,77380587498735597255950484),(1485,157233451491359),(1486,12618969110134936494111),(1487,9445881516150925017278),(1488,120960709066900),(1489,1153060609606778989),(1490,180325276237849),(1491,14094897809210108289103),(1492,14020088513049668231213),(1493,1441221708136063035),(1494,1477234009393643528),(1495,19948309149407446254534660),(1496,1441220604597854239),(1497,18790686727),(1498,162730271219717),(1499,1026940575633997924),(1500,216192575000969224),(1501,14094897809208564785231),(1502,990910128676315293),(1503,9408979023553701355727),(1504,9445881522748665594029),(1505,391846156487041044),(1506,1148557009375428796),(1507,6509764625),(1508,1333122118241779720),(1509,77078097884006443927306402),(1510,1819512527936503857),(1511,8892375605650314944687),(1512,1148557009375109293),(1513,981902380337037398),(1514,3800484181233130405896),(1515,1080949678985674777),(1516,1950128466028929083),(1517,176480140083262),(1518,1400689311489646623),(1519,6510313497),(1520,292768063861080089),(1521,7674638256168252850309),(1522,9408961004756541432034),(1523,9408947493957323702462),(1524,210560839303228),(1525,1108007568553853078),(1526,9445872508951535780027),(1527,4686022469615054446621),(1528,43985028718600),(1529,436886548928143368),(1530,1148557009912430780),(1531,14020088513050138124341),(1532,846783026615450633993923690500),(1533,572025878663102524),(1534,981897982156251301),(1535,8412706209390170570900),(1536,9408961006405741690977),(1537,9408979024653212639413),(1538,119859250946199),(1539,292768063860973576),(1540,7464832944337904382840132078010414),(1541,13577366650332836921392),(1542,26390695190536),(1543,62128916733960),(1544,193522435891229),(1545,1085473625552068770),(1546,18858385488),(1547,53331682861076),(1548,99515802632220),(1549,292768064666525746),(1550,74357498236005667501949062),(1551,69823350890544),(1552,193528878342224),(1553,292764215570382879),(1554,572024230268117084),(1555,210015244755054),(1556,66498484090639526938181777),(1557,1153061709319905485),(1558,23623114769),(1559,9445872513900143747292),(1560,421992675450469732951032966912516370636824),(1561,64680704482127553788846088),(1562,9408924972108614082722),(1563,463924093772234760),(1564,22952239191),(1565,53332488675410),(1566,563003285909954620),(1567,9408979015304142626978),(1568,1612350795918622799),(1569,4169459609949858037808),(1570,67626475421783),(1571,563003285909987388),(1572,8892375604550803300525),(1573,6493974569610265034833),(1574,9187550532977523703905),(1575,1085497268072390820),(1576,14905446628856040898589),(1577,1121526065091354820),(1578,911199133069738041490151178309),(1579,9187519006128649724039),(1580,4685909891720206098463),(1581,9445818464107209556049),(1582,140204712665245),(1583,1657421977235603564),(1584,1121527164602982497),(1585,1720444884227874895),(1586,846783026726225685025485504516),(1587,495452590436966470),(1588,1148557009912316094),(1589,572019280922140680),(1590,1603340847884836900),(1591,53332488708183),(1592,68725987041367),(1593,9224480049372071608498),(1594,153935184896025),(1595,188574767521847),(1596,136349105725449),(1597,22951944259),(1598,77077913344508114605703313),(1599,9445881521099398504670),(1600,9445881514501254799550),(1601,9445881516150522241214),(1602,130304208838788),(1603,1153060608667033757),(1604,77078097838972647616594086),(1605,9445872513898734166173),(1606,1139548160517439645),(1607,9408979014204631015586),(1608,1026938368556441637),(1609,572010485164523575),(1610,4685909894467978453023),(1611,1148557009375518910),(1612,125908712800453),(1613,9445881518899099820187),(1614,9187519006122944766017),(1615,233650919079944),(1616,1396185707164639263),(1617,77379554490089513994952861),(1618,122608030015634),(1619,1441187618577842207),(1620,2547999),(1621,292764215704543258),(1622,9335137996365948010660),(1623,53331683229721),(1624,8744788127965018103940),(1625,67),(1626,8707908163813707849909),(1627,1387141674270367764),(1628,1139548157295960173),(1629,279253416822431770),(1630,68010194790009567702106260),(1631,77380144857966262831538351),(1632,9224493560170953719986),(1633,9335178524913699397813),(1634,1153060608667254995),(1636,1135039063399170237),(1637,1657386792661942337),(1638,231452566929476),(1639,572017632325795902),(1640,4685936913317299232823),(1641,62871706577752443885592712),(1642,9076622340864584368191),(1643,8560320698773868544132),(1644,8560320690527531335812),(1645,238048629981232),(1646,9335137994716412084412),(1647,7932955736241568268438),(1648,1148557009375502556),(1649,1148557009039925468),(1650,8782563164870349599989297003798559),(1651,1387137825308385300),(1652,8080475631340185878675),(1653,1441220604597878837),(1654,227054990057510),(1655,1148550411634647238),(1656,9224412492627606724791),(1657,9408924972660920205478),(1658,1008928926910300366),(1659,108313976340645),(1660,72846488539946321196851380),(1661,5192923328738667914020240177209492),(1662,572025879535558748),(1663,9335137998564367016093),(1664,981897982155882520),(1665,99516138307731),(1666,227054990114871),(1667,77380587633858430155210914),(1668,8449626711987856973988),(1669,14094852773211485511735),(1670,115465033918169381509677135),(1671,56631627538470),(1672,563017030140698653),(1673,56630687506440),(1674,6912925721),(1675,107602515458931721138618404),(1676,4685864843626015825940),(1677,1603411766250586148),(1678,14020088513049668362285),(1679,9335097462319832539309),(1680,3514393),(1681,30239925518361),(1682,89471357796394751366332422),(1683,9445881521099398504638),(1684,1657386792662081584),(1685,1585335794821365789),(1686,53331011706888),(1687,609138741206458775317889073286),(1688,74357498236005668575559814),(1689,1657456062096048208),(1690,11363649242107861958661),(1691,1148554810352263394),(1692,1950091627557437476),(1693,131957302001805),(1694,77380661434359818600587447),(1695,15237573608719084118071),(1696,1441221704109490207),(1697,544759510679549845812714553484),(1698,633901773564576422044139577501),(1699,23624032353),(1700,1333122116966621191),(1701,9408979015306290380975),(1702,1387164214124494868),(1703,9335174030108285902912),(1704,188023401275411),(1705,1612349146651205719),(1706,9408979012556504359090),(1707,1603343596529541197),(1708,77078356138428975969476770),(1709,170427993604115),(1710,14094852773211485429791),(1711,1148557009912447198),(1712,1657386790648406055),(1713,16107044960),(1714,4686022496006085288016),(1715,23623114829),(1716,2150175605558518084890695901233196),(1717,16643702808),(1718,16710811672),(1719,704536),(1720,484580037223544979833145699940831188074540),(1721,136905304703000),(1722,136905774579814),(1723,262470492037476332790507159556),(1724,14906410421716555104311),(1725,77378373754336014173970577),(1726,83567179104280),(1727,93701159728911094554992664),(1728,1387164214258737172),(1729,8744747577974843482260),(1730,262472305979671133941301526556),(1731,864795044384989340),(1732,13503521126143398363185),(1733,1711436585125773371),(1734,117661570228361),(1735,1148550411634647206),(1736,1333121018596032520),(1737,13577884562641187070032),(1738,14905446623357811671084),(1739,170431215026231),(1741,279253416688271385),(1742,103371939267685651202752599),(1743,309519165997544756919495245870),(1744,8707908163813707776172),(1745,1711436585125814331),(1746,15385134050510213890067),(1747,126045163959114853190877234),(1748,1062975421308764293),(1749,262474118076966323544475885574),(1750,15089914069593136472110),(1751,1860056472005304382),(1752,262474420603564631530274086916),(1753,436893147541569544),(1754,1387141674136125445),(1755,20771337592410081520240230993746149422),(1756,119688342114800850189107244),(1757,74357498236005667501957255),(1758,162730942308357),(1759,6003845802398177097205290543136772),(1760,1657386792527716423),(1761,1387144422915153940),(1762,123315119627687931564097602),(1763,9408695262138332397718),(1765,77380661420835823968157760),(1766,1783487581959700529),(1767,77075773310498890396647488),(1768,14610298723676822274079),(1769,5172611206156221633643797888123037),(1770,9445881521098123124919),(1771,180325745983495),(1772,9335183037310225391812),(1773,1085497268072390852),(1774,76473118411324069168709764),(1775,11806335077677747380245),(1776,911234490275623093608414576718),(1777,981897982156111924),(1778,1657386792527724609),(1779,14905446628856175190060),(1780,981897982156128310),(1781,9445881518900173889758),(1782,114859316620739711664037924),(1783,14905446628856040955950),(1784,311994441502579288907440308268),(1785,15053110678729783885870),(1786,628948804444721803116825395297),(1787,633902378470275643323539177662),(1788,154487222681655),(1789,77380587633858429484122274),(1790,76473450434700800018735264),(1791,115465993148859566883962927),(1792,628947897750361596845895303334),(1793,633902378470293655521213210786),(1795,74357830281905344559308966),(1796,77380144848943670346776751),(1797,9335178533710396661980),(1798,77380587539282836839481501),(1799,623994323909329235073576566948),(1800,3023169),(1801,9482747976646218530880),(1802,202864257908784),(1803,1121519464799273024),(1804,15238055566999756136503),(1805,13208440776058035019863),(1806,446468079719961639672241948649216935002116),(1807,9076843046383383339107),(1809,508967238280945744),(1810,8458787377351261859661367428530180),(1811,4848067889464883355353859535077400),(1812,117661570228367),(1813,5192928284428645743144262272819362),(1814,1148557007965921437),(1815,9445881522749001294014),(1816,1914091971422199856),(1817,1121519458960539702),(1818,6003873049170070558247691078402054),(1820,136902150111284),(1821,9187523510829667180641),(1822,56830785129391737090137780721354711060),(1824,169876224376840),(1825,103915929772164),(1826,9335174030108284944436),(1827,633902378470253129172015087778),(1828,9408979024653212680375),(1829,1265544484197007380),(1830,633901773564567400001813487778),(1831,9445872513898667016349),(1832,77078356138405333248000157),(1833,8892407130847169839230),(1834,77380587593326033307549858),(1835,633901773822817328268465872916),(1836,77078356138428975969394850),(1837,136902083346496),(1838,633902378470253102782527930530),(1839,227061969641527),(1840,1391671665398423588),(1841,633901773896662857967342469301),(1842,98967590576263),(1843,8707908163813707776177),(1844,5050916748534422440199289138298977),(1845,572013783363887159),(1846,1071984270166769703),(1848,8781695141206178652343),(1850,1873545279245156359),(1851,136901412257846),(1852,5838675975),(1853,4685864852973475381279),(1855,62128916733972),(1856,1657454962584191041),(1857,4685909887870908629023),(1858,4169401047208830345221),(1859,9408884439714383716527),(1860,1387141674136125485),(1861,77380587593326032367927453),(1862,15681592505930850164789),(1863,9408979015305954599074),(1864,1387137825643855877),(1865,1337624619230134325),(1866,9408979020804251230383),(1867,1148554809681158351),(1868,391848905870336048),(1869,124809201172684),(1870,1153060608063275196),(1872,2515296122367639840116399866781742),(1873,1121496922730266648),(1874,1860056470931382303),(1875,238718270457454612),(1876,17047494782),(1877,17046683744),(1878,136901278040116),(1879,1121479874394374168),(1880,454892702778204180),(1881,238710573137821715),(1882,7748752016770491292439080270831660),(1884,136354475475031),(1885,136349643186263),(1886,5192928284428498056581888085262360),(1887,1032519373351632004896761749524),(1888,732949363068065812538844037125),(1889,8117414157133615865989),(1890,67405252188283597323616392),(1891,1139536614974398628),(1894,860289795288826018),(1895,10367642182659047350337),(1896,945863570601655384002408226847),(1897,67798376576661560934468369624605507650),(1898,9150157065545731743764),(1899,15100985398),(1900,1139532215585308700),(1901,1031432627436011654),(1902,14905446626656480772125),(1903,8377516618003675290208169290645508),(1904,1387141674538803220),(1905,170982581944382),(1906,9150157065545060655124),(1907,292766964819337247),(1908,15238019463981541285938),(1909,105565197107255),(1910,1747451636101980164),(1912,14094852839734623526977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b346f7868f1735 0x1f444978e990fbe 0x13ec64b8d5905a6 0x1f3c73c866517ae) (w 0x1f2c3ee87d70f92 0xe1424947d19966 0x317413447df8702 0x2af43cb87d1100f)) (q (w 0x2dc05a82b9087e 0xeee1dd8273015e 0x150c71147979076 0x10fc5af882e8fa3) (w 0x127255ec3bb0f2e 0x1f3436d87251bbe 0x209458588271a0a 0x325c72c8d5905a6))) (q (q (w 0x20bc55e883909f6 0x200c41f8797087e 0xae613982b90776 0xd2c01580270121) (w 0x2466628420804f 0x29123cbc7b1175d 0xf7c2c0857f0a3e 0x109a28fc6ff1b9a)) (q (w 0x19fc5ca4a45880a 0x1f0a55ecd670942 0xd542154b958572 0x2ebe52287969737) (w 0x25825ebc01f1d09 0x24245cd8baf0532 0x2ebe0fb8bd707c6 0x3a8c3e083e3130a)))) (q (q (q (w 0x2e543d5843f0f6e 0x1e92662c2b904e6 0x261448489331aba 0x10fc3db83e30f8e) (w 0xae466287ad0f82 0x1cdc5894985972a 0x2f3c55584af0b62 0x2aae2418e8b1a8a)) (q (w 0x2c4e3d884d91331 0xb8c16c81ef1ad1 0xc6433f84a11ace 0x2c4c36d87250626) (w 0x2aac3d180b90532 0x1b5c3d787b90292 0x1ea43d587b104ba 0x2ac21f87b70f7a))) (q (q (w 0x18fc2b887c704e6 0x2e544c282b909f6 0x2c4e05c89989557 0x1ae439281d5106d) (w 0x1e8c36b87b91626 0x2aac3d68b0b0422 0x1ec426c89850ae2 0x2e5421f87b70f56)) (q (w 0x75615c87c704e6 0x1ea43188ebd1d1d 0x11944c349858b7a 0x1ea43188c309557) (w 0x7dc4b04b138b7a 0x13ec72c496187c6 0x1ebc56789610f82 0x18ac2ed87a9130a))))) (q (q (q (q (w 0x21fe3ef887e930b 0xb5416d81f317f1 0x1b9448483130632 0x2e425087310e4a) (w 0x1ec456788070f46 0x26143d685db0f7a 0x1edc3e083e30f56 0x7543158273087e)) (q (w 0x1b120f9c2b9172a 0x1ebc7478b1308b6 0x1eac3e083e303e6 0x75421f87b70f52) (w 0x341a0f9c2b9172a 0x284422d86011b0e 0xb4c3d187af0532 0x13ec64b8b0b1ab2))) (q (q (w 0x18ac2ed87a903e6 0x2e5421f87b7130a 0x75615c87ab03aa 0x7540f9c441115d) (w 0x13d41e9804c84e7 0x20dc45e42b986ba 0x1dd40558adc8d8b 0x1ac43a748079342)) (q (w 0x2c405c86648e9f 0x75422182728163 0x2c60588edc84e7 0x35324c2c211106d) (w 0x32ec36381071336 0x1802083c211125e 0x23be144829911de 0x144c0a48e61106d)))) (q (q (q (w 0x2b766708931117a 0x21ba585c5c11a79 0x8fa589c7c704ce 0x41c3fc4b9582b6) (w 0xb4c10887fd125e 0x2dd469e8e2f10a6 0x1f8c40f85bd187e 0x382083c14918ba)) (q (w 0x1fe61088167136a 0x1b2c541874706cd 0x1a0c4cd893c86cf 0x249605a8c75124a) (w 0x163a49ecc3f1c8d 0xbdc2af89d9078a 0x267468385330362 0x39242e0881f0bb6))) (q (q (w 0xc164298305136b 0x2fe60708a6d196d 0x1e4c68084711281 0x30c63d485610abe) (w 0x4ec40280db1b9d 0x126a06dc191027a 0x64622d85fb18b6 0x4fc27a83cb1525)) (q (w 0x9922fdc00f0276 0x8ba62dc211016a 0x1a044cd8909125a 0x8be05a8c750d06) (w 0x13dc67c4cc58f86 0x1a9c05c8ce6998f 0x74c2a987530cba 0xef401d85970c26)))))) (q (q (q (q (q (w 0x1e44091842b084e 0x3c44cd868f0e26 0x1b1c36686cf01de 0x844178892f1976) (w 0x24bc57a86cc81df 0x32ee487885295eb 0x1e6a3fcc0b50ff1 0x17ec63f479b87ca)) (q (w 0x16f42ed893d0ab2 0x111c12d8cba99cf 0x214a67cc4970846 0x1f8c0778d3d84b6) (w 0x234c4438571058a 0x47c01585209ab3 0x31409389810842 0x3bc3f1848319fe))) (q (q (w 0x1b3438984270802 0x221c2b882f1125e 0x33e46ac8d3d11a6 0x108c22388e70ffa) (w 0x166c68b402b892e 0x9ec6aa4cf98802 0x162425b82cf1a2f 0x3556238840919c2)) (q (w 0x2b7445e859f12a9 0x2a3c238854319c2 0x39446c389b51bee 0x125c2118cbb0b82) (w 0x21ac477881f0452 0x210a56ec8c90bb6 0x68250ec211143a 0x33842c484b71a2e)))) (q (q (q (w 0x26d46fb84710812 0x214c2e08e511b0e 0x108c4648353143a 0x1ff4435881f0452) (w 0x3a544cd86c4936b 0x84449783070d8e 0xc1464b82d30482 0x21ac4778c9704f2)) (q (w 0x20da182c9b50bb6 0x24bc36386c59336 0x214c45e821105ba 0x1ff41828e49162a) (w 0x176c43588ef092e 0x3fe07f8286860b 0xec03f86791799 0x48c21580f1077a))) (q (q (w 0x1a3c38981f50242 0x2a3436d86cd061e 0xee16e81670416 0x1fe48889091739) (w 0x3a40758a7915bd 0x8a105c4090842 0x1eca011c3c501d2 0x30ac26680230416)) (q (w 0x75c2ed8c7f17a2 0x8e0638c9703be 0x1e7c0118a330f85 0x75c187819103ea) (w 0x158401d88c9192e 0x234c14489eb0386 0xb7426687e3103e 0x1fc39286810db6))))) (q (q (q (q (w 0x1ff4601885310d6 0xd0414e820c8047 0x48c07881d30076 0x1d1c3478b2b0242) (w 0x59c54686cb0d9a 0x764183403b85ba 0x31e2d9821d09ea 0x24c2c38a2119e5)) (q (w 0x1401283e50f3e 0xf5411f862702b6 0x25fc07087c281e3 0xf2c06380f10156) (w 0x16f464b8c7f07a2 0x22f424d803b1192 0x2c541da855f08b6 0x8c5ba8969178a))) (q (q (w 0x234c03f86810e4a 0x181c26687e30ffa 0x214c5e885710bb6 0x8e435883b1806) (w 0x48c2a8854f0ced 0x1a3c3c886130cba 0x101402b805100ba 0x1d6436686cf0b2e)) (q (w 0xbc40b38d971cf6 0x14612a88528077 0xbc402ecd051475 0x9843e18051018f) (w 0xbec0ca40518ffa 0x10242db40f18586 0x4f409f83930243 0xbec2498b3e8323)))) (q (q (q (w 0x2fd44a0853308e2 0x16e42ed819101e2 0x14cc5fa41959856 0x3c62dc80f105f6) (w 0x74e64b8d551bed 0x11c476c822f1a01 0x39446c381d31a0e 0x110c24b842304d2)) (q (w 0x176c2dc8c2b0322 0x9ec2db41d38512 0x33842c484b7059e 0x325c6fb84710812) (w 0x1c29041d78bb6 0x267457a872e83bf 0x2c0088d0105a6 0x11c476c8df7002a))) (q (q (w 0x2fd430085330906 0x125c211819103a6 0x110c61585b90bb6 0x14cc0d8858e83a7) (w 0x31b438584268417 0x16dc39981490802 0x3c09f85fb1026 0x3944009813d0012)) (q (w 0x3384498851304d2 0x9e410582cf0906 0x38bc22185db0846 0x157c6af83c50b72) (w 0xa643e7413d83a6 0x14a40eb420d9082 0x2a3c23885610c02 0x82a0ebc5db1bee))))))) (q (q (q (q (q (q (w 0x274655420b878a 0x316c3dd409d8432 0x1f3a167c90f0fb6 0x8be16787ad045e) (w 0x3a3c4a0828904ba 0x38bc3ef84710322 0x125c2118c691bee 0x16e42218c5d0bb6)) (q (w 0x36c57a87a8859f 0x1e6a06dc4230f96 0x1b34396849b121e 0x6cc18f8095125e) (w 0xc043c98bf5037e 0xc3416980db05f6 0x1e521a0cc5d0886 0x126c1f2877115ea))) (q (q (w 0x3941f187c0877b 0xef4049804f0936 0x24bc36686890e5a 0x6fc0d9845b05a6) (w 0xf1417d879317ea 0x11c4211849307a2 0x110c16980db1a0e 0xc042ed830d18ba)) (q (w 0x1a0a027c497059e 0x212463a80b51206 0x34020d9c7ad0f9e 0xd021dec01715ea) (w 0x6cc2b283d3078e 0xc043c98bf50a26 0xc3416980db191e 0x357c62e844305fe)))) (q (q (q (w 0x6cc1de845b009e 0xbfc6478bf50a26 0xffc2ed8d0708e2 0xc0418680db0f26) (w 0x317422182cf05a6 0xcd40688420809f 0xe4c00a800b0022 0x196a06dc5371932)) (q (w 0x22dc07741b386ce 0x6cc3d242cf8fb2 0x1f220d9c1670f8e 0x32cc3fc87e70076) (w 0xc040d987b88603 0x1e9407787a28367 0x3be65987bd0f8e 0x2d463a8a6d1a99))) (q (q (w 0xc0406387e68603 0xc043e443418422 0x1fca1a0c2110682 0x3bc1a088c1059e) (w 0x1ee2077ccb30366 0x172446087f30076 0x31c3dd403b9966 0x144c01d88cd0fea)) (q (w 0x3bc241875519fe 0x9743d6403b8ae2 0xc04484892c818f 0x9743e78c750d02) (w 0x3bc12e884881df 0x212a077c03b018e 0x31c12e81b39a2a 0xee01d80ef0eaa))))) (q (q (q (q (w 0x133c14485ab1629 0x97436b841b045e 0x13bc29584fd0906 0x1f6a01dc4430076) (w 0x3412063c8b50602 0x266c48889091c7a 0x1aca077c6830d02 0x1b2441b422f838a)) (q (w 0x1f1a167c2110b92 0x1d0c55443419a2a 0x392c07343679666 0xf1e14c80b5077b) (w 0x322a24dc68301c9 0x106c26745298906 0x184e557836e8b0f 0x106c64c85dd185d))) (q (q (w 0x14ac6308c530ab6 0x91c2cd84e08cb7 0x3bc55a44e1950e 0x10740028b9481df) (w 0x7644f58b711456 0x148411c85b0883b 0x11c40028931178a 0x33cc1e58d011526)) (q (w 0x325c32d85b3083a 0x1eec60084fb1a6e 0x30ac2118241121e 0x26e422187a917a2) (w 0xf2e22187c70886 0x1fc72f8c970fe9 0x353c03180e50d02 0x106c26b452184c6)))) (q (q (q (w 0x13f458a82370cef 0x19e62ed8ce10a56 0x1a3e09f8d371029 0x1b261e5890f0a41) (w 0x16cc1a6841d19e5 0x13ec69b8c97120a 0x1a3c12c884b00c6 0x2f4433c86c91a2a)) (q (w 0x98c6a7441d8796 0x108419c87728cf3 0xc2a364c5ad0a26 0x20dc2d6859d1a36) (w 0x52439c8479100e 0x2c4436486008617 0x2684055830b0512 0x163a185c73908f2))) (q (q (w 0x1b261f58dfd079e 0x1b5e26a88730841 0xacc3c98c131c11 0x17044ce81d68e17) (w 0x3ba435c41d79022 0x75c4238211045a 0x52442f84230b12 0x82c4ec41d7905e)) (q (w 0x82e2af85c10612 0xc2a3aac48918fd 0x59c599430b9336 0x64472e8b708eb3) (w 0x11e416485c1177e 0x13020c8cc2b0bb6 0x39523cac14b067e 0x11fc3ab479b8f26)))))) (q (q (q (q (q (w 0xd4c63347c988e2 0x142e2a1850a8f97 0x3423fcc4031aed 0xa240eb497f813e) (w 0x29ca0ebc5db0c02 0x59c45349b59a0a 0x75e12c81d69373 0x2dc42b387df1abd)) (q (w 0x243c45389c3105e 0x108c22187b700c6 0xa242c488a51022 0x287645681f707fe) (w 0x1a744cd87391031 0x20bc03181490312 0x211c22182590f6e 0x22b445281f7143a))) (q (q (w 0xffc14489310a26 0x28860a483c6943b 0x20bc12c89b5108d 0xb4c45280631442) (w 0x1f5c42f85b91c5e 0x32d2539c7c90906 0x30bc4c084ef0b56 0x1eba53cc4fd0a56)) (q (w 0xe4c19a4a878886 0xb746fc80e08727 0x26d616f89b4955f 0x2444484834d16d9) (w 0x3940af868107fa 0xb245b84ab594fe 0x120c184820c95bf 0xa244b486010a66)))) (q (q (q (w 0xa245e2420d8bb6 0x25a637e8bcc8a67 0x2dc46bc81c318a1 0x116c22f86fd0592) (w 0x128424e8d6707ae 0x2bd66288d788593 0x2cae1ee84650945 0xb6c59fc1e9062d)) (q (w 0x1f9a57acaf516e3 0x2e5646d88230592 0x2d360a080611699 0x24c414485131031) (w 0x20662ed81490c02 0x1e9a5cec51318d9 0x1e9e4d085fd0156 0xbc44958635135d))) (q (q (w 0x24ae03f89728c6b 0x10824b9c2e3167d 0x1c9211ecb43047a 0x8040d04b3f80fe) (w 0x1d142cb87009687 0x2d142d68ba28e03 0x1fc23a2c739100e 0x16b41f448078c6a)) (q (w 0x49c5cb811f191a 0xfa61628483018a 0x2036369880d023d 0x2c0237dc6fb08d9) (w 0x3b7c5a2c05b067e 0x2d4e02b8b52972f 0x294e499890914a5 0x12845d383b713a5))))) (q (q (q (q (w 0xa740f78318876f 0x182c0e8855293a7 0x135c25a84fe8aa7 0xce4289814109aa) (w 0x18459185810312 0x196437444d783f2 0x127422f83e08c17 0x2e40a643e18942)) (q (w 0x53617986108173 0x230a179c34f131d 0x364a32cc5051aa6 0x2e02374c5030a0a) (w 0x354c59986ad039e 0x2bc33346598cb2 0xda4215498f816e 0x351c2c84b238942))) (q (q (w 0xe941d084ce9747 0x1d643dc43a587ee 0x1fd21fbc7ad0f76 0xd4c5274ba7921e) (w 0x2b6c2cb88ec949f 0x22b256dc9331212 0xbe45454bbf8e02 0xbce179842a85f3)) (q (w 0x16b429e83a90841 0x330c302853d8372 0x11e432482bf1732 0x25dc54c86649517) (w 0x2e660aa8da89533 0x22f446485c91075 0x191c43545c98886 0x1c044344bd18c7e)))) (q (q (q (w 0x20dc0e380b098cf 0x1544fe8a091a9a 0x1f8c36786a50d86 0x844643874b06ce) (w 0x20ec435875902ce 0x1ec422188bd1192 0x1c0446f40b181ba 0x17a44a988c913fb)) (q (w 0x319c4314c6997a2 0x254c634864318cf 0x2c2634cbd10bd2 0x31a42e485030a26) (w 0x172648087368163 0x2c42218d3d10d5 0x322e14c89628163 0xb3a655ce6b107d))) (q (q (w 0x1d2c47386c30bb6 0x232441d87591cd6 0xb3e0588443117a 0x18b43528a7111bd) (w 0x1d640b388e70e96 0x22f4464883b1cd6 0x1d643a18a70996b 0x39ac0b388c114d2)) (q (w 0x29c44f088cc94e3 0x2784655883293c3 0x17a41678cb50c56 0x2b7472442cf8162) (w 0x27844b088de93c3 0x29c618685db11de 0x10aa2e4c3530b91 0x1e9e1a987a70e1a)))))))) (q (q (q (q (q (q (q (w 0x143c16c82e3034d 0x120c3f182991422 0xcec28987a708b6 0x17242608c6d0672) (w 0x17a453888e70e02 0x23240a484b110a6 0x14362868c6c834f 0x143428988f112c1)) (q (w 0x176c31688df07c6 0x20ec45e88c90292 0x153c3a68cda94e3 0x10944aa845f0e2a) (w 0x2556380835312ba 0xa6456ec1090ff9 0x8540b487969957 0x1d1c41b82331666))) (q (q (w 0x1c5438888f10d86 0x33e421084250b5a 0x32ac3f18483018a 0x1e5463683390a26) (w 0x29c447385c90982 0x12c40a48353034e 0x22bc45e88c91076 0x2c4167844301ba)) (q (w 0x143c201874c8163 0x1e120d3c955076a 0x317406342cf816a 0x84448788630f76) (w 0x233431a87f4818f 0x31e05880c7121e 0x31c3a6c90f1065 0x30c40788a8e818f)))) (q (q (q (w 0x1e1661585b90f52 0x1e120cace2f0329 0x34543d747859a2a 0x23c23c2c78511e3) (w 0x2c475c8785009e 0x38cc457404f98d2 0x218c12e884a8f0b 0x1e1402789559192)) (q (w 0x34543e1404f818e 0xee01d88f094e3 0x23c6428839110ad 0x974437839110d1) (w 0x2c4538803b11e2 0x1e1402780c718d2 0xee0638955018e 0x13e4198d150f55))) (q (q (w 0x1c9201dc0b10076 0x3baa063c49d1a0a 0x1e1601d80b1061a 0x832478c9e110a5) (w 0x116c508829910ee 0x38bc2af8bc505a6 0x23c42dc81d3027a 0x25843e0413d861a)) (q (w 0x29d20e9c5db159e 0x34540e9420d920e 0x21de4838e7e83a7 0x4f40e988c70f76) (w 0x4f63c280b10076 0x120c0eb8a1d10f5 0x1edc0318a210fae 0x4f445288af108e))))) (q (q (q (q (w 0xec18680b10bb6 0xa640d3413d8f0a 0x11c423f87a31a02 0xcec3d3845b0906) (w 0x31b426085130672 0x1f1c25881490b92 0x69e2f487b10f72 0xc4c18b8ea118d9)) (q (w 0x5246d786db0e6e 0x277c1ee836702c6 0x69a0e9c06306a6 0x2bf20d3c5711a2a) (w 0x1dbc0ebc063016e 0x21f445a88cd0f76 0x69e2f48571034e 0x17263e383910f81))) (q (q (w 0x241c196476f9a2a 0x22d446687bb118e 0x6220d3c1a70ede 0x7dc196ce1b0e86) (w 0x34543db47439ac6 0xec09e81a7114e 0x18fc2e4413d8162 0x111a0d3c7c30c56)) (q (w 0x237a2e4c4230c7e 0x271c468476f841a 0xb645c98def179a 0x2bc05b81d30cca) (w 0x220c46788e31502 0x18c1b3816302d2 0x1dbc315820d1176 0x17a41a981a70b92)))) (q (q (q (w 0x74e09e80b10076 0x233446389070d29 0x22d43dd862b0c7e 0xec0e988c91186) (w 0x74e09e87850162 0x18ac31f87431165 0x22bc3db814900c6 0x4f40e988a7114a)) (q (w 0x2c402780b10076 0x110421f87c28077 0x28ca058c03b009f 0x22f4185813d8d06) (w 0x2c401d8645087e 0xa2466287e283a7 0xc2e23c896f18ba 0xc2c1b3c70111cd))) (q (q (w 0x2dfc473430b81ba 0x266c39c89a31032 0x7dc0c4869d0d36 0x237c0a4830b10d6) (w 0x18c1a98479117a 0x18c196430b887e 0x237c47381f70292 0x19043178c69117a)) (q (w 0xec05881d30616 0x2c421f88c88163 0x10fc41d40b18076 0x239a01dc03b0162) (w 0x8a401140b180a2 0x334412b88528047 0x984435802311ce 0xec1a988af0f86)))))) (q (q (q (q (q (w 0xf2c66889ba83a7 0x74c22186790f6e 0x345401d83530452 0x2bd46ad866483a7) (w 0x16c02a86e50d9e 0x59c3ac8bd50e96 0x21ac0fb825710a6 0x234c443835304c2)) (q (w 0x13343f188df117a 0xc2c65787c28617 0xd4c45788df07c6 0xf8c4f787488617) (w 0x110c3e087b707ee 0x2142196c03b04b2 0x18c4868847153a 0x74c1858259065a))) (q (q (w 0x29c20e9c3530076 0x3344429830b84ae 0xec31f862d11ce 0xcb60e98c6906a6) (w 0x60c1b584bb1bc9 0x268c35286f70eba 0x59c3ac874b0e92 0xc2c42981f706a6)) (q (w 0x22bc45e88df07c6 0xcb40e98c690076 0x34540d387b68617 0x69e0e9830b0886) (w 0x1a0463b89331a15 0x1eec29080e5119a 0x2bf20e9c8c90886 0xf5c08540b38166)))) (q (q (q (w 0x74c12c884a8617 0x110c3dd80630cf2 0x303c46341d39192 0x110c3dd806303a6) (w 0x69c45388c90076 0x69e303841c8077 0x1f0a0e9c2d9130d 0x28d43e1432d8882)) (q (w 0x23241a9844106d7 0xec21f803b07ef 0x10760308db28077 0xae41d81070055) (w 0x1d12083c6350ff9 0x1cc439385218d86 0xd947498d248b93 0x1c32320c14906aa))) (q (q (w 0x273a290c7150a42 0x190234ac59f1a72 0x148434a842506d2 0x19fc2508abd0d2e) (w 0x148614c81490b92 0x24cc19d85270215 0x1c9c39287751212 0x12741da81e903de)) (q (w 0x148422d82f70a1e 0x148646988870532 0x1c942e4817d11dd 0x16b4013842082fb) (w 0x4243d988ef010a 0x4942c787fd0a62 0x1c7c3cf84490402 0x12741ea83d707ca))))) (q (q (q (q (w 0x15740be84a11ace 0x120c0628d451d16 0x13642f485210fc6 0x15c440f88d3110e) (w 0x75441d810710a6 0x21ac18288e7117a 0x22f441d803b0056 0xae67380b0804f)) (q (w 0x262c4b540b18846 0x1c9437289330626 0x23420bec2df0e62 0x1a7c212810b06d2) (w 0x273c1eb89091266 0x359c36d86df0dca 0x5f4164867f0942 0x5f62b88adf0386))) (q (q (w 0xb7c0be845b1925 0x207c469888702fb 0x3462100c4cd0fc6 0x3b3c07240b38166) (w 0x18c05987fc8593 0x80442982570f86 0x2c4435802311ce 0x15c445e888709b2)) (q (w 0xec01384cd0fc6 0x3d422f87028047 0x290c3048519080a 0xc5c5cd8b451bca) (w 0x24244df87630d56 0x153414e828d0dca 0x1cc439287290e56 0xf8c250889112c2)))) (q (q (q (w 0x3afa013c1f711fe 0x12843938725175e 0x133441d848307c6 0x234c45e80270fc6) (w 0x2c606e88df110e 0x150c37289950875 0x2ce25088910e62 0x3d62ed89790875)) (q (w 0x752059c5db0165 0x9c05887e3099a 0x221c0fb80b311ce 0x237c1f188bd11a6) (w 0x13341f481d48163 0x95470c88528403 0x237c1f184a10e4a 0x3b7a182c0b110d6))) (q (q (w 0x1c9436187390172 0x234c44387310e4e 0x22f4182883b0942 0x8043f188df07c6) (w 0x285205cc0b110d6 0x214c1698d050e4a 0x2dd422d8b0b1c5e 0x239c2de8c3f1d1e)) (q (w 0x1404058886b0172 0x22bc01d802311be 0xed42aa4023903e 0x1ac4301875b05ee) (w 0xa74146851303a2 0xc646f28ccb0512 0x1cac3728763062e 0x176c0fb88d30e62))))))) (q (q (q (q (q (q (w 0xf8c26c84a111ce 0x144c5bb8de48163 0x22bc1f182cb191a 0x2c43f140b98bb6) (w 0x17a44a988e70172 0x41c42940b1915e 0x181c02886548173 0x2e5a028c8df0162)) (q (w 0x1c943948739137e 0x128446988870e4e 0x22f446f88af07c6 0x80659f84a08163) (w 0x1cc2182c8530ffa 0x9043fe84a119ca 0x20ec0588953060a 0x17a446f83e300a2))) (q (q (w 0x234c457803b09b2 0xae2028c023117a 0xcd43d9817500ca 0x10842d8840b0812) (w 0x47c40580730696 0xf943cf81251d86 0x207c084828918b2 0x1072058c0c50b8a)) (q (w 0x2d2a15cc1f507ca 0xc6416c87e9052e 0x52418b81891412 0xc1637289730d4a) (w 0xd2e392805b1331 0xd3c4c885d71461 0x276c4ef8aa90676 0x25cc18281ef0696)))) (q (q (q (w 0x24cc39886a50dca 0x42a1a5c4a10e4a 0x7bc1b4ca310bae 0x1b94182893312e6) (w 0x1ff21f4c7310e4a 0xfa424e845b0162 0x9041a583d707ba 0x136444388d30ae2)) (q (w 0x2c611481d5117a 0x2f345c9821312c5 0xd94212441d83de 0xc1436e87150eea) (w 0x1a5437e841d0632 0x2c43f182990cfe 0xd2c1eb83dd07d2 0x234c44384d90482))) (q (q (w 0x2e445e81490ae2 0x18c16440b18076 0x494182c7c30593 0x5040748b8a8697) (w 0x20341a5879f0572 0x136424180cd0596 0x25cc1b440e98076 0xd3c15cc6e51266)) (q (w 0x277c39887250676 0x1c921a5c4a113b6 0xc4a15cc7310572 0x22021b2c97318a2) (w 0x2e4c1b286db1212 0xae455e867f0dfa 0x5141a583d707ba 0x221c46988bd0296))))) (q (q (q (q (w 0x19fc0f4830a86d3 0x6244688b2b0942 0x1b8c499869f0e5a 0xd92185c6db0dbe) (w 0xae433f86fd1726 0x274c1a583d707ba 0x234c44383690616 0x2df447342b9917a)) (q (w 0x199463b8a448617 0x266436d434b86ca 0xc2c12b88530696 0x136415c805b00aa) (w 0xc1447388d3110e 0xec26c80e90fc6 0x239c058883b11ce 0x15c4323862d17a2))) (q (q (w 0x8e457802300a2 0x1ef43d1817d1375 0x8a431f87b90f52 0x75465984d90592) (w 0xec22181d5099a 0x1f2456f40518c7e 0xb7c55a855b0aba 0x20443db884700c6)) (q (w 0x110c0ea825900a2 0x8c31f803b09f6 0x18c1698ab480a3 0x1edc4238559192e) (w 0x13ec0ea82591d56 0x1b8c3988b948163 0x18c07286890d16 0x2c40d383cb10ae)))) (q (q (q (w 0x133412c8cb300a2 0x8c31f844303aa 0x12ec0c440518076 0xf8c0fb8b011bca) (w 0x2c63b186f51506 0x1a2c03f87311591 0x3a603180e50d02 0x2c407a86e11329)) (q (w 0x212442b83e303ee 0x96403180e910a2 0xf8c0fb80b281d3 0x75407487c10f8e) (w 0x180415b887e8167 0x8a074c5db10f6 0x2ce01d80510166 0x22cc12c8a7301d1))) (q (q (w 0x108c0ea80b30f6e 0xc3401d80230b76 0x2ce011844300a2 0x1334074c44303a9) (w 0x5f6144896081eb 0x1ee43de80270f45 0x110c65982c90f82 0x14407a80b309b2)) (q (w 0x301a013c03b0046 0x96442340f585be 0x7543db806301ea 0x9c22188ad03ee) (w 0x14401d80230166 0x1a02013c0230b96 0xcfc1a786831c4a 0x18c5f8861301ca)))))) (q (q (q (q (q (w 0x219443487af07c6 0x754131885910c2 0x110c01d8023004e 0x19e407440518046) (w 0x217c13180e88167 0x8c01380b300a2 0x9e21f80238076 0x21ac12a8ee510a5)) (q (w 0x3b5447381d50f86 0x2ac11c896f11ce 0x1463e181d508f2 0x2c44300853d1715) (w 0x2a52059ca8b08f2 0x21ac0fb80b30512 0x237c01180511516 0xec0ea87c300c6))) (q (q (w 0x7dc5514051804e 0x8c22080508167 0x214c60188e680a3 0x3b4414488eb1a82) (w 0x1a0434489330dc6 0x1f0c43587fd1466 0x9c01d844103aa 0x75401580510046)) (q (w 0xec21180510882 0x3bc2015c0270046 0x39434089091266 0x1f0c03187c310d6) (w 0xac324862f11ce 0x8c2208023004e 0x1764174860e8047 0xae31d8a48804f)))) (q (q (q (w 0x2f3c27585570341 0x10ec2d585e10bc6 0xbfc31d8559186a 0x3d609584ac80a3) (w 0x69e46783e30dd1 0xae646984371131 0xb2641a8bf710c9 0x2e42182c55b1675)) (q (w 0x18fc32d430b8e72 0xd960b0898c8697 0x301a1b4c4371089 0xd9412343cb85ba) (w 0xfa610880af016e 0x108220ece110af9 0x12c12944499636 0x12ee2448dd4895b))) (q (q (w 0x10d4290c43f113d 0xec61789fc8a7b 0x12ec12e88c911ce 0x11bc4b380dd03aa) (w 0x13c29e86490bba 0x9540ea803a88df 0x23241b388de8077 0x17f406d8b0b087e)) (q (w 0x75423c8529185e 0x1924237803b04aa 0x326436484fe81b7 0x1b5c39e825d0642) (w 0x16ac23782c30bf2 0x16b423c864904aa 0x1e7c0f38b288587 0x237c17e8993064e))))) (q (q (q (q (w 0x14e43e188c911ce 0xb0c302843f19ba 0x9540ea85db08f2 0xee01d80db0c92) (w 0x9ca06dc43f103d 0x24141a988c904aa 0x1f0c097879f00be 0x36c01d843f092e)) (q (w 0x2aa40e281888077 0x14f202fc14900c6 0xf342c7403b8076 0x13440db8da081b7) (w 0x46c050810284e7 0x13d409d8b1c8143 0x37419642c3896a 0xcc201dc03b088a))) (q (q (w 0x38217ec0d901ae 0x213a00cc0e50032 0x2a321b3c1ef053e 0xcc01a8b5d1952) (w 0x6407280030067 0x1fc5578681013a 0x180c2ed8654806b 0x13e427544458c0a)) (q (w 0x363a237c5bb096a 0x3a22025ccef0096 0x11741bf44bb854a 0x88c06b80a889ff) (w 0xf9c26b440f881e 0x14f614c810889af 0x4222aac4f909a5 0x119c50845578536)))) (q (q (q (w 0x4ec09f84f08b93 0x182627e8cd68bf3 0x65c09d8df515d9 0x1ea4221881e832f) (w 0x19262958c4e8c83 0x4fc09d800f1a61 0x176c3168b148cb7 0x157c1b184328cf3)) (q (w 0x16fc31186250b5a 0xd8e1e183628d2b 0x1c8a364ce151a51 0x10dc32d46d7886e) (w 0x1c0e0588ad68dd3 0xd3c215473d80c6 0x16ec69984f48e87 0x4fe1f1813f0276))) (q (q (w 0x1bfc40a85171112 0xd341a9834f0ebe 0x10ac44087390806 0x2400982f3084e) (w 0x1d1640b8809001e 0x4fa3acc90913cd 0x12f440f87390ebe 0x205401188210a2a)) (q (w 0x166c1a68353067e 0x1d64213842b0e8a 0x3a5c549413f8972 0x4ec007819715da) (w 0x4ec32587328277 0x3c00480130ae2 0x222409f88130846 0x4ee00780090026))))))))) (q (q (q (q (q (q (q (q (w 0x1b5a09fc2a71055 0x3c00980090276 0x10dc444413b903e 0x1b5e22e8a60832f) (w 0x1afa3a2c1f71771 0x204235fc6b91d1a 0x24444813b087e 0x46209dc00f0026)) (q (w 0x7742b6475981da 0x10820eec4f109d6 0x1dbe22d84671832 0xaaa3c2c8f516e5) (w 0x2afc2fa81450af6 0x2bec54187630162 0xf8c3418687122e 0x121c08280e50a2a))) (q (q (w 0x1c5c3b7878517fe 0x307427c87050046 0x8a419986d9066e 0xcd4221873500c6) (w 0x1d5c0cb8bd30662 0xe3c1c18389087e 0xaae12c85bb0276 0xd4c48682590e5d)) (q (w 0x65c5e982ab0e66 0x4ec1c783830712 0x14546298bb68557 0x6d457f47058a26) (w 0x2c823b7cd8309aa 0x39fc39a4785835e 0x116c21084430156 0x1c5c2e887051236)))) (q (q (q (w 0x16ec0ee84f90046 0x15c438c83910e66 0xcd41998331066e 0x1d5c1f1819717a6) (w 0xe3c1c18389087e 0x2ae439a47058276 0x1db405580c51206 0xd4c6f947a78556)) (q (w 0x29542bb86b1069e 0x1a74378875f0af6 0x116c39a8afb00c6 0x5c3d384210886) (w 0x20ac15382a50526 0x2f4c19a83310db2 0x10fc3ab83e3032e 0x4ec1c783830712))) (q (q (w 0x1db40a487050c0e 0x1c2200bc5150556 0x2434106872f04ba 0x1ccc1a984430e6a) (w 0x5c5db89e909f2 0xcc419b85710bd2 0x65c5e9843f0eae 0xe241c182ab0eda)) (q (w 0x15aa00bc13b071e 0x176c3158ddd09f2 0x1c1400b87170046 0xcdc2b882ab087e) (w 0xe240cb8bd30662 0x222409d838f0706 0x16dc22c8014802f 0x2b02155c4b506b6))))) (q (q (q (q (w 0x2f219bcd030816 0x237c031868703ee 0x48205ec4f71466 0x18d447343898bc2) (w 0x18c64f8686871f 0x34fa2b5ca330672 0x2bc32e46d98806 0x1c1648788568cbb)) (q (w 0x20da38bc3cd0b19 0x1cbe4cd8917155a 0x1d5e4cd89171bd9 0x1db632684fb0b21) (w 0x1e9e05781491d65 0x128a3e4c34f1209 0x1a023f4c3dd08c6 0x394437885700fe))) (q (q (w 0x18c400826304b2 0x20063e384371146 0x2332404c35b0609 0x6e42b7480b921e) (w 0x20020d7c18f035e 0x15be473883f0886 0x200601784cb02b9 0x1d5a273c16709cd)) (q (w 0x1f9c24188e90536 0x2332406c45b078e 0x204e27c88118682 0x3a9a40ac51515f5) (w 0x241c3a248178422 0x208614d83bc9033 0x6e4427cc531021 0xb420f815d02ae)))) (q (q (q (w 0xb621b88a30452 0x241c47184fd035d 0x1f9c51f88e91042 0x6e40318141078e) (w 0x213c4514859836a 0x315a427c1b9086e 0x29c43dc905069a 0x3ec22c87191982)) (q (w 0xd044668c4d1ca6 0x22cc11485e90ca6 0x29a21a0c7c700c6 0x1f9c45983411032) (w 0x1f1c031886f078e 0x3ec43d87188683 0x9a448388e31ca6 0x21644748c4d1042))) (q (q (w 0xd0c08e8341147e 0x105420d88010992 0x6e40da81b7109e 0x10fc459822902ae) (w 0x1f9c01684371146 0x18c0a0886f078e 0x39a440843418f8e 0x16c420484cf0a5a)) (q (w 0x132627e83490842 0x132424dc80d0935 0x22cc410890711c6 0x238a264c7c700c6) (w 0x120c27780631032 0x8a41a084c911d2 0x10dc451843f1166 0x21bc1e387e7005a)))))) (q (q (q (q (q (w 0xd063e380630282 0x108408e84090205 0x1c017849b0993 0x5640ae8193036a) (w 0xf1c3f383410c4e 0x18c114814110de 0x23a1a0c02d0f8e 0x23e09480990792)) (q (w 0x1f1c03180b511ed 0x215c1f48816878f 0x236c340891104ba 0x39414982a5111e) (w 0x1c9a1e4c8e900c6 0x39224dca150eae 0x215a329c9f714da 0x18c1e4865304ba))) (q (q (w 0x12d472989e88793 0xf2238ccc6109f2 0x116c1e387e70906 0x1f1c21f88b30282) (w 0x1c6440843c98682 0x10dc45184210812 0x4a45f987a08e33 0x33dc0da81b7023e)) (q (w 0x18c45987190672 0x14b426747198f8e 0x2bda406c4fd1003 0x4a4761809903fa) (w 0xa4289888d0f42 0x336426783a5004a 0x238c45981411046 0x10842d8880d1026)))) (q (q (q (w 0x1f1c38c83810686 0xf1a014c4371146 0xbc26443c788ce 0x5740c981b5000e) (w 0x1f9c014862702b2 0x22cc11488e9078e 0xf241a0802d087e 0xa40ea88108053)) (q (w 0x8a447384371146 0xb60fb86c88053 0xbe1f28671158d 0x5660b3835309c1) (w 0xa647384430051 0x2a821a0c44311cd 0xa42b743c787ae 0xf260318bc88053))) (q (q (w 0x132603186a11551 0xd922b7c4b510b5 0x25dc57a46278526 0x1a864bb8bcc8ce3) (w 0x15521cbc3970651 0x2bc3324555896a 0x52c20287f88e33 0x52e39c84c10b42)) (q (w 0x12d46ba89d708dd 0xf141d18de288df 0x7dc448445188a2 0x33b4587842a8983) (w 0x31544be47f99212 0x38e43fc86ef0eba 0x12d42dd84c1104e 0x31842a183e309f2))))) (q (q (q (q (w 0x2260f180888983 0x20ca408cdeb09e9 0x7dc13a40e981d2 0x110c51a87aa9027) (w 0x20f4074881986a6 0x208621b882c81d3 0x1406840e981d2 0x2afc575883081a3)) (q (w 0x1c9c39289171266 0x208e07485d1142a 0x20c419f805906e1 0xefc4df8aeb18ca) (w 0x1c9439489091266 0xf8c2e888351052 0x3a4411845d08c6 0x20c43ca82f29047))) (q (q (w 0xd342cd883315da 0x10ac213815f02ce 0x1c9439c890919da 0x20f641a88290e4e) (w 0xcfc5a2814b0de1 0xd3c2cb859b18ca 0x10ac496842702ca 0x37820a5c90919da)) (q (w 0x1d7452a8dc1128e 0x20c428a814b0dde 0x18c48788330982 0x117407488351052) (w 0x3a4303849908c6 0x1eac1f1883b107a 0x20b441d8e3904ce 0x16e45688c4c8297)))) (q (q (q (w 0x130657b832682cb 0x52e41d814b1d59 0x1db241ec21706c9 0x156461a85ab1662) (w 0x200c48788331a6e 0x38e441686370b72 0x213e0a588391076 0x6fc18f84570235)) (q (w 0x59422883c50926 0xac3b68dd30b16 0x300461a84fb096a 0x17a44018d370ab2) (w 0x1d34417863701d2 0x20b40a58839109e 0x20ec21b883b1c72 0x52e21b883a8057))) (q (q (w 0x20bc0748467160d 0x1eac01587cd087e 0x592015c83b0886 0x20cc2ac8ab505a6) (w 0x38e42e68063121e 0x20bc0a5882d0c6e 0x20ec22187ab087e 0x15da015c02b1072)) (q (w 0x193c47c414b87c6 0x243c537883288a3 0x20b43d58e390b9a 0xac41f84370886) (w 0x7c42c0402b9076 0x16dc22c85e68c9f 0xd345b7474d9582 0x7fc3c98e4c8edb))))))) (q (q (q (q (q (q (w 0x2a611280a88f27 0x376a112c5c31011 0x2223e6cc990a5a 0x14c521408987a6) (w 0x12c54943d380b2 0xb7c306480999de 0x213e074883a8c1b 0x1e4a308c2e50c21)) (q (w 0x323c71747938c8e 0x16fc71548598b7e 0x18c442c487f8c62 0x23be2df8b8e90b3) (w 0x23ba478c2091af5 0x892477c55f0922 0x154c307422589ee 0x23d63168c2a8aa7))) (q (q (w 0x1e6a483c5bf1795 0x34068479b8c8e 0x24361a48ba081a3 0x36da4a3c63b173d) (w 0x2ec418b831905c2 0x341c0f089d892ab 0x12824b1c5db0c46 0x18b44b1496787ae)) (q (w 0x10b4218862892df 0x10c60f0856c885b 0x3b3232ec0b70cb9 0x2f0a0d8c2790362) (w 0x1f0c13cc0b5054e 0x23943f1889f0056 0x1ed405a87d492f3 0x19624c6c82d1317)))) (q (q (q (w 0x10444e4465989b2 0x94612886688823 0x2c14334c1e104a5 0x2a4a4c9c5c502e2) (w 0x94c1e6899581ae 0xa04006885b09da 0x12d410d840b0b6e 0x30412849998b8a)) (q (w 0x17142058ac11332 0x30411f4251896a 0x54426881bd1333 0x86c25a81710342) (w 0x10c24e3c2510026 0x8ec30d84d10a5e 0x264c12985b70342 0x4c10d809f0146))) (q (q (w 0x13b442d83cd04a2 0x28e2e284b5138e 0x54426881bd047d 0x6844ca89929393) (w 0x13b41e680a31392 0x4c12889c710b6 0x86c25a85c5001a 0x326440080108147)) (q (w 0x94c14085b70812 0x86c2748a930092 0x12d45e78c490342 0x9462ad85c50cb6) (w 0xa060ba81551111 0xcc62698a290661 0x5d419882590501 0x12d4051825109e2))))) (q (q (q (q (w 0xcc2128c5c50cb6 0x13ac0ba833302aa 0x196c05184b509da 0x5c39042818b8a) (w 0x13a61988155002f 0x5444e4841909a5 0x1aec30d899d0b6e 0x216c024899304a6)) (q (w 0x86c25a84e902ea 0xa042e2865b0146 0x134e12c88888833 0x94614082510831) (w 0x28c198815509a5 0x96440f40a3896a 0xd7c6dd40a38146 0x94405182818b8a))) (q (q (w 0x4ec40d40a3896a 0x9462068a0a8277 0x21aa198ca6b16a9 0x2f627c87c3017a) (w 0x95c1a684f906d5 0x50405e436b8146 0x13e41b5889e881b 0xebc005436b8146)) (q (w 0x10664868b9908aa 0xd0c21084810201 0xcdc155845908ab 0x106419980d71a06) (w 0xd6c20389890b6e 0x12d42e2836b06be 0x28c27b813b0436 0x116420384548557)))) (q (q (q (w 0x95424184448667 0x179c08082cd0a72 0x541e784910586 0x10cc22c84350666) (w 0x13dc06b8d03066e 0x16dc15580a309f2 0x171425a821b080e 0x17dc1d78cc881af)) (q (w 0x24340aa8b99047e 0xf3c30c84308667 0x5d421984f519be 0xcca1b5c5c501b2) (w 0x30406b4333819e 0x16dc1b58333032e 0x86c25a85c5080e 0x35e15580a309ee))) (q (q (w 0x68416181710cd1 0x13dc09d821b0b8a 0x402199c2ab0146 0xccc0a8823f058e) (w 0x86c681833708b2 0x12d42e28abb0182 0x237c059886a8203 0x34c12a83338f86)) (q (w 0x28c27b84f90202 0xdae206823e866f 0x34c10d83370512 0x30412a80a30202) (w 0x4062f18af081a7 0xcde2f3838b0ad9 0x180a199c2890665 0xccc1b5440d88fe)))))) (q (q (q (q (q (w 0x13dc27c821b04ae 0x54468443338146 0xcce12a833286d7 0x178c4ce823901fd) (w 0x4ec10d81990ada 0x239c59a88e481ff 0x100444f886b0ffa 0x8ec76385e70b6e)) (q (w 0x13d407f8af104aa 0x33c066838302ea 0x13e410d85c50666 0xaac05184f70276) (w 0xe141c080d301ae 0x35e25a834306d6 0x237c47388130ff9 0x12d427a854309ee))) (q (q (w 0x5d405184f90556 0x28c27c886b0b8a 0xe2400840ff84aa 0x13d407f83838aca) (w 0x86c06b82ab02ea 0xcca06bc5c5096a 0x13dc06b8017019e 0x1032051c0d30146)) (q (w 0x28c25a8ec71c86 0x34e00885370bb6 0x10842d68dd50179 0x1294602811b12fe) (w 0xecc0c984ab0952 0x504721842902ae 0x111c64c847709aa 0x4405180d501b2)))) (q (q (q (w 0x12d42e284f115da 0x21c02640bd82ea 0x11dc1d983f100d2 0x344094806a810f) (w 0x126a068cba10766 0x23943f188af054e 0x116c240883b11be 0x1854137832701a2)) (q (w 0x111c20384330c3a 0x13d42b38aed010e 0x10a40a081750b8a 0x21e05184b509aa) (w 0x21ac45781f7093d 0x150c22d825b11be 0x11040ba85c509ea 0x21ac64587e281a3))) (q (q (w 0x16bc31182d31076 0x172206bc657041e 0x23943f188af0ef6 0x94c169883b10d6) (w 0x23408d825b01ae 0x19402681030fbe 0x110406883b300d6 0x64c3c280870872)) (q (w 0x504721842902ae 0x440518c9909aa 0x5d425a85c515da 0x19600b80d3017a) (w 0x372c253827d12f1 0x111c186863d082e 0x94c06a80d904de 0x2674080822119e2))))) (q (q (q (q (w 0xcbc29d83af0342 0x2bb427a856700ca 0x5d405184b50b8a 0x4ec00b80d30022) (w 0x1ae64c84ce80cb 0x159c0d080878a76 0x94c310822109c6 0x171417f863d0b46)) (q (w 0x28c137408d896a 0x5d40088049011a 0x5c032813b087e 0x15546428c52811b) (w 0x28c04684471932 0x19600b806506be 0x5d42e2835d1911 0x1ac6588554811b))) (q (q (w 0x2f627c84b51932 0x3461d883ad18a5 0x34e5a98bb31485 0x3d206ac4f908dd) (w 0x4ac63e40d787ea 0x128422e8d6881eb 0x309a07fcd67093a 0x4ea080c8f903a2)) (q (w 0x2c7c09d41038d1e 0x7463188b0a8257 0x30a06ac4d901a9 0x18b45e040c3824a) (w 0x9f627b830484df 0x642155c6311279 0x18b410541918c5a 0x1462e080508417)))) (q (q (q (w 0x1d3a161c5c50585 0x191c38543058a0a 0xd7e1a783c68667 0x3aca1c4cc7b1101) (w 0x8f430243ad815e 0xebe1cc871e847b 0x2d421d9c2a10b91 0x31ec17943c78bf2)) (q (w 0x2bdc07e82f885e7 0x140c16442f98bca 0x18e42f087548593 0x105e1118ce8881b) (w 0x5a20cc63d1945 0x1d6c2a944298016 0x63c59244319b8a 0x2acc4b68d4088ab))) (q (q (w 0x16040d184be88df 0x1dfc3b1877d0e76 0x174455f449b8b36 0x60e1218182893f) (w 0x9f2121c2a71275 0x12d4406801106ba 0x1c408d44a98b76 0xb7c5f4860c8957)) (q (w 0xb945ed8d4089a7 0xdbc1cb836c89c7 0xe5e16e805c86db 0x772274c60b06d9) (w 0x1cc4529453b9526 0x30722a9c6810d16 0x51407b456d9526 0x18cc2ac816481ef)))))))) (q (q (q (q (q (q (w 0x22c421f88e48b47 0x17e622188e48bef 0x23da305c4831779 0x148c52f460d80c6) (w 0x150230ac1ef053e 0x362a0dfc1bf0762 0xc5614782d9062a 0x213c28a83e314c5)) (q (w 0xec641d8ead03ee 0xec61d8802b104d 0x14541ef89830349 0x18662cd87948a83) (w 0x10c41bb84f31c39 0xd3c5d643778cce 0xec61d8883089e7 0x85e14782171835))) (q (q (w 0x191e488890916d9 0x50457689d50aa9 0x1a7c0c381ad02be 0x2d0a32bc063137e) (w 0xb945004669840e 0x3474686810a8d1f 0x245c484893312e6 0x1cc439387250dca)) (q (w 0x2f643c8470b8ba2 0x347238fc10b130e 0x1c8614f81ef1286 0x1c7c47c896d12e5) (w 0x1c2c1db86fd1726 0x20a441a8c3b08ba 0x20bc2e88721123e 0x3a40158827087e)))) (q (q (q (w 0x25cc4b681008e9f 0x1b8c3968a528eab 0x165c4f8475b8db6 0x3a5c404477b8e4e) (w 0x20061ea8a188f0b 0x150c66586570ec1 0x204e0fb83e318c2 0x20bc69b88390762)) (q (w 0x10fc3d5802b104e 0x20bc4118a0c9037 0x5b40c04823887e 0x3843aa8bab003a) (w 0x7600086990f7e 0x1bf437f8c6507a6 0x291425083d706fe 0x1a2c352870f0e5a))) (q (q (w 0x1e3c22e84630dca 0x309c61287910f16 0x20e427d8c4d0a86 0x206c41f85d11046) (w 0x3a44148835105a 0x209c21f882f0f56 0x5b621b84d90056 0x110c0b684b50761)) (q (w 0xf5c1a789de8303 0x100c34cc71f0763 0x1d3c3aa8721123e 0x3a441488350ba2) (w 0xac413843f105e 0x200456a474f80c6 0x20062ac85a3133a 0x200c3a7883f0c66))))) (q (q (q (q (w 0x20c421f882f0f56 0x1d3e416883909f6 0x34140f387251745 0x15642d182d31d32) (w 0x20943df883f0c66 0x20bc074882d0e9e 0x13ec0158827087e 0x12d40c084371072)) (q (w 0x20ca015c44302da 0xae410802b1032 0x142074c05b1671 0x288c678405189ee) (w 0x1474327416d8342 0xae015883a8303 0x227a143c5e5050d 0x19144d4474f8886))) (q (q (w 0x1b3c35281828f57 0xabc015418382c2 0xafe15f802a855f 0x200e25a84f71891) (w 0x20662de85e10c45 0x206e47e8c630265 0x20f2248c49116d1 0xf8c44842198432)) (q (w 0x62425d88aa9043 0x1a2c35286c31496 0x209605789e49047 0x3522c1c5831ccd) (w 0x2f7465040d58ab2 0x66e0cd8242904f 0x369212ac2550055 0x77c6a14829842a)))) (q (q (q (w 0x16b422c82850842 0x2040f241df823a 0x17e43e2408182de 0x7966b386fa82df) (w 0x15540dc823b10e5 0x1552142c41f18a6 0x55c27c84b51c1e 0x20be0438de8905b)) (q (w 0x1eb23f5c5570fd5 0xd2c42888319026 0x98c42048338886 0x10dc42281d51066) (w 0x204c42848338886 0x20cc73b48359082 0x107620e83189067 0x1b0c3878a2f0459))) (q (q (w 0x20e661387910f16 0x20ba41dc44304d1 0x20f64028a230bc2 0x64c41782270241) (w 0x15b40068005105a 0x35441985bb107a 0x31342b38e970c0e 0x10dc27c84b51cee)) (q (w 0xac3f588408243 0x20cc42a812110ae 0x30b45b047eb9cee 0x9cc20f81b5023e) (w 0x144c26784d11b42 0x1f3c2f885ef08b6 0x52e2f5814a836b 0x193442881b5142a)))))) (q (q (q (q (w 0x1e343b185d10fd6 0x245c4db878f0e5a 0x31342a18c270f12 0x215c01584f9096a) (w 0x39dc41988550242 0x215c2a18cfc8fd7 0x1c413f81a0905f 0x2d84478811f0232)) (q (w 0x21442ae8c2d0f32 0xa24417845b0296 0x1d8c2e88805036a 0x1f3c3c7872d0f1a) (w 0x309c3c48917136e 0x13e425a8c4d0a86 0x39dc09088570056 0x20cc42a87eb050a))) (q (q (w 0x309442b41219076 0x110c3d688351a6e 0x12d473b8c4d0a86 0x110c418414b89f2) (w 0x174442b80d510a2 0x215413188410296 0x52e0908e771066 0x181c13180d51069)) (q (w 0x110c3d681211cee 0xf8c62a8b00836b 0x13e425a8c4d0a86 0x1bf400e837e850b) (w 0x128407383d70006 0x15b401882631082 0x291414288510ab6 0x1c3c4df87630e5a)))) (q (q (q (w 0x1e3c372868b0d4a 0x309c3c8878b0f1a 0x211403181b510ae 0x118c22184370f5a) (w 0x13640a5846708ba 0x21544268cb30b76 0x39dc62685431066 0x48411484f9096a)) (q (w 0x255c4b986b0803b 0x24cc37184311b86 0x1a242a983dd1336 0x39c60b86830d02) (w 0x37bc4b2412180c6 0x359c218414b92e6 0x1b8c3ad89330e5a 0x1994333814b0db6))) (q (q (w 0x39e409080b7015e 0x235c44584371142 0x15c42a184d90243 0x12d46268d3711d2) (w 0x1f14051802b09f2 0x106c55841b58886 0x27e04f80a51a22 0x107c20a8a471575)) (q (w 0x17442ab809f17fa 0x9cc01481390742 0x16ec2688593198e 0x160c015855b1a6e) (w 0x13e425a8c4d0146 0x13f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,131951194325124),(12,18790686725),(14,1121523316177682486),(17,16980410455),(19,210015244214327),(20,17047003262),(21,1474612),(22,508967237542486078),(23,436899745752383505),(25,292764214429294599),(26,215421516510004265364960280601),(27,12618906059741294002183),(28,1026920227353051161),(29,139103321989303),(32,6494006103054195196039),(34,13825794191),(37,1148550411634647175),(39,1843224),(40,77077913371533558848872610),(46,47832917008409),(47,1333121018596024345),(50,42374010715946587046437480186510459012),(52,10201727113),(53,8707908163813708087502),(60,139650863194294),(63,1860034479222349855),(64,71938096854073946101915783),(67,70126147164367627486863533),(68,16040190086),(70,9408879933364500881543),(71,62569032400989367489888392),(72,9445872506202152796308),(78,292764214429392915),(79,23386802968143082377304066845206755071597977804865),(80,544759510679549847462585999500),(81,127008962437301),(83,100067639189659),(84,7748474768760792842387),(88,15680241424942859034632),(89,62126769537049),(92,136351656697943),(94,616563963479792805475801006212),(97,8117414155484079988869),(99,436899747228794935),(104,1121523316177870989),(105,14647975838706877800466),(106,9408961006405741748350),(107,77380144799411771899355281),(109,77380144848943670346965168),(111,8117535719683770228744),(116,180326685523973),(119,38387305874351510429835284),(120,77078356174462718240612514),(122,77077913344508114605678737),(123,1603336999258169389),(127,871547570499917299768749309996),(128,210015244754991),(129,140204443983974),(131,136347965382711),(132,4685909879624235917343),(133,63473212927219888730776961222961381420),(137,467994533489602041545992814728),(144,343046000653847839325112345761775140380697),(149,127558852305022),(153,2576128490155799620174094440783916),(154,114859759342597481028878381),(155,218259904036963),(156,108312969494662),(157,1966243),(158,3407897),(159,563012082606710813),(165,14906410433264178700341),(166,1720444884026253343),(167,89471284000410157895974916),(169,8707908163811694452869),(171,98967590576260),(172,56630687752242),(173,125355869642884),(174,125356406513796),(178,633902378322665666335762530401),(182,631419243840500862888850063522),(183,16912449560),(187,1121523314164293729),(188,126455515504774),(190,103911432921153),(192,1657393389933035565),(193,1950088878577016868),(198,311992928758686608703401328670),(200,9408979020803848200373),(202,42540468506039163696436937178092150974),(203,118207298977924),(205,4611924736697375596564),(207,995348848325410876),(208,102266259734690),(210,1603350193599430733),(211,202326246514785),(212,1603336999258267693),(213,11363685274753373192237),(214,162730942431257),(215,77380624486820780614983845),(216,105016045478050),(217,1035927975692255257),(218,5111783787106089125179996980912193),(223,138554371768461),(232,1148557007093506231),(233,21103644591356310488466182758950354988),(234,1139537711398584407),(235,314470623664963439933039779861),(238,628947897750361596845895565510),(239,621517536988779257672169062540),(242,7139715221655244070559828821950492),(246,15089945617330784911409),(249,16644251744),(256,3579060207452061884447),(261,77078356138415229255475362),(262,4169401048309483085849),(267,562985691710447671),(268,32038969437731422795522052),(274,1085494519158989007),(275,837769598330101906),(279,277330607695589446404731625488),(286,633901773380099974109601497269),(289,11363757328498918924313),(296,9335160511064878801074),(298,12953509940),(306,270245118056013844),(311,1148557009375166637),(313,8707908163813707776141),(314,572017630178050079),(315,93998483759847569669636122),(316,562997785734127641),(318,9076883578784258318534),(320,8560329705974398378119),(321,105015844151461),(322,911223010018767288041026101256),(323,8080529691580627828890),(330,1711436584052023325),(340,20771337592410081520240228794521468957),(341,9408979020804250935458),(342,1144034165945630846),(343,869298643609600052),(348,876630),(349,572024230469533743),(351,139101174472756),(353,71939609694265668510605484),(356,14020390286112150470763),(359,391851654045212697),(373,210015244214303),(377,107607016027613452670001156),(378,51510140682738183577860897397419638814),(379,139104865722574),(380,66195809909387146512580765),(381,1148524020670759074),(382,7932987261437885997188),(384,454892702778236953),(386,33854018585804027250196524),(388,77380661434355418943291554),(389,229255355867172),(392,34156139261156903927382064),(394,4686036004053637881904),(398,279808000370424893023302664236),(404,1459221259950268420),(406,16644841496),(407,138554573168781),(408,508942496047505416),(409,626470506366834265832541364386),(410,950348591616016516),(411,76776087835077566113726638),(416,17046904958),(421,9335174030110903541857),(431,6510272591),(432,1585329198691262513),(433,126457864577158),(434,262463237744594294381683556356),(435,562985690569408520),(436,136901412175926),(437,8449626711987857039533),(438,12102523333613012975620),(442,47830433693715),(443,157164769795969853069377349901895942978409411912764059689701916676),(446,74357461319989076585472166),(447,15053020595190753755202),(449,631423777792034362898391646343),(451,6247616059698279057990599152410644),(452,218276010057732),(454,15975173130948530315272),(455,1144050650632871967),(456,572019281996030039),(457,65894242622850078675615876),(459,391848905400377369),(462,59152694578462176571797440854736879652),(466,72544109497576526230200526),(467,594278926303732231058777817224),(468,1153060606586691772),(470,29139474259987),(471,307041169708493862060008423452),(472,53332153065480),(473,563003284097843229),(475,106390158148574576292544591),(476,1657386792527716400),(477,76473081297118850762317849),(478,2213847999418284015624),(479,1860056472676393039),(480,15495760461860801396750),(483,5192923330552536312854939442921660),(484,1333122118241779737),(485,2398324453952106733576),(489,1787965337627672585),(496,123323420617485105863606301),(500,6287809440369762425722977720147989),(507,136354878726231),(510,1071984270166769830),(511,1148557009912176828),(518,1148550411634614491),(519,968374535534575763),(520,9076816018189959184531),(523,8080498149338322731155),(524,77077323035185856701276317),(526,34156213174242234870497328),(532,8855419053362740609158),(534,9408965508355027689662),(536,8276168942867422884375129521487938),(541,9445881521099197178046),(546,626472622134718654160500687036),(548,12102055019730141052936),(551,15385147558010829815834),(552,572025877991768119),(554,1135012671898640540),(567,572025876515356703),(570,1139540462795194525),(574,13577871053488552017967),(578,1139543210634780829),(582,1148554259522642124),(584,1148554259388358860),(589,115154353768898377913335853),(591,14020097521898996146268),(596,75264524642111616764641415),(597,66497856833787026402918545),(598,74356280566225577106915463),(601,222108194734179),(603,15436906723),(605,1387177408264028205),(608,633883637795466583818462560413),(612,55528894283801),(614,140754468380829),(617,4686022494354267406391),(619,911223011752837798218487963665),(622,1612349146651181143),(624,3800421130838347235366),(625,572024227247915039),(626,139654687866966),(627,170431214968885),(628,812118891499541243854078394372),(631,9335174030110769250484),(633,1477234009930588168),(639,1010196854899879905402200621122),(643,1035890043883544624),(644,1121528261563514934),(645,1612476699126849623),(646,34156139364759487774203940),(647,436899745752383536),(648,572017631654584375),(652,279807395833728110513388732462),(655,8032745365302539742121615679832122),(656,15101247574),(658,2271899778577775274351287710793772),(659,22951977047),(660,1153060609606557853),(665,1148557009375428669),(669,5152341178370962201361577009594502),(670,4685909879623765975069),(671,1135039063399170220),(672,4612194980717195272240),(681,1265581320789745743),(682,1121523316177797284),(683,4686035998006323879967),(693,13221019673),(694,609136625549358436973670744198),(695,8560329707622524969126),(698,3137817),(701,111232096386003657017384968),(707,1062977070778040541),(708,1153061709319733421),(720,1878068121400131634),(721,77078208564476386293039201),(724,77380661434346623454322867),(728,124809335308436),(740,4612122903329531985949),(755,1144052860663316666),(761,77078097884015240020369570),(763,16912449632),(764,16912687228),(765,9076870067984973611171),(772,75264524633102766765932676),(773,1139528916379541661),(774,53332488167444),(776,1720444884026400799),(777,43985162936328),(778,563005484933062701),(780,195719848419333),(786,1153061708313116862),(787,20771337532983820924986806187289886724),(794,69824827285535),(800,1335320),(803,1860034479557951543),(804,1139543212379906212),(805,62129319977047),(807,1657386792527724589),(809,2213857015964125831176),(811,15533280033379619045401),(812,59485508672314747789346716269643661378),(813,1108013067185864867),(814,14499438108649850052614),(815,9445881522749269713084),(816,77380587552798587014054061),(817,1751958533056086060),(818,1823994134176776196),(819,1842008532686258180),(820,1085469776657268881),(821,15385147558008749203476),(822,22079610960),(823,4169401060401426366472),(824,6490633536406537384366286752096262),(825,1445717610041311280),(826,1860020734655873062),(827,1062977070777999524),(828,1148557009375502524),(829,3514641),(831,193520556793885),(834,3449113),(836,3514649),(837,3547417),(838,3383583),(839,4686022487209253806111),(840,3547423),(842,5192928280801130306443336580513926),(843,3252519),(844,1416267478904393599456443337770893454690582536),(847,3449129),(848,2150098845719447346877296055328774),(850,3547433),(851,1769972931565568044),(852,14352044320389790793794),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(857,277330607695589446404865884176),(858,74357719596934553157623974),(861,1144046262788087982),(862,3121461),(863,1391668916484759605),(865,3547445),(866,1878056573977665586),(868,4169459609948045951024),(871,3547447),(872,4686036006805437022256),(873,68916889231285583149793437),(874,292768064666279956),(875,1711436585126076507),(876,124826203002631686776643639),(882,3547457),(883,9297978754048064987190),(884,1121531562716618915),(885,3252549),(886,3318085),(889,202865264607240),(890,3481929),(891,3514697),(893,307041169708493860410606764060),(894,14942340130748496445506),(895,14610298737421724516418),(896,69826572509271),(897,4169419077551399313416),(898,1144014369366794327),(899,3318109),(900,981897982156210240),(901,480499806122361870223252348303330729541697),(903,3449175),(905,3514711),(907,72846488539933675336818864),(908,122406174444903459155132420),(911,21104029996756487978627263282022826028),(912,563017030409134125),(913,963850593599782998),(918,3514721),(919,15385147562958699069493),(921,1035908187637710950),(922,684627416702812184),(924,3416421),(925,3449189),(926,508962289740161049),(929,22951944271),(930,4169256914427024932872),(931,3481959),(934,76776087812551869449257115),(935,14362550358),(936,2398355985746165399560),(938,69827377504303),(939,15385147558008749203492),(940,8117414157133615890459),(941,1445725305884565583),(945,3481969),(946,1720444884831576111),(949,1860053722890649650),(950,1148538315932352583),(951,567044850418962585529831628948),(952,1080947483116970008),(953,1603340847750348853),(954,1878056574514593845),(956,136902083264576),(957,1589839394113216572),(962,9408961006405741748438),(963,6247244621162532862840330510303238),(969,9335137994714264248482),(970,195719848542213),(971,1033125766064871882756),(973,9335137989766461898914),(979,55528894177299),(981,76473450493253093336817872),(984,548888),(985,136354073264332),(991,572025877991792695),(996,47834057613320),(997,60480052543575),(998,8892371100950639263949),(1000,1076422440597069904),(1001,1878060425020194852),(1007,123160269340877),(1010,563012082606809141),(1012,193522435891277),(1020,124830667718256849698086967),(1024,42540468496133225013960773116929777689),(1025,1085494519158710445),(1027,1008876141962518583),(1028,9408924972111030304974),(1029,1144040757645729847),(1030,9187564042126802657476),(1032,633902378211985201343145492646),(1033,75264155698159163523211289),(1034,15385147569556373078052),(1035,247727118979637268),(1036,9445881510652762874046),(1037,63473212944555885426804132052294098988),(1038,1148557009173881015),(1040,62129789739056),(1041,589389830966391896271163224068662740852744),(1042,17614360195764928003636770164286070788),(1043,572025875844210719),(1044,15385134050510213914643),(1045,563012082606768181),(1046,623997044287580282015953813636),(1051,1387164214594281522),(1052,314474552969025094856703647780),(1057,1396151622304153631),(1068,77078356084376432981581986),(1075,13134644792563942072373),(1083,508960088569323545),(1085,616563963479635140448260136968),(1087,631425893818038048723517841570),(1090,279256165937225748),(1092,136349240836228),(1094,4169450602746844749841),(1096,508967237542608944),(1101,1387177408666705956),(1116,1720444884832018511),(1122,188023401308247),(1128,1333121019401314312),(1130,1612356293946564646),(1132,1585447395251560456),(1134,13135667103081949831245),(1141,1441187618913443871),(1142,188023401275474),(1143,1148557009375387855),(1145,1008928926440513742),(1146,140204713058509),(1149,1720444885032951839),(1151,572019280922140720),(1152,27716673606),(1153,1878060425019826196),(1154,47833453633544),(1155,77077913330993465621053602),(1156,3383639),(1157,47834125090824),(1158,1031445275376517253),(1159,6912925751),(1160,3383607),(1161,2547993),(1162,279253417023709204),(1163,3416445),(1164,563012082338471996),(1165,4612235516962065317968),(1166,563017030879158364),(1167,563017030409396301),(1168,210015244238899),(1169,51510160965148391581760664216128339974),(1170,391848905266143257),(1171,47834258939921),(1172,194072325636151),(1173,3579082729298489434143),(1174,22951944243),(1175,170428463505461),(1176,1153061709319864540),(1177,3383679),(1178,4686035995257544867871),(1179,3121521),(1180,37783433377478385121067088),(1183,1148557009912430812),(1184,1148557007965921468),(1186,1157562001888608320),(1187,9408924972110560370878),(1188,508960090381033480),(1189,1148557009912299708),(1190,76171182117838041390874757),(1191,3137889),(1192,25703489616),(1193,141295700901952),(1194,53171655395067583412431608611286155295),(1196,1603336998251692068),(1197,2892119),(1198,436899747228958790),(1199,2892097),(1200,62128917061692),(1201,77380661434359819607441570),(1203,23623114831),(1204,262470492037476332793661702193),(1205,1720444884831707191),(1206,3137857),(1207,77078356160951921304895650),(1208,292768064330924070),(1209,175930383802415),(1210,228700096462856),(1211,14942159953224739758086),(1213,1724940787072729168),(1214,180325276221465),(1216,9445872508951536042172),(1218,1387164214594297909),(1219,262470492037476332793191841836),(1221,7895909108658213396501),(1222,7896017197252722999317),(1223,15089733919008555704326),(1224,262470492369517728868474404903),(1227,123323420671532150286983234),(1228,846776247694688403),(1229,3416373),(1230,1148522920622260386),(1231,4169419059958877954068),(1232,126039962567322489535766548),(1233,3383655),(1234,2941285),(1235,210015244476478),(1237,140204712927420),(1238,14020088513050473963580),(1239,1720563082667417662),(1240,77380144857964061660651685),(1241,1711436585125765173),(1242,4685864843627626438664),(1244,1035951066040426535),(1245,136892821962776),(1246,226503757905980),(1247,3449161),(1248,4612235510912603635741),(1249,3726512549107098583048),(1250,517249969098023311461261407400700556984364),(1253,1108009767845454002),(1254,2271904730338006202848682145497134),(1256,3137879),(1257,175926222888989),(1261,53331683213320),(1262,436899746759098376),(1263,53331683229704),(1265,10201726985),(1268,76171182117838041390874820),(1269,1139514621721690274),(1270,3023145),(1273,563017030140919868),(1274,4612235510914415722556),(1275,1387141674270367780),(1276,14021128846212858257453),(1277,9335097462319832735908),(1279,1603336999258325045),(1280,572024229395660862),(1281,4686022487208448499743),(1282,9224480046622017282231),(1283,2810167),(1287,4612172460519632535612),(1288,436899745752399932),(1289,1117024655492980756),(1290,193521630584924),(1291,314470321470415540720478142508),(1292,9445818464106941382829),(1293,53332488675398),(1295,633901471333153050184327495884),(1296,3726535066004113006600),(1297,1148555905367113890),(1298,4612235516959917588540),(1299,4612235516959917514800),(1300,1044961022799282309),(1301,100067236438150),(1302,391858251249369126),(1305,2293785),(1306,5839044633),(1307,13355376665),(1308,4169401047208830468104),(1309,3375129),(1310,9076870067985173766183),(1311,1153060608666992797),(1312,193521630584849),(1313,1787965337157812228),(1314,22951944211),(1316,633901471333153050184327233708),(1317,18790686737),(1318,9076816018191838306482),(1319,1477237308465381401),(1320,3726481021159048642568),(1323,1477242806694625305),(1324,436899746759081992),(1325,1603338098971279413),(1326,851279847053607069),(1328,1711436585126035547),(1330,4169450602750603296816),(1331,508960090381402120),(1334,2531609),(1338,508960088904638484),(1339,227057674494007),(1340,9445872513350387933404),(1341,194072326029374),(1342,3579082725447514095624),(1343,279253416017076232),(1345,3481897),(1346,2433305),(1347,136902083084312),(1348,572017630178164784),(1351,9445881522749001547966),(1352,1121513960731312182),(1353,117661570228358),(1354,292766964349345800),(1355,136903023714438),(1356,122414069709916001290829830),(1357,153935184863237),(1359,23690141766),(1360,53332153073734),(1361,35738154827801),(1362,1445681871215427592),(1363,1261037034399662085),(1364,1333121018595950600),(1365,17614238568165740544017971682778382365),(1367,3210026233039891406868),(1370,589329584920166268654061821960),(1371,1333121018595950617),(1373,1126035161940942995),(1376,1108009767241474203),(1377,14020088513050473570349),(1378,4169428084752466501714),(1379,175926223011857),(1381,136905304703072),(1382,138555176222816),(1385,8560320698774472663204),(1386,6510215193),(1388,26390829408264),(1389,15237582618667453521951),(1390,9150157071043290169397),(1391,77380587593326032837787810),(1392,9445818464106941358256),(1393,163279154610184),(1394,26390829408276),(1395,162730942447641),(1396,22952075351),(1398,1121523316177813670),(1399,66497856833787026402869393),(1400,631419243840446821342454792354),(1401,1117010917370028164),(1402,14906410421716555063325),(1403,869298643609600157),(1404,1062975421307985957),(1408,1477242806694608904),(1409,1116978473051824149),(1411,62128917282841),(1412,34156213174254881468710950),(1414,1612356293946564678),(1417,1144051203006005272),(1418,9445872513900143747260),(1419,1080981565830127687),(1420,77380661366797577248817318),(1425,1585455091833036809),(1427,76473265944715673285705885),(1429,193520556679197),(1430,131951059542065),(1431,66497856797758229383905413),(1435,1080969475564880037),(1438,136354945851492),(1440,1130533264211607716),(1443,1657456062096048176),(1444,869296994543485073),(1446,162738794405905),(1447,1711436584052072507),(1449,153933574250501),(1450,175929444278332),(1451,122113314269304002955452469),(1452,3023129),(1453,1116998822943662096),(1455,7584096281),(1457,3547161),(1458,9408979020803647135934),(1459,13209454080476299665487),(1461,9150157074341153677320),(1464,175926222970927),(1466,9445881522749135503548),(1468,1612345298024710199),(1469,1121519465470361654),(1472,14462814868921438027822),(1473,170427993702407),(1474,2398324448454548594696),(1475,210560637722650),(1476,1148557009039663292),(1478,1603340847749963781),(1481,14905541226988472623148),(1484,1062975421308903557),(1485,22951944199),(1486,1603411766384828452),(1488,120960709066900),(1490,180325276237849),(1491,126449676115998),(1492,14020088513049668231213),(1496,1441220604597854239),(1497,18790686727),(1498,162730271219717),(1500,216192575000969224),(1501,14094897809208564785231),(1502,990910128676315293),(1503,8855446031523017130071),(1505,391846156487041044),(1506,1148557009375428796),(1507,6509764625),(1510,1819512527936503857),(1511,8892375605650314944687),(1512,141304224686144),(1513,981902380337037398),(1515,508960087428210693),(1519,6510313497),(1520,292768063861080089),(1521,7674638256168252850309),(1522,9408961004756541432034),(1523,9408947493957323702462),(1525,1108007568553853078),(1526,9445872508951535780027),(1527,4686022469615054446621),(1528,43985028718600),(1530,1148557009912430780),(1531,14020088513050138124341),(1532,270246217768968212),(1533,572025878663102524),(1536,9408961006405741690977),(1540,7464832944337904382840132078010414),(1541,13577366650332836921392),(1542,26390695190536),(1544,193522435891229),(1545,1085473625552068770),(1546,18858385488),(1547,53331682861076),(1549,292768064666525746),(1551,69823350890544),(1552,193528878342224),(1553,292764215570382879),(1555,210015244755054),(1556,66498484090639526938181777),(1558,23623114769),(1559,9445872513900143747292),(1561,64680704482127553788846088),(1562,9408924972108614082722),(1563,463924093772234760),(1564,22952239191),(1565,53332488675410),(1566,563003285909954620),(1568,1612350795918622799),(1569,4169459609949858037808),(1570,67626475421783),(1571,563003285909987388),(1573,6493974569610265034833),(1574,9187550532977523703905),(1576,14905446628856040898589),(1577,1121526065091354820),(1579,9187519006128649724039),(1580,4685909891720206098463),(1581,270246217769000985),(1582,140204712665245),(1583,1657421977235603564),(1584,1121527164602982497),(1586,846783026726225685025485504516),(1587,8855473088856519794752),(1589,572019280922140680),(1590,1603340847884836900),(1591,53332488708183),(1592,68725987041367),(1593,9224480049372071608498),(1594,153935184896025),(1596,136349105725449),(1599,9445881521099398504670),(1600,9445881514501254799550),(1601,9445881516150522241214),(1603,1153060608667033757),(1606,1139548160517439645),(1607,9408979014204631015586),(1608,1026938368556441637),(1610,4685909894467978453023),(1611,1148557009375518910),(1612,125908712800453),(1613,9445881518899099820187),(1614,9187519006122944766017),(1616,1396185707164639263),(1618,122608030015634),(1619,1441187618577842207),(1621,9150157071043290112029),(1622,9335137996365948010660),(1625,67),(1627,1387141674270367764),(1628,1139548157295960173),(1630,68010194790009567702106260),(1631,77380144857966262831538351),(1632,9224493560170953719986),(1635,8892393620049025802420),(1637,1657386792661942337),(1638,231452566929476),(1639,572017632325795902),(1641,62871706577752443885592712),(1642,9076622340864584368191),(1646,9335137994716412084412),(1647,7932955736241568268438),(1648,1148557009375502556),(1649,1148557009039925468),(1653,1441220604597878837),(1654,227054990057510),(1655,1148550411634647238),(1657,9408924972660920205478),(1658,1008928926910300366),(1659,108313976340645),(1660,13135072653769861390372),(1661,5192923328738667914020240177209492),(1664,981897982155882520),(1666,227054990114871),(1671,56631627538470),(1672,563017030140698653),(1673,56630687506440),(1674,6912925721),(1679,9335097462319832539309),(1680,3514393),(1681,30239925518361),(1683,9445881521099398504638),(1685,1585335794821365789),(1686,53331011706888),(1687,609138741206458775317889073286),(1690,11363649242107861958661),(1691,1148554810352263394),(1693,131957302001805),(1694,136352395108406),(1698,633901773564576422044139577501),(1700,1333122116966621191),(1701,9408979015306290380975),(1702,1387164214124494868),(1704,188023401275411),(1707,1603343596529541197),(1711,1148557009912447198),(1712,1657386790648406055),(1714,4686022496006085288016),(1715,23623114829),(1717,16643702808),(1718,16710811672),(1719,704536),(1720,484580037223544979833145699940831188074540),(1721,136905304703000),(1722,136905774579814),(1723,262470492037476332790507159556),(1724,14906410421716555104311),(1726,83567179104280),(1727,93701159728911094554992664),(1728,1387164214258737172),(1730,262472305979671133941301526556),(1732,13503521126143398363185),(1734,117661570228361),(1735,1148550411634647206),(1736,1333121018596032520),(1738,14905446623357811671084),(1741,279253416688271385),(1742,103371939267685651202752599),(1743,309519165997544756919495245870),(1744,8707908163813707776172),(1745,1711436585125814331),(1747,126045163959114853190877234),(1749,262474118076966323544475885574),(1750,15089914069593136472110),(1752,262474420603564631530274086916),(1754,1387141674136125445),(1756,119688342114800850189107244),(1758,162730942308357),(1759,6003845802398177097205290543136772),(1763,9408695262138332397718),(1768,14610298723676822274079),(1770,9445881521098123124919),(1771,180325745983495),(1772,9335183037310225391812),(1775,11806335077677747380245),(1776,911234490275623093608414576718),(1778,1657386792527724609),(1779,14905446628856175190060),(1784,311994441502579288907440308268),(1789,77380587633858429484122274),(1791,115465993148859566883962927),(1792,628947897750361596845895303334),(1793,633902378470293655521213210786),(1795,74357830281905344559308966),(1797,9335178533710396661980),(1798,77380587539282836839481501),(1801,9482747976646218530880),(1803,1121519464799273024),(1804,15238055566999756136503),(1805,13208440776058035019863),(1806,446468079719961639672241948649216935002116),(1807,9076843046383383339107),(1809,508967238280945744),(1811,4848067889464883355353859535077400),(1812,117661570228367),(1814,1148557007965921437),(1815,9445881522749001294014),(1816,1914091971422199856),(1818,6003873049170070558247691078402054),(1821,9187523510829667180641),(1824,169876224376840),(1826,9335174030108284944436),(1831,9445872513898667016349),(1832,77078356138405333248000157),(1833,8892407130847169839230),(1835,633901773822817328268465872916),(1836,77078356138428975969394850),(1837,136902083346496),(1841,633901773896662857967342469301),(1842,98967590576263),(1845,572013783363887159),(1846,1071984270166769703),(1848,8781695141206178652343),(1850,1873545279245156359),(1851,136901412257846),(1852,5838675975),(1856,1657454962584191041),(1857,4685909887870908629023),(1859,9408884439714383716527),(1861,77380587593326032367927453),(1863,9408979015305954599074),(1864,1387137825643855877),(1867,1148554809681158351),(1869,124809201172684),(1870,1153060608063275196),(1873,1121496922730266648),(1874,1860056470931382303),(1876,17047494782),(1879,1121479874394374168),(1880,454892702778204180),(1882,7748752016770491292439080270831660),(1885,136349643186263),(1888,732949363068065812538844037125),(1889,8117414157133615865989),(1890,67405252188283597323616392),(1897,67798376576661560934468369624605507650),(1899,15100985398),(1901,1031432627436011654),(1904,1387141674538803220),(1905,170982581944382),(1907,292766964819337247),(1909,105565197107255),(1910,1747451636101980164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68476d84110029 0x16ec04f852f0a5a 0x12d4626855b179e 0x20e43ea409f89f2) (w 0x9cc0a08029023a 0x270428984d1198e 0x31cc2e78459144a 0x107c20d84151932)) (q (w 0x124129834d05a6 0x27c0ba828118ae 0x156c69b85430b76 0x13e425a8c4d0536) (w 0x27e2e580a30056 0x14bc00589cb0341 0x27c6298609101a 0x31342ad8bcf0b76))) (q (q (w 0x27e05184f9096a 0xa0441c85570fdd 0x134409c81410052 0x2bb4297834d099e) (w 0x88c110824b0342 0x2f3c69b8543013e 0x13e425a8c4d0536 0x16ec37480a30056)) (q (w 0x155c3d2409f89f2 0xac22187c7014b 0x27e04f81b48273 0xa040dac8131139) (w 0x3332110c4f9096a 0x332c4f487610672 0x4e403283e3070a 0x150c05184431ae6)))) (q (q (q (w 0x27c27c84b5189a 0x315c1a6835d001a 0x3a5c05e8d0080cb 0x97c55d81390bc2) (w 0x28c2dd8065002e 0x1f12032c09f096a 0x19603281398886 0x178474b80bd0029)) (q (w 0x12d42dd8abb066e 0x28c4168193031e 0x315c51b822084a7 0x31340328253002e) (w 0x19604f84f9096a 0x1072110c53f1b41 0x204c09c87710536 0x144c626854303ee))) (q (q (w 0x314c22180a30056 0x27c25a84f9068e 0x2a94563427380ca 0x1e7414d89e3165a) (w 0x15540a0827311c2 0x110c0af80a30056 0xe0454984f1068e 0x12d427c85bb000a)) (q (w 0x9ce0328437013e 0x2cdc13980450125 0x10dc54984f102e2 0xd1c1d28555004a) (w 0x12d42dd838101a2 0x27c186849709f2 0x12d44a68065000a 0x96032809f09f2))))) (q (q (q (q (w 0x10741448c210c01 0x1962be87670e5a 0x940ea81b50f69 0x7422184370146) (w 0x9600e80250696 0x150c6138b630f21 0xd2c43684f9189a 0x1ebc25a8d3710de)) (q (w 0x7412e80250886 0x27e1a689048127 0x92c66088f30c45 0x3a5c54984f1049a) (w 0x12d424b85cb0b76 0x21c38441b589f2 0x6d2043ca230bc2 0x3a5c743808710f6))) (q (q (w 0x12d403184230276 0x1d8c142408789f2 0x1e2c3c689bf036b 0x6d637a81b484e7) (w 0x9cc613808710dd 0x12d4626854300c6 0x754436886909f2 0x1de454380a301ba)) (q (w 0x960498025003a 0x55c1c080050a75 0x314c2aa89e90372 0x21e27c84b50b76) (w 0x9600e825d0049 0x88466081930bcd 0x21c1c0838b082a 0x92c27c84b5152e)))) (q (q (q (w 0x13b40ba84eb0146 0x21e25a85bb09f2 0x63c6d08513144d 0xac27c84b50d76) (w 0x174442f88ad03ee 0x16da049cacd1166 0x8840c98337082a 0x5c4125838113d2)) (q (w 0x10fc04984f103ba 0x13e425a85bb010e 0x5a043c0a304ba 0x12d41a1894d04a6) (w 0x1d842bc409389f2 0x24c62985130cae 0x22b40fb854318ae 0x2a4a049c25d10be))) (q (q (w 0x15540dc8157000a 0x15ac74b80a318a6 0x2f943db8093069a 0x21e27c84b5010e) (w 0x21a049c4891031 0x740128437087e 0x77621f8892810f 0x772043c443010d)) (q (w 0x10dc043844303aa 0x21e00e80250146 0x18fc295858714f1 0x1fc2110c4f9096a) (w 0x22cc14d824b88de 0x28c015843f10be 0x2b3425a8d3704ba 0x114c66042218442)))))) (q (q (q (q (q (w 0x88404342538bca 0x1eb200ec025003a 0xf452b40258886 0x1a743788aa91c6a) (w 0x261a01ec14900c6 0x291406940878576 0x9ce2e9891c8443 0xd3c392890918c9)) (q (w 0x18c1f189df0942 0xcde4bd8c26850b 0x1c9c14289170dad 0x276c250833f0676) (w 0x211401188550a2a 0x110c3d68063086e 0x2134659884707c6 0x10fc00e884910a2))) (q (q (w 0xd1e12f8ea2850b 0x1a621aec29f0d61 0x2fec3aa891f08ba 0x7144c8438b8ba2) (w 0x7bc0f480fe8743 0x5921d2cbb10632 0x16741ce44119ce2 0x1174279805f035a)) (q (w 0x26fc34f889b106e 0x1b7c4cd87390e5e 0xe7603181490dba 0x1b0220ac6851465) (w 0xe940c6889b1a42 0x33ac0f484150e52 0xd9c1c5839d0632 0xeec470829b00c6)))) (q (q (q (w 0x1f044348437113a 0xac0a4825f04ba 0x22b444188cf04b2 0x10fc142801d1176) (w 0x107614d8960882b 0x114e20e873d117d 0x160414485ad1971 0x1da42418b550842)) (q (w 0x2ac4c686e10672 0x1d140588a39071a 0x324444a83e300c6 0xac0fb845303aa) (w 0x15dc5b187688163 0x17342578c4d0a86 0xa4c01e8739097e 0xeec436882b0a2a))) (q (q (w 0x2194548814907c6 0x105426c80b110c2 0x964015825d04be 0x1f1201ec01d050a) (w 0xd1c3da87e503aa 0x105400e803d0f72 0xa1412c802b04be 0x108c6b7403d886e)) (q (w 0x114e2118d6c8163 0x77a22cc0390055 0x120c2948c871a76 0x22844c68643058a) (w 0x1fba0efc0ab10ba 0x110c3db44898212 0x13b621b889289d7 0xac3f288b103aa))))) (q (q (q (q (w 0x97c12c825d10be 0x10fc20a803d114a 0x22ca01ec01d050a 0x2ac2d88d370496) (w 0x1dd4119845b0672 0x52409e899b0eae 0x2b3414d84430f6e 0x224c01e88a50046)) (q (w 0x211c70b801d086e 0x92e12c802a827b 0x10ea09ec847027a 0xa1669b85590b56) (w 0x4f220aca5d023d 0xe43d6413d887e 0x132221dc845087a 0x18c482834d1cda))) (q (q (w 0x215c2ac84430f5a 0x74424803d09f6 0x1bdc3ca8376887b 0x1ce448b88291266) (w 0x2aa434e869b0d46 0xd3c1aa83fd02be 0x18c2e884d9069a 0x30b407b86b286ef)) (q (w 0x1c9402f81ad1136 0x242435286c30e72 0xddc21287150e1a 0x13ec2b88c4d095e) (w 0x5244268cb3007a 0x4f421e801d1092 0xdc5d48daa81ef 0x17c0d68aa91136)))) (q (q (q (w 0x1a9436189170e1e 0x5243c887890f16 0xd9c1c5403780c6 0x309c2a180f70536) (w 0x32cc26c8063006e 0x744248149109a 0x9421e85d1027a 0x10ec015403786d2)) (q (w 0xdde38583b681ef 0x1c8448f845d0e3e 0xe2e2e88c3b0eaa 0x79c11f89b11491) (w 0x57c0ec8be114ba 0x334482834d07fa 0xb4c2ac8063100a 0x1f3c37385c8876f))) (q (q (w 0x168c2d982d3076e 0x1eb41c588571a6e 0x21244268cb30886 0x210400e80f70bd2) (w 0x13ec01b802b04c6 0xe2a1fec13d007a 0x215c420884d1966 0x3dc13183fd0c66)) (q (w 0x4f401e80370056 0x1a6201bc01d1092 0xe2e3908755123e 0x16cc68883b70f9d) (w 0x215c3198d370b46 0x210401280630716 0xac07b82630806 0x32cc09e803d09f6))))))) (q (q (q (q (q (q (w 0x7442485e9109a 0x35da07bc0370b2e 0x247c73c83b1016e 0x1014201806314a2) (w 0x167c4268cb3027a 0x7442480370b2e 0xde012836901ee 0xdc42a801d0045)) (q (w 0xa24244403786d2 0x120c7458bcf1d3a 0x1ed40318a210faa 0x396444a88a31522) (w 0xac09e801d03aa 0xf412f84fb04b2 0x237421840f7806e 0x1ce4499872d0cce))) (q (q (w 0x1a7434d86a3016e 0x5241d681ad1772 0xda603183b11cf2 0x1d4c1ea865d182d) (w 0xda40f38d890b22 0xec42a18c4d095e 0x15c426c81211cf2 0x228446b888b0056)) (q (w 0x4e4031801d117e 0x196c12c80f710da 0x97421b84fb0b76 0x48609e8037007a) (w 0x23a42ac809f0821 0x4e445080630242 0x16ec21b865b01ee 0xdc01e84fb027a)))) (q (q (q (w 0x226c02f80fe813f 0x1a2c4cd8a830e62 0x18c1b386830d0e 0x18c5d98dbe81ef) (w 0xda607b8a328243 0x22544388c911522 0xac04f813d003a 0x10dc15c803704b2)) (q (w 0x2c8c6df42b99ada 0x39d43be873b0f2a 0x17c434e870d0e4e 0x16640a487b10eae) (w 0x20dc10a859f0b3a 0x26fc1e0438b8536 0xf5c279807d0a86 0x16c43548663189a))) (q (q (w 0x148c02a83550cfa 0x12fc3cb80bb0672 0x226c3d8879513fe 0x16740a482330156) (w 0x116c14d8837042a 0xe2c22e846708c6 0x743dc87bd068e 0x96401582b904be)) (q (w 0x136401e84fb006e 0x264202ac13d013e 0x36f45da80e903d2 0x1a9437b8e750f2e) (w 0x1543a0873f0e72 0xe2c231846708ba 0x8cc41b859f042a 0xa6c0a487bd09b2))))) (q (q (q (q (w 0x27c12c802b068e 0xae409e801d0f72 0x1e9202ac03704be 0x266c39686dd074a) (w 0x1ef43d880550d82 0xd1c14d813d04be 0x27c01b82590056 0x1c9c3c48eb480ab)) (q (w 0x2dc1ac866480fb 0x8cc16486af130e 0x1f44cd89171136 0x1c843aa891f08ba) (w 0x174414d87a713e6 0x2ee195802b0292 0xc142cf837906ed 0x1f44cd889b106e))) (q (q (w 0x20e4390891f0a0a 0x11743aa81490176 0xac2e8829b13e6 0x52c4b68c2680fb) (w 0x1f243aa86fd139a 0x21e445b846308ba 0xac14d807d13e6 0x13643f680630ba2)) (q (w 0x96409e8571003a 0x27c01b803d04ba 0x226a03ec0550572 0x63434e80bb9336) (w 0x33ac18c8121038e 0x3dc1b3839d154e 0x236c0a487a700c6 0x7426c88c1111e)))) (q (q (q (w 0x964015829b0572 0x97403e87ed013e 0x200409e8055006e 0x4f427d807d0256) (w 0x1f602a8037007a 0x28641a683d51541 0x15642d1899d0822 0xae401e803709f6)) (q (w 0x5241b440e9827a 0x3a4460888f11b6 0xdc12c802b003a 0x4ac09e8055013e) (w 0x1042074c03d09f6 0x3a44378559146e 0xf412e813d09f6 0xf602a82b9006e))) (q (q (w 0x132448283a11819 0x21940a4891f00c6 0x17442ab8c7110c2 0xae402a807d007a) (w 0x964015825d013e 0x172c01b813d003a 0xde05287c4803b 0x238a01ec21f1331)) (q (w 0x15645980631602 0x2a54488817b048d 0x39414d86810ca6 0x1f1c0ea806311d2) (w 0x74221802b0422 0x1f621b88a310de 0x18c07287f90d01 0x110c3e3809f8b76)))))) (q (q (q (q (q (w 0x13ec21b88a3003a 0x35e446c86fc814b 0x2942d9823f0512 0x1bd43e488db1966) (w 0x1cc434486e30d0e 0x1f1c03180e50d16 0x10dc45180290886 0x1bd402a8527003a)) (q (w 0x39434086871212 0x1f422187c700c6 0x22cc20f84371146 0x15621f886f0672) (w 0x110c3e3806317e1 0xce421f88b307c6 0x60c411407d91c6 0x33e421340a58422))) (q (q (w 0x29438a874101d3 0x27a090c0630292 0x230425a801d09f6 0x1f1c474841f0242) (w 0x98c221802b03aa 0x236c00e807d0ae2 0x106c2728055061a 0x1f6131802a80ab)) (q (w 0x110c4598b5f0f8d 0x2ac074409f887e 0x2943a08715102e 0x249a074c0630292) (w 0xfb470e87a10806 0xab47298a1f07aa 0x13cc07484730902 0x2bc05b80a50df2)))) (q (q (q (w 0xc0440b88e90fce 0x18c10881490046 0x2c4c01588a31166 0x13ec1318437087e) (w 0x32cc186809f11c6 0x155446088db003a 0x2f8204fc02900aa 0x261c6f38bcd02c2)) (q (w 0x31c45a788d90dfa 0x245c37a87310c2a 0x1a0c343868b11d2 0x32cc0318a330046) (w 0x2961af88c111b6 0xc5a090c73101fd 0x35e46f3828f179a 0x31c423188d10dfa))) (q (q (w 0x1a244748a830dc6 0x28cc05280230d0e 0x22cc3e3835f00c6 0x10dc21f84431146) (w 0x230446d801d1966 0x21bc01480550aaa 0xa840594029813e 0xa62e5802880ab)) (q (w 0x4d204fc74318c9 0x1a0c34489170dc6 0xd43fd40a5853e 0x4d616a82168257) (w 0x4f61f182010f49 0x5ee22e85d313e9 0x206a0c6cac31389 0x1ddc499876b0936))))) (q (q (q (q (w 0x152c62684af031a 0x118c19b85430a9a 0x32cc1f1891b08ba 0x14542e8801d0422) (w 0x71e16e8c1a831b 0x92210bc43f09d5 0x87e65982450432 0x35c212cc5651901)) (q (w 0xf0c40841a98352 0xa94313425f8aca 0xab6116829f9966 0x1e9215cc2f11401) (w 0xb5601482c98c6a 0xb2622182c90039 0x2f61c183850179 0x20b4180c193044e))) (q (q (w 0xb240148e9704c6 0x3422187af0bd2 0x85c6308d2f000a 0x90427c84b50846) (w 0xcae2b885bb003a 0xb5219bc26303a9 0x1f1419587c10f0a 0x110c3d7801d066e)) (q (w 0x1f4c363432b8846 0x162c6bf84af0a26 0x30d42d18d370ab2 0x85c32682c90052) (w 0xac0a487af0f52 0xb26221832b0f72 0x12fc2bb84af1c75 0x1b1c36587390ec6)))) (q (q (q (w 0x2e345228a42866f 0x1ce448189090d56 0x1da43af875d0306 0x35fc0b285430aee) (w 0xa9431b83371706 0x63441580290526 0xb243e083e30a2a 0x85c3d787bd1966)) (q (w 0x7410880230f8a 0xcac3dc802b0292 0x1ebc13185cd0886 0x381a0b2cd6d0886) (w 0xf1c7458e9d02ee 0x193427d85bb058a 0x1ed409e801c82ef 0x287a0c1c21702ca))) (q (q (w 0x1e943ef820107aa 0x125c31985591802 0x740b282170bd2 0x60c3e084fb0f6a) (w 0x12e43da801d05aa 0x12d469b82d4831b 0x1f040c687b9003a 0x15520c1c7b50306)) (q (w 0x34bc5f2418d95a6 0x98e00e82410b76 0x8020c1c4430305 0x114c0c1420187c6) (w 0x8741298d008307 0x27ac6fd81a107fe 0x18ac2b382691a3e 0x13e46308e970bb6)))))))) (q (q (q (q (q (q (q (w 0x110c3dc87c5096a 0x190410b801d0482 0x94e0c18165061a 0xb7c731802d0f81) (w 0x12d40c187c50052 0x85c630854309f2 0xc3400e824104d2 0x177c713402d82ca)) (q (w 0x3184320802d0bba 0x9041348d1f042e 0x1f140b2830d003a 0xb625a84f90306) (w 0x27ec62982370751 0x904134802d0a6e 0x1f140b2830d003a 0xb627c84b50306))) (q (q (w 0x102463982350c05 0x1e9211ac5dd08e2 0x18fc3e081f704ea 0x1f146308543005a) (w 0xa40c182170f72 0xb6221816504a6 0x35ba0b2c4830fa9 0x60c22187c50046)) (q (w 0xd82016c02d0972 0xa8426941839252 0x94e0058392846f 0x18c0fb83cb0fe1) (w 0xb5640380288593 0x3264254432b8c66 0x8dc42e43378ab6 0x10a211bc5d10faa)))) (q (q (q (w 0xe444943478022 0xd8653b868086b3 0xda63fd873d0fe5 0xd1a164c2c910bd) (w 0x204c42e4347802a 0xd660168359113a 0x6321bbc54b199d 0xa20c6c4f9096a)) (q (w 0x7416982df050a 0x13ec2ac8ab486f3 0x10dc449837900c6 0x10fc016801d10be) (w 0x7421b889305aa 0x16743ca42d5887e 0xb5210fc245043e 0x7421b88930656))) (q (q (w 0x10fc164843f115a 0xb2603e802d003a 0xb560f881450359 0x109a195c34d1631) (w 0x28ec01643798802 0x285422d84488717 0x1a1c34586f50e62 0x3341f1806301ca)) (q (w 0x4ac43443938056 0x41403e8cb30726 0xe2c4848379003a 0xa2095c2c9005a) (w 0x4ac1c9c5a31c32 0xb2400e85cd0716 0xb544f6864e8257 0xe2e2e584cc85ab))))) (q (q (q (q (w 0x102410e8ac1050d 0x157419b8a5d0342 0x12d44018c611a5e 0x16ec21b880f0072) (w 0xac016801d0482 0xa1e09584fb0592 0xd6219bc38b0055 0x1f424b802b086e)) (q (w 0x4ae09582870592 0x2ad2143c0cd0055 0xac630803900c6 0xb409582d30592) (w 0x1ce410f4359803a 0x15dc3b4875f0d9e 0x21b41f1851505aa 0x87e432886910c2))) (q (q (w 0xe410f803506d1 0x4141648cb30716 0x7403e802d05a6 0xd6015812b0a86) (w 0xe0c20980d10239 0xc1c10e827f1982 0x16ec21b80cd04c6 0x297403e801d0482)) (q (w 0x12d409d802b03c2 0xd64095861b006a 0x90403e812b00f2 0x17401c4035803a) (w 0xac01a84f901a3 0xb409582d30592 0x3540684035803a 0xb4c164802b0c0e)))) (q (q (q (w 0xd400e802d0256 0x3460088252806b 0xd400e824100f1 0x7201ac12b00fa) (w 0xb4c1c940799a0a 0x28cc34084fb00f2 0x1e600e802d0592 0x3561648b5f0059)) (q (w 0x2bd459585270df9 0x35443488cf0fc2 0x2424371873100f2 0x1f2434086890d16) (w 0xd465980631466 0x7401682c900fa 0x35622f8c6e80f3 0xd2c01482371141))) (q (q (w 0x32742a1889d0f0a 0x1e401c885d18c2 0xb24015802d003a 0xd621b803500fa) (w 0x1fba01cca7b0939 0x263452840799942 0xeec03c801c823b 0xb406e80350452)) (q (w 0x8a41dd81dc8257 0x4ee01680dd006a 0xb406e8eeb0039 0x5da0f0c0350452) (w 0x35344c681df0906 0x266c09d81e1061a 0x74108812b0d8e 0xeec44a880f0bd2)))))) (q (q (q (q (q (w 0xb406e80350452 0x120c031811c8257 0x203c00e82111d1e 0xd411483bb112a) (w 0x4ac014802d01ba 0x3994515411d83c2 0x4ae1e6856915da 0x314c2aa8bd30a72)) (q (w 0x90420d847108fe 0x10fc4498c61003a 0x37401a82290776 0x4aa09dc11d005a) (w 0xd4114801d0482 0x12d4002856c8257 0x10242ee8c7282ef 0x4ac0bb815683bf))) (q (q (w 0x7412085bb0cc2 0x13e425a80350452 0x10fc4498c610b96 0xd411483bb023a) (w 0x4ae09d802d01ba 0x1e436586f512f9 0xf8c00e8e970052 0x10fc449834b113a)) (q (w 0x37401a82290776 0x4ac2aa8339005a 0xacc3004079823a 0x3442e82270c86) (w 0x9042dd856d193a 0xd411483bb003a 0x13e425a802d01ba 0x1e45e985dd03be)))) (q (q (q (w 0x227409d812b031a 0x47421f88930696 0xd411483bb0b76 0x34d203cc02d01ba) (w 0x47602c8aa714da 0x47203cc43700f1 0x11fc1a3411d816e 0x24a4250412b88e2)) (q (w 0xab4123413b85e2 0x63610886cf0d86 0x2d400e82110335 0xf4a0cdc02d006a) (w 0xa7a0efc0e5015e 0x84475884c9015e 0x7844cd898483c3 0x84408e8a330d06))) (q (q (w 0x28cc0da868683c3 0xa43c2889d00c6 0x7401a87ef104e 0x10fc44980791142) (w 0x7210fc437005a 0x1e4450803503c2 0x87c44a802d1132 0x1af465b421f886e)) (q (w 0xc2c34142378bde 0x394152829306ca 0x52441584c90f4e 0x84408e8cb300c6) (w 0x94e01a801d005a 0x2bb470083cd0179 0x20b40c98227031e 0xd41148079000a))))) (q (q (q (q (w 0x108c27c8d2f001a 0x9042dd84b5043e 0x51c1c44005803a 0x1aac1f48817017b) (w 0x91c0b089091966 0x22a20c7c2111222 0x11aa0c9c1a7087e 0x1c7425989970db2)) (q (w 0x2bc52186650cce 0x2fe40a385f10a36 0xa4c44d85d51366 0x12ec5c18193031e) (w 0x24443b187310486 0x1a1c345899b122e 0x18c07286830d02 0x84465984d904a6))) (q (q (w 0x15c400e802d043e 0x1aa47764193806a 0x89e1aa836c834f 0x94e05a8e410485) (w 0x8de05a82a7046d 0x63438a874105e5 0x3ac408e8149015e 0x34180418d8422)) (q (w 0x3a5c0bb856d105a 0x91c0da86ca801b 0x844031800502be 0xb42b8801d006a) (w 0x1e40c98acd18c2 0x1bc439c84c2800b 0x1bfc70e85170676 0x24245c185271486)))) (q (q (q (w 0xec41f18cb31222 0x4740a480af1476 0x1445f80631d62 0x8440c98acd11ae) (w 0xb410f8079006a 0xb4c02e4005803a 0x2b3410f801d0b46 0x1447084fb005a)) (q (w 0x244c650405d80f2 0x17401487ff1466 0x740168079006a 0xfa4503838880bb) (w 0x47605b8cb30d56 0x5de15281ab0bdd 0x63e10884bb031d 0x32cc25d83e9196d))) (q (q (w 0x47407741938422 0xbbc3bb86b902ee 0x114470c87f705d2 0xd42e88211104e) (w 0xa400e821f005a 0x209c3fd411d80ba 0xd4014811d09f6 0xa602e8005003a)) (q (w 0x13e446781e11175 0x1400e803509f6 0x78208ec02d00ba 0xb400e8035119e) (w 0x31820bbc00500ba 0x5dc45d84b5001a 0x1e411482410b76 0xd408e80050846))))))) (q (q (q (q (q (q (w 0x3610f8029003a 0x46c3ee80e90fb1 0x3a6c0df8cf508ae 0x1644570858b078a) (w 0x17cc18d831f061a 0x30042d1863304d2 0x343c28d370ab2 0x9042dd84970336)) (q (w 0x7401a822901ba 0x174002842300f2 0x87c26c80290206 0x102006c11d005a) (w 0x12941e283f9037e 0xc7c2c88ae10b16 0x7641348a2b186a 0x1c4c215834d19e6))) (q (q (w 0x31fc169892f0d9a 0x156431985ab050a 0x37412087851a6e 0x108c03c80350452) (w 0x13640148103003a 0x2b2c08e802d043e 0x2f8a002c005001a 0xaf4015400d8cd2)) (q (w 0x4a41048cd2803b 0x158465f86208053 0xd661e895c805b 0x1062e9845d13e5) (w 0xaa02ec0cd0829 0xb1c015407984c2 0x3a611f802a819b 0xaa064c0c90055)))) (q (q (q (w 0x8e401540c18182 0x33e067802a8207 0xaa08dc23b0055 0x86c015411d84ae) (w 0x66e10e802a82ef 0xaa0d5c2b50055 0x54401541b5856e 0x5560aa802a82a3)) (q (w 0x9a20dfc22904d5 0x8a40ab421b8452 0x576114815c82af 0x29a10ec2cb0055) (w 0x27ac01540a78452 0x8e65de802a843f 0xaa11dc6d30055 0x8a4277423f997a))) (q (q (w 0x986266802a84af 0xaa131c22919ed 0x64401542698b52 0x9ae11483ba8323) (w 0xaa11ec23d0055 0x2b7c015427f9732 0x75611481d4850b 0xaa051c0a30055)) (q (w 0x182c015422986d6 0xf601e802a853f 0xaa156c8030055 0x1740154235846a) (w 0x1760a080e88057 0xace0c38a3d06dd 0x19ba15ac1430465 0x376458a42b780c6))))) (q (q (q (q (w 0xba449142bd89fa 0x59c1088d22858f 0x1444b830d1522 0x2dc74842c980fa) (w 0xb5617889148597 0x6ae0cd81ab01d1 0xd72180c5bf17d5 0x1a141104307851e)) (q (w 0x88636d86df1212 0x88418989d31725 0x119422f86fd0dfe 0x290c4bb83748617) (w 0xb645c986ab1766 0xc4c4e9897316a6 0xc2e185875b0aa6 0x1cc433f8d670215))) (q (q (w 0x1a0434585531266 0xdd2085c97313a6 0x338401140ad815a 0x11f4358431f91be) (w 0xc5c144828d0c06 0xc7c0fb8b5507c2 0x176c4e9849d08b6 0x1cc44738c1111ca)) (q (w 0x1a1c345810b0ec6 0x221c469822101a6 0x123c30f410b815a 0x306a110c5bf0bc2) (w 0x228218fc2110532 0x59614d829902ca 0x99e16482670f69 0x594241898b133d)))) (q (q (q (w 0x25841448bf48697 0x203c31583090a72 0x2a3c0d8858a86b3 0x25cc4e981d286bb) (w 0x99c44f41d38626 0x59442e436590ba 0xa6c49a87fc82cb 0xa9c233866a86d3)) (q (w 0xdb622f8aaa86d7 0x121c74d852b00d5 0x3421b7c48308e2 0x12b2068c40b0812) (w 0x5cc70340498092 0xdd62d28be682e7 0x311a1c5c10711cd 0xa245aa439388ce))) (q (q (w 0x17c42b98b0c8743 0x2ecc4c743a98bea 0x185c70143b781c2 0x18e464143bb8bb6) (w 0x73e0e783048783 0x30a21e3c15101d1 0xf8c66743cd8902 0xc7e16e831e87a7)) (q (w 0x23521f0c63f14f1 0x71446a43e99ac2 0x2d6407341c58eca 0xe2e1c5889e87f3) (w 0xe2a1fecae9113d 0x9921c5c9ab087e 0xb1414482111606 0x10fc3e1838b087e)))))) (q (q (q (q (q (w 0xe2a132c441086a 0x99621a8265057e 0x237a15fc537068d 0x3b9c3fe438b887e) (w 0x10064d5828907ff 0x52a208c2e7125d 0x17fa209ca9b0cca 0x13f431f84d10b56)) (q (w 0x1afc4fb44158a56 0x1a0c6d886c48837 0x13246068a3303de 0x21c444c83bd016e) (w 0x324444a8005112e 0x224c03184fd08b2 0x107e3a787b5087e 0x2a6c214c8251551))) (q (q (w 0x1d0434586a501ce 0xa5c3028513097e 0x120c20f82890516 0x32440318a210faa) (w 0x13f444a84590962 0x1444b88711132 0x1ed421f88930c7e 0x10a4073441f8e9e)) (q (w 0x12fc3a0868b0d4a 0x22640318a3f0a26 0x18fc3a787b510e2 0x52400288970962) (w 0x1f5414b828b0512 0x6bc13144298532 0x1433c8415057a 0x5944d041af8c7e)))) (q (q (q (w 0x10a405b8a9b0d06 0x1ed414481af112a 0x1d3c31f830d083e 0x2dc02b83bc82cb) (w 0x1ed403183bc80af 0x324415ec1650e9e 0x262a20ac41f035e 0x10563a784150906)) (q (w 0x52c6a487190465 0x1d0437286a50d86 0x18144518513097e 0x12c402b84151296) (w 0x22640d788951922 0x1ed4002889710e2 0x5943a7863f083e 0x1a946a484128297))) (q (q (w 0x2420d7c6e50d16 0x296c63683390a26 0x394445181af0e82 0x2254648841b108a) (w 0x2bc4c5848304ae 0x203c43888990156 0x18fc3da8005112e 0xaf40a581650e9e)) (q (w 0x14ac33b83e08123 0x2440a08c910297 0x52c22c4091883e 0x10fc449874f0f6a) (w 0xf220a5c41f0122 0x1f520b2c06315c6 0x1b845d984830ce2 0x5943518a830d12))))) (q (q (q (q (w 0x21140a581410792 0x24422c824b07c2 0x1444b88711132 0x10fc449874f0f6a) (w 0x244164885c8123 0x2172048c74f0f6a 0x7dc410414b84ce 0x217400288970a8a)) (q (w 0x596048889d04ce 0xd2c2868513127d 0x1444b88951922 0x2174048889d0e9e) (w 0x116c49f41af84ce 0x150c0328c430a26 0x7dc1f181af06b2 0x99c42e8091113a))) (q (q (w 0x594451862b0bb6 0x38c434340658496 0x29d457280e709b6 0x7720b2c1f700c6) (w 0x308c3f7406580ca 0x7dc032884502ce 0x1444b826710ba 0x183a032c091113a)) (q (w 0x110c46f4091970e 0x1f8c23382b8835f 0x8ce2e888530ffa 0x164212bc36b0e4d) (w 0x15644048c350786 0x99e27b863b19de 0x1ac215cc005115d 0xc4c18c82d903de)))) (q (q (q (w 0x70215ec9731b5a 0xf4c46f41c1840a 0x119c4fa420591ce 0xd2e771892e8593) (w 0x22ba1acc005112d 0x92c3fe43d38886 0x104e2578af887c3 0x222220ac5db0cbd)) (q (w 0x171c66a441b8886 0x10a60028e12883f 0xbe2135c0dd04d5 0xe043e6419d833a) (w 0xa61f9802885f3 0x97a218c5db10fd 0x14146f8425f878a 0x36004800c8877))) (q (q (w 0xdba21ec5030a49 0x72c0e2436f88f2 0xe0e2de8382838b 0xd72139c45d04e5) (w 0x15c426b435d8c5a 0x114e22e849c8893 0x8ba0ecc1d91455 0x8be0c4818513f2)) (q (w 0x22240028d150e65 0x65c391841b0e6a 0x38c00d8230832f 0x14461401b816e) (w 0xb14727423191a6 0x110c3dd441b8bba 0xf8c740447d800a 0xc3445788df088a))))))))) (q (q (q (q (q (q (q (q (w 0x121e5e88980888b 0x2392086c10d0115 0x122622d8483102a 0x122408f806d0115) (w 0x3534055810d0fc6 0x1a8c144899b0cf6 0x7e46c889c30d3a 0x5241f280610422)) (q (w 0xd14065842080db 0x2c0cb408b880e 0xff2005c0150022 0x8427440118e26) (w 0x3544573818902d2 0x18c1a9870f0d3e 0x227a00ac9bf149e 0x43621f843507ee))) (q (q (w 0x1ddc0b4c9090a4d 0xfde14d83fe868b 0xa6c19843fd91ca 0x1f0c031826b11ca) (w 0x15602a87e284d7 0xc3413580a304d9 0x237c2208435113e 0x10fc1c2810d05f2)) (q (w 0x239c47d87fc84d7 0xde61bc84208663 0x36340f181db09e9 0x108404c80950b4e) (w 0x78e08182af0642 0x207c0cc8af10661 0x26401f80948333 0x100c15485ee8133)))) (q (q (q (w 0xee40b084270b2e 0x65c04c81e715b2 0x66c3f180e9019e 0x234c0d0802b04e2) (w 0x9944728887103e 0x1a044848683122e 0x4bc07286870ec6 0x76c0cc402b807a)) (q (w 0x7f404a80991526 0x144c19781e30056 0x207c1ca838109aa 0x99447284b50452) (w 0x21ac09786811266 0x11243cf83f104d6 0xe1417c88df0ec6 0x39434386f51506))) (q (q (w 0x227c08680a310a6 0x18c23b8343086a 0xae21f84410f86 0x2424015811b06f1) (w 0x10d444f80e50d02 0x1f0c03184770686 0x3192015c43f0882 0xd3c01ec4030596)) (q (w 0x24244828427125a 0x39434186811336 0x18c44388d3072a 0x1104015889f0f86) (w 0x3b02015c43f086a 0x1a5c1c4800100b6 0x16e07c80a88003 0x3b82054cbbf114d))))) (q (q (q (q (w 0x10ec2bb411b8526 0x8d403541998302 0x192425a84f7044a 0x36a035c5c30a56) (w 0x32645d040db8786 0x87c1d1802c83c7 0x176c29884150bfa 0x8a61e28432805b)) (q (w 0x4ac24782bf1261 0x2152095c8590862 0xd1a11ac8cb121e 0x1302049c2590126) (w 0x10440c7426b825a 0xabe1f5800a8553 0xafe1f785350b1d 0x129c19381bf0205))) (q (q (w 0x11042c783ab0842 0x17ec609847707de 0x122c2d685e30016 0x10344a38d2704b2) (w 0xf2197c5bd0ab2 0xdfa01ec8ed0b3e 0x20c1a341ed83da 0x20e04c809700e6)) (q (w 0x1eda04bc48f0015 0x884005433187a6 0x886477862d005a 0x338a1a3c1251851) (w 0x2cbc07443798a6e 0x3341e340c98192 0x66e0cd8a4c8703 0x1eb200bc175002d)))) (q (q (q (w 0x25a1c2c84100f2 0x18b45b288ef005a 0x12c0ec40978b7e 0x1e43dc404b9b1e) (w 0x8842b0821e83b3 0x21821d1c5bf0cf2 0x11c400541d983b2 0x2400781968757)) (q (w 0x32c48640098026 0x4e0628346801f 0xf0e107841f1241 0x53650b814d130d) (w 0x1e440e486910245 0x62c2a8814d1512 0xf5c2a78cce8393 0x1e445dd8b66878f))) (q (q (w 0x12421f8c7310e96 0x242df896f11ea 0x31e41f280de87ff 0x72c18240df8f3e) (w 0x71e0e387fc8397 0x259c37f81df0da9 0x1b7c37186850e5a 0x2b520efc29b19d6)) (q (w 0xb5c170898707ae 0x7bc55141df83be 0x221c469829b03be 0x89417c87b2860b) (w 0x50e0a1836685f3 0x108c6b783050ff9 0xc16231845d086e 0x237a1c6c38d0e61)))))) (q (q (q (q (q (w 0x3a0a20ac3ff10ee 0x11b41eb8707179a 0xf744ed441f8df6 0x73c5f044218736) (w 0x10520e7c2e504ea 0x9d618288e508b6 0x10c60fb83e31d05 0x73c0e58b870c21)) (q (w 0x107c1bd844d0862 0xb9414b828b0842 0xc1413a88e70212 0x1ff4031888711a6) (w 0xebc1cd89da8397 0x113404841cf883e 0xa2c1e381cf0bae 0x1ff4031810905ca))) (q (q (w 0x234c22d841511ce 0x72c18288e5110e 0x1b8c5aa88de8123 0x50445e86890c92) (w 0x18c1de8a2101ce 0x74a0e5c0b50532 0xffc37188e707e2 0x39c46f86890d16)) (q (w 0x221c469806302ca 0xa6405a81cb1192 0x116c048846508be 0x246058830511ca) (w 0xa2439587630889 0xf8c24b89610942 0x10dc04841cb91be 0x32b413184ce8123)))) (q (q (q (w 0x13f42958c2f0b56 0x10d445741cf8c7e 0x24621b809104c7 0x33ea13ac0dd0161) (w 0x2863028d3b0142 0x3592145c2a50569 0x237c1f185290b9e 0x5c41be4297915e)) (q (w 0x1ecc14b88c906b6 0x171c2438e0d0a6e 0xb1474e8c870836 0xa5e004845b10d6) (w 0xad66368b630e81 0xad44648d450d69 0x1e6c24287b30ac6 0xb1474e841b0b8e))) (q (q (w 0x2445e8c870a26 0x1e7c09480a0856b 0x52415a88df111a 0x144c2ef8297117a) (w 0xb1420d8c870a52 0x24443588af08b6 0x36c11483328143 0x17741a48c9905fa)) (q (w 0x14ac3c98c2f070e 0x101c048845b090e 0x266c50980090b8e 0x21ac03180e70d06) (w 0x1f8c05a8e570122 0x1f0c457845b0142 0xbc41a540a1886e 0x36e29485cf0ffa))))) (q (q (q (q (w 0x1f8c05a82d50ff9 0x21ac050885301b6 0x28621b87c30122 0x2e8419c866d1601) (w 0x18c22d8a130156 0x1f0c45788df07c6 0x2440508bd101b7 0x4ec3fe40a1886e)) (q (w 0x8a601083288277 0x22f405a820f1d61 0x4ac25b87e30b6e 0x3a3c71685db07fe) (w 0x28447389530b7e 0x244435845b080e 0x242f484370f86 0x36e21b80da8143))) (q (q (w 0xa5e1eb89511171 0xad63cf8c791a59 0xb1616081290955 0x277c09482091895) (w 0x18c0238043056a 0xd8c38b4043869a 0xbe40f184c5098e 0x105c5d0874d1826)) (q (w 0x2fc111840f00b6 0x2bcc2198043032e 0x242e38407001e 0x2a0c44d822e8087) (w 0x1a1c4cd8739122e 0x18c5e38a330d06 0x5242b888d30122 0x116c02188e5117a)))) (q (q (q (w 0x119c3f1809110d6 0x209c42980db0c0e 0x239445787c30ffa 0x532021c4370142) (w 0x266c499811b0516 0x263c07386830d02 0x18c2e8829706fe 0x13dc25a8280808f)) (q (w 0x234c01880471192 0x46e4138853110e 0x131c1e783c50b19 0x1d3460981e3098a) (w 0x103c02d84171742 0x46c0cb80bf0446 0x181c203800f15e6 0x239441388530b8e))) (q (q (w 0x329408b405b8012 0x4a4761806f0562 0x1e7a003c0cb000e 0x32e003806f978e) (w 0x294407385750785 0x1a8c3968966822f 0x2bc4c78dbf06fe 0x23240ba8117016e)) (q (w 0x221c4698031008e 0x18c0a4882710a6 0x45e1e88ec4808f 0x19c05f8417092a) (w 0x4a41048047032e 0x2bcc3038bc70f3e 0x1f0c3fe882710a6 0x16c45e80cb115e))))))) (q (q (q (q (q (q (w 0x21ac22d87fd0086 0x1f8c22e84630122 0x28447280db08ce 0x10e21b88af0f86) (w 0x1a52023cb5f11bd 0x14418085af0092 0x6fc17f8af31baa 0x2431d85bf001e)) (q (w 0x22c0ae81c0801f 0x157c3d980750a6a 0xbfc6ea86250bc2 0x3c45e81e110a6) (w 0x1f0c46989070582 0x19a007c0090c76 0xa40398095007e 0x1e7c0948209000e))) (q (q (w 0x124456a83d507ca 0x11c048886b001e 0x239c23387e30f86 0x22bc05088e50086) (w 0x214a007c43708b6 0x3a014c2650076 0xfe42bf400f886a 0xee03181f907ce)) (q (w 0xfe54186f50565 0xec2a180e70d0e 0xee03181f907ce 0x2a007c275001d) (w 0x1aaa021c48108e6 0x2852024c293054a 0x7dc15b8063071a 0x22bc0078bde80a3)))) (q (q (q (w 0x16e14d8bfa801f 0x3e21a800f0f85 0x682039c00905f5 0x2451140758012) (w 0x2460048af68117 0x87a04ac0091339 0x245a440a18012 0x32e0048334817f)) (q (w 0x304a06dc0090be5 0x2461a411b8012 0x5760048308829b 0x2bc20bac009164d) (w 0x2415541a18012 0x7860048e508383 0x3a3a10fc009191d 0x2407842238012))) (q (q (w 0x82e004820a81e3 0x25ba117c0090509 0x244b142658012 0x6c600481b08503) (w 0x19a20b6c00902d9 0x241ae42858012 0xaae00483ba8517 0xb2133c00904cd)) (q (w 0x24095402d8012 0x9ae004826a8257 0x25a110c0090441 0x241d140978012) (w 0x3e13a800e8013 0x1d213acadd11cd 0x150c01f42b18ace 0xa9c164403f8e56))))) (q (q (q (q (w 0x58c0e281868567 0x3e21b800e82c7 0x16e466805b1195 0x1ae428e83bf0265) (w 0x11a41218237110a 0x8442e880b508c2 0x41c44f41c5854e 0x1c044644237801e)) (q (w 0x23241c888ae8487 0x3c44f81d50052 0xade121889e856b 0x11c3e142c1801e) (w 0x245c4d9818e8593 0x1be437886ef0d86 0xe7c1cd839912fa 0x64c09b804885ab))) (q (q (w 0xba436786c30b42 0x114438a870d05de 0xb546c2844b0a4e 0x31ac2e88211038a) (w 0x2d401d413780c6 0x4b409787e30f3e 0x375a01dc8af10d6 0x51c1148a430dea)) (q (w 0x38c1de82150d0e 0xa9c05a806304a6 0x118423486ff0dd6 0x26cc00086aa8327) (w 0x24243b3857b1586 0x1bbc37b86a5122e 0xe641b886f90de2 0x227c469839f0736)))) (q (q (q (w 0x71647385d1001e 0x1abc37682270cc9 0x2b0c1758101015e 0x1bd43c780e31536) (w 0x1c44389868b122e 0x1ff421387150e1a 0x64c0e28d850896 0x4dc0318c6b0ba2)) (q (w 0x3c44f84b909b2 0x237c473888711a6 0xad447282c10592 0x1f0c46f88e710d6) (w 0x386c4d28866826f 0x117423180868327 0x57c70f40878ba2 0x1e3c55b84bf1da6))) (q (q (w 0x1c4c35287390ec6 0x109c38a870d0e22 0x361422582bb0d62 0x23242e28087038a) (w 0x214c14982a50326 0x63428a882b027e 0x4dc45e85010292 0xad447285d118d6)) (q (w 0x1f0c469888700c6 0x3c44f88e711be 0x1c0444f408790d6 0x23940ea82b6826f) (w 0x4fe473800f113e 0x1ff20c6c02b0f65 0x4fc0c9c29b08de 0x21e46f88e7010e)))))) (q (q (q (q (q (w 0x7dc66580150ec1 0x23940ea8242827f 0x3c44f88df11ce 0x1a2c54d8c64838b) (w 0x234c44389090f06 0x21c2f88777077e 0x227c3e188e70ba2 0x8560e288df001e)) (q (w 0x26fc3c186a50891 0x89e3bf87630efa 0x9c401382c310a5 0x1f8c357847b0ede) (w 0xcf405580b50cca 0xd341aa87870672 0x4bc5d2818112fa 0x150c52282270f3e))) (q (q (w 0x234c4438dff0aee 0x24243c186c310d6 0x1df44df87771266 0x2854457877f0ec6) (w 0x17442f887810e5a 0x146c007889f11ce 0x22f425a88df07be 0x89c6ab8426844f)) (q (w 0x24243e188c9042a 0x17c43be873b0eee 0x21c47381c50ba2 0x856007889f11be) (w 0x4043c8868b076d 0x18c635898706fe 0x239c44f88d3110e 0xa94149800f11be)))) (q (q (q (w 0x40610a81c50f86 0x3b0c27a809b002d 0x1e7c2a185c51486 0x214c1a68355067a) (w 0x2e944be84491272 0x234c443818f0a3e 0xf7c1b982930512 0x1e0c36186a50eee)) (q (w 0x1dfc3b1877d137e 0x2854457847b025a 0x146c2f687810e5a 0x227c46f88e70ba2) (w 0x12d415387e3001e 0x71404387c31192 0x22f419d8772802f 0x17b43be873b002e))) (q (q (w 0x237c04381010a36 0x85443588e70ba2 0xd1444f4017838a 0x369c024409b801e) (w 0xd2c29382ef0e1a 0x12620185d10422 0x1c340558759089d 0x100c23d852701c6)) (q (w 0x2854457803b00c6 0x17140b486810e4a 0x12d43f1804910a6 0x17c445e8289054e) (w 0x1f0c469809b093e 0x7142e888df010e 0x227c00b88e71192 0x3c09b4017801e))))) (q (q (q (q (w 0xda446f88e7002e 0x5e4738087038a 0x316c42987d11039 0x24c44a085130512) (w 0xf8c62e87e308b6 0x285201dc029115e 0x22bc1a9803b153e 0x254c0ea80291192)) (q (w 0x181c46f889f11ca 0x1f0c007886b002e 0x12624b84468077 0xf644854087801e) (w 0x94c0248d85069e 0x237c469888700c6 0x1f0c42982110076 0x30e204dc00f113e))) (q (q (w 0x1ddc36685ef0e26 0x24c1698d05125e 0xe7c23188af0c7a 0x21ac00b809b072a) (w 0x227c42988c90076 0x84417a409b801e 0x1c4c00d809e8203 0x1b1c366899b0d12)) (q (w 0x40417686628037 0x11ac00d871b125e 0xa945af82d50422 0x214c04d82a70526) (w 0x237c44f88d3110e 0x1f0c00780170c0e 0xac45e401b8076 0x18f4049882b0137)))) (q (q (q (w 0x237c043809f915e 0x21ac00b82ff0076 0xd3c1ec86f28203 0x18c0f38d850772) (w 0x24c0968327072a 0x1f8c04388af0c7a 0x40414482a70bd6 0x234c443801b05fe)) (q (w 0x3c43588df113e 0x5c464803b0f86 0x4de4d6809a8037 0x17ac193843b18bd) (w 0x24c09b82890526 0x24bc56182d3039a 0x1c4436789170ec6 0x28b421387150e1a))) (q (q (w 0x3c44f88530422 0x18f4464860711be 0x8ac0d64137825a 0x18c34586a501c6) (w 0x18842f18b5a81c7 0x15e42c0854307ce 0xc9c0f380e30ed2 0xbfc08082890bd6)) (q (w 0x1f8c31e812d026e 0x11842e9844b115e 0x237c00d837b08ba 0x16f401d87c310d6) (w 0x36fa00dc0171192 0x18c73c80e5150a 0x245c62285f08203 0x4de1f184990e4e)))))))) (q (q (q (q (q (w 0x27c46f800f113e 0x27e00b82ff11be 0x26a0c7c00f088d 0x8ac080409b9d62) (w 0x24b404d80b7015e 0xc9c0f380e30e2a 0x63c31e8093025a 0x27c14482a70fc6)) (q (w 0x1f0c007889f110e 0x5c17f82411192 0x6c01d886b037e 0xee487889e8037) (w 0x3c44f864b115d 0x1364086409b91be 0x2f0a00dc01b0136 0x39e41af837f131e))) (q (q (w 0x234c443845d0137 0x237c48c800f113e 0x239446f80510536 0x6c007889f03aa) (w 0x227a028c8c90f86 0x14446f800f0c96 0x214c20083fc80a3 0x14445780170036)) (q (w 0x3c3e5889e813f 0x12341bc88bd0962 0x16240ae82810a86 0x75431784791192) (w 0x144457800f113e 0x5e00b809f0b82 0xa6c3e180b311bd 0x5e00d801711ca)))) (q (q (q (w 0xaa200dc6730631 0x345444f40519222 0x27e46487c3001e 0x23940078279113d) (w 0x21ac04388af0052 0x93413540af8f86 0x13dc25a856f179e 0x69445e40b38ca2)) (q (w 0xb2c632859b0166 0x24244968527084e 0xd341a7899b0e72 0x39448286830d02) (w 0x239400b88d3110e 0x21ac04388af0052 0x27c0df87c300c6 0x3c44f80af0fc6))) (q (q (w 0xd5425d8daa8167 0x10ac4968aa900be 0x266c4848a831136 0x18c34186810d0e) (w 0x9f40c6405f8292 0x241402f834d117a 0x7fc3cf819d1496 0x1f8c05982090236)) (q (w 0x27c26c85c5015e 0x234c03181bf0482 0x1f0c007889f002e 0x21c457802911ca) (w 0x118c04d408790d6 0xdfc4c7860c8137 0x2f1204fc3dd075e 0x345446440af83c2))))) (q (q (q (q (w 0x227c47281d50167 0x64c05bc7c3001e 0x33bc45e40e3810e 0xd341a988c900be) (w 0x1ff45198397120a 0x227c46980e311ce 0x1f0c0078087002e 0x5e3e18063016e)) (q (w 0x8b420282c71a79 0x24cc4968427135e 0x1c9436786c31212 0x2a8425083550e62) (w 0x5c469888711ce 0x17e1f1800f113e 0x38bc41b821f1179 0x1b0c48482f7125a))) (q (q (w 0x1cc439282230b7a 0x18c432584a11192 0x227c472886b00be 0x17e46f83e3001e) (w 0x21e00b82371a79 0x2de108816709c1 0x214c27380110d99 0x239c0e088c904b6)) (q (w 0x3c472805f010e 0x20a008c86b002e 0x102c06580d1078a 0x24dc0c0405f8812) (w 0x5fc41c40839586 0x152c1a78c6b11fe 0x5ec23180830266 0xf8c2e88451026e)))) (q (q (w 0x290401f8890810f 0xfe1f1806103f2 0x261c20882e704ed 0x46404181c301da) (w 0x1c419185cf0116 0x159404786250c52 0x20e2de8211076a 0xd1c08c80a70705)) (q (w 0x13d42b380890122 0x20c1d380451c52 0x31409385bd04b6 0xc9464d81188107) (w 0x16f404180bf0642 0x41c0c5024e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,119998506502819933556490293),(1,19949194611137382822494212),(2,2040039),(3,8228238754905890889861),(4,9408979020804116897844),(5,14631420108),(6,72845455315073572302602373),(7,1761333),(8,9150143560244340949045),(9,8117490733720444018833),(10,127243242994126700727894041),(11,16644243509),(12,18790686725),(13,4169450593402942357552),(14,106115556941876),(17,16980410455),(18,136901411913752),(19,210015244214327),(20,139104865755329),(21,15369773261),(22,77380661434359820882386996),(23,436899745752383505),(25,292764214429294599),(26,4612122918174616764476),(27,76167935017930529062690840),(28,572017632325894206),(29,136353803984951),(30,56830744064437499659568813942512197657),(31,9076838540031420014609),(32,68725987041340),(33,14832746653),(34,13825794191),(35,136355548766233),(36,136353804386401),(37,9408924972111030116534),(39,1843224),(40,8377397775155182643883748484177945),(42,9150287690828867969049),(43,270245117116489733),(45,628949710769570595687635623989),(46,846774596413063205),(47,39881363373361448798824150348323684484),(50,139104932773974),(52,10201727113),(53,9335137995816192106548),(54,614066620687752279067682316305),(55,136349106315289),(57,140200686117036),(58,12483674284),(60,12953264180),(62,16711688244),(63,1860034479222349855),(64,71938096854073946101915783),(65,2127887809602851508193093630468633553809812393085785345221359657498766134152132476443640163901471),(67,21104030014092484932926860043837956149),(69,140204578291884),(70,9408879933364500881543),(73,77380661375804778315612350),(74,140200551833772),(75,9408979020803177168948),(76,7674638256168252833927),(77,20771337609745776058662519907469926425),(78,292764214429392915),(79,168797668231346213258059016840524786245638),(80,139100905914420),(81,127008962437172),(82,1265580220942393389),(83,100067571884085),(84,8855473106448705912919),(86,47830702170131),(87,9408979020803512656029),(88,1761304),(89,136354877595673),(91,463918595073040437),(92,136351656697943),(93,1878069768050090020),(94,1788117074393341989),(95,106115355779217),(96,10000425012),(97,8117414155484079988869),(99,436899747228794935),(100,66497856856305024539598900),(102,103915459944500),(103,10000310324),(104,14161658060),(105,14647975838706877800466),(106,53332421566493),(107,77380144799411771899355281),(109,9408947495607329104049),(111,9150575970685123567641),(116,846774597487591476),(119,38387305874351510429835284),(120,9408979025202968535231),(122,77077913344508114605678737),(123,46691668915619443778960727676777955353),(127,871547570499917299768749309996),(129,12684795956),(131,136347965382711),(132,4685909879624235917343),(133,119995037618709502500249625),(137,467994533489602041545992814728),(139,8228180198765087563912),(142,12282175540),(144,1069617976785578143752609185836),(149,77380661434356521542279361),(154,68723839295543),(155,4612194978517769445436),(156,138555176222744),(157,1116962533086462007),(158,45943350546413563970773016),(159,2292184663154811137315112837718041),(161,562985691106353160),(165,136903559659584),(166,1148550411634352305),(167,89471284000410157895974916),(168,125905692565556),(169,8707908163811694452869),(170,125905155432500),(171,94569074032693),(172,56630687752242),(173,125355869642884),(174,9445881522748464226476),(177,115465624975089177826025480),(178,4169428084750654054420),(180,27716706391),(182,77077544414123640489361580),(183,16912449560),(185,74357830281905344559308935),(186,9335115471767049961629),(187,12282388532),(188,126455515504774),(189,563003285842821180),(190,103911432921153),(192,1657393389933035565),(193,38387564236878023768858673),(200,9408979020803848200244),(202,42540468506039163696436937178092150974),(203,9798992004),(204,61147043699235356224753855194479411246),(205,9076816018191838306356),(207,995348848325410876),(208,77077544414117043620905126),(211,262473514794756239832709087236),(212,484580037223544979833145699940831389499438),(213,842263300809064500),(215,16107380848),(216,12819341489),(217,1035927975692255257),(218,139100906020916),(224,1148557009375518913),(227,1116928445742768178),(228,1416241616945905103132765249476379811852443679),(229,9335169525960781078593),(231,76473745654667421699899445),(232,1148557007093506231),(233,53171695959886790715772456505788825629),(235,314470623664963439933039779861),(236,1026875694917255192),(238,136903559741526),(239,170158797699029965600312514390597807890457),(241,8449599697538193670292),(242,7139715221655244070559828821950492),(246,2292174755704676234238833057022001),(249,16644251744),(256,4169401057655331938335),(258,9372063014100818206782),(261,9408979020802640289975),(262,4169401048309483085849),(267,16710893592),(268,32038969437731422795522052),(269,105565331324981),(270,139100905775156),(272,77078356160951922378596404),(274,1085494519158989007),(279,9445872508950931685428),(280,876646),(281,9150404801462549848161),(282,1135033562149388375),(284,990910128676118580),(285,68916889231285581740482612),(286,633901773380099974109601497140),(287,68010194789996373361197108),(289,1117019159948828759),(293,16711606324),(296,9335160511064878801074),(298,12953509940),(299,13023964319322235707412),(300,9445881510652964102334),(303,77380661402826375006118054),(304,140754468184116),(305,16644759648),(306,9408979023553701331164),(307,9408924972111030304961),(308,77380661434346623454306356),(311,1148557009375166637),(313,68726725288027),(314,9372062935482716618805),(316,562997785734127641),(319,1062975421308510260),(320,9445881522749001416924),(321,105015844151461),(322,132503634845841),(323,10537312308),(325,631425893670518148126872502461),(330,1711436584052023325),(331,572024229798355023),(335,1139528916379344948),(341,9408979010907908071607),(342,1085494519158644788),(343,1085491219885859020),(344,1148549312122667180),(345,4612235510913610194973),(348,15503982688),(349,572024230469533743),(350,15090877874001274216501),(351,77380144857960215316136109),(354,8117436682278578372753),(359,391851654045212697),(377,107607016027613452670001156),(379,139104865722574),(380,9150670555079096615127),(387,15089999660526313381934),(389,21103644608692004916113431088351911961),(392,34156139261156903927382064),(394,4686036004053637881904),(398,279808000370424893023302664236),(399,292764215905869853),(405,77380661366797576711749703),(406,16644841496),(407,5192928282917156359676453652512950),(408,15033171992),(411,139104932306996),(416,17046904958),(428,136903559790678),(431,6510272591),(432,154489907060791),(434,14362001472),(435,562985690569408520),(437,15385147560757058314260),(438,2150175606465101724096830399414301),(439,76473450466229845768126668),(442,1148548762098712766),(443,4685981954811802279998),(444,9408979014206778736845),(447,15053020595190753755202),(448,8449410521610939695156),(449,77077839584555615481380999),(450,819690320177823768),(452,218276010057732),(453,16107970672),(455,1144050650632871967),(456,572019281996030039),(457,563003285574221853),(459,391848905400377369),(462,6510962998310963556624934250127385),(464,175934544945217),(466,7140200499893373642191608127914015),(467,594278926303732231058777817224),(468,7708202052238864384415947920293948),(469,139103053660364),(470,29139474259987),(471,307041169708493862060008423452),(472,53332153065480),(473,563003284097843229),(480,1148550411231813822),(483,572013784035090494),(484,1333122118241779737),(485,2398324453952106733576),(486,7564011834922329342097),(489,15033639008),(496,12281348126),(500,911232072313303401007386591279),(504,1945624864925425743),(507,1116961431427145781),(518,1148550411634614491),(519,968374535534575763),(521,1062975412785160229),(524,77077323035185856701276317),(526,563012082338373685),(532,1157562001888428096),(534,9408965508355027689662),(536,572019281593114655),(541,38085258954455229361668140),(542,277331515718263861816842534956),(551,15385147558010829815834),(553,193522435891291),(554,1135012671898640540),(556,1026874047126208537),(570,1139540462795194525),(574,16710942744),(582,1148554259522642124),(603,15436906723),(605,1387177408264028205),(622,1612349146651181143),(625,572024227247915039),(630,136904230830166),(639,1010196854899879905402200621122),(643,1035890043883544624),(644,1121528261563514934),(645,1612476699126849623),(646,34156139364759487774203940),(647,436899745752383536),(648,572017631654584375),(652,279807395833728110513388732462),(656,15101247574),(659,22951977047),(665,1148557009375428669),(670,4685909879623765975069),(672,4612194980717195272240),(708,1153061709319733421),(763,16912449632),(764,16912687228),(774,53332488167444),(777,43985162936328),(780,195719848419333),(786,1153061708313116862),(803,1860034479557951543),(804,1139543212379906212),(805,62129319977047),(812,59485508672314747789346716269643661378),(818,1823994134176776196),(826,1860020734655873062),(828,1148557009375502524),(831,193520556793885),(834,3449113),(836,3514649),(837,3547417),(838,3383583),(839,4686022487209253806111),(847,3449129),(848,2150098845719447346877296055328774),(850,3547433),(851,1769972931565568044),(853,1783483730447679532),(854,14499618272979467206722),(856,1842030525603495980),(865,3547445),(868,4169459609948045951024),(872,4686036006805437022256),(882,3547457),(890,3481929),(891,3514697),(894,14942340130748496445506),(895,14610298737421724516418),(896,69826572509271),(897,4169419077551399313416),(898,1144014369366794327),(905,3514711),(912,563017030409134125),(918,3514721),(924,3416421),(931,3481959),(935,14362550358),(936,2398355985746165399560),(941,1445725305884565583),(945,3481969),(950,1148538315932352583),(957,1589839394113216572),(970,195719848542213),(971,1033125766064871882756),(981,76473450493253093336817872),(984,548888),(985,136354073264332),(991,572025877991792695),(996,47834057613320),(1007,123160269340877),(1010,563012082606809141),(1012,193522435891277),(1027,1008876141962518583),(1028,9408924972111030304974),(1029,1144040757645729847),(1045,563012082606768181),(1051,1387164214594281522),(1057,1396151622304153631),(1092,136349240836228),(1122,188023401308247),(1128,1333121019401314312),(1132,1585447395251560456),(1141,1441187618913443871),(1142,188023401275474),(1143,1148557009375387855),(1146,140204713058509),(1152,27716673606),(1154,47833453633544),(1156,3383639),(1158,1031445275376517253),(1159,6912925751),(1160,3383607),(1163,3416445),(1164,563012082338471996),(1167,563017030409396301),(1170,391848905266143257),(1173,3579082729298489434143),(1174,22951944243),(1175,170428463505461),(1177,3383679),(1183,1148557009912430812),(1184,1148557007965921468),(1186,1157562001888608320),(1188,508960090381033480),(1189,1148557009912299708),(1191,3137889),(1193,141295700901952),(1194,53171655395067583412431608611286155295),(1196,1603336998251692068),(1197,2892119),(1199,2892097),(1200,62128917061692),(1203,23623114831),(1204,262470492037476332793661702193),(1205,1720444884831707191),(1208,292768064330924070),(1209,175930383802415),(1210,228700096462856),(1211,14942159953224739758086),(1219,262470492037476332793191841836),(1229,3416373),(1233,3383655),(1235,210015244476478),(1237,140204712927420),(1242,4685864843627626438664),(1244,1035951066040426535),(1245,136892821962776),(1246,226503757905980),(1247,3449161),(1248,4612235510912603635741),(1256,3137879),(1262,436899746759098376),(1273,563017030140919868),(1281,4686022487208448499743),(1282,9224480046622017282231),(1287,4612172460519632535612),(1288,436899745752399932),(1290,193521630584924),(1291,314470321470415540720478142508),(1292,9445818464106941382829),(1293,53332488675398),(1296,3726535066004113006600),(1300,1044961022799282309),(1305,2293785),(1306,5839044633),(1309,3375129),(1310,9076870067985173766183),(1311,1153060608666992797),(1314,22951944211),(1319,1477237308465381401),(1324,436899746759081992),(1328,1711436585126035547),(1330,4169450602750603296816),(1331,508960090381402120),(1339,227057674494007),(1342,3579082725447514095624),(1343,279253416017076232),(1345,3481897),(1347,136902083084312),(1348,572017630178164784),(1351,9445881522749001547966),(1356,122414069709916001290829830),(1357,153935184863237),(1361,35738154827801),(1367,3210026233039891406868),(1378,4169428084752466501714),(1379,175926223011857),(1382,138555176222816),(1386,6510215193),(1388,26390829408264),(1389,15237582618667453521951),(1399,66497856833787026402869393),(1401,1117010917370028164),(1408,1477242806694608904),(1411,62128917282841),(1412,34156213174254881468710950),(1419,1080981565830127687),(1420,77380661366797577248817318),(1429,193520556679197),(1438,136354945851492),(1440,1130533264211607716),(1443,1657456062096048176),(1446,162738794405905),(1450,175929444278332),(1451,122113314269304002955452469),(1455,7584096281),(1461,9150157074341153677320),(1464,175926222970927),(1466,9445881522749135503548),(1468,1612345298024710199),(1469,1121519465470361654),(1472,14462814868921438027822),(1474,2398324448454548594696),(1476,1148557009039663292),(1481,14905541226988472623148),(1485,22951944199),(1486,1603411766384828452),(1490,180325276237849),(1491,126449676115998),(1496,1441220604597854239),(1497,18790686727),(1506,1148557009375428796),(1510,1819512527936503857),(1515,508960087428210693),(1519,6510313497),(1526,9445872508951535780027),(1527,4686022469615054446621),(1528,43985028718600),(1531,14020088513050138124341),(1540,7464832944337904382840132078010414),(1541,13577366650332836921392),(1542,26390695190536),(1546,18858385488),(1551,69823350890544),(1552,193528878342224),(1558,23623114769),(1561,64680704482127553788846088),(1563,463924093772234760),(1568,1612350795918622799),(1576,14905446628856040898589),(1580,4685909891720206098463),(1582,140204712665245),(1587,8855473088856519794752),(1592,68725987041367),(1593,9224480049372071608498),(1594,153935184896025),(1599,9445881521099398504670),(1606,1139548160517439645),(1610,4685909894467978453023),(1611,1148557009375518910),(1612,125908712800453),(1619,1441187618577842207),(1621,9150157071043290112029),(1625,67),(1646,9335137994716412084412),(1647,7932955736241568268438),(1648,1148557009375502556),(1654,227054990057510),(1655,1148550411634647238),(1666,227054990114871),(1671,56631627538470),(1673,56630687506440),(1674,6912925721),(1683,9445881521099398504638),(1685,1585335794821365789),(1694,136352395108406),(1701,9408979015306290380975),(1711,1148557009912447198),(1715,23623114829),(1717,16643702808),(1718,16710811672),(1719,704536),(1721,136905304703000),(1722,136905774579814),(1726,83567179104280),(1728,1387164214258737172),(1730,262472305979671133941301526556),(1738,14905446623357811671084),(1741,279253416688271385),(1742,103371939267685651202752599),(1743,309519165997544756919495245870),(1745,1711436585125814331),(1754,1387141674136125445),(1756,119688342114800850189107244),(1759,6003845802398177097205290543136772),(1763,9408695262138332397718),(1768,14610298723676822274079),(1775,11806335077677747380245),(1776,911234490275623093608414576718),(1778,1657386792527724609),(1797,9335178533710396661980),(1809,508967238280945744),(1812,117661570228367),(1815,9445881522749001294014),(1826,9335174030108284944436),(1837,136902083346496),(1845,572013783363887159),(1851,136901412257846),(1852,5838675975),(1857,4685909887870908629023),(1874,1860056470931382303),(1876,17047494782),(1879,1121479874394374168),(1885,136349643186263),(1899,15100985398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb1408c827b0341 0x115c0228e2918e6 0x45c24983a70bc2 0x1f7c2de84b500be) (w 0xe0c4444045800e 0x46431080a701f2 0x2fc19083250116 0x1c02281fd0406)) (q (w 0x234c44380830fbe 0x12d412d8853001e 0x20ac45e87fd0b7a 0x5c062812711be) (w 0x1cc18d8aee800f 0x1140758006808b 0x49c062803f0f3e 0x116c23184670fc6))) (q (q (w 0x239c2de813702f6 0x56446484b5010e 0x20ac42988bd0422 0x5c469888704b6) (w 0xf8c24b800f113e 0x1e008886b11be 0x10ac0af82d30655 0x24444848ced125e)) (q (w 0x156445e88370d72 0x564464863b04ce 0xe3c007889f0422 0x5c12d88530ffa) (w 0x34f2008c00f113e 0x227c00b8353016e 0x44003405f801e 0x1dec562400790d6)))) (q (q (q (w 0x2e2008c3e30932 0x239c435801704b6 0x10ea041c00f113e 0x243c5328e2303d6) (w 0x250422d88df07c6 0xed444f8b890a26 0x31743f182a30522 0x254c5ba81d110a6)) (q (w 0x3c00382890c0e 0x21e041886b11ca 0x21c0e0805f1191 0x21e041886b11ca) (w 0x49c0368b3d007d 0x1c04382a70fc6 0x243c46485bd11be 0x5c435825b10a6))) (q (q (w 0xfe041800f113e 0x261c31481c30115 0x1b62de83b50aca 0x178407e82b10c51) (w 0x234c443806d0f66 0x33b43ae406d8b7a 0x261c3a981611bc2 0x115c3d983b50d5a)) (q (w 0x46408f807100da 0x17ac0628013008a 0x221c22d845d08c6 0x49c303828911a6) (w 0x4e464825b10a6 0x5841a78d9f0331 0x33b43b185270856 0x2854392872b1212))))) (q (q (q (q (w 0x243c01f879f0026 0x5c443825b10a6 0xa4c041860710d6 0x21c15387e3054a) (w 0xf8c007889f000e 0x18643cb401391be 0x36045228b9b084e 0x1b344cd87390e26)) (q (w 0x22f416982450d8e 0x23240a68267064e 0x96c429821100be 0x1f8c09380130c76) (w 0x227c0418087054e 0x21ac00b80dd001e 0x1ff2003c0070512 0x10c43fe40138402))) (q (q (w 0xfe00388df11ce 0x17e4738cab000d 0x18603083e5186d 0x2cac33f896706fd) (w 0x1b636d8725057a 0x20e616895f158d 0x3a0a043c275000d 0x8a044c3e503ea)) (q (w 0x47c03881570c92 0x2243cf81250186 0xa2401f88e70ffa 0x23940628483113e) (w 0x3c00380870536 0x8e00b805f0fc6 0xebc46289d1134d 0xf1c392849d0942)))) (q (q (q (w 0x23243fe82e515b6 0x17c043829b0046 0x239c00388d3110e 0xbda011c00f113e) (w 0x176c132861f0abe 0xa641c9403f8c5a 0x12dc502807480bf 0x3442b08ce10b12)) (q (w 0x325c7178a8f05ee 0x23d431685db0b82 0xb4c0cf82aa80e3 0x17c4728071007e) (w 0x214c2e0896111be 0x8c14c87fd063e 0x17e007889f000e 0x72a043c01310a5))) (q (q (w 0x1c02f87e30906 0x22420e88e48113 0x71a044c00711be 0x22e2418bc50512) (w 0x22c47283f7000d 0x17c3f180890422 0x22e00388530046 0x3742047c483015d)) (q (w 0xc4c11684bb017a 0x1c9437286c31212 0xe22048c29b0e62 0x1bfc484899b1b6a) (w 0x1fa44b386db0dba 0xa6c0208091074a 0x1a7c47680008123 0x1b6c36f86ff1212)))))) (q (q (q (q (q (w 0xa6c02083a512ce 0x7bc1a789868003 0x242418c842503d2 0x439887250dca) (w 0x167c10989f308c6 0x1ff402080910b32 0x221c04788e50536 0x227c003802311a6)) (q (w 0x22402f87e3001e 0xbda003c08b0482 0x254155826f0416 0x8e2e0803f00e2) (w 0x1e00b800703e5 0x21aa00bc0f3089d 0x11f201fc8e50052 0x110c003405f98ea))) (q (q (w 0x226633886e80e3 0xf8c3258c1500bd 0x1f0458b82ce80bf 0x194002805f118e) (w 0x1f8202fc00f000e 0x19400287db0c96 0x1c402f8007001e 0x229c1a982ce80bf)) (q (w 0x17c19887d7000a 0x17e003800f00ca 0x1c61f182571a55 0x1f1415384670021) (w 0xfa2008c353059e 0x1d8c6208d9f063a 0x174c2ea851d1346 0x2464392872b0b2a)))) (q (q (q (w 0x119c25182b3141e 0x225c45083e3054e 0x14007889d10e2 0x2d4038408b800e) (w 0x4400287bb1196 0x18c1b589748023 0x4447087c1016a 0x110c02f808b000e)) (q (w 0x192c3ed4011800e 0x1c00787d5000a 0x2b32008c0110fc2 0x224c3eb805f04f2) (w 0x44003800f0662 0x15e0a380568023 0x1a02fc4430f8d 0x1ed2008c011087e))) (q (q (w 0x19445040718e9e 0x229c5af847c80cb 0x192045c007000a 0x1c00780a79a2a) (w 0x317402f40af8116 0x2bc19881390722 0x1c03280110116 0x268c285408b801e)) (q (w 0x2104377815d1212 0x2a1c1a9890f174a 0xf8c4a284830b12 0x319c431886d0112) (w 0x44002808b10be 0x226007800700ca 0x231c434890f0a11 0x1c03280050112))))) (q (q (q (q (w 0x2a6c3324089801e 0x1a2c4848b57148a 0x128439887250dca 0x252a045c3e31cf2) (w 0x21f404588cd02fa 0x22e24180051186 0x22c057c3530419 0x1c00780650022)) (q (w 0x2bc465408b8112 0x1c0078065000a 0x2d1a045c0890116 0x2404289815d0eba) (w 0x22cc315893f0b12 0xd4c48788470e02 0x1940fb8005114e 0x1c5668483001e))) (q (q (w 0x22e04480110116 0x1a057c47d000d 0x142c54740b580be 0x1d7416989091346) (w 0xa2428985810622 0x16e4315894b127e 0x2bc1c883e3016a 0x1c03280110906)) (q (w 0x3c045833103ee 0x1c04581390112 0x22e0f2849c8113 0x144638b171469) (w 0x224007800700ca 0x10fc00380891ae6 0x3c0a54089800e 0x243c5bd40b5800e)))) (q (q (q (w 0xf205bc005114e 0x151c28d86c31212 0x4fc6f286f90dde 0x543b08353174a) (w 0x137201ec7e503ee 0x1d1c0c48a4f0826 0x1c5438886a50dea 0x2fdc47685130ae6)) (q (w 0x7dc03185d30806 0x1d2438988ec8173 0x36142f883a90b2e 0xf41ec83df0172) (w 0x1f9400a88a50efa 0x2dc42f829b03ee 0x22a443a810506a6 0x2d7c4498005114e))) (q (q (w 0x1c0448011001e 0x1468a88c68023 0x3c44e8007007b 0x192c3dd40118022) (w 0x3c1988071000a 0x22600880070886 0x35ca05bc21102b1 0x4600380110112)) (q (w 0x42044c0150dbd 0x1fba008c007087e 0x2264231845d03be 0x2d4031814310e2) (w 0x2f7c007800700ca 0x2d6007800703ba 0x357c140855f0755 0x26a05cc8f50b72))))))) (q (q (q (q (q (q (w 0x75c07740418082 0x1c00288c31096 0x2d465980110ae2 0x39da04dc0b51a2a) (w 0x10fc45340bd921e 0x30e0788194817f 0x1a044cd80510fe9 0x212c05a88c30d06)) (q (w 0x8d45198007000a 0x23346ba84290186 0x1c002800f10c6 0x125c05a809b0022) (w 0x2fc028c0b51a2a 0x14405e8007000a 0x86a028c0b5000e 0x14606e8051061a))) (q (q (w 0x26e0038005017d 0x218c003825d00a1 0x27a05ec007000a 0x28cc56a868102d2) (w 0x17a473c892506be 0x2d443e88c3017a 0x10204fc007000a 0x27c465805b0536)) (q (w 0x14461887d0c0e 0x2fc05e80b5000e 0x2d2020c007000a 0xb340e7405b9a2a) (w 0x1c31f8483147e 0x10204fc0110a56 0x345405e404180b6 0x244465405b816a)))) (q (q (q (w 0x1f6c484809f125a 0x1fd451989250d02 0x21f402d80b5116a 0x2f600380051186) (w 0x199434e80bb1799 0xe745d98dbf0632 0x232c14d80f700ae 0x28841d687db011e)) (q (w 0x230c46680bd0292 0x44003800510fa 0x1040288241016a 0x2d468a805b00c6) (w 0x10605a8d150136 0xf042af8a190129 0x104757800680a3 0x1c23e80b70886))) (q (q (w 0x15e007804100e2 0x27c3d1890100d9 0x1eec1a987bd0f62 0x1040078071000a) (w 0x104057405b800e 0x28fc0a48b9c80db 0x1e8c14487370f72 0x42456d863f00b6)) (q (w 0x1c3d280370a7a 0x3c02080710022 0x15c003844300da 0xde020800700be) (w 0x16e18682410435 0x338433c820b06dd 0x256c000405f91ea 0xd42cf846311da))))) (q (q (q (q (w 0x1f1414d87a50122 0x1c27e805f0003 0x1c41a987b10022 0x16c3d687bd001e) (w 0x1d1c32c40358082 0x3541af871108ca 0x1e8c1a9842b1436 0x181c3d88571011e)) (q (w 0x1eb400780710022 0x10401a87b900b6 0x1ec43de805b0002 0x3c020807106a6) (w 0x15c00380370886 0x1c020821700da 0x1640108b008003 0x3e1f782ae800f))) (q (q (w 0x2cac33f89670df9 0x8623f83aa8023 0xfac12c80510095 0xd631c880909ee) (w 0x298401bc46309fd 0x74a020c6b1130e 0x3232028c01118a2 0x214a02bc001043a)) (q (w 0x110c0838059823a 0x24ac3fe405b8002 0x474670885308b6 0x402d844311ce) (w 0xa74146836c80b7 0x21a00dc01b14ca 0x1d3c02d88df023a 0xf4a02dc4430002)))) (q (q (q (w 0x21aa02dc05b0882 0x17e421c805b0886 0x66a02dc00100f2 0x114049405f8002) (w 0x1aa022c47b079a 0x10dc472406b8002 0x2c40318b6a80db 0x1ac464800911ce)) (q (w 0x1632047c00100da 0x280c06f83d5050a 0x1ecc0ba85630ffa 0xd0c26585cf0bbe) (w 0x15c23a838101d2 0x120c143821d053e 0x239c29580b110d6 0x214c0bb806d0012))) (q (q (w 0x14202bc001011e 0xfc40b1867f1656 0x24cc54186e30e62 0x1a1c344868b1346) (w 0x1f8c51980518d02 0x1ac47388c900ae 0x221c469806d0012 0x4058886b00c6)) (q (w 0x10dc13180b1008e 0x9545b58852808f 0x2403588e71192 0x952004c00100c6) (w 0xf8c09d40578002 0x214c01488af11be 0x16c3e1800900ae 0x239a035c06d008e)))))) (q (q (q (q (q (w 0x2403589530256 0xc34036805b0f86 0x122004c437008e 0x30da023c00900b6) (w 0xc62024c06307c6 0x13dc0f388c90112 0xfac2b187ab0b1e 0x16b42ee823d1932)) (q (w 0x3374705822f0512 0x221c25c852b0c8a 0x2444f805b0f86 0x11c457847910d6) (w 0x90a035c00111ca 0x227c13680010146 0x1ac46f805b0012 0x1b7c00a88c880db))) (q (q (w 0x2842468b551a96 0x239c4d583790512 0x1ac46f81f700da 0x21ac02388af08f2) (w 0x16c3e188870972 0x44728009113e 0x540148446802b 0x56004805b11ca)) (q (w 0x16c3e28009014d 0xa600a80051196 0x26ec03e8e6b0f5d 0x19400080050f76) (w 0x11e004801500b6 0x2e414583cf0041 0x14ac27e867919c2 0x1f02010c62b0b72)))) (q (q (q (w 0x92c3d68021027a 0xcc402387c71afa 0x10fc004806500b6 0x11e0008029002a) (w 0x16e00081b517d9 0x1e641ea82850b25 0x18c4878061186e 0x1ae1b08a3280c3)) (q (w 0x211a030c0611096 0x16c03088a7121e 0x13f4125807d1c8a 0x10fc002852b0c7e) (w 0x2d7c463405b8002 0x1b60028d1500c3 0x11c002805b0152 0x5421f800900ca))) (q (q (w 0x1c14466405b8052 0x400280210496 0x19468a80468043 0x229a044c0150012) (w 0x16c010808900c2 0x194014843f008e 0x260048015000a 0x66200ac20f00b9)) (q (w 0x922010c58103d6 0xc5a014c647147a 0x359c5d8896712d2 0x1fc63886db0e4a) (w 0x11e16e8cb307a6 0x234c03c886b0882 0x28a202dc0010012 0x1ff202ec00102aa))))) (q (q (q (q (w 0x11202dcd6f00b6 0x18f40978287003a 0xa5401040458002 0x3652010c51b08d2) (w 0x186124824502c2 0x18417382ed0d61 0x186659837f0dfa 0x5e2018461002d)) (q (w 0x24041a7802100c1 0x147460440218302 0x1843a9818b03e2 0x841ef83d90d5a) (w 0x5e48b8cb3002e 0x26f2010c05b0f85 0x5cc0cb405b8c8e 0x46402f80fb00ea))) (q (q (w 0xa1c00e804303c6 0x12d427b805d055a 0x17e00085c3044a 0x374120830d04d9) (w 0x2e143fe40618042 0x10b2032c06302ce 0x33bc2ac804b0bc2 0x541e4404b85f2)) (q (w 0x1a1c4888a83048e 0x39400081670d02 0x1f8c00e828700c6 0x4a403740158002) (w 0x21ac00a88c900be 0x1f8c21a88af00c2 0x308411c40158042 0x2fc434583390e62)))) (q (q (q (w 0x237c1f1800101ca 0x1f8c21a88af002a 0x7ea00ac02100c6 0x440d183e50d6e) (w 0x58c1e481870946 0x268c4998a830e62 0x32cc34086870d16 0x18c072816700c6)) (q (w 0xd445c0401188ce 0x68c5bc84df0d4e 0x2a0c12383c90b3a 0xbb417389111346) (w 0x29fc56c86810d0e 0x19400887fd01ca 0x5403188d30012 0x53a008c1670042))) (q (q (w 0x7c4bb86a50d26 0x29f452c873106ae 0x441f18a1514ce 0x18c65984b902ce) (w 0x5400484670042 0x90411940118002 0x227c00a8009020a 0x12c4a488de803f)) (q (w 0x44464801f11ce 0x18c120800908ce 0x98c44f80150042 0x37475d8011913e) (w 0x18c4da40158042 0x22bc211803511ce 0x4448788c9002a 0x156c005401f8042)))))))) (q (q (q (q (q (q (q (w 0xfd406b859108ae 0x8fc08f80770412 0x21ac328801d025a 0xab427b805d003e) (w 0x4448788c9096a 0x54457802b08f6 0x1ff200fc001050e 0x18c01ac1f70796)) (q (w 0x41c008404b91be 0x7e40af8d9a80bb 0x1e7c1fd825f05a6 0x18f402284190126) (w 0x17447385bd091a 0x7c46f804b10d6 0x54457847b0056 0x84008890f1192))) (q (q (w 0x239c133826c802b 0x108c06e824100ba 0x84008890f1192 0x234c00b87fc803f) (w 0x1a0434387631222 0x243c03180e50d06 0x1f8c004801f11be 0x1740108011002a)) (q (w 0x56000811c8023 0x43e1801100b1 0xa3c0e48306803f 0x138c231845d006e) (w 0x1ff42e882e50d1e 0x174414b888711a6 0x22bc00480a31192 0x40088853086a)))) (q (q (q (w 0x2140064021913e 0x2434021811507da 0x44a006c001050e 0x371c20781db0222) (w 0x34579888900ce 0x20c3cf82850102 0x3a403a82890ac2 0x10d445780dd0356)) (q (w 0x5dc1c08095003e 0x40088853050e 0x2ec44b48954801b 0x1b8446c845312ce) (w 0x1a8c54186f70e5a 0x2bcc6e3815f030a 0x234c006814102aa 0x22bc00f8063110e))) (q (q (w 0xe0404a8009086a 0x44429828702ee 0x143a006c7fd0002 0xb44138860d0d42) (w 0x1eca015c031061a 0xfb41f989dd0eda 0x81c0dd809907aa 0x221c46980d90056)) (q (w 0xbc3cf87e300c6 0x2940f481208057 0x9c45198aa30d16 0xbe18685e905a2) (w 0x5dc66f82d31421 0x161431140318002 0x9fc2178b4106ea 0x2bcc127834902a6))))) (q (q (q (q (w 0x5e4017852f0062 0x234c2f484550056 0x119c2e380a3110e 0x22bc00487e30542) (w 0x214c21a800d0262 0xc3400f80dd0022 0xb5c090402b8002 0x1d4434580a505c2)) (q (w 0xbe23382a101ce 0x2ac0bb802b01d1 0x22bc00687e3005e 0x18c0088853086a) (w 0x244698887003e 0x259c21e402b8002 0x1cb42fa88d908a6 0x1a7435189170dee))) (q (q (w 0x2bcc6e3815f030a 0x5440aa8367012a 0x221c25c802b0282 0xa8400f806302ee) (w 0x237c00687e308ce 0x214c21a88af0012 0x239c3fe80010022 0x69a006c89f0042)) (q (w 0x2fc4231845d06a2 0xf8c5eb8b070c26 0x12e400681f702ca 0x18c44388d30012) (w 0x10d445780a31192 0x7c0088853113e 0x95443540098002 0x400888530012)))) (q (q (q (w 0x28c68988c88013 0x214c004801f00c6 0x35b4004c0010022 0x4621b8008801b) (w 0x7e0b380631865 0x140088845112e 0xd92006c00d0012 0x1eea006c00d0022)) (q (w 0x342218011921e 0x32010c009000a 0x1fc3fa402b921e 0xac03180e50d02) (w 0x340108009000a 0x8401280088043 0x212c68a800c804b 0x9400480050042))) (q (q (w 0x9603e88628043 0x840048005121e 0x2102006c001001a 0x84006800900fa) (w 0x92c004400d8002 0x218a004c00d0002 0x19d2006c0050c96 0x270418986db0b32)) (q (w 0x1401240218542 0x406640258002 0xbe000807c8057 0xa1a018c00101d1) (w 0x406040378002 0x11600081028087 0x5da025c001019d 0x412540598002)))))) (q (q (q (q (q (w 0x17e00089ba80bb 0xa030c0010475 0x422c40038002 0x19e000826080cb) (w 0x9a2037c0011c89 0x40c840758002 0x1f6000833680ef 0x1e200ec0010039)) (q (w 0x41f040798002 0xb6000802c8103 0x762041c001012d 0x411040858002) (w 0x23e00083848113 0x1fc2000c0010191 0xd6444f4091970a 0x27402980028127))) (q (q (w 0x39400c80e1021e 0x1b6c34088eb192a 0x32cc42987fd14ee 0x14e4578d6b10d6) (w 0x10e021804b032d 0x14c00a80650f85 0x9a025c8af0012 0x22ba013c4a1129e)) (q (w 0x12c03c87c300ca 0x1ed2025c4370012 0x12c449874f00ca 0x2445e404b8012) (w 0x25e00a885280a7 0x12c21180dd088d 0x25c083804a8133 0x34c37f40978f86)))) (q (q (q (w 0x143a045cd670116 0x26e0f7829d0616 0x284401c828d1b71 0xb8c16c86aa8073) (w 0x1aac0f48a88813f 0xc2c22f828d142e 0xe604d803908ca 0x22a050c5d917dd)) (q (w 0x24cc342872d134e 0x1b6c36f86e30eb6 0x2b405086ab12e6 0x42c04d809f0136) (w 0x25a045c8d3110e 0x39ac02f40978132 0x1402584430f76 0x34544654099812e))) (q (q (w 0x2e4c01c409f800a 0x26c0288a9901a6 0x1f3c0318e79015a 0x174659884d1096) (w 0x1b4002863f00ce 0x12c04c806b013e 0x1bc4364039812e 0xe604b803910d2)) (q (w 0x26402e87bf0365 0xe404b80050096 0x243c02e88408073 0x14025803910c6) (w 0x15c4294039812e 0x1460258039020e 0x142035c0790f85 0x7b201cc039005e))))) (q (q (q (q (w 0x14642c084bd0676 0x1d8c4b589a70b2a 0x1c9439587391266 0x1284013854d0e4e) (w 0x234c1f1820506ee 0xe42b8860700a6 0x9e43582df1966 0x12c60f81830a21)) (q (w 0x1f0a028c2df0072 0x22c3f1406d802a 0x21ac03688e500ce 0x181c01c85710caa) (w 0x9e025802710a6 0x261c2a583db0da1 0x247c1398721062a 0x221c469886b03ee))) (q (q (w 0xe402985150576 0x319a013c0270ba2 0xe42b8804b00a2 0x12a028c027000a) (w 0x202037c00518ce 0x1442583e318b2 0x1442b8806f0722 0x9e0258039004e)) (q (w 0x109c003833f12b1 0x1ce448489bf05e6 0x128439387250e52 0x1f0c02988d307c6) (w 0x9c03c80390096 0x12a003c027005e 0x211a013c007100e 0x1c457802700ba)))) (q (q (q (w 0x9e21b886a800f 0x86201cc435000d 0xe4290404b91a2 0x11040034039800e) (w 0x41c01c40518f86 0x6dc0ad406f90a6 0x1842da80010062 0x11ec01b801d023e)) (q (w 0x28ea000c009025a 0x15c43587fd1d4a 0x10fc03780510072 0x1ac4354007800e) (w 0xe602b886a803b 0x1874005807504a1 0x20c31688ef005a 0x377a016c5bf0112))) (q (q (w 0x31c03f8aaf0db6 0x64001405185ba 0x1fc5578681013a 0x5ac0d4400380a2) (w 0x16c1af87370bd6 0x24ac6878c71026a 0xd4c25882dd00fe 0x239429988ea8033)) (q (w 0x24ac1d986db08b6 0x1c47382dd00fe 0x1a0401980e480a3 0x1ff4001c00300fe) (w 0x192019ccb310a6 0xd043e3405b8012 0x144734061800e 0x22cc03080651016))))))) (q (q (q (q (q (q (w 0x186004800710ae 0x184003805d11cd 0x19e316806680c3 0x214c3fe80471add) (w 0x19c0b7844311a6 0x1c400c87ba808f 0x1e943e18437000a 0x1ee43de87b70f5a)) (q (w 0x1ec4033816f008e 0x1446b740198012 0x22bc42987fd0fc6 0x5ba023c0190886) (w 0x343c038802d0042 0x1425b87bb02ce 0x1e8c3d287c305ba 0x11c3dc87b70f5a))) (q (q (w 0x184004830d0032 0x5402e87c28033 0x19200cc0190043 0x2e9a016c0090066) (w 0xe00480650006 0x140018d131095 0x32cc0318065005a 0x144dc40038012)) (q (w 0xc42388af0122 0x2dc44c3400380c6 0x1b8c39888d111b2 0x1a243458a830dea) (w 0x31c411888b50d0e 0x243c51987c9026a 0xb6004806500c6 0x2552001c0030031)))) (q (q (q (w 0x2ec422980ff03d2 0x2a0c371873111a2 0x1a1c344868b07ba 0x23940728ad50762) (w 0x234c45e88870ffa 0x174004806500c6 0x8e02e80228067 0x229c21b8d131125)) (q (w 0x18c01988af000a 0x18400c80030046 0x59c6878d6c8007 0x23c042801d08fa) (w 0x2c6200cc0090006 0x33b4682815f05a6 0x1564072834d0d02 0x21ac464863b120a))) (q (q (w 0x8e21188530076 0x140d9890f0049 0x8e02d80630046 0x229c21b890f06c9) (w 0x8c42388af0572 0x6600180610032 0x64001805d0039 0x111c02b80268047)) (q (w 0x6401180dd00ba 0x243c03240038006 0x6bc3e040198012 0x1446f40238006) (w 0x22b40118019118e 0x543e040198006 0xf446f401590a2 0x22b400c801500ca))))) (q (q (q (q (w 0x13c001c0090006 0x16ac1698028802b 0x15642de8c7f0c4a 0xc0038ea88033) (w 0x211400f80928047 0x244400c401f886a 0x961cb87fc8033 0x210c2ce87950095)) (q (w 0x1a1c39c89111506 0x2e1407286830d02 0x9400287f5116a 0x24487823100c6) (w 0x54659801f1dae 0x79c15f401f8006 0x9e21f80b2804b 0x5c456c802502d9))) (q (q (w 0x16ac2d68d9d02be 0x18e41e08d270016 0x1e7a012c40d0ab2 0xac07a8031169a) (w 0xc2014c03708f6 0x6e40de808d0086 0x79c15f858f0016 0xa43f182a1061e)) (q (w 0x16431c8c7f0b56 0x125c03b85f7087e 0x2e206800f0ab2 0x57c127804d0085) (w 0x6c456c80690062 0x1ec0f382850506 0x241409182bf069a 0xc0c04a800b091a)))) (q (q (q (w 0x2a0c371802505a6 0x1a1c344868d1212 0x15643fe80e50d02 0x10fc21a889f004e) (w 0x18e400a806301ba 0x7c02c80030046 0x214c01d88c88017 0x64340401f887e)) (q (w 0x1cc29a80e5091a 0x36c007832f0b1e 0x1564206885310d6 0xd9400f80050b7a) (w 0x8c31c8063086a 0x3e00580150006 0x2c007843f0071 0xe001838b0006))) (q (q (w 0xc2005c5190035 0x1a240a086e30742 0x3e0fb80e5181a 0x1b244b881610875) (w 0x2a00ac00703ee 0xd7c06a801505b6 0xf8c0fb828d053a 0x21c6b7400b921e)) (q (w 0x17a00ac003115e 0x10dc22180710022 0x192008c015000a 0x2445788530026) (w 0x2403284ec8027 0x2a8c00587da802b 0x141c48788a7116a 0x212a005c00903ee)))))) (q (q (q (q (w 0x2c42380198092 0x1400a823500fa 0xc65980110026 0xa008c0210017) (w 0x14c45780630e06 0x2c008805d0027 0x214c65387fc8017 0x14c60587690dca)) (q (w 0x2c45783e303ee 0x102008c06d0006 0x245c2a385491b46 0x1d7c2a08b09028a) (w 0x302c25881670a1a 0x1ef43d687bb0a2a 0xf8c3d881f70f72 0x110c3db805d0012))) (q (q (w 0xc0058011000a 0x62009c0130023 0x246598065005a 0x229c48784ec8013) (w 0x1740028009108e 0xc00580110026 0x214a004c32d000b 0xc0048063006a)) (q (w 0x26ac022800e8017 0x18c02c88e711ca 0xdc0074011800e 0x18c008805500b2) (w 0x14001800b0012 0x2421f80048013 0x22ba004c01d000b 0x2e001800916be)))) (q (q (w 0x1a1c4888763002d 0x18c07286830d02 0x214c3fe8007121e 0x43f1803f11a6) (w 0x144358435113e 0x15c00480030016 0x396a000c00510d6 0x35bc000800500b6)) (q (w 0x1c0178000800f 0xc006885e800f 0xe0028001000e 0xbc001843f0001) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h11 h16 h20 h28 h36 h44 h47 h52 h58 h59 h64 h79 h92 h106 h108 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3980 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1218,Z2064,(R Z3207 u122 122)⟩,⟨⟨Z332,Z4093,Z332,Z332⟩,(R u85 Z1488 85),(R u106 Z2373 106),Z3432⟩,⟨(R (R Z668 u69 69) u79 79),Z1588,(R (R Z2699 u84 84) u100 100),Z3666⟩,⟨(R (R u20 Z1010 20) u28 28),(R u101 Z1889 101),(R (R Z2885 u52 52) u64 64),Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1274 121),(R (R u106 Z2168 106) u122 122),Z3259⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1516,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3512⟩,⟨(R (R (R Z747 u11 11) u16 16) u47 47),(R u92 Z1643 92),Z2770,Z3747⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1341,(R u108 (R u106 Z2262 106) 108),Z3302⟩,⟨⟨(R u106 Z495 106),Z4147,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1540,(R (R Z2565 u52 52) u58 58),Z3569⟩,⟨Z883,(R Z1737 u42 42),Z2804,Z3783⟩,⟨Z1128,(R Z1983 u47 47),(R u121 Z3038 121),Z3936⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4071,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u92 Z1432 92),Z2339,Z3322⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z4163,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,Z1561,(R (R Z2618 u52 52) u59 59),Z3617⟩,⟨(R u20 Z941 20),(R Z1813 u100 100),Z2841,Z3828⟩,⟨(R u85 Z1170 85),Z2025,(R u121 Z3143 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1228,(R u121 (R u106 Z2096 106) 121),Z3226⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4098 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1500,Z2411,Z3437⟩,⟨Z678,(R Z1602 u79 79),(R u37 (R u21 Z2720 21) 37),Z3683⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1894 101),Z2906,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1288,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3263⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,Z1520,(R u108 Z2478 108),Z3519⟩,⟨Z817,(R u37 (R u1 Z1666 1) 37),Z2778,Z3760⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z2938 121),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2276,Z3306⟩,⟨⟨Z502,(R Z4151 u60 60),Z502,Z502⟩,Z1544,Z2577,Z3575⟩,⟨(R u20 Z898 20),(R u106 Z1758 106),Z2813,Z3791⟩,⟨(R u21 Z1132 21),(R u101 Z1988 101),(R u108 Z3095 108),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4075,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u92 (R Z1441 u84 84) 92),Z2349,Z3328⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4167,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,Z1566,Z2639,Z3632⟩,⟨(R u20 Z946 20),(R u36 Z1825 36),Z2851,Z3832⟩,⟨(R u20 Z1187 20),Z2031,Z3158,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z401,Z4102,Z401,Z401⟩,Z1506,Z2425,Z3467⟩,⟨Z700,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3721⟩,⟨(R u85 Z1061 85),(R u101 Z1901 101),Z2910,Z3886⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2204 108),Z3294⟩,⟨⟨Z465,Z4139,Z465,Z465⟩,Z1529,(R u57 Z2490 57),Z3525⟩,⟨(R Z826 u79 79),(R u101 (R u65 Z1692 65) 101),Z2793,Z3764⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2942 121),Z3926⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4061,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u92 Z1375 92),(R u101 Z2304 101),Z3310⟩,⟨⟨Z506,Z4155,Z506,Z506⟩,Z1550,(R Z2589 u122 122),Z3593⟩,⟨Z927,(R u36 Z1771 36),Z2824,Z3817⟩,⟨(R u21 Z1144 21),(R u101 Z1999 101),(R u57 Z3106 57),Z3946⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,Z1447,(R u106 Z2361 106),Z3337⟩,⟨Z621,Z1572,Z2644,Z3653⟩,⟨Z980,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2859,Z3861⟩,⟨(R u20 Z1195 20),Z2052,(R (R Z3181 u58 58) u64 64),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1251 57),(R u106 Z2152 106),Z3251⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,Z1512,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3506⟩,⟨Z720,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2766,Z3735⟩,⟨(R u85 Z1066 85),(R u37 Z1907 37),(R u57 Z2925 57),Z3902⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u92 Z1326 92),(R u108 (R u106 Z2253 106) 108),Z3298⟩,⟨⟨Z476,Z4143,Z476,Z476⟩,Z1536,Z2541,Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2797,Z3776⟩,⟨(R u85 Z1109 85),(R u37 Z1961 37),(R u121 Z3026 121),Z3932⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4065,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u92 Z1424 92),(R u101 Z2322 101),Z3317⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1557,Z2594,Z3613⟩,⟨(R Z931 u84 84),Z1783,Z2837,Z3824⟩,⟨(R u85 Z1166 85),(R u36 Z2017 36),(R u57 Z3118 57),Z3953⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1475 85),(R u106 Z2367 106),Z3388⟩,⟨Z650,Z1580,Z2675,Z3660⟩,⟨(R Z985 u84 84),(R u37 Z1878 37),(R (R Z2881 u52 52) u64 64),Z3874⟩,⟨(R u20 Z1201 20),(R Z2059 u100 100),Z3193,(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1222,(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨⟨Z333,Z4095,Z333,Z333⟩,(R u85 Z1490 85),(R u106 Z2374 106),Z3433⟩,⟨(R (R Z670 u69 69) u79 79),Z1592,(R u37 (R u21 Z2710 21) 37),Z3668⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1890 101),Z2889,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1277 121),Z2170,Z3260⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1517,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3514⟩,⟨(R (R (R Z749 u11 11) u16 16) u47 47),(R u92 Z1645 92),Z2771,Z3756⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),(R u121 Z2935 121),Z3918⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u106 Z2265 106) 108),Z3303⟩,⟨⟨Z496,Z4148,Z496,Z496⟩,Z1541,(R (R Z2567 u52 52) u58 58),Z3570⟩,⟨(R u20 Z894 20),(R u106 Z1755 106),Z2806,Z3784⟩,⟨Z1129,(R u101 Z1985 101),(R u121 Z3039 121),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4072,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u92 Z1433 92),Z2343,Z3323⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4164,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1562,Z2626,Z3618⟩,⟨(R u20 Z943 20),(R Z1814 u100 100),Z2842,Z3829⟩,⟨(R u85 Z1171 85),(R u36 Z2028 36),(R u121 Z3144 121),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1229 u84 84),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4099,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1501,Z2414,Z3439⟩,⟨Z681,(R Z1604 u79 79),(R u101 (R u85 Z2736 85) 101),Z3716⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),Z2907,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1305,(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3291⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1521,(R u108 Z2479 108),Z3521⟩,⟨Z818,(R u37 (R u1 Z1672 1) 37),Z2790,Z3761⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z2939 121),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1369 92),(R u37 Z2281 37),Z3307⟩,⟨⟨(R u106 Z503 106),Z4152,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1545,Z2583,Z3577⟩,⟨(R u20 Z899 20),(R Z1761 u100 100),Z2814,Z3792⟩,⟨(R u21 Z1133 21),(R u101 Z1995 101),(R u108 (R u92 Z3097 92) 108),Z3942⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4076 u60 60),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R u92 (R Z1444 u84 84) 92),(R Z2351 u42 42),Z3331⟩,⟨(R u108 (R u92 Z611 92) 108),Z1569,Z2641,Z3635⟩,⟨Z954,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2855,Z3833⟩,⟨(R u20 Z1189 20),Z2045,Z3178,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),(R u108 (R u106 Z2144 106) 108),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,Z1507,(R Z2430 u79 79),Z3495⟩,⟨Z705,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2753,Z3722⟩,⟨(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2911,Z3895⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1314 u28 28) u58 58),Z2222,Z3295⟩,⟨⟨Z470,Z4140,Z470,Z470⟩,Z1530,Z2511,Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2794,Z3769⟩,⟨(R u85 Z1106 85),Z1957,(R u121 Z2943 121),Z3927⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4062 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1393,(R u101 Z2307 101),Z3314⟩,⟨⟨Z541,(R Z4156 u60 60),Z541,Z541⟩,Z1553,(R Z2591 u122 122),Z3598⟩,⟨Z928,(R u36 Z1773 36),Z2829,Z3820⟩,⟨(R u21 Z1145 21),(R u101 Z2000 101),(R u57 Z3111 57),Z3948⟩⟩,⟨⟨⟨Z288,Z4084,Z288,Z288⟩,(R u21 Z1449 21),(R u106 Z2362 106),Z3339⟩,⟨Z622,Z1573,Z2645,Z3654⟩,⟨Z981,(R u37 Z1873 37),Z2862,Z3866⟩,⟨Z1197,Z2053,(R Z3183 u58 58),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1265 121),(R u108 (R u106 Z2154 106) 108),Z3252⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,Z1513,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3508⟩,⟨Z721,(R u92 Z1633 92),Z2767,Z3742⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),(R u57 Z2926 57),Z3911⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4047 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 Z1328 92),(R u108 Z2255 108),Z3299⟩,⟨⟨(R Z481 u42 42),Z4144,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1537,Z2560,Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1724 36),Z2798,Z3778⟩,⟨(R u85 Z1110 85),(R u37 Z1970 37),(R u121 Z3027 121),Z3933⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4066,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u92 Z1426 92),Z2329,Z3318⟩,⟨⟨(R Z560 u79 79),Z4160,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1558,Z2613,Z3614⟩,⟨(R Z932 u84 84),Z1808,Z2838,Z3825⟩,⟨(R u85 Z1167 85),Z2019,(R u121 Z3132 121),Z3954⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,(R u85 Z1478 85),(R u106 Z2368 106),Z3397⟩,⟨Z651,Z1583,Z2678,Z3661⟩,⟨(R u20 Z990 20),(R u37 Z1879 37),(R Z2882 u52 52),Z3875⟩,⟨Z1206,(R Z2060 u100 100),Z3204,(R Z3977 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1223,(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨⟨Z336,Z4096,Z336,Z336⟩,(R u85 Z1493 85),Z2375,Z3434⟩,⟨Z671,Z1597,(R u37 (R u21 Z2716 21) 37),Z3670⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1891 101),Z2890,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3261⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1518,(R u108 Z2466 108),Z3515⟩,⟨Z814,(R u92 Z1650 92),Z2776,Z3758⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2936 121),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u108 Z2268 108),Z3304⟩,⟨⟨(R u106 Z498 106),Z4149,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1542,Z2570,Z3572⟩,⟨(R u20 Z896 20),(R u106 Z1756 106),Z2811,Z3787⟩,⟨(R u21 Z1130 21),(R u101 Z1986 101),(R u121 Z3040 121),Z3938⟩⟩,⟨⟨⟨Z172,Z4073,Z172,Z172⟩,(R u92 Z1436 92),Z2344,Z3325⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R Z4165 u60 60),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,Z1563,Z2630,Z3619⟩,⟨(R u20 Z944 20),(R u36 Z1819 36),Z2849,Z3830⟩,⟨Z1180,(R u36 Z2029 36),(R u121 Z3150 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1230 u84 84),(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z388,Z4100,Z388,Z388⟩,Z1503,Z2416,Z3460⟩,⟨Z688,Z1606,(R u101 (R u85 Z2742 85) 101),Z3718⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),Z2908,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2201 108),Z3292⟩,⟨⟨Z460,Z4137,Z460,Z460⟩,Z1525,Z2485,Z3522⟩,⟨Z819,(R u37 (R u1 Z1677 1) 37),Z2791,Z3762⟩,⟨(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z2940 121),Z3924⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,(R u92 Z1372 92),(R u37 Z2285 37),Z3308⟩,⟨⟨(R u106 Z504 106),Z4153,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1546,Z2586,Z3578⟩,⟨Z903,Z1765,Z2815,Z3810⟩,⟨(R u21 Z1140 21),(R u101 Z1996 101),(R u108 (R u92 Z3098 92) 108),Z3944⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,(R u92 (R Z1445 u84 84) 92),(R Z2354 u42 42),Z3333⟩,⟨Z618,Z1570,Z2642,Z3639⟩,⟨Z962,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2856,Z3835⟩,⟨Z1191,Z2047,(R (R Z3179 u58 58) u64 64),(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1245 57),(R u108 (R u106 Z2145 106) 108),Z3245⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,Z1510,(R Z2432 u79 79),Z3500⟩,⟨Z713,(R (R Z1630 u16 16) u64 64),Z2764,Z3724⟩,⟨(R u85 Z1064 85),Z1905,(R u57 Z2923 57),Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1319,(R u108 (R u106 Z2250 106) 108),Z3296⟩,⟨⟨Z471,Z4141,Z471,Z471⟩,Z1532,(R u121 Z2516 121),Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2795,Z3773⟩,⟨(R u85 Z1107 85),Z1958,(R u121 Z2944 121),Z3930⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z4063,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u92 Z1421 92),(R u101 Z2310 101),Z3315⟩,⟨⟨Z546,(R Z4157 u60 60),Z546,Z546⟩,Z1554,(R Z2592 u122 122),Z3602⟩,⟨Z929,(R u36 Z1774 36),Z2830,Z3821⟩,⟨(R u85 Z1156 85),Z2011,(R u57 Z3112 57),Z3951⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,(R u21 Z1455 21),Z2365,Z3341⟩,⟨Z625,Z1577,Z2646,Z3656⟩,⟨Z982,(R u37 Z1874 37),Z2869,Z3868⟩,⟨(R u20 Z1199 20),Z2057,(R (R Z3184 u58 58) u64 64),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4011 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1268 121),(R u108 (R u106 Z2156 106) 108),Z3257⟩,⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1514,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3509⟩,⟨Z722,(R u92 Z1637 92),Z2768,Z3745⟩,⟨(R u85 Z1069 85),(R u37 Z1911 37),(R u57 Z2927 57),Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1331,(R u108 Z2259 108),Z3300⟩,⟨⟨(R Z484 u42 42),(R Z4145 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1538,(R (R Z2562 u52 52) u58 58),Z3566⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1725 36),Z2802,Z3780⟩,⟨(R u85 Z1111 85),(R u37 Z1971 37),(R u121 Z3036 121),Z3934⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4069,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u92 Z1427 92),Z2332,Z3319⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,Z1559,(R (R Z2615 u52 52) u59 59),Z3615⟩,⟨(R Z933 u84 84),Z1810,Z2839,Z3826⟩,⟨(R u85 Z1168 85),(R u36 Z2022 36),(R u121 Z3137 121),Z3955⟩⟩,⟨⟨⟨Z319,Z4089,Z319,Z319⟩,(R u85 Z1481 85),Z2371,Z3412⟩,⟨Z654,Z1584,Z2684,Z3663⟩,⟨(R u20 Z995 20),(R u37 Z1882 37),(R Z2883 u64 64),Z3876⟩,⟨Z1216,(R Z2062 u100 100),(R Z3205 u122 122),(R (R Z3978 u60 60) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1224,(R u121 (R u106 Z2093 106) 121),Z3211⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4097 u60 60),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1496,Z2379,Z3436⟩,⟨Z677,(R Z1600 u79 79),(R u37 (R u21 Z2719 21) 37),Z3680⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1892 101),Z2898,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1282,(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3262⟩,⟨⟨(R u65 Z449 65),Z4134,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1519,(R u108 Z2468 108),Z3517⟩,⟨Z815,Z1656,Z2777,Z3759⟩,⟨(R u21 Z1080 21),(R u101 Z1935 101),(R u121 Z2937 121),Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u108 (R Z2274 u100 100) 108),Z3305⟩,⟨⟨(R u106 Z501 106),Z4150,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1543,Z2573,Z3574⟩,⟨(R u20 Z897 20),Z1757,Z2812,Z3789⟩,⟨(R u21 Z1131 21),(R u101 Z1987 101),(R u121 Z3041 121),Z3939⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4074,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u92 Z1439 92),Z2345,Z3327⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4166 u60 60),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1565,Z2636,Z3620⟩,⟨(R u20 Z945 20),(R u36 Z1822 36),Z2850,Z3831⟩,⟨Z1182,(R u36 Z2030 36),Z3155,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,(R u121 Z2106 121),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z400,Z4101,Z400,Z400⟩,Z1504,Z2420,Z3465⟩,⟨Z690,(R (R Z1627 u16 16) u28 28),(R u101 (R u85 Z2745 85) 101),Z3719⟩,⟨(R u85 Z1060 85),(R u101 Z1898 101),Z2909,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2203 108),Z3293⟩,⟨⟨Z462,(R Z4138 u60 60),Z462,Z462⟩,Z1527,Z2488,Z3524⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),Z2792,Z3763⟩,⟨(R u85 Z1103 85),(R u101 Z1939 101),(R u121 Z2941 121),Z3925⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,(R u92 Z1373 92),(R Z2299 u47 47),Z3309⟩,⟨⟨(R u106 Z505 106),Z4154,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1547,(R Z2588 u122 122),Z3579⟩,⟨Z908,(R u36 Z1770 36),Z2823,Z3816⟩,⟨(R u21 Z1142 21),(R u101 Z1998 101),Z3105,Z3945⟩⟩,⟨⟨⟨Z284,Z4078,Z284,Z284⟩,(R u92 (R Z1446 u84 84) 92),Z2358,Z3335⟩,⟨Z619,Z1571,Z2643,Z3652⟩,⟨Z979,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2858,Z3854⟩,⟨(R u20 Z1193 20),Z2051,(R (R Z3180 u58 58) u64 64),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1248 57),(R u108 (R u106 Z2147 106) 108),Z3247⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,Z1511,Z2435,Z3501⟩,⟨Z719,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2765,Z3733⟩,⟨(R u85 Z1065 85),(R u37 Z1906 37),(R u57 Z2924 57),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1325 92),(R u108 (R u106 Z2252 106) 108),Z3297⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,Z1533,Z2537,Z3550⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2796,Z3775⟩,⟨(R u85 Z1108 85),(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122),Z3931⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4064,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u92 Z1423 92),(R u101 Z2317 101),Z3316⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1556,(R Z2593 u122 122),Z3610⟩,⟨(R Z930 u84 84),(R u36 Z1775 36),Z2832,Z3823⟩,⟨(R u85 Z1157 85),(R u36 Z2016 36),(R u57 Z3117 57),Z3952⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1470,(R u106 Z2366 106),Z3384⟩,⟨Z634,Z1579,Z2674,Z3658⟩,⟨(R Z983 u84 84),(R u37 Z1875 37),(R (R Z2880 u52 52) u64 64),Z3873⟩,⟨(R u20 Z1200 20),(R Z2058 u100 100),Z3192,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4012 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1271 121),(R u108 (R u106 Z2158 106) 108),Z3258⟩,⟨⟨(R u65 Z434 65),(R Z4130 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1515,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3510⟩,⟨Z723,(R u92 Z1638 92),Z2769,Z3746⟩,⟨(R u85 Z1073 85),(R u37 Z1913 37),(R u57 Z2928 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1339 u122 122),(R u108 (R u106 Z2261 106) 108),Z3301⟩,⟨⟨(R u106 Z492 106),Z4146,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1539,(R (R Z2563 u52 52) u58 58),Z3568⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1728 36),Z2803,Z3782⟩,⟨(R u85 Z1112 85),(R u37 Z1974 37),(R u121 Z3037 121),Z3935⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4070,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u92 Z1430 92),Z2333,Z3321⟩,⟨⟨(R (R (R Z587 u11 11) u16 16) u44 44),(R Z4162 u60 60),(R (R (R Z587 u11 11) u16 16) u44 44),(R (R (R Z587 u11 11) u16 16) u44 44)⟩,Z1560,(R (R Z2616 u52 52) u59 59),Z3616⟩,⟨Z936,Z1811,Z2840,Z3827⟩,⟨(R u85 Z1169 85),(R u36 Z2023 36),(R u121 Z3138 121),Z3956⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4090,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1487 85),(R u106 Z2372 106),Z3417⟩,⟨(R (R Z666 u69 69) u79 79),Z1586,(R (R Z2698 u84 84) u100 100),Z3665⟩,⟨(R u20 Z1001 20),(R u37 (R Z1888 u5 5) 37),(R (R Z2884 u52 52) u64 64),Z3877⟩,⟨Z1217,(R Z2063 u100 100),(R Z3206 u122 122),(R Z3979 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
