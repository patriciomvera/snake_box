import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2739507 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 828755251310133384) (lf 15906513101) (lf 8389615707)) (node (node (lf 110511187370117) (lf 139650057355316) (lf 110511187370117) (lf 110511187370117)) (lf 797232803100295312) (lf 1720516) (lf 3350935)) (node (node (lf 47832446984211) (lf 138553766936676) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 6510338141) (lf 3547567)) (node (lf 303139) (lf 112713432342661) (lf 139104127590573) (lf 3506547))) (node (node (node (lf 4630814725) (lf 1597603) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 14966989007) (lf 1711436586065559612)) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482805) (lf 6376104027) (lf 3293463)) (node (node (lf 12282159239) (lf 16644964464) (lf 12282159239) (lf 12282159239)) (lf 103916399665309) (lf 1603340847750594596) (lf 3244363)) (node (lf 88255274378863047984037892) (lf 98530627489893313900199942) (lf 132507192058031) (lf 3473791))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 62128917192721) (lf 141304358985967)) (node (node (lf 936845489248256140) (lf 17046683715) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015777091763) (lf 12839492374438441861148) (lf 3424553)) (node (lf 12550643867) (lf 69823216705591) (lf 127008828350631) (lf 3293533)) (node (lf 56628540203047) (lf 44535120437257) (lf 1657386792661942320) (lf 16644177936))) (node (node (node (lf 22541666230281) (lf 16644374568) (lf 22541666230281) (lf 22541666230281)) (lf 3288719401) (lf 123709085524113) (lf 141304358904033)) (node (node (lf 1482899) (lf 131955757547606) (lf 1482899) (lf 1482899)) (lf 136901614297241) (lf 123710025162959) (lf 3522869)) (node (lf 104463940632718) (lf 565315) (lf 68727060930661) (lf 3506535)) (node (lf 8486322024707295297670) (lf 745539) (lf 679987) (lf 10201423896)))) (node (node (node (node (lf 1335429) (lf 16644276252) (lf 1335429) (lf 1335429)) (lf 483373) (lf 15906480269) (lf 8255135803)) (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 1080961228892078224) (lf 1540282755446358086) (lf 3514795)) (node (node (lf 10268893331) (lf 131956831289446) (lf 10268893331) (lf 10268893331)) (lf 9224227824150620029082) (lf 15101313232) (lf 3342661)) (node (lf 1351843) (lf 15369609413) (lf 9298240007368015970476) (lf 3187075))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 16040714439) (lf 140754468946156)) (node (node (lf 13892722831) (lf 15301640259) (lf 13892722831) (lf 13892722831)) (lf 169328347856932) (lf 16846151899) (lf 3522841)) (node (node (lf 7896026202252887867526) (lf 17047683198) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139100905971885) (lf 129757741859012) (lf 3359055)) (node (lf 125905424130181) (lf 113812943986823) (lf 140203773452495) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 98967321215016) (lf 13355835527) (lf 13355835527)) (lf 91277957943850287122137102) (lf 132505178595529) (lf 141304358887615)) (node (node (lf 10109185075051814371347) (lf 125357748158536) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 105015777091735) (lf 53332690034775) (lf 3162411)) (node (lf 14698373275) (lf 17114325179) (lf 127008761233574) (lf 3408225)) (node (lf 88859811120685952352403462) (lf 1477220814650114056) (lf 141303419363505) (lf 10200834072))) (node (node (node (lf 79790579942186610048679940) (lf 12080144436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703085) (lf 8855378520966094717072) (lf 141303956250849)) (node (node (lf 1253509) (lf 125359358771296) (lf 1253509) (lf 1253509)) (lf 136901614182553) (lf 15101321423) (lf 3473719)) (node (lf 122058542596238) (lf 1614019) (lf 68727060930605) (lf 3211631)) (node (lf 1333091880732508196) (lf 1794253) (lf 2056371) (lf 138548666662936)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 6376005711) (lf 17114816731)) (node (node (lf 24740957888517) (lf 12214689846) (lf 24740957888517) (lf 24740957888517)) (lf 3557187603) (lf 12617996332616565440534) (lf 3293449)) (node (node (lf 12282175639) (lf 16107044971) (lf 12282175639) (lf 12282175639)) (lf 68723570860085) (lf 17181712592) (lf 3375433)) (node (lf 1351717) (lf 1630279) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 1105927) (lf 15302156388) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 8781650092566125265038) (lf 140754468831420)) (node (node (lf 1140973577) (lf 876611) (lf 1140973577) (lf 1140973577)) (lf 12685090997) (lf 1126021967331868826) (lf 3490077)) (node (lf 12416393367) (lf 1135011022429847708) (lf 129757741613220) (lf 3408215)) (node (lf 8412526037914533249156) (lf 127008023109831) (lf 9372026984762365821102) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 109962437656616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 132505178595473) (lf 1153061709118423230)) (node (node (lf 1728659) (lf 16644636744) (lf 1728659) (lf 1728659)) (lf 828762948696850582) (lf 69825498701903) (lf 3326251)) (node (lf 6241361933) (lf 17114325167) (lf 909419) (lf 3391845)) (node (lf 100616656707719) (lf 114912455598217) (lf 9445818464107209818288) (lf 100065759117336))) (node (node (node (lf 110510650499207) (lf 123157382692916) (lf 110510650499207) (lf 110510650499207)) (lf 7583703057) (lf 6107586579) (lf 3162371)) (node (node (lf 1482885) (lf 131956428636256) (lf 1482885) (lf 1482885)) (lf 1116994424628641944) (lf 17114587355) (lf 3440955)) (node (lf 6509797401) (lf 1613893) (lf 110016824881924623630434348) (lf 3408241)) (node (lf 101716168335525) (lf 1679437) (lf 137454121795762) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 7449862223) (lf 2072701)) (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 118211594469526) (lf 3391763)) (node (node (lf 118209782161559) (lf 16912449643) (lf 118209782161559) (lf 118209782161559)) (lf 8389107757) (lf 8634112179769926238370) (lf 3490121)) (node (lf 55528894308389) (lf 47833655336967) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 62127843418185) (lf 1720444884832075838)) (node (node (lf 114910844559501) (lf 2031683) (lf 114910844559501) (lf 114910844559501)) (lf 1396149973036711974) (lf 68725987057693) (lf 3227943)) (node (lf 1269787) (lf 8523341883) (lf 1612349146651181094) (lf 3539287)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 62129856946225) (lf 123154966773776))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 132506252353741) (lf 141304359002353)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 101717107974297) (lf 12913288357932669026382) (lf 3391797)) (node (lf 12684861595) (lf 516145) (lf 1958123) (lf 3359079)) (node (lf 127005338427527) (lf 114362699792520) (lf 1007699) (lf 117657945423896))) (node (node (node (lf 84122371432581) (lf 15772057652) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 14698602707) (lf 3252619)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 8254873627) (lf 17114587343) (lf 3440961)) (node (lf 6509764625) (lf 11953832472922519257092) (lf 132507057823917) (lf 3506545)) (node (lf 101716705222821) (lf 6241755205) (lf 2039992) (lf 13087506460))))) (node (node (node (node (node (lf 548871) (lf 126454307012636) (lf 548871) (lf 548871)) (lf 828759099802173576) (lf 14027432077) (lf 8389615675)) (node (node (lf 110512261111941) (lf 12214362166) (lf 110512261111941) (lf 110512261111941)) (lf 1080961229026328744) (lf 1761367) (lf 3416479)) (node (node (lf 47832446984199) (lf 139653278580836) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 1585320401457348688) (lf 3178821)) (node (lf 319523) (lf 15369576645) (lf 130307497500845) (lf 3539315))) (node (node (node (lf 1122437) (lf 13422362659) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 1216014781417381894) (lf 14362894422) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 33538661834789) (lf 6241869907) (lf 3375385)) (node (node (lf 14429642887) (lf 138554572243056) (lf 14429642887) (lf 14429642887)) (lf 139100906021045) (lf 1603336999258325028) (lf 3260747)) (node (lf 95119098552453) (lf 98531217785703672605851654) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 101553310987325458780586000) (lf 141304358985951)) (node (node (lf 936845489248256136) (lf 17047249022) (lf 936845489248256136) (lf 936845489248256136)) (lf 101717107957927) (lf 12839492372788972978204) (lf 3457321)) (node (lf 14698127515) (lf 69823216672815) (lf 131407143297191) (lf 3211615)) (node (lf 56628540137479) (lf 1477224663142154308) (lf 1657386792527724592) (lf 138548129792016))) (node (node (node (lf 40133852274697) (lf 138549740404776) (lf 40133852274697) (lf 40133852274697)) (lf 7583703087) (lf 132505178546321) (lf 141304224751857)) (node (node (lf 10537345157) (lf 16644751446) (lf 10537345157) (lf 10537345157)) (lf 101716973658265) (lf 140202833862871) (lf 3359031)) (node (lf 122056126677134) (lf 581699) (lf 62129722662989) (lf 3539303)) (node (lf 1384489) (lf 12175328519692063703106) (lf 1666398938913718322) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 1062963875027648652) (lf 17114833147)) (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 1540282755446358038) (lf 3547567)) (node (node (lf 100615582834835) (lf 16644882534) (lf 100615582834835) (lf 100615582834835)) (lf 1548349) (lf 17181712606) (lf 3227975)) (node (lf 1368227) (lf 125907840311429) (lf 1957999) (lf 3219847))) (node (node (node (lf 1351813) (lf 15033172003) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 13893165199) (lf 1153060609606910140)) (node (node (lf 11745222791) (lf 15302418532) (lf 11745222791) (lf 11745222791)) (lf 169328817643556) (lf 14967070875) (lf 3195163)) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (lf 139100905906333) (lf 129757741858980) (lf 3178833)) (node (lf 125906229502117) (lf 127008023060679) (lf 140203773452463) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 114912858284177) (lf 140204578824383)) (node (node (lf 1237139) (lf 126457259802696) (lf 1237139) (lf 1237139)) (lf 101717107859607) (lf 69825498701915) (lf 3195179)) (node (lf 981886983818403986) (lf 12819292335) (lf 130857387475110) (lf 3490145)) (node (lf 100617059377319) (lf 1477224663142154248) (lf 141303419117745) (lf 10939990040))) (node (node (node (lf 79791760533807327459983364) (lf 13087703092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288670225) (lf 1728595) (lf 1157564759124410608)) (node (node (lf 1482905) (lf 126458870415456) (lf 1482905) (lf 1482905)) (lf 833265998702641304) (lf 17114603743) (lf 3506487)) (node (lf 999903581216882830) (lf 1630403) (lf 68726792429645) (lf 3285391)) (node (lf 1333088032240467976) (lf 1794255) (lf 1859795) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 6375989319) (lf 17114816699)) (node (node (lf 86321394720901) (lf 15772074038) (lf 86321394720901) (lf 86321394720901)) (lf 3691405331) (lf 122609976631495) (lf 3326217)) (node (node (lf 14429659287) (lf 16108052592) (lf 14429659287) (lf 14429659287)) (lf 4094074925) (lf 1859683) (lf 3408201)) (node (lf 29140078370853) (lf 47834058006599) (lf 69826572574799) (lf 3441021))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 1712209) (lf 2089087)) (node (node (lf 114908697059469) (lf 1925187) (lf 114908697059469) (lf 114908697059469)) (lf 12416622757) (lf 68725987057755) (lf 3178789)) (node (lf 101715094462601) (lf 1135011022027194524) (lf 1892455) (lf 3424599)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 9372022478413690945710) (lf 9664225296))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 123709085556937) (lf 1153061708313116862)) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (lf 855785096552431766) (lf 69825364451415) (lf 3457325)) (node (lf 6241624093) (lf 1144019321196298414) (lf 876643) (lf 3424613)) (node (lf 127005875314855) (lf 114362699792580) (lf 1153054011731607728) (lf 10201096216))) (node (node (node (lf 92919001325703) (lf 125356405981236) (lf 92919001325703) (lf 92919001325703)) (lf 97318524493969) (lf 1761491) (lf 3187075)) (node (node (lf 810733705035399300) (lf 16644833376) (lf 810733705035399300) (lf 810733705035399300)) (lf 1116994424494424216) (lf 140202699579599) (lf 3350935)) (node (lf 237585) (lf 55530505183301) (lf 110016824868412175078228012) (lf 3441009)) (node (lf 101716705222823) (lf 5436448837) (lf 2097401) (lf 98966515908636)))) (node (node (node (node (lf 872488965) (lf 548899) (lf 872488965) (lf 872488965)) (lf 1532067) (lf 7449731087) (lf 68726792364093)) (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 122060220711062) (lf 3490067)) (node (node (lf 12282159251) (lf 16913358972) (lf 12282159251) (lf 12282159251)) (lf 8389107741) (lf 1876069) (lf 3539273)) (node (lf 55528088969221) (lf 56629748359175) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 62128917192781) (lf 1720444884831944766)) (node (node (lf 792713258540826760) (lf 2031811) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396149973036711958) (lf 68725718491165) (lf 3309863)) (node (lf 1270064576834273307) (lf 4228309039) (lf 1612345298024710182) (lf 3178845)) (node (lf 30239321546759) (lf 1646665) (lf 1657386792662171728) (lf 125353990062096))) (node (node (node (lf 22541666164741) (lf 11275165736) (lf 22541666164741) (lf 22541666164741)) (lf 16040452239) (lf 123709085556881) (lf 141304359002337)) (node (node (lf 10537345171) (lf 126458199326806) (lf 10537345171) (lf 10537345171)) (lf 136901614297269) (lf 123710025195735) (lf 3424565)) (node (lf 103364630364300) (lf 499761) (lf 1925347) (lf 3408231)) (node (lf 127005875298439) (lf 114362699776136) (lf 1007667) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 131953475846196) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 14430134419) (lf 3293443)) (node (node (lf 30238247673863) (lf 15772450916) (lf 30238247673863) (lf 30238247673863)) (lf 94905178124558541550665754) (lf 9371954918371161194702) (lf 3473729)) (node (lf 794649) (lf 11953940561512599404548) (lf 139104396091597) (lf 3539313)) (node (lf 101716168319113) (lf 7315497029) (lf 17181909176) (lf 109961632350236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802157192) (lf 15906480325) (lf 8523833435)) (node (node (lf 92919001391241) (lf 13087719478) (lf 92919001391241) (lf 92919001391241)) (lf 1080961229026328720) (lf 52232641470535) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 15435915366) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16845889723) (lf 141302345490641) (lf 3227973)) (node (lf 417827) (lf 13490495621) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 14027448463) (lf 141304224768237)) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (lf 1387141674136125476) (lf 8255135771) (lf 3408153)) (node (node (lf 14429905047) (lf 139654083887216) (lf 14429905047) (lf 14429905047)) (lf 139100906021021) (lf 1603340847750348836) (lf 3293515)) (node (lf 125905692598437) (lf 118211393167559) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 13355786375) (lf 17046683683) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 101553901350691461298487312) (lf 141304358985919)) (node (node (lf 936845489248239752) (lf 117661166649416) (lf 936845489248239752) (lf 936845489248239752)) (lf 101717107957911) (lf 12839492374438441746460) (lf 3506473)) (node (lf 12550627475) (lf 12819325111) (lf 130857387704518) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 12101424440460528091144) (lf 141303419363565) (lf 139647641436176))) (node (node (node (lf 40134926016521) (lf 139649252048936) (lf 40134926016521) (lf 40134926016521)) (lf 3288703017) (lf 132506252353681) (lf 141304224751841)) (node (node (lf 12147990681) (lf 138552827412566) (lf 12147990681) (lf 12147990681)) (lf 136901614280873) (lf 15101321431) (lf 3408183)) (node (lf 122058542629014) (lf 680003) (lf 62129722662957) (lf 3178861)) (node (lf 26940786663461) (lf 1695949) (lf 2056419) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 1695823) (lf 16980599003)) (node (node (lf 6198790635083801870468) (lf 125356540198966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3691421747) (lf 1540278906820018198) (lf 3383707)) (node (node (lf 118207768879251) (lf 138553901154406) (lf 118207768879251) (lf 118207768879251)) (lf 4094124085) (lf 140752589668560) (lf 3293511)) (node (lf 1466531) (lf 15369543813) (lf 69826572574823) (lf 3375485))) (node (node (node (lf 1613957) (lf 15033720928) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 16040845519) (lf 140754468946108)) (node (node (lf 13892706439) (lf 15435874371) (lf 13892706439) (lf 13892706439)) (lf 12416622771) (lf 14698569883) (lf 3293467)) (node (lf 1677910025) (lf 851282596235411612) (lf 125909249589412) (lf 3211601)) (node (lf 125906229436549) (lf 118210990497927) (lf 131407143362735) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 11274838056) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 132506252353743) (lf 1153061709118554334)) (node (node (lf 1269907) (lf 13422649416) (lf 1269907) (lf 1269907)) (lf 855785096552530086) (lf 53332690001999) (lf 3244331)) (node (lf 1286173) (lf 140200551833775) (lf 1071983720075411622) (lf 3514795)) (node (lf 96218610196615) (lf 1477224663142137864) (lf 1153054011731837104) (lf 92369177608216))) (node (node (node (lf 84122371432583) (lf 109963242962996) (lf 84122371432583) (lf 84122371432583)) (lf 7583703081) (lf 6107619411) (lf 1157564759124345056)) (node (node (lf 1286277) (lf 15033262176) (lf 1286277) (lf 1286277)) (lf 1116994424628740264) (lf 140202699612375) (lf 3522871)) (node (lf 1946361873) (lf 1728707) (lf 68726792429613) (lf 3342703)) (node (lf 1333091880732508168) (lf 1794243) (lf 1859763) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 7449731143) (lf 16846119099)) (node (node (lf 95117487743109) (lf 131953610063926) (lf 95117487743109) (lf 95117487743109)) (lf 12282405043) (lf 122060220809414) (lf 3244303)) (node (node (lf 100615582834823) (lf 2031723) (lf 100615582834823) (lf 100615582834823)) (lf 4094074909) (lf 6913040483) (lf 3424585)) (node (lf 55528357437477) (lf 56630151028807) (lf 69826572574767) (lf 3473789))) (node (node (node (lf 2617319431) (lf 1335403) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 62127843434569) (lf 69826438225983)) (node (node (lf 114908697059465) (lf 16107044931) (lf 114908697059465) (lf 114908697059465)) (lf 846777897163571364) (lf 68725718605853) (lf 3227941)) (node (lf 12416393353) (lf 1564735) (lf 61029808136231) (lf 3473751)) (node (lf 1368103) (lf 8486466157489772093634) (lf 1974385) (lf 109960827043856))) (node (node (node (lf 22541666164743) (lf 123156577386536) (lf 22541666164743) (lf 22541666164743)) (lf 11745419407) (lf 132505178579145) (lf 1148555359906676926)) (node (node (lf 14161207443) (lf 139651399532616) (lf 14161207443) (lf 14161207443)) (lf 855784546461073558) (lf 69825364418639) (lf 3457327)) (node (lf 10478164998020038606860) (lf 4228358193) (lf 1007723) (lf 3457381)) (node (lf 127004935774343) (lf 936859236700815496) (lf 1153054011597390000) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 126455917625396) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849705) (lf 1794259) (lf 3195139)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 14967038159) (lf 3375425)) (node (lf 794653) (lf 42336097181701) (lf 139104396091621) (lf 3457393)) (node (lf 97318121824393) (lf 6241787981) (lf 17181909176) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 1597475) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 100949364644900102929432590) (lf 1711436586065690716)) (node (node (lf 112711552868493) (lf 13422362691) (lf 112711552868493) (lf 112711552868493)) (lf 12550824083) (lf 999917328870719638) (lf 3211543)) (node (node (lf 14429642899) (lf 17046683755) (lf 14429642899) (lf 14429642899)) (lf 68723570810925) (lf 59930162274341) (lf 3162443)) (node (lf 55528894341157) (lf 56630687948871) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 4765048839) (lf 2031651) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 62128917192777) (lf 1720444884026638398)) (node (node (lf 936828446616682632) (lf 16912449603) (lf 936828446616682632) (lf 936828446616682632)) (lf 1396146124410372118) (lf 12839492374438441861196) (lf 3375401)) (node (lf 1270064576834265106) (lf 8523341879) (lf 1612349146650951718) (lf 3195229)) (node (lf 56628540153895) (lf 44535120453701) (lf 1657386792662171696) (lf 126453501706256))) (node (node (node (lf 40133852209157) (lf 15771959336) (lf 40133852209157) (lf 40133852209157)) (lf 8781505959783715618958) (lf 132505178579089) (lf 141304358969585)) (node (node (lf 1253523) (lf 14362173526) (lf 1253523) (lf 1253523)) (lf 101717107875993) (lf 140202833862875) (lf 3473717)) (node (lf 14966841499) (lf 175926021685296) (lf 2056427) (lf 3424615)) (node (lf 6715398561535624495238) (lf 745549) (lf 811091) (lf 125354526933016))) (node (node (node (lf 110510650499205) (lf 16644472884) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833297) (lf 14698569875) (lf 3318163)) (node (node (lf 47830433718279) (lf 131956697071716) (lf 47830433718279) (lf 47830433718279)) (lf 12819341499) (lf 1843297) (lf 3506497)) (node (lf 794641) (lf 13758963909) (lf 139104396091565) (lf 3359091)) (node (lf 828759099802173604) (lf 7315628109) (lf 2056315) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (lf 385069) (lf 13758931085) (lf 8523833403)) (node (node (lf 110511187435657) (lf 109963377180726) (lf 110511187435657) (lf 110511187435657)) (lf 1080961229026295952) (lf 52232641372183) (lf 3482023)) (node (node (lf 10256777027746147745798) (lf 15772467302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12550824091) (lf 140752589668560) (lf 3293509)) (node (lf 811043) (lf 125907571875973) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 11074117765) (lf 14362001443) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307602444) (lf 14966972615) (lf 141304224653501)) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (lf 169328817643570) (lf 14967070931) (lf 3490073)) (node (node (lf 118209782145159) (lf 16913465468) (lf 118209782145159) (lf 118209782145159)) (lf 103915996946589) (lf 130307497435301) (lf 3342667)) (node (lf 125906229469349) (lf 127007486189767) (lf 132507191861423) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 17046986878) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 123709085573321) (lf 141304358887647)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 105015777091751) (lf 1826911) (lf 3522857)) (node (lf 14698111123) (lf 140200551866551) (lf 130857387704486) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 141303419363537) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 8855446076609906966728) (lf 141304224686305)) (node (node (lf 1286297) (lf 139652339056726) (lf 1286297) (lf 1286297)) (lf 136901614280857) (lf 140202833862863) (lf 3424567)) (node (lf 122058542629006) (lf 811075) (lf 68727060930637) (lf 3309933)) (node (lf 10920688686960707141640) (lf 1679555) (lf 2056403) (lf 16644243480)))) (node (node (node (node (lf 1335431) (lf 11274616867) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 5436465223) (lf 16980598971)) (node (node (lf 7379454317793297612932) (lf 126456051843126) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3959857203) (lf 1540282755446259734) (lf 3211529)) (node (node (lf 10268893319) (lf 139653412798566) (lf 10268893319) (lf 10268893319)) (lf 8389107771) (lf 140752589668560) (lf 3342663)) (node (lf 1859747) (lf 8412634141899923931268) (lf 62129856897103) (lf 3391869))) (node (node (node (lf 13221798021) (lf 15301640227) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 16040714383) (lf 139105000063164)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996995749) (lf 16846119067) (lf 3326235)) (node (lf 153933305790472) (lf 1135011022429913244) (lf 1062975421309026468) (lf 3359063)) (node (lf 6641602578041397330052) (lf 127007083520135) (lf 8855513644349823500462) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 13087604776) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 123709085573265) (lf 1153061709118554302)) (node (node (lf 1466515) (lf 131954818023496) (lf 1466515) (lf 1466515)) (lf 855785096552530070) (lf 69825498701911) (lf 3309867)) (node (lf 6241361947) (lf 17114325175) (lf 893035) (lf 3375461)) (node (lf 127005338443943) (lf 114912455614661) (lf 1085498367919390896) (lf 98966247473176))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 5839151123) (lf 1157564758855909600)) (node (node (lf 1482909) (lf 15772418144) (lf 1482909) (lf 1482909)) (lf 1116994424628740248) (lf 14967070935) (lf 3359035)) (node (lf 237593) (lf 1859779) (lf 110016382146554406048989228) (lf 3375473)) (node (lf 1333091880732491784) (lf 1053962173398220994) (lf 1728691) (lf 10940022812)))) (node (node (node (node (lf 873787397950718084) (lf 12214255651) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 5302181903) (lf 9372081034554964132026)) (node (node (lf 112709673787525) (lf 16644489270) (lf 112709673787525) (lf 112709673787525)) (lf 12550840499) (lf 122060220809366) (lf 3358995)) (node (node (lf 118207768879239) (lf 2031851) (lf 118207768879239) (lf 118207768879239)) (lf 8389107765) (lf 15504023779) (lf 3457353)) (node (lf 29139809902597) (lf 56630687899719) (lf 69826438291535) (lf 3539325))) (node (node (node (lf 4764803079) (lf 1925283) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 62128917192783) (lf 1720444884832075870)) (node (node (lf 114910844559503) (lf 16107724912) (lf 114910844559503) (lf 114910844559503)) (lf 1499191) (lf 68725987057741) (lf 3211559)) (node (lf 101165338640520) (lf 4228341815) (lf 1612349146651181126) (lf 3490135)) (node (lf 30239724216359) (lf 7896134315035445444742) (lf 62129856946257) (lf 117657408552976))) (node (node (node (lf 40133852209159) (lf 125355600674856) (lf 40133852209159) (lf 40133852209159)) (lf 16040452263) (lf 114912724066449) (lf 141304359002361)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 101717107974313) (lf 12913153249393756520526) (lf 3375413)) (node (lf 10537361549) (lf 516157) (lf 1941739) (lf 3539301)) (node (lf 127005875364007) (lf 110514207752328) (lf 1007715) (lf 109961363914776))) (node (node (node (lf 110512261111943) (lf 12080472116) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849681) (lf 1728659) (lf 3227907)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 8254906427) (lf 17114587351) (lf 3408193)) (node (lf 204817) (lf 55530236715013) (lf 132507057823949) (lf 3482023)) (node (lf 101716168335497) (lf 7315529805) (lf 17181909176) (lf 10469531676)))) (node (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14027448519) (lf 1711436586065690684)) (node (node (lf 112711552966797) (lf 13423370312) (lf 112711552966797) (lf 112711552966797)) (lf 6863008549520194945170) (lf 1794139) (lf 3277079)) (node (node (lf 118209782145171) (lf 17047576702) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810909) (lf 1603340847750594628) (lf 3195211)) (node (lf 55528894275589) (lf 56630687883271) (lf 132507192058063) (lf 3441023))) (node (node (node (lf 9597689991) (lf 2031779) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 62127843385361) (lf 14093884496544365527102)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036613654) (lf 12839366271999406604316) (lf 3408169)) (node (lf 10537361555) (lf 8523341871) (lf 13208364209366475784230) (lf 3277149)) (node (lf 56627600613383) (lf 40136939708425) (lf 13577312605488510795824) (lf 131951059927056))) (node (node (node (lf 40134925950981) (lf 131952670539816) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 132506252353737) (lf 141304358969569)) (node (node (lf 1286291) (lf 15772336214) (lf 1286291) (lf 1286291)) (lf 136901614297257) (lf 15101321435) (lf 3506485)) (node (lf 14966841487) (lf 1597507) (lf 1941613) (lf 3457383)) (node (lf 8486285992611741450374) (lf 647235) (lf 811059) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 138550545711156) (lf 92919001325701) (lf 92919001325701)) (lf 132503030800529) (lf 1728709) (lf 3326211)) (node (node (lf 47832447000599) (lf 16644866148) (lf 47832447000599) (lf 47832447000599)) (lf 12685107379) (lf 53332690051153) (lf 3522881)) (node (lf 1335331) (lf 125907840344261) (lf 139104127590605) (lf 3391859)) (node (lf 792726454291169416) (lf 14027432133) (lf 8523849851) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1222496c3970911 0x18ba497c39d099a 0xa5416749318616 0x24d62ff863a9267) (w 0x1d4249bc5d90c75 0x24e63b887518f22 0x1cba49dc4f30929 0x24fe388893d8f36)) (q (w 0x1bac29d85df0579 0x1cdc34386890ebe 0xe5c0de848f0e6a 0x25063cd86e28d0f) (w 0x1d244a1c7910f1d 0x251e12d80ae928b 0x18e24a4c5ed0a8d 0x179c326494b8b1a))) (q (q (w 0x15d4016838e929b 0x11d430686290902 0x25462ed82ba929f 0x1e7c37589538c76) (w 0x1ccc39b86850d12 0x13a426f83ee92ab 0x25662f0848a92af 0x120401680df002d)) (q (w 0x257614682ba92b7 0x125a4afc60b0c51 0x1e6c3cc49618226 0x126a4b2c78d12c7) (w 0x1dc24b3c4e1074a 0x16ec30e89699286 0xa6c14c814a92d7 0x25be32b895e92db)))) (q (q (q (w 0x14da4b8c2e50bf1 0x1e4437b49738a2a 0x25de3c5871e92eb 0x1d1a4bcc60b0c59) (w 0x1df42f1497b8f36 0xb9c430477d8d1a 0x195c2f942e385c6 0x1b6e3c386da92fb)) (q (w 0x25fe3af87770e69 0xb4a4c0c9410dad 0xd3c1674983869e 0x25ee4bd872e930b) (w 0x1d2a4c3c68d0dad 0x25d436c474b8e9a 0x129417c813c92eb 0x1a0c36c82a8827b))) (q (q (w 0x12961d5849885f3 0x18da4c4c4e5092d 0x2636244898b8bb2 0x12024c7c6890f45) (w 0xba443e499186fa 0x18aa171c2e31092 0xeb424d49938c16 0x265e19e863a932b)) (q (w 0x1bd24ccc2e50bf5 0x1e2c355499b8f36 0x26763cd878c8d57 0x1fc24cfc69d0209) (w 0x1fca4d0c80905d2 0x1b8c15c49a381d6 0x269e22f8510934b 0x1d644d4c79b0edd))))) (q (q (q (q (w 0x26b607588669357 0x18c24d7c0eb10f9 0x19f435049b18aea 0x1a8634486b08cfb) (w 0x170a358c0eb1101 0x1d1439249b39272 0x26d610583e30d9e 0x26324dbc0e1002d)) (q (w 0x1b4220bc4170836 0x122220dc20b0d02 0x13dc4b046d1926e 0x263607389a292c3) (w 0x268e1eb83ff07b1 0x1b624dcc2290439 0x22ec00b49bb8f22 0xeb424c48bb907e))) (q (q (w 0xd1e1a3821c937b 0x17d24cdc99b0f31 0x17bc24c49bf8cae 0x6240c582009383) (w 0x27162af86309387 0x1d624e3c4e50935 0x272e3a789c98f36 0xb424e6c6050c75)) (q (w 0x272c29d49cf8bde 0x274e30684b093a3 0x143a367c6cf0415 0xba447949d589d6) (w 0x26a43cc49d790aa 0x18f44ecc5c11353 0x27764d4863893b7 0x122a4efc14302c5)))) (q (q (q (w 0xb4440c49e1926e 0x5a4f1c18b031a 0x230c44d81150216 0x279e36d879293cb) (w 0x13dc46a49e9854e 0x27b63c3879293d7 0xaac4f7c9e70c41 0x26de07889b693e3)) (q (w 0x5a4f9c4b90c41 0x27d64ad847701da 0xdac07480dd002d 0x27e60ba87fc93ef) (w 0x185a4fdc473092d 0x86410b84a90c86 0x27f64a0878c8c87 0x13dc4b085e70ca9))) (q (q (w 0x18844fe82b893ff 0x1f42500c5ff067a 0x219a501c7cf05b6 0x280e50182e105ce) (w 0x1f1a502c33d0571 0x1e4435f4a0782ea 0xa940f48a098db2 0x13ea505c19904da)) (q (w 0x58421384ab8956 0x62c4fb4a0d82d2 0xe0c29649f7809e 0x284630a85f0941f) (w 0xa92509c68b0f2d 0xc7c25c8a1593de 0xdac4fa8a06942f 0x5a50cc04f0316)))))) (q (q (q (q (q (w 0x120424b802d0196 0x1da250dc4730952 0x1da62cd83e312ee 0x256a4bbc19103d1) (w 0x62c1b583b708e6 0xbac2fc495b809e 0x1b4250fc1e3143b 0x1a14344879f0e6e)) (q (w 0x133c15c86e70dd6 0xdc42404685867a 0x1b463c387328d13 0x288624487338f3e) (w 0x1a142ed85e1132e 0x1e1c38a4685899e 0x1bb4509861e9447 0x2896305864c9427))) (q (q (w 0x1b9e3cf87870dcd 0x1e9a513c63b0572 0x1e1433b4a2980ca 0x1622515c0050d9a) (w 0x28b6294852d0466 0x1b02194c3290439 0xc8c1944a2f8f0e 0x1a0c3c786208647)) (q (w 0x25164a286208653 0x1c82518c28d0549 0x175c2904a338f0a 0x28de2678488946b) (w 0x14a251cc1430961 0xa3415c4a3b8afe 0x28fe04d80bc947b 0xc96192832b0439)))) (q (q (q (w 0xd4a520c1990a45 0x290e0b481630606 0x17c233fc6810cfd 0x1d2c28146818532) (w 0x291649e878c8e97 0x1bac523c74d0e6d 0x292e03e83da9493 0x872526c19903d1)) (q (w 0xcf451e4a4f8532 0x294e30685f094a3 0x188252ac5ff0c41 0x7cc0ee4a578f1a) (w 0x184c10e41f38496 0x292652482bc8c27 0x296607f828d091e 0x1c6252dc5690c3d))) (q (q (w 0xf2c36287198e9a 0x9b421e8a5d83da 0x29862dc861e94bf 0x12354c68b0d51) (w 0x269233bc6790cee 0x5040b246798d1a 0x269623c8a108d1b 0xf22508c02f035d)) (q (w 0x106c3b64a6380ce 0x29961fd861c8edb 0x62c0eb8a4f059d 0x29a614a82b494cf) (w 0x1bb2363c68b0d8d 0x73c10e46ed8d16 0x1b8634586e094d7 0xf0a515ca2b0415))))) (q (q (q (q (w 0x1b341054a6d887a 0x29be2ef82b88d9b 0xf8a538c5d70a3d 0xc8410e47218e42) (w 0x1ddc3ba4321864e 0x240432b8902864f 0x195c32e89228eeb 0x24ac331892494e7)) (q (w 0x13c451c4a7394e6 0x1e443524a758c22 0x1d443894a778db2 0x29ee1368a4c94f3) (w 0x1bfc2e1868b0ef5 0x29f6012808e8d17 0xa7a38bc7770e2d 0x11043da40d781ae))) (q (q (w 0xb6c5344a7f887a 0x2a0616d893294d3 0x18ea541c5810a55 0x19c40024a858bb6) (w 0x24f436b46718ce6 0x2a1e3bb86c28ce7 0xa34524ca490919 0x3d42474a8981fe)) (q (w 0x184e2ae86129517 0x193a546c14307dd 0x62c0f94a8f8c16 0x166c19c876c83e7) (w 0x166e31b863b048e 0x17e23b6c17b1431 0x178415e4a1985b6 0xe342964a91891a)))) (q (q (q (w 0x2a5633685f29527 0x1cbe371872f1521 0x7aa548c34f0ca9 0xdac4fa4a978332) (w 0x18824fac04f0316 0x1e3c1538a998bb6 0x302341c6830db2 0x19c54b478f84fa)) (q (w 0x214c26788649537 0x11dc14d85f0953b 0x2a8617085f8953f 0x1af2551c47907dd) (w 0x1b8e3718aa58f36 0x17e23b6c9f70ed9 0x5d440549f785d2 0x2aa617485fa954f))) (q (q (w 0x1872555c0cd02c5 0x94c0b44aad8ac2 0xc7430f4aaf84aa 0x190c2f84ab18ad2) (w 0x5840b480d70926 0x140a249c2170226 0x954057497b92f6 0x2ace398848c815f)) (q (w 0x1b0c30f87770f29 0xc5c5058a7b0bb6 0xb9c2fc46c38ac2 0xcbc1088332956b) (w 0x18dc4d485bc865f 0x158429588e88667 0x1e6c3c6861f0abe 0x21c407f83170e5e))))))) (q (q (q (q (q (q (w 0x2ade3ed888b11ae 0x17d255cc981054d 0x10ac5464abb85b6 0xdac4ab816902ca) (w 0x2af62728508951b 0x2a341f2845b076e 0x1f142fc82eb0596 0xcd40b78177101a)) (q (w 0x1b043c386f906ba 0xdac46a806703da 0xc5c150891f009e 0x24ac432826d0256) (w 0x6ba360c1b5124a 0x14a429680250b06 0x96229837f07b6 0x1b0401283831459))) (q (q (w 0x6d443286c31206 0x249448f85410316 0x199449582a10cd2 0x1b062f9876d11ee) (w 0xaf255fc6d7054d 0xeac47380ff1572 0x19944958317036a 0xa342f9876d11ee)) (q (w 0x2b0636081d31136 0x24ac561c317054d 0x17cc3b688f70cca 0x1b040e9889b051a) (w 0xec45518496958b 0x3d407f88e712ae 0x1b643c886e5057a 0x247c1b581b5158a)))) (q (q (q (w 0x226c146876d11ee 0x27ea551c6c103a6 0xaf407a8ac789ca 0x1b641db87910dca) (w 0x2b045518ac507ca 0x1b040e9889b051a 0x23dc027836b036a 0x101429546c18eda)) (q (w 0xeda551c52d0db3 0xdac1f280250926 0xba417086650542 0x284429540258bf2) (w 0x94249c589145a 0x95412986c31206 0xba40ee8865041a 0x62c0da85f905c2))) (q (q (w 0x1994495891f009e 0x1fac1508669124a 0x1db447b85410d82 0x107c28440258be6) (w 0x5bc4fa880c8d83 0x944408ab50fd6 0x28462af85bc804b 0x1004560c08107b5)) (q (w 0xdfc2968529035e 0x2b144ff83b6958b 0x1b0c474849307ca 0xdac0c581b510e2) (w 0x78c47a88ef009e 0x8341298ab511e2 0x13c0c58aa103ba 0x78c32b85430a82))))) (q (q (q (q (w 0x9432f876d0cba 0x27d43ff44938be6 0x197c24987db02de 0x124e3b685f3004a) (w 0x124c361c9d70bf1 0x1db42f980250cbe 0x17640c88ab693af 0xc5c1468a89054a)) (q (w 0x1cbc3cd86d710e2 0x222c46b87db01fe 0xe440da89d712e2 0x23d432e88f10a82) (w 0x124c42a81d30cae 0x1db42f980250cbe 0x1cbe0b787fe8a83 0xeac1d8865f12b6))) (q (q (w 0x1db42f980250a82 0x150436187da8a83 0x17cc012865f0eda 0x1e6c3a740258926) (w 0x46c0a2816a8927 0x4441674145868a 0x177c290454185c2 0x17324adc2a90d87)) (q (w 0x7b24ebc5d30802 0x27742de49f580ce 0x14dc2eb863e93bb 0x27fe2ee85368c7f) (w 0x10fc1e54a89891a 0x2b1605380c2956f 0x1e62564c58d0c6d 0x276431b44938926)))) (q (q (q (w 0x2b2e3c3879e93b3 0x17d24c7c98f1269 0x145c2a44acd8cd2 0x27b64f68752959f) (w 0x138424a4ad18c3e 0x11e426d849495a7 0x2b5e23d849895ab 0x52a56cc4730931)) (q (w 0x1843da4adb88ea 0x13ac328406180ce 0x2b7e1b8852e95bb 0x14e430f899d0eb1) (w 0xb424cec5150ac2 0x16c2570c04d009e 0x16644da4ae38852 0x177429d4ae58b2e))) (q (q (w 0x26de1b589b695cf 0x2ba62de89ab0a6d 0x1dca575c5170a8d 0x1d742de8aed8f0e) (w 0x2bc63b785c095df 0x2bbe2b08aef0a71 0x2672579c043026d 0x2bba4cec5ff0b1a)) (q (w 0x16f2577c5150b1a 0x175c29b4af59272 0x2be6229851095ef 0x1e623a9c7870ea5) (w 0x157c3154799930e 0x2b2e565875c930f 0x255a4ecc5ff13b1 0x1d7a4abc86b10f2)))))) (q (q (q (q (q (w 0x1134287475f8eee 0x2bf608c89e295f7 0x1d6257fc4db0a15 0x158430f4759954a) (w 0x1d563bb8754954b 0x1c52580c023026d 0x29c12e471595da 0x2c0e573848c95db)) (q (w 0x233a582c1410611 0x26e2583c8e1072e 0x1142a4424d849a 0x2c262c689d89373) (w 0x2c2e30e89690b85 0x282586c5e50c9d 0x19fc0024b0f8812 0x2c4626d849a8cff))) (q (q (w 0xb42589c5ff1615 0x11840614b1583b6 0x2c661cb853c962f 0xd1a58dc0a702d1) (w 0x95c1664347869a 0xd36305834d0c9e 0xa54499825305a1 0x170438a83ca963b)) (q (w 0x14e258fc43f0b1a 0xebc1ec4b218a2a 0x6d419a82d29647 0x2c9e2c685bc964b) (w 0x2ca6136826b0f7d 0x170a37fc7010dfd 0x11940624701887e 0xe5c28a853a9657)))) (q (q (q (w 0x2cbe2fe862e965b 0x2cc63d3826f0fc9 0xd3614a834d0645 0x17c239bc98f0e6d) (w 0x2b2c31e498f8bfa 0x1d763c3875c9667 0x2bf23c3c43f0f4d 0xdfc2944afd856e)) (q (w 0x145c2a24b358aee 0x2ce62ff8638966f 0x2cee44c831b0fe9 0x2cf6486831b1005) (w 0x28ce1f18a330e09 0x2cfe14a81111309 0x184c10e83490ca1 0x251e21789469683))) (q (q (w 0xa7a057c047015d 0x157430b429f831a 0x16ce2ac85b28abb 0xed22d7c5590b5d) (w 0xdac1dc43b586d6 0x14661b785188773 0xe3a1dbc36b076d 0x62c0ee438f86d2)) (q (w 0x7860c581e083bb 0x16c20efc18b03bd 0x155c2c345b18ab2 0x16262ab85888b0f) (w 0x6c20d7c189035d 0x6240d941b18312 0x35e18380d68367 0x93216cc2d9167d))))) (q (q (q (q (w 0x1564571424d8312 0x15ce2a78572860f 0x15ba2b8c54f0ae1 0x60c0e2456f8a9e) (w 0x7260c181c8838b 0xdea0e3c183038d 0xd8c1d0437b86c2 0xe8e1b183a28743)) (q (w 0x6821bcc36106f1 0x211c4f241a18302 0x279616f85f88c2f 0x253a571c6650bed) (w 0x135420b494f87da 0xfb61f68a1a882f 0x1250dc55115c9 0x19d4002467b8cf6))) (q (q (w 0x19d634b80c8800b 0x32234bc6990191 0x1b2410540c98d36 0x82e365820a8d33) (w 0x922113c6d3044d 0x1bbc17d42498daa 0xbee37882fa8d37 0xf8a364c71d07c5)) (q (w 0x1c8c1f146cb8e3e 0x1b5639283e28da7 0x10721f1c72707c5 0x1dfc2f1441d8e52) (w 0x1bc63c185e28ddf 0x19d22f1c7810bc5 0x1e6c34d46758f36 0x10763cd841c8d37)))) (q (q (q (w 0x1bba34bc7910d2d 0x1ddc11346ef8f22 0x9263bb8248844f 0x322353c74d0d4d) (w 0x1e2434c40c98e9a 0x1b263c486c88d33 0x1238ec78b0e79 0x1e2c10540058f16)) (q (w 0x1b2e3c586ca8417 0x1ae235ac7850d69 0x1e1438246b98f0a 0x1c2e3c2870a8e0b) (w 0x1a42369c76b0da5 0x1d1435646918e8a 0x1c1e3a287068d5b 0x1d02386c7450e19))) (q (q (w 0x1d1433d471f8e8a 0x1b563a286d48cf7 0x1a4a357c6f30d5d 0xdb400b46938de6) (w 0xda61b4801686db 0x5a379c81d002d 0xdac00b435f86be 0xdbe1b7801686d7)) (q (w 0x5a1f3c3e7002d 0x22ac00b4723909e 0x1c9e44f80168e4b 0x5a394c8bf002d) (w 0x22dc00b473d9186 0x1d1645180168e83 0x5a3a6c885002d 0x1f5400b476b915e)))))))) (q (q (q (q (q (q (q (w 0x1dfe45380168eef 0x5a3c0c86b002d 0x541f740178ff2 0x1e0e41083ee802b) (w 0xfba005c00b07dd 0x20dc3c140118022 0x14660c7851887df 0x1bca06bc18d01ad)) (q (w 0x207c1af417f82fe 0xdbe0c7836e86bf 0x1c92379c8110e45 0x209439347239062) (w 0x1c9e42187288e4b 0x1d02394c8470e79 0x20a43a2473d9076 0x1d1640c874c8e83))) (q (q (w 0x1dda3a6c8330ed5 0x20b43bf476b8f96 0x1dfe40a87808eef 0xb4a00bc7ef002d) (w 0xfa44a7478194ce 0x1e160cc895a8f07 0x1e2618a83171015 0x1e2e148828f1455)) (q (w 0x1e4615582a7032e 0x22ea3cdc38307b5 0x245c0058011002a 0x45408588ba8fab) (w 0x1d4c36182a48ff3 0x187c3cb87930dc2 0x152240ec1990ac2 0x1bb415d482183a6)))) (q (q (q (w 0x18b2427c7a5106f 0x22162c3886b846e 0x1c0613885610e01 0x227e436839710e9) (w 0x123c23783990ced 0x163443a48a38916 0xc6c3f948a790f6 0x221431448ab862e)) (q (w 0x22be2408405110b 0x148245bc1d30a8d 0x175c45fc6dd0eaa 0x15840cc881d054a) (w 0xad240ec81d0bb6 0x6fc51548c38056 0x182c328494f8372 0x28ae2c585bc92b7))) (q (q (w 0x19da533c1b503d1 0x132c4e64ae581ee 0x10dc21d83e2939b 0x2cfe2b185ba886f) (w 0x2c825a1c5e70931 0xa5c5824b45837a 0x162c263864c852f 0x153c2a885bc968f)) (q (w 0x60c0c081e89693 0x13bc23c8a389697 0x1d9c2b94b4d8c1a 0xa4c15d45738daa) (w 0x18b207bc0f7169f 0x2940b44b518c1e 0x2d56052836896a7 0xd7a5abc1bd0a75))))) (q (q (q (q (w 0xf525acc0e101e2 0xe9449d4b5b8752 0x2d7e2c6853696bb 0x176c15c4b618a2a) (w 0x2d960dd82bc96c7 0x247c00580110e51 0x29404c80ba96cf 0x25e04b80c496d3)) (q (w 0x265207dc0fb15c9 0x258c4a949958246 0x2b962b0851e92a7 0xd841b388a9117a) (w 0x155430f891896d7 0x17fc5524b6d8a9e 0x26f609189bc96df 0x18825b8c4f50935))) (q (q (w 0x90431c4b738c06 0x1d942b8423f847e 0x1caa2b8c54f0d92 0x19fc384472b8d92) (w 0xd2c5764b7586f2 0x2dde32c8a2495db 0x27ea5bcc34f12b5 0x154c2904b7b824a)) (q (w 0x2dfe1878b7296fb 0x2c825c0c03b0a75 0x2e025c1c241047a 0xcd415c4b818072) (w 0x2e1e28a851e970b 0x14925c4c06703d5 0x18da5c5c3f907fa 0x18ea5c6c5550aa2)))) (q (q (q (w 0x2e025c7c3390c0e 0x19c1e54b918a2a 0x2df62a78b7c9727 0xda2538ca710c3d) (w 0x75c16a4b95805e 0x540088722972f 0x16c0f74b998016 0x11cc2524b9b8336)) (q (w 0x2e560c48b94973b 0x2e7e1c884c70935 0x10c25d0c6070c71 0x2a4228859f0762) (w 0x1d9c2b7443189ea 0x75c2a34ba38daa 0x443a04ba58b42 0x237e46f80150016))) (q (q (w 0x2e9e37a89630c75 0x2ea61d681270931 0x2eae1c884730939 0x18ba5c7cb8f1369) (w 0x25044a94bad8c1e 0x2ebe1bb83c892a7 0x147a5d8c1bd03d5 0xfcc30e89ed93da)) (q (w 0x105429d4bb38ad6 0x2ed60de8515168a 0x18da5dbc3a50929 0x11543ea4bb98b16) (w 0xdc41e44bbb8892 0x2efe0088b94977b 0x167432685e50a8d 0x17942a24bc18cba)))))) (q (q (q (q (q (w 0x2f042ce876d0c9a 0x1bb43b14bc18cba 0x134426586d49787 0x19e633c86bc8997) (w 0x2d9e48f801516cd 0x18f25e2c65d0be5 0x13dc4604bc78f4a 0x264e32b89929793)) (q (w 0x119a5e5c4290ca9 0x62415a4bcd883e 0x17ac2a442b5831a 0xecc24c4bcf893a) (w 0x1cf25e9c12317a3 0x2f5648980150022 0x2f5e37a89410575 0x12521c0c38107b5))) (q (q (w 0xf625ecc3a509ea 0xcf44a94bdb80e2 0x151412b81dc92a7 0x118c1ec4bdd8a92) (w 0x156c28c4bdf80e2 0x2f8e12c85ae97c3 0x16f24c3c30b130d 0xc9c2908b2103ca)) (q (w 0x2f9e23d836c97cb 0x18da5f4c1230e51 0x15ec4af4beb8bfe 0x2fbe05380c097db) (w 0xd443274bf184ee 0x198c2fb4bf38b4a 0x2fde05280ba97eb 0x16c25fcc6630be5)))) (q (q (q (w 0x15ac28f4bfb8846 0x1ae40e34bfd86e6 0x10141c74bff8d9a 0xe8601e83a09803) (w 0x300e19d81c10571 0x19ec07d81c30579 0x2272602c6cf0d9a 0x301e1b183610786)) (q (w 0x1252604c3ff0fa9 0x942a34c0b89da 0x30363198545004b 0xee2607c3170c3d) (w 0xc142ae4c118852 0x1a7c08246458c8a 0x304e07a82d28d3f 0x25ae2c685ff12d5))) (q (q (w 0xcca60ac6ef0f39 0x17da199c58d0bfe 0x17fc4ee4c178cbe 0x15d431449dd8ac2) (w 0x306e1cb8b1e9833 0x26e24c4c1131311 0x176424549b98086 0x15844f68622983b)) (q (w 0x46424b49ed862e 0x17fc194879c983f 0x4644e784989843 0x309602286f29847) (w 0xdb2613c65d0bf5 0x109c1dc4c2980ea 0x11ec615c499092e 0x30be0878136985b))))) (q (q (q (q (w 0xe5429b4c3180da 0x163431e43958b1e 0x30d608b81369867 0x14f261bc0410de5) (w 0x2b9c4964c399356 0x15e40d5852a9877 0x15143b68546987b 0x310628b852a987f)) (q (w 0x2b3a621c5170a51 0xd343164c4583b6 0x30fa1a6c60b0cae 0x164c31b4c478a2e) (w 0x3e407e867e9893 0x312e39083e31146 0x164c1c984170839 0x14da20bc963127a))) (q (q (w 0x3136247841d92fe 0x14ea572c51515c9 0xeac1e94c4f92fe 0x314e4d485ba98a3) (w 0x120262ac4730901 0x18c60d4c578706 0x24f44e48a8898b3 0x316e38883ca9513)) (q (w 0x2b6262ecacb0c71 0x14542904c5f824e 0x318e22f850e98c3 0x17c2632c0ff0919) (w 0xc5c40e4c678a2e 0x31ae016848098d3 0x12b463580cd06bd 0x133c19e895498db)))) (q (q (q (w 0x3fc32b88c118df 0x31c61b1836518ca 0x1e341ae8a610c71 0x1bbc3be86f70f3a) (w 0xd9c1b2828d062e 0x5a2530c33d0bfe 0x11942864c7384b6 0x31de1d3854498eb)) (q (w 0x11cc4b04c798b52 0xc5c3be8a5698f7 0x1df61b38365051a 0x1232360c4e10d81) (w 0xd7a52bc36506c6 0x113463ec0150016 0x320633089d498ff 0x2902641c42502d1))) (q (q (w 0x6ba642c36706c2 0xd8c5ab4c878466 0x116463f4c8986ce 0x322e1d583d698ff) (w 0x32362d184f90ca5 0xd7a647c93d18c9 0x1ce2648c0cd01da 0x32440a54837906e)) (q (w 0x31ac2f3862d0602 0x1fda180c35f0cca 0x3a43e94c9382ea 0xd7c18088a502f6) (w 0x230e17388c28603 0xc025f9c60b17e5 0x2292180c8b918da 0x113c2874c9582f6))))))) (q (q (q (q (q (q (w 0x32663708756992f 0x326e24b84270931 0x256a649cc931149 0x3341804c9d8cae) (w 0x1b743aa85228603 0x32860bd87d2993f 0x14da648cc911925 0x22cc63f4c938b16)) (q (w 0x328e2ff899698ff 0x14224c4c4731311 0x329653088b518fe 0x328a653c2e710d2) (w 0x230460ac5ff182a 0xd9c1b284c709d6 0x197c2f94ca9851a 0x329c656c8c11957))) (q (q (w 0x329e17388691952 0x16344a58acb0a6d 0x17e2654c36706c6 0xc0445e8c91194e) (w 0x329e4418c6d1172 0x32be3af87a11945 0x17ca658cc851099 0xcf431c4cb38cd2)) (q (w 0x32de2198508996b 0x2dac3a887710b86 0x32e645e88a90ac2 0x4fc1af81ad1525) (w 0x1bfc1ae831b0fee 0x120c0944cbb867a 0x4fc3a1816909ae 0xc6418787f70416)))) (q (q (q (w 0x206c1ef835d0636 0xc0445e83e11162 0x4a66538c9109fa 0x3fc44e83ab1141) (w 0x250451782bf13ea 0x94c09486f50df2 0x151c0da81dd04aa 0x265c31c858b0b2a)) (q (w 0x145c5ee8cbb0f4a 0xb94426826d1972 0x32946548869115a 0x32cc45a85f9067a) (w 0x31b46488ca70fa6 0x22e418088bd0bfe 0x3fc24841299106 0x1b4427288a107bf))) (q (q (w 0xd941b18ca30f3e 0x124626383e1917a 0x329c3e98c910252 0xf7a094c3011106) (w 0x2282180c36506c6 0xa342f143df89ca 0x135e2ff836706ca 0x22e464881291959)) (q (w 0x2dac647874e8253 0x31b623984948bc7 0x323e24a804d092d 0x32bc6444c9188e6) (w 0x2f22652c4c71792 0xd9c1b2828d182a 0x25c44344bc9898e 0x32944268bc9182b))))) (q (q (q (q (w 0x2ccc29b4bc99922 0x22d4460858d067a 0x17cc652c6630cae 0x220c263836706c6) (w 0x32b619e8ca8994f 0x32961b383631949 0x32445e48ca71179 0x16c25e4c1291106)) (q (w 0x15242a281d9085a 0x108423c8010994f 0xf644d184990936 0x2f4a657c0430096) (w 0x15d42954cbb8bd6 0x15240258ad8997b 0x2f2445683b31976 0x12c24c4bc98252))) (q (q (w 0x147c49c85ba9977 0x21346348868997f 0x1f4a660c2e9156a 0xd8c4548cc10bc6) (w 0x6ba2f1c8bd06ca 0x14a42968cc38b06 0x17c425680110712 0x1f4c1748ab501ae)) (q (w 0x311c2d4864102f6 0x22cc2fc85e30a2e 0x228409480071106 0x195c65588a51792) (w 0x12b62f98bc5116a 0x21a226bc4d710d1 0x2ad417488a91962 0x3fc2c587d3188e)))) (q (q (q (w 0x1e8c19e89550c7a 0x17e43988a470ea2 0xd8c658ca37099e 0x124465c4cc586ca) (w 0x2fec1ec449184da 0x2b3c4dc854503b2 0x1f4c42684910a2e 0xebc2fc8ab505ca)) (q (w 0x3192663c8b51182 0x1f4c03383c9127e 0xd8c17282e7109a 0x22742fc836106ca) (w 0x22d45308869198e 0x22943328669117a 0x12b42f988c1198a 0x2f2445081291106))) (q (q (w 0x22d42ff8cac8253 0x199433488c1117a 0x22b42f984ad8cbe 0x2f8c3284cad914a) (w 0x1bb45024cc58c9a 0x14fc2ed8cc98ec6 0xd9c1b1858d1952 0x32b229fc33d037a)) (q (w 0x3222654c8830252 0xd8c6324cad8ebe 0x133c6514ccb86ca 0x333e4fb8ca0999b) (w 0x2b0a668c28d054d 0x2ad44348ac3851a 0x10f46034cd3917a 0x195c6694cd5913a)))))) (q (q (q (q (q (w 0x332c51b87d31182 0x1d8c3b086e1148e 0x17cc667884d1912 0x228409488ad1952) (w 0x220c1b283631792 0x2f2623989908253 0x12be30784af0295 0x323a654c44907b5)) (q (w 0x13944ca4cd78bce 0x33662298508932b 0x31fa094c1291171 0x4463e4c7f8022) (w 0x11344598c7e98fb 0x31f64598c7c98ff 0x14b266dc2390b11 0x13a42844cdd8a2e))) (q (q (w 0x137430884b099bf 0x338e26f8c7c99c3 0x18a23bec5ff0ef9 0xffc20084810bce) (w 0x31f423a89d299cb 0x298445a49d399ca 0x199433488c1117a 0x21a42888a618cbe)) (q (w 0x3fc41b4ce7956a 0xcf41ef828d0602 0x220c3e984eb1182 0xf844604301898e) (w 0x131c288865f0cca 0x56a1efcce70fa6 0x9b45ff43e18136 0xc458881b04d2)))) (q (q (q (w 0x206e18c8a5a8007 0x220c45c83df0a11 0x20de19e82ba87bf 0x296e07f88b1851a) (w 0x17025ffc5f31171 0x2302673c271087e 0x135c460477d8efa 0x1c6423a8ce116b2)) (q (w 0x220c1b08363078a 0xf7c21980670252 0x2d6623c8c8e89af 0x2284632893f0789) (w 0xd8c03384d716b2 0x10cc441836106ca 0x298428543c587be 0x22e444180eb10d2))) (q (q (w 0xf1644e83c50fa6 0x17cc5308ab510d1 0x331c1e78bdc89af 0x14fc24888ad145a) (w 0x17e432f88c105d6 0x22d426b87d30be6 0x220c45983c508be 0x18640f183df1172)) (q (w 0x6d42a688ac878b 0x1b1c4e481ed1912 0x1941e3871b0e22 0x22d444e87b304de) (w 0x111c2278423083e 0xd8c1e28c7d18fe 0xf7c219888306c2 0x22b45678b6a878b))))) (q (q (q (q (w 0x27240f68c89036a 0x1c4c38886c70ea2 0x9bc03283c70e36 0x107c45a889d0f66) (w 0x31f463f8447089e 0x1864219836106c6 0x17942f584b0879f 0xf7c1e78129078a)) (q (w 0x179444243c59106 0x6d44568acf0a9a 0x1b1c4e481ed1912 0x1941e3871b0e22) (w 0x22d444e87b304de 0x111c2278423083e 0xd841b18c7d18fe 0x274a1e7c6650866))) (q (q (w 0x4a444183cf07d6 0xf1445e866507be 0x108467143c59172 0x30521e2c3df078a) (w 0x22e44418bff14c2 0x301a1e2c3c5109a 0xf3e29b87610e32 0xb94174830110d1)) (q (w 0x2daa180c8b90bee 0x32244568c4319ca 0x1c4c38887511392 0xc044268065078e) (w 0x10cc441836106c6 0x114c44e840107fe 0x116c3d98459116a 0xc0628583df078a)))) (q (q (q (w 0x12b44568c431971 0xc04332850504e2 0x100422d88b50f66 0xf7c1e283ff08b2) (w 0x17da180c8b91106 0x9b42e043c585ce 0x14fc65888ac878f 0xd8c2fc82e9109a)) (q (w 0x19b463887d306ca 0xc0445285b50c66 0x21321efc8830be6 0x26e41af449184da) (w 0x12041ed802b01a2 0x283c6218a2d0802 0x145c2da88b30706 0x230432b85f90bc6))) (q (q (w 0x34644185f307be 0x3352256c3170549 0x229439a871701a2 0xd941b184890602) (w 0x1cd4656884c89af 0xd941b18489199e 0x22b418088a51106 0x334c3e944d789ae)) (q (w 0x1d843708a471996 0x333c4268c890ec6 0x23042f986571106 0x14fe18088a507be) (w 0x34629f80d11159 0x1bfc1ae833502c9 0x21a418b8c070e36 0x17e41748491156a))))))))) (q (q (q (q (q (q (q (q (w 0x332c52b87d301ea 0x135c26388bd0252 0xc04452889d087a 0xf7c460865701a2) (w 0xf0a1efc8830be6 0x10f41ef87350e2e 0xd841b180d1113a 0x3252068c301114a)) (q (w 0x1b8415343df8602 0x301c26bc71b0923 0x2ad4434828d062e 0x14fe44183df0fa6) (w 0x220c2f1c28d157d 0x11cc62b493f862e 0x14fc06888a113a7 0x22a46608ca08a7f))) (q (q (w 0xc0445285f90a7e 0x229455a8ca08a7f 0x34c4fd4a578602 0xd7c1f684ed0be2) (w 0xe141d68c7d0a32 0xf645ae837d0706 0xbac044847307b6 0x10cc459881f0256)) (q (w 0x17e433684410f66 0x10f444e80d11142 0xc0430c88a50a7e 0x34e52b85f30b6a) (w 0x6f449f89c90a75 0x34c3e989f7109a 0xd8c4568a5710d2 0x3282069c88306ce)))) (q (q (q (w 0x34c1d583d9010e 0x110421e87b3113a 0xc04452853f0866 0x2f1a069c0d11142) (w 0x11ec252435f8dda 0x2f74657854887db 0x1d3c64245198756 0x22a407a84c712a6)) (q (w 0x17ac28b84a5092a 0x2ad442688690a32 0xeac1ef87d313ee 0x195c46088831166) (w 0x22842f980d3117a 0x131c652453f81a2 0x22b423984950f67 0x34c45e85f30a7e))) (q (q (w 0x22ce06888a11106 0x31f430687b30961 0x2f2423988b3074a 0x2284094853f115a) (w 0x17cc06988bd01a2 0x16341e740d19106 0x2812094c36706c6 0x17042ed82630006)) (q (w 0x220c19e86391742 0xc0466788a48007 0x1f4c07287f6879f 0x2904434817b02ea) (w 0xd9c1b083cf109a 0xc2c58c471152 0x1c444b187190ef2 0x1c4c3a8871b0dda))))) (q (q (q (q (w 0x10f409488ad180e 0x34418088a5113a 0x34c45e86571182 0x19743be40038be6) (w 0x12e407387f681a3 0x220c55a886901a2 0x198c45e8301114a 0xe2f98003116a)) (q (w 0x312068c1bd0d09 0x39622e80d38136 0xe00183df0fa5 0x22e2180c65917e5) (w 0xe9c1ec40038006 0xf7e1dc8494879f 0x125a29fc33505a9 0x4644fd468588f2))) (q (q (w 0x1ece2f585288efb 0x220e2968c870a51 0xb8445c489d8bd6 0x17e445c48a98006) (w 0xd3c16a48a99152 0x22ce33389b0915b 0x182c2ba86590c51 0x10c0228c22927f)) (q (w 0xd9c1b18b5e92a7 0x26c635c81c886cf 0xf5252bc231035d 0xd2414b43d580fa) (w 0x125c1d98be6852f 0x14045134a618936 0x280619e85ff1402 0xf8a55fc2510b61)))) (q (q (q (w 0x26d25aec3fd0942 0x6ba5afc3410686 0x14a41178b6b805e 0x17ea5f3c52b178f) (w 0xc945d64bf385be 0x543b54bad843a 0x2ffe3f1800b0022 0x52a555c0cb1555)) (q (w 0x114c008414b8606 0xd1c5474303888e 0x8dc17e821c980f 0x2f5211bc62d0c52) (w 0xa7a5eac9130016 0xa9a156c0cf055a 0x11e4605478b8f16 0x52e0a581629817))) (q (q (w 0x27ce2ff831f13e5 0x264260ac1190935 0x2d940d04c238bd6 0x1b3433d86b50206) (w 0x88c31146b58d9e 0x96c21785ae98e3 0xc7463882a498fb 0x2d2a638c9431376)) (q (w 0x21141368a050dc6 0x60c334865f1072 0x133c4f04c7f830a 0x5ec4154c87867a) (w 0xb9c3e48c7f1913 0xb9440782db102e 0x6040c284ac98ff 0x325637a835c895b)))))) (q (q (q (q (q (w 0xe5c596897f091d 0x32961368b4a9943 0x14e2656c391091d 0x46424c4caf8eb2) (w 0x6040c18b889963 0x2bae0eb8aea9713 0x122a65cc4650185 0x148c417498b9316)) (q (w 0x6041ed83710706 0x3fc15e4187830e 0x33060d58a82905f 0x283a663c17b0f91) (w 0x16745474ccb8bd6 0x2cce5998538999f 0x18e263fcc7f0be5 0x335619e8cd38dce))) (q (q (w 0x338632a85e70939 0x18da63fcc7f0bf1 0x20f2671c5ff099e 0x10a41db4c7f98fe) (w 0x12b2675c54719d3 0x33b663f88131376 0x33be63f84ad1025 0x1522678cceb1041)) (q (w 0x61a679c1d5075e 0x14c3d5883908c6 0x7ac135826d1046 0x6040c18b4b1712) (w 0x12b436e87550d7e 0x203c6768c7f1026 0x205a0c3c83d05be 0x6140c18187105e)))) (q (q (q (w 0x20e20c3cced0dca 0x203c5e2826b994a 0x2944422883d05d2 0x1f2435f8c7f1026) (w 0x33b43728817030e 0xb8441e44ad8306 0x61e0c387c9095a 0x17e2256c4010a51)) (q (w 0x30320c3c83d030e 0xc2c4e247ab8b3a 0x27161708ae2905f 0x2104652c6650be5) (w 0x2e244114cf5830e 0x133c1cb8a589047 0x2e2667a8c8894b3 0x60c50282f90dc9))) (q (q (w 0x31fc4098181030a 0x33d4550881699eb 0x195c4228b890f92 0x61e0c388410be6) (w 0x14425c4c2731589 0x18143774cf58842 0x33e61fa84c299ef 0x20f267dc2991609)) (q (w 0xdc46214187830e 0x5fc5d4882299fb 0x31ac07380df0f92 0x1afc50b88170fda) (w 0xc5c67685ff1402 0x1974420882b108a 0x6140c186630cd2 0x61c41384730302))))) (q (q (q (q (w 0x5fe2f98c7f1026 0x32cc1748cc71055 0x5fe0bf880f0bf2 0x17cc0c2c6651911) (w 0x9aa0c3ccef1082 0x61c36e8a8702fe 0x33b40c28840830f 0x204c0c18a510dca)) (q (w 0x279440b85f318fe 0x32220c1c187101e 0x17cc0c188450cbe 0xc5407387ec8307) (w 0x31fc40981810556 0x1b745438b4a8303 0xba4407826d0302 0x20e40c187c90bf2))) (q (q (w 0x4341f6417f82fe 0x60e02981ea8303 0x20f20c2cacb1591 0x22a43e9417f82fe) (w 0x9ae2048cda830f 0x2d721f6c659199d 0x3461647c98a9e 0x15ce2a785728fa7)) (q (w 0xd323f6c3f51765 0x135420b434d85b6 0xa1c1068288882f 0xa2632b8978850f) (w 0x1f0220bc435082d 0x22ea407c8610112 0x2b5a409c86100ee 0x145452048178196)))) (q (q (q (w 0x209e00a8bbe9047 0x1860308a290fad 0x20ae14686e10551 0x2e0c123867903d1) (w 0x1afa33ccb45037a 0xbe60cc828d05f2 0x7c1df83fb06f1 0x20ac3ab85230a42)) (q (w 0x1b3c38382f903d6 0x19e428a81bd0a76 0x2d142a88199051a 0x11c437842f982fe) (w 0x1c141bc44718c12 0x19e61fd86098e42 0xbe433c847116e9 0x14841df83fb0442))) (q (q (w 0xc41587570a46 0x2d142a88bb5056e 0x14ec0f5803703d2 0xde0bf8515037a) (w 0x7aa1dfc19f0551 0x2892238c1bf00aa 0x198463a46798cb6 0x1c1e23085108de3)) (q (w 0xe5c23780f90919 0x20e664f82a89057 0x14da41eca6f0a71 0x211628a8841872e) (w 0x2fea454c0ff025d 0x23ec5cc425184a2 0x28a601a81c492f3 0x1362520c0f90915))))))) (q (q (q (q (q (q (w 0x1232537c6cb0e86 0x2f0c15e4ad7872e 0xa4c15e4b4b965a 0x13c43ea4b5d8202) (w 0x19042f84b7589f2 0x2e662b0896a9707 0x280212ec58b04b9 0x142a5d9c28d062e)) (q (w 0x195c5124bb599ea 0x8f412285c0977f 0x31262ec8c48985b 0x15ca63ac7510f09) (w 0x31fe2dd85c10442 0xcf41468bd706b9 0xae401c810697af 0x11424d40398576))) (q (q (w 0x15944da41078082 0x5fc291852107f6 0x327e1d58ad49913 0x18da1eac38507a9) (w 0xe8a663c60509a6 0x13544da470f8e1e 0xd72667c17f09a6 0x2a66dc7970dfe)) (q (w 0x2de2676c45b089e 0x5fc2cd4cef8cb6 0x286e0bf8a1a8b37 0x253a3c8c17f0f21) (w 0x5fc338494f82fe 0x160bf80048ce3 0x19da33fc17f0cfd 0x5fc33d467782fe)))) (q (q (q (w 0x1b3e0bf86ce8cf7 0x1b3220dc17f0835 0x5fc34c46cd82fe 0x82e0bf820a8d33) (w 0x2e3a451c17f1145 0x5fc4da4b8f82fe 0x3ee0bf80fa936b 0x312a602c17f1809)) (q (w 0x5fc5af4c4b82fe 0x1e2e0bf878a96bf 0x1bca0bfc17f0d69 0xe141eb46b581be) (w 0x19ec35d81c699eb 0x1cfe369873e8d77 0xe6c29d4cf999f2 0xeac165854a8737))) (q (q (w 0x6644294cff973a 0x33fc2fc4d0191b2 0x8cc11485ce99ff 0x14542c68b328b9f) (w 0x1b3435c81c49667 0x341621e89da9a07 0x18f2683c43d0b81 0x443bb4d09899e)) (q (w 0x342e47780150016 0x28f2686c67f07c5 0x7042cc834319a6 0x11ec08f84969a1f) (w 0x344e0cc82a89a23 0x1f5a68ac5e90c51 0x29aa3c3c7e50f0e 0x36456d4a6b8316))))) (q (q (q (q (w 0x1b2439d84be81b3 0x267e002899e8e77 0x2b6e10682170659 0x345e0ea83b30a91) (w 0x346626684c90e41 0xb4c16781cb149d 0x100428441cb85be 0x7a4517879e949f)) (q (w 0x17fc2c681bd0c72 0xa3407f82ba9a37 0x347e0cc81ee9a3b 0x34862a3804f0a89) (w 0x4da691c55b0ab2 0x6f451e4d258196 0x4040818d0c9a4f 0x34a62ff894a9a1b))) (q (q (w 0x2b7a695c58d13b9 0x11cc1ef4adf8322 0x2eac29e4d2d9922 0x34be2b489b49757) (w 0x1de2698c5df1081 0x89417c474b8e96 0xa3469382a50682 0x1af44e489411376)) (q (w 0x66435f87510a42 0x34ce0f482258a2a 0xa9269ac3970785 0xa3469bc1ef1412) (w 0x19fc3874d398332 0xb541c88a8a8e1f 0x34ee2b085bc9517 0x2dae2958b6b0a51)))) (q (q (q (w 0x84e2ad85570426 0x122a69ec46f0ddd 0x12c5794d3f8202 0x133c637848e95e7) (w 0x38c06d836a9a83 0x156c2ac88b69a87 0x35162398c6a916f 0x252a4e7c9cf092d)) (q (w 0x5ec3f14d47867e 0x258c49b892c9a93 0x25d41ae4d4b927a 0x353e0bd88ee9a9b) (w 0x354619e89e51125 0x34ce0de81991a65 0x30ea6a9c08707b1 0x40c5814c3b872e))) (q (q (w 0xd3c56e4b03873e 0x355603381ee95bb 0x77a609c3351825 0x32ea0fac04303ea) (w 0x272461d4cbb809e 0x13c1dc4d57927a 0x356e2c889b49ab3 0x14aa6aec2e10bed)) (q (w 0x2c822abc55b0aae 0x7726afca4d0eb2 0xbe2691c5471a46 0x272e0cc8c611396) (w 0x156c10c85591a45 0xc7418889ca8433 0x84c47d8561103a 0x23ea4e5c85d10f2)))))) (q (q (q (q (q (w 0x84c43c826d1a66 0xba4173889310ba 0x195c48f85f905c2 0x30fc48386631226) (w 0x15642f9866511de 0x213c31e4d238ab6 0x3fc19e8c6f12b2 0x348c6a44d61899e)) (q (w 0x348e2f9866511de 0x244c5d9865d123d 0x217443c89cb037a 0xb8417482e71126) (w 0x156461f89070bf2 0x348c48d85f30ab6 0x358e3708ac29397 0xcf46948d658f4a))) (q (q (w 0x224c0da8a509acf 0x156c2ac88b70a8e 0x241c6a88d28916f 0x258c3cb86ed116e) (w 0x247c2ff8aa50f1a 0x2ad443c83170cbe 0x272c47786691226 0x35462f98d231236)) (q (w 0x244c6a8881d10b9 0x21e418b85f30cd2 0x246c4e588ef156a 0x27dc10949cb9a46) (w 0x272e55a89cb11f6 0x35044ac8535144d 0xcf46b084cf18de 0x197c6a7453581fe)))) (q (q (q (w 0x1f8e2f989cb0fc6 0x35226a7c4b31435 0x9b469549cb9396 0x86442e833d120e) (w 0x246c16d82e51126 0x1f8c48f85f91a46 0x272c47786691226 0x359c4834d498be6)) (q (w 0x1bb444988b71aa3 0x2a9442e879705be 0x352443c8317103a 0x1f8c48f85ff0bf2) (w 0x19a44898d231236 0x22de2f989cb11de 0xcf4483826d1a35 0xb94449821910ba))) (q (q (w 0x17e4691891b05b6 0x19a448987e3123e 0x6442f989cb11de 0x86645b88fb0aae) (w 0x7c444985471aa1 0x86443c821305be 0x244c45b88fb0aae 0x247c4e588ef0cd2)) (q (w 0x348c48d85f90fc6 0x84e2ad85590be6 0x866635838f0901 0x1d7463081e50a71) (w 0x1d4c5f245578ea2 0x1e343c987951392 0x177442045598a2a 0x1b443ae855b925a))))) (q (q (q (q (w 0x1f8e2678ce30f3e 0x2a942de83551295 0x1d7c4a1876f0f42 0x16342b0875b1392) (w 0x26ac420485d8bfe 0x147c53c83c290f3 0x15942b189b49127 0x25544ac884e916f)) (q (w 0xcf4427c0ff1946 0x23ee5108ac891df 0x1e7c2ee875d1081 0xe5c2c68ac911f6) (w 0x349c4c082a491f7 0x6641524907851a 0x246e66d8aa49227 0x247e694899b06b9))) (q (q (w 0x34724aac0490771 0x3ec36649cb866a 0x288601581ae81f7 0xa9253cc30b054d) (w 0x165c31b4be5851e 0x134c24444d189a2 0x1d9268dc39708da 0x9940f746998d32)) (q (w 0x1cac2224765832a 0x1cae19c8ba0888b 0x1422691c0670799 0x6ec33b4d4988c2) (w 0x9b41ae4d518d9a 0x1804250861c9ac3 0x3e407e867e9ad3 0x180c188861e9ad7)))) (q (q (q (w 0x2b1a6b7c9b51adb 0x17fc5644ac7824a 0xc64134835c9ae3 0x170411085ba9ae7) (w 0x35de13186ce9aeb 0x35e619f83390d9d 0x5a2109c213122d 0x2bdc4a54917815e)) (q (w 0x14e26bec58d1af7 0x16345648d7f8bae 0x360e0de8d569b03 0x2c0a6c2c1030ced) (w 0x91c29c4b038386 0x79415242438486 0x1bb4370835d147a 0x3f409741e58dfe))) (q (q (w 0x10442e04d8780aa 0x13ac67744118832 0x122420a8bea99df 0x15b430f441589aa) (w 0x7bc11e81c89b13 0x17f431b4d8b83d6 0x180c30f4d8d8c5e 0x36462dd89109b1f)) (q (w 0xaaa6c9c26d03d9 0x36226cac313033a 0xc3c6c74d898632 0x26c64d886cc9b2f) (w 0x2c966c08b251865 0x362a6ccc1db0a91 0xc4c1554d8b8d6e 0x8840f74d9b8326)))))))) (q (q (q (q (q (q (q (w 0x36762ca863c8443 0x2f926cfc0a500a1 0x9c52b4be58622 0x6340c582cc804f) (w 0x32608080c8859b 0x151a52bc1010919 0x1641e44da18b3a 0x6f429e40598732)) (q (w 0x19e62d586789b47 0x6ba5a7c101169d 0x84c10e4da58b02 0x1e061098780843b) (w 0xc82192c2130649 0x84c51643218426 0x2a361098a8c945b 0xd1a126c2130499))) (q (q (w 0x84c19143478426 0x2d061098b408647 0x42005c2130015 0x84c00a40118426) (w 0xd36109834c802b 0x146211bc213046d 0x84c60345198426 0xc0e1098302980f)) (q (w 0x33b25d6c2131759 0x84c4134ced8426 0x72e10981ca904f 0x1dfa109c21314d5) (w 0x9b42e14a6b8016 0x36a619d86ce9b4f 0x1d125afcb5f14dd 0x2bb26d5c00b002a)))) (q (q (q (w 0x36b60eb82770b42 0x2d9a6d7c0150e4d 0x29aa6d8c453088e 0x14aa535c0150022) (w 0x1bca6d9c1a50af2 0x8726dac00b002a 0x52c0b44db786a2 0x188a056c10f015a)) (q (w 0x176c1524db9862e 0x2c0088dae9b77 0xc3418986ce9b5f 0x36fe18d87f09b7b) (w 0x12326ddcdbb0c41 0x14542914dc18732 0x371663e81689b87 0x8726e0c1031b81))) (q (q (w 0x87213dc27504f6 0x25ca6e3c34b068a 0x2ac0284dc98b16 0x4400b40ab839a) (w 0x18c20e6c00b002a 0xc8c316422f845e 0x13c427c8d0a9b97 0xc4c0ce82a49b9b)) (q (w 0x3746131835c9b9f 0x36aa6dac0111b69 0x32c3bf4dab8022 0x46c09087769ba7) (w 0x375e2ca86389bab 0x7fa6ecc5d71295 0x199c57d4ddb8b92 0x371c346821c95f7))))) (q (q (q (q (w 0x8fe11f835c8d1b 0x31ca6eec5950b79 0x20842a383070696 0x377e1ab82aa98e7) (w 0x22ea6f0c3f50785 0x15226f1c1210236 0xc1c2a34ceb99d6 0x379e0d28a829bcb)) (q (w 0x22ea6f4c9691549 0x37b60848deb821e 0x1f526f7c5a10a8d 0xa5a6f8c44f08b6) (w 0x319214bc21d0c26 0x13a43ea4df3989e 0x2bee2748afa9beb 0x221431484010a19))) (q (q (w 0x37de305865b09d6 0x2bda5b4c06f16d1 0x160410e4df98b1a 0x37f608487449bf7) (w 0x1ca2617c073185d 0x2c0c33f4dff80e6 0x1622497c92f07c6 0x14b4700c52b080a)) (q (w 0x38162c585469c07 0x9cc0fe4e078c72 0x25fc42241cf839e 0x10f42b0889292ff) (w 0x2da613c8b689127 0x24be49e89c9125d 0x38262c881c10a71 0x1aea697c5671a5d)))) (q (q (q (w 0x1e8c31f4e0b985a 0x122439a8a470ebe 0x18fe1ce84d50b2e 0x38362bb837f0a61) (w 0x383e26e84e70fa9 0x384610e82131bdd 0x1bb43af8d310575 0x34c656b87390e6a)) (q (w 0x32745df83350b16 0x8fe19f823e9c27 0x4ba70ac2631bb9 0x152a70bc0fd00ae) (w 0xe5c5b04e198b16 0x38760bb87c09c37 0x387e0b48c7d0ca9 0x72a710c4530fa9))) (q (q (w 0x43c6fe4e239b8e 0x43c08487289bfb 0x25fe4bf892c9c4b 0x782570cae106d5) (w 0x78610282010496 0x389e08d81210e4d 0x16341cb8a8918b5 0x1a6634c856e98b7)) (q (w 0x25ee21e897b1259 0xe5c49685d70839 0xd2c16a441d91f6 0x38ae22c85109c53) (w 0x2b32716c4dd0fa9 0x1d6c5964e2f85d2 0x38ce275850a9c63 0x346271ac34f0a81)))))) (q (q (q (q (q (w 0x62c0fe4e378d72 0x17b42a64e398312 0x38ee5658c328a9b 0x170270cc3911c31) (w 0x1a2c1ae4e3d8882 0x1c5638a85ba8d17 0xa9c15483130341 0x33de67b879c9c7f)) (q (w 0x2342720c1770885 0x36a2721c8f315f2 0xd445474da9866e 0x37bc10e4e458b56) (w 0x371c16a85ed0532 0x391e1838c469bdf 0x1072724c2711835 0x9a4681441d8b1a))) (q (q (w 0x18b2725c339067e 0x1f2c3058e4d864a 0x2ee65dc8c3e9c9f 0x290a728ca470911) (w 0x290e2d6842d085e 0x394e12d8a0d159d 0x39562d8825704b2 0x256a72bc5df0a6d)) (q (w 0x193e305864f085a 0x2f7272aca431ca9 0x95c5674ce999d2 0x1e1272cc5b1076e) (w 0x152a3c2c2ab105e 0x2c1410e482f8b3e 0x3976216868c9cb7 0x16c2729c1d71ca5)))) (q (q (q (w 0x394e6e38e531cba 0x283253bca77025d 0x36942964e5d84b6 0x6b42964da58a52) (w 0x12c2a44e5f870e 0x270e04589c29cc3 0x258c6c04825904a 0x37942a44d819392)) (q (w 0x399605480bc9cc7 0x5a40b084df12d9 0xb540eb8e5a9ccf 0x87472e85489cb7) (w 0x397614c82c31292 0x145c5b586251cb6 0x2c00887249cb7 0xe9c4174e69802a))) (q (q (w 0x28ee1bf8a3a905f 0x18c4735c57d0439 0x18b42f2860f174a 0x2b1613b8ac49cdb) (w 0x152c6f78121076d 0x2bee19281d715f6 0xaa263bc59f18ed 0x33ec10e4e6f950a)) (q (w 0x2dd65ba8b7899f7 0x6ba035c17d00d5 0x8a42954e71800e 0x18343174e7396d6) (w 0x18dc19c8a1a9ceb 0xd246db4e778c76 0x3461cb80d09b6f 0xc9419585a115f5))))) (q (q (q (q (w 0x2e5e6e38b9695f7 0x39e62f285fd1771 0xa9273dc7710b79 0x22fe185855f117e) (w 0x31822d7c5af151d 0x93c1414af595ea 0x3992127c0c5017a 0x2fec10e85b10132)) (q (w 0x39f66e387809ccb 0x39f46e385ed1cb9 0x2e342498b7c9cbb 0x39fe08881368927) (w 0x19ec6de4e8185c2 0x29ec3718a3c9d07 0x37ea371c33b036e 0x37345bc4dfb8c1e))) (q (q (w 0x16046e38cfa96f3 0x15fc3144cfb8c5e 0xd4e10883529b9b 0x35e2742c4f11b69) (w 0x311c3ef4e878daa 0x30ca744c58b0b1a 0x3a366938e8b8dce 0x28a747ce55188d)) (q (w 0x2a1c12481e70162 0x16540db8a510dd2 0x19ec33b8dbd0d2a 0xc92051c33d04da) (w 0x2212058c62d1c8a 0x37ec31841e78802 0x16ba124c3250c5a 0xbf419645af8c9e)))) (q (q (q (w 0x79e0f3862885fb 0x3962196c1d71c51 0x2bac16a85ad0242 0xeda34ac1d70696) (w 0x16c42a3854503b6 0x16041178a829bf7 0x2d2443c8904845f 0x2d2243cc5510aa6)) (q (w 0x369a4d4cb8d1352 0x164c5784b499272 0x2baa714c435082e 0x163c6ad4e598b56) (w 0x4446e28a909ab7 0x26c2054a91869e 0x37162bf837f08ae 0xa92716ce2d0a15))) (q (q (w 0x39745cb4e918326 0x8be28b822f0492 0x25325cbcd4d0555 0xc9c6d34e5d8b52) (w 0x26ec54282a69d27 0xd7437a86f712c6 0xcf46a682a69d2b 0x1b445d4e97851a)) (q (w 0x7d612581f49d33 0x318a125c1111bf9 0x61c4cf4dfd8cd2 0x1c3e1b1870e933f) (w 0xa5a064c2930191 0x33bc5bc42938642 0x2b600680ac852f 0x34ba190c5a91485))))))) (q (q (q (q (q (q (w 0x153c45b4a438a9e 0x2de62a88d5a916f 0x166a01bc199006d 0x2df4644459b971a) (w 0x32623780c89913 0x33ea056c3eb0159 0x19e411b4cfb864a 0x19c454467992b6)) (q (w 0x256e2638dfc9153 0x34be47880d11211 0x18b4318860f1cd5 0xb7c3e8460f864a) (w 0x32ac3f54d5b85d2 0x6d472a85469cd7 0x18cc4588a5101ea 0x26046934e558a2e))) (q (q (w 0x272454380369d37 0x31ce0e98c72806f 0x37d274ec5e905a9 0x10942d84df589be) (w 0x14405583d90a96 0x1c3a028c3af03aa 0x1a32055c5930b1a 0x14ea212cdc71636)) (q (w 0x50c0b2470f9786 0x39be4dd8e6e9637 0x39ba74fc1970551 0x39be35f86bd12c6) (w 0x2ed47164ea18332 0x38b6479865b1c86 0x390e0ba817b0f8d 0x3fc6f985df1491)))) (q (q (q (w 0xebc0ec8ace9be7 0x16941f78b4083b3 0x169632b8a250b46 0x3a8e28b85a91819) (w 0x3a9628584591be9 0x37d42864ea78a22 0x3aae19386e89d53 0x300a4a5cd7f1295)) (q (w 0xd7e19e859906be 0x106a756c5871759 0x142a757c26904c6 0x111c66f4eb189be) (w 0x145c5e38c4099bf 0xb5419a863c978f 0x15242a585ed0b16 0x28dc245839101ea))) (q (q (w 0x3106267893d12c6 0x872759c1210e51 0x211a5a8c32316a2 0x36860c5818f1b42) (w 0x4400a800b06dd 0x3ade2f2862c9d6b 0x233a75cc0f51161 0x23ca75dc7e50116)) (q (w 0x2fe441f4ebd97f2 0x3b065fc87e69d7f 0x269c75e4ec382f6 0x5ec75e4ec39d86) (w 0x3af67608ec30cce 0x39b2761c5f311a1 0x36b43074afb95f6 0x20226d6c7b90ffe))))) (q (q (q (q (w 0x5bc6d685f315f6 0x36b62418afb82ee 0x36b4331866711e5 0x1d443c24dad82f6) (w 0x36b23c2c1991376 0x36b67608ebf1d7a 0x36b444b82eb17e9 0x36b60cf878a97eb)) (q (w 0x31d2736cd950556 0x32944784c759376 0x32944744ebd9242 0x1b446564ec191fe) (w 0x18f4219879f07b2 0x16544d84cad93b6 0xd5c7508a7b195a 0x32b6136830d0626))) (q (q (w 0x122c4c5846f0155 0x1b5c49e8963091e 0x4b402d8cad0556 0x6641dd805300aa) (w 0x3a844dd8dde8157 0x9b405581ef0d7e 0x31d473d40ab8332 0xa4434b879c995b)) (q (w 0x19fc31c813b08de 0x18bc1f185fd0d5e 0x1a5e656855f0ac6 0x31d41d1846f1565) (w 0x36f445b870d0cf6 0xc341ab86970b2a 0x32b21d1c26d0616 0xce419f8635116e)))) (q (q (q (w 0x16c1d1469784da 0x1560b78055025a 0xaa445b85db1bad 0x1af44dd8c7512c6) (w 0xc3402a81ef0d7e 0x134c26a8697172e 0x23b445288f70156 0x9b41dd8533194a)) (q (w 0x131c05540558332 0x24a43e084610a12 0x14cc02a891511e6 0x33bc479405582ee) (w 0x3b0402a805b92fa 0x199476140559d7a 0x329447b40ab918e 0xddc33d8dbd1bae))) (q (q (w 0x177c14883570a46 0x32145be8d870bb6 0x258c35382a90556 0x1af436289bb0ea2) (w 0x2ac03381ef0d7e 0x333a1d1c26d0332 0x1abe31d86979bae 0x158c2ed828f06ae)) (q (w 0x258c6cd82a90556 0x1afc35e89bb18ea 0x2344494806703de 0x6641d189151172) (w 0x3af402a805b04da 0x329442a40559d82 0x21c21d1c86100b7 0xe8c02a887d194a)))))) (q (q (q (q (q (w 0xa2202acbf502f6 0x20b43ff8e45064a 0x33944ab470d8cae 0x2ace33285110a16) (w 0x2ffa01ac0350391 0xf6c73a83a706fa 0x32b4219855f07b2 0x1adc01a4cad93b6)) (q (w 0x32b412280358416 0xc4c1ab8ea114f6 0x1f84299830b061a 0x3222656c05304da) (w 0x31042ee846d1892 0x2a1c3aa8a7b036a 0x1b7419c833f12c6 0x6641558b970dae))) (q (q (w 0x7ba5cbc4cf04da 0x2e5c1ab8cad1d42 0x61c4be87eb099e 0x7ba624c26d0332) (w 0x3a842ca8a7b006a 0xc3418983571a0a 0x66429984cf172e 0x195c058403584da)) (q (w 0xd43f580b18c16 0x31243eb81750f8e 0xd63f087cb030e 0xd601a8ca50fb5) (w 0x1f925cbc60d1109 0x1f3c3e687dd006a 0xd65fa80550fce 0x2b8c02ac17b1115)))) (q (q (q (w 0xd444b87d105d6 0x283c0158da4806b 0x312628b8bf58706 0x1a525dec3911779) (w 0x17d4124822f058a 0x151c5418e52845f 0x7bc07a81b50322 0x1a9435f812f13ea)) (q (w 0x33f2162c0670a2e 0x121c21283c90b02 0x4bc07a8e6f098e 0x7bc36286a70e32) (w 0x396c3c045f580ce 0x2a4c34acdc71baa 0xd5c2fa81911506 0x20b428b84830616))) (q (q (w 0x5bc3ff81770f72 0x189c34a45f591ee 0x6442958a831526 0xb144dd85f50556) (w 0x222c41687ff045e 0x120c136816f0a2e 0x3af40b78ca50e1a 0x5ec62480ab17f2)) (q (w 0x2f1c45940ab806a 0x17f434b422f8aea 0x8341e58cfb0872 0x3d47378e7d090e) (w 0xaac097830d06ae 0x258c35387191b36 0x1afc35e86c51376 0xb16136806703de))))) (q (q (q (q (w 0x20fc73e80ed1bc5 0x17d62278508890f 0x14bc1c48df50faa 0x121c2c0832b1cea) (w 0x33bc49482c50322 0x5dc0b787c11012 0x3124468822f1242 0x245428b817b11e6)) (q (w 0xbcc44b883f1172 0xe8a055c0350156 0x21c2055c0ab02f6 0x21f4652822f82f6) (w 0x394a055c0ab058b 0x39e407a8cfb041a 0x120c3f584cf1316 0x1f6c623858b0f96))) (q (q (w 0x195c72743a3994a 0x5d43e383a31cb2 0x17043b7893d12c6 0x311c136843d0b16) (w 0x1f5c5fc87db0fca 0x1f343e88bf5194a 0xd428b80ab0fce 0x2ae0388d9e806b)) (q (w 0xe8e0ed83af0242 0x2a4a243c5a10ba5 0x21ac4af452f8056 0x62c16845a18c16) (w 0xebc0554695831a 0x1a5473e40ab83b6 0x13a405481688d2f 0x1c3628b8a0e8d8b)))) (q (q (q (w 0x2a40b484210185 0x5ec4f288f28f03 0x2fca435c055006a 0xcb418348b38cca) (w 0x3adc2f485471042 0x22122f4c1d30c5a 0x14342f2851708b6 0x2fba410ccef18e6)) (q (w 0x2024192809b04e6 0x20846fa845b02de 0x17a62f481770f82 0x13f424189a715f5) (w 0x17a2410c8b3107e 0x17a64598cef107e 0x20224c5c1d319e1 0x378c0768a8382de))) (q (q (w 0x17a645988210bd2 0x142410c4390b75 0x37c07688bb1026 0x22cc54188b303c6) (w 0x11d41d38e2080a3 0x20c63583d707b6 0x22cc0288de3070a 0x17b45c48dfa80a3)) (q (w 0x109416a86c50a0a 0x22ec5b4806f1b8e 0x20fc0e980df01da 0x120c54186670cb6) (w 0x204e45981770f82 0x378c4c585eb18d5 0x120c02888130242 0x17a445986670cb6)))))))))) (q (q (q (q (q (q (w 0x144652889680a3 0x2a4a028c03510d6 0x2a2a0d4c5170352 0xcd42c5854b1292) (w 0x31042ec89370c6e 0x17a64b1893d099e 0x183c13f8465090d 0x36f473644878cce)) (q (w 0xcfc1ab8e6c8c6f 0xf8c2b188209027 0xffc1c74821998e 0xa446eb8e8290d7) (w 0xaac15483570bb6 0x196c27586789167 0xcd458246798c16 0x874192835d0c4a))) (q (q (w 0xa2c15182690492 0x38fc0d0852b039e 0x19c445986b30322 0x145c6f3851b03c6) (w 0x73e355813a8343 0xb52124c4df0961 0xa9a355c3470532 0x27943f346b3851e)) (q (w 0xd601a80510fa2 0x1461c1846107b5 0x161a459c0df0efd 0x8745d6814107c2) (w 0x6820a0c27904e6 0x7540a088bb018e 0x6440768201040a 0x245415382a90616)))) (q (q (q (w 0x329441f84871242 0x329417787c11012 0x1bb44dd86f50f4a 0x22c40b786e51282) (w 0x14c14682b70006 0x18c01a80ff025e 0x3fc097805700ba 0x250445841a1806a)) (q (w 0x3fc0d082ef8d46 0x379456741a1806a 0x7fc13981410a2e 0x7540ff827f0283) (w 0x64407680df0eee 0x20b415382a90616 0x1b943dc87ff1376 0xa34458817b02de))) (q (q (w 0x3fc09780530c66 0x3fc097806304e7 0xd407f81a105de 0x20fc33c89288343) (w 0x23da1f0cca505df 0x1ffc479882d0162 0x23ca058c16f02f6 0xf84058448782f6)) (q (w 0xa220d0c1a10163 0x161e0bd88f714f2 0x14241ed837d1be9 0x329446887c108c2) (w 0x4bc02981a104e6 0x2c401a80ff02ee 0x22c41f084868163 0x3fc05886a31282))))) (q (q (q (q (w 0x22c41f08587006a 0x1a9435189bb1282 0xd414680ff0162 0x344c47f40b1858a) (w 0x1a9c45488d11892 0xa3437286eb1376 0x22c417741a190c2 0x17e424380ff0342)) (q (w 0x2c401a82b705d6 0xbac571822e8343 0x2c40d0887d056e 0x9a474b40b1806a) (w 0x2c43f341a18626 0xefc3398a3684e7 0x9142a586bb0722 0x29445a78103036a))) (q (q (w 0xadc00185331162 0x9162c5833d051a 0x19ea162c5f304e5 0xefc64381030202) (w 0x1b9437589bb148e 0x68436787dd048a 0x18f430385951d12 0xadc0018997126e)) (q (w 0xcf4267828d0fc2 0xefc705424583c6 0x14cc21e8e8f0fba 0xbbe3f287db0006) (w 0xc540c881410f8d 0x1f2c15382a90616 0xbbc3eb80890c66 0x2d3c07a8103036a)))) (q (q (q (w 0x1b8419388b114a2 0x9143d287a10dda 0xadc241817d0f4e 0xcf43ed8633051a) (w 0x1b720a0c1e30fca 0x10dc68988b71d26 0x164c0d0841b0fba 0x18f430385951d12)) (q (w 0xadc0018997139a 0x68619e828d0fc2 0x344c07a8e8f0fb9 0x1e9437686e11162) (w 0x1f940a087cd0342 0xadc24182c50cc6 0x133c31987cf051a 0xd41398ca50fb6))) (q (q (w 0x393450340358162 0x195c30587cb1c8a 0x32943ed80350fd6 0x381a01ac0b104e6) (w 0xb52058c5e50bfa 0x541b441418bde 0xe341c483ef0022 0xd8c1b284888343)) (q (w 0x9ce0028d8a848b 0x1834162c4751471 0xd8e07f8c8685df 0xd960cc819302fd) (w 0x31bc1f0c6e713c1 0x10de267833d1162 0xadc001828d06c9 0x121e0bd88f686cb)))))) (q (q (q (w 0x161e269846d0915 0x6440cc870d0fb9 0x19e62378d3e8ce7 0xd0e1a181b71479) (w 0x399a4c5c1a10fb9 0x1cc09b49e1814a 0x120428b838e94f3 0x12bc16084750be2)) (q (w 0x58c0b4845b1be2 0x12be45d80a50a12 0x2742408dc70281 0x37d422d80bd080e) (w 0x30c4052806d095e 0x20fc07381730f82 0x37445d81db0ff2 0x39c40483bb01d2))) (q (w 0x5cc05587c0895f 0x20243fc88bb11a2 0x3a407388f3095e 0x1dda055c03501ba) (w 0x257c0dd01d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,9187550532427432124542),(19,98967322140813),(26,1139537711398584407),(27,8621046651157975999391358970568708),(28,767606847874518221259964350482),(40,1031448023216038024),(42,123157516566553),(44,12101455965657785245703),(45,1139547606197469224),(48,900803498021822473),(53,79792683087188193097859076),(75,7674768869353539567749),(81,11601929382710443779676135716488170385249289682948),(85,76473708716117986554675287),(86,999912927199961223),(87,113260906021007),(88,14094443002825301549118),(100,1932092072588951571),(104,38387195238940657974698025),(105,7674768869354344947848),(107,100067639189659),(108,116010960257179),(114,8892253978219175354504),(123,1396149973036507155),(125,2150098843603716468584700197396484),(131,122060220211335),(148,7379269648765816537155),(158,155039394127890),(160,950363987262095510),(162,999901933895573646),(165,67103426629301357362954382),(191,28317776298909169624835092882556359134184931999748),(192,1040449724912705683),(193,1333140808999944228),(194,13245334269153927553118),(195,548888),(208,125908712800453),(212,127008962322565),(215,810742502202318980),(216,1026919682362613892),(217,1026919682631049348),(226,10846928735012546469894),(227,10847144907794660253702),(228,10847144912193109417990),(229,75262642858011976906588310),(230,981897982155915292),(231,1769964135472398363),(236,1040457421494280327),(238,819750800968704134),(239,1035923583082487942),(240,69520023849408354581545094),(242,130868507639794965915516969),(243,9445872513900076630225),(249,833265998501306502),(250,126455716831369),(261,1769972931565568044),(265,1040433780048076967),(268,125358420099272),(270,102266259734690),(272,10920963408737201324040),(274,89767428043307229095829545),(275,128452353101016640017170444),(279,123157382332441),(283,9445872513896787853474),(287,14094753694022032130095),(289,1612345298024652847),(290,188022797295683),(292,1126023616599310490),(293,84122774044726),(294,105015844151461),(295,72543223797123918272233608),(296,1144046262788169905),(302,7010555477762455486575),(309,138554573168781),(313,49183504813245866964854251157456994308),(317,1085469776657326242),(323,131953274978448),(324,140204713124028),(329,9408654724793481052317),(331,9445881522746182525024),(335,837769598330101906),(342,102266998014131),(346,103366442524835),(354,137453853434013),(358,104465954168995),(364,140200014946457),(369,101715093651496),(375,139103120875677),(380,886396201694690895436865437737),(381,126941712344346214680379418),(382,860291444757594268),(384,140204713058479),(385,1013429776953188487),(387,1144046262788087982),(400,1076487318427582614),(401,1139514621721690274),(402,1139514621251829917),(403,3481969),(404,1878069772278267964),(406,1040432131183337622),(407,138551150149788),(409,38388006967749042118574128),(417,11437553313092724973609),(419,1148522920622260386),(422,9408979025199076122786),(425,1144019320927797421),(431,4685936917164583174191),(433,115465033918153988346667033),(434,421967749017621098016838501415330152333316),(435,1612358493171146819),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(444,1459208065542299652),(445,1459221259950268420),(448,936861435924906117),(455,1026932878649892996),(458,13208377720165357969481),(461,13208332681418627137543),(464,12027664488512367419431),(465,1040442027123286151),(474,1035945575865450695),(475,963883583378350214),(476,1035941177416278150),(479,1387164214124494853),(482,140754199945369),(483,1657386792661942313),(487,1040445877025054856),(490,936859236700397701),(495,69521425950599287018160262),(496,103374632023873477340020758),(497,15053020595190753755202),(499,923326993851793540),(502,1148557009375518910),(503,119860593524899),(520,1657386791655301168),(522,115465033918169381509677135),(523,15237582624165011775561),(525,1842030525603495980),(526,38387564200847579160395849),(530,67102135271651103778979985),(536,1085494518219399313),(539,4685909891718528278550),(546,2271892347914856037619194541916176),(568,10920936384940078211079),(579,139653010145305),(584,238048294379570),(585,572015983326904356),(594,1040449725517078678),(597,9371954918370892693659),(598,1031448573509214404),(599,123155571064928),(613,122408425186410819356295234),(616,14093884496543895789647),(619,180873689735218),(652,8523413693780588937384),(663,15369781381),(666,38387896242242555199545369),(671,824256599484973119),(672,1121500773102272665),(678,1071983718196207782),(683,8539926918379562255679575762018345),(684,115154353777909426801123369),(685,108211478923908318638039113),(686,1144052860663316666),(695,13429734148748914294828),(696,307042983687519092713074475052),(697,307042076661112988414421516332),(707,1540300897656692758),(708,1135039063399170220),(717,945824577910313307724025806892),(720,140754603188397),(722,631425893781198603771828601004),(727,77380661434356521609183406),(728,1144046262788145326),(729,1144045712428351662),(743,1085498366040055973),(753,226503422304309),(756,124830114095222515898785879),(762,123709957988497),(772,262470492037476336092465086468),(775,9445872508947844579485),(777,1148555905367113890),(779,9371635123209427206198),(795,1000348642941862232041174974470),(799,4685936913318104653886),(801,1157563659545469103),(802,1157563659545428159),(807,1153061709319626942),(824,1751936540138848260),(825,69822882358438749249249304),(826,15237379927543069720595),(827,1787965337157812228),(828,1540282755446136851),(829,1823994134176776196),(830,3318039),(831,1842008532686258180),(832,1126024165750956215),(833,1878069770264739893),(834,122060489285782),(835,31133308234815862091358230),(836,1720389),(837,4169450593402741030960),(838,67102135280663800927461526),(840,3318025),(841,3350793),(842,101167352012950),(843,1040432681274671254),(844,277331515939669825596911108140),(845,124826092160020613624643610),(847,14757638466543202484230),(848,3514653),(851,3514649),(852,3547417),(853,77075920906969478210011286),(854,3318043),(855,519972560624360835845645331322873953337388),(856,139648245415988),(857,169328817692725),(858,756691058054692904),(860,3252519),(861,252559716987521837668862312452),(864,123709488226503),(865,1603340847750209572),(866,1013423728363749521),(867,3547433),(868,14352044320389790793794),(869,14499618272979467206722),(870,1783483730447679532),(871,1819512527466643500),(872,3449175),(873,14794766178158820032578),(874,14942340130748496445506),(876,1031448573240713380),(877,3449141),(880,3547445),(881,4169419054460850004009),(883,3137847),(886,3547447),(887,1878068121400131634),(888,1148550411231936657),(889,756685010740740136),(895,3547457),(896,13577366650332836864017),(898,3252549),(899,140752589496465),(901,3252551),(902,127008962584740),(903,1400676115538296870),(906,1481746407194722384),(907,3481929),(908,3514697),(910,3219805),(911,3318109),(912,14610298737421724516418),(913,1026900988382969956),(914,900800198816596040),(915,1134987379439861884),(916,1143994578694602878),(917,210015244632123),(919,123155772080153),(921,3137879),(923,1544804499565822014),(925,262472305979671133941301526556),(926,1080944183911415920),(927,12876304794493026664514),(928,963850593599782998),(930,819735405523927094),(933,1661881595122647120),(934,1035908187637710950),(936,3416421),(937,3449189),(938,3481957),(940,2941225),(942,3449191),(943,3481959),(946,1333121018059104264),(948,2271904730338006202848682145497134),(949,684627416702812184),(950,13356032097),(954,9482747975546707083364),(955,1008886589873487968),(958,122060220588185),(959,810728206269186100),(960,7637807827212045525128),(961,1153060609002791112),(962,15385737618073372237865),(963,8855337958878606925848),(964,138548934582325),(965,6247244621162532862840330510188548),(967,8892267487367984693388),(968,6247244621162532862840330510475270),(972,3137845),(973,125908041670792),(981,1148554810352263394),(985,129757741736132),(996,15053034108739421585474),(1001,1035946125218201747),(1002,136354073264332),(1009,38388006954235494054682697),(1014,4612235513113841639501),(1020,1116993323170717828),(1031,1117003217700716560),(1033,762609451505731657291058814982),(1035,14430027923),(1037,1711436586065731629),(1038,4612194980714644938793),(1040,4549872033103966266778950729439387015143039042),(1041,13134545706772720951337),(1042,828755251108716616),(1043,981897982156251301),(1045,12618036865012607426579),(1047,1085494517682479270),(1051,1396185707164614678),(1052,3726683693039764258852),(1054,108210298332287599078989862),(1056,13208364209366475923529),(1058,13208364209366677250121),(1063,38388006882169101574660121),(1070,13245334270803194994789),(1077,1026935627428962436),(1084,8486011239493997764656),(1089,8449626707038980866180),(1090,9445872513900076630220),(1097,309519165702432890982991708228),(1102,8449559153044570308740),(1103,8486403092793753395252),(1105,983027757818548728225922727940),(1107,8855473082259450224692),(1108,10330568534580795875353),(1109,98966516506685),(1110,1148518522240155798),(1111,77380587633869428358938834),(1112,1396185707164639254),(1113,810734253583138868),(1115,279807395833728110513388732462),(1117,136349240836228),(1119,71635828136344082803212324),(1121,9187325324955051303045),(1135,981902380337037398),(1143,4686035996358532849689),(1149,38387896287281850478157897),(1155,31132127521588059002183716),(1161,11363649245956354228265),(1163,8191282214715092287632),(1165,37783433377473434231472176),(1167,38388006967746290587762736),(1174,12618036868861838114889),(1175,4605248180335926218953484603356482119204487172),(1176,139105000063037),(1177,855785096552554646),(1178,1720444885033271358),(1179,1720444882952806462),(1180,3023205),(1181,1148536116574019782),(1182,3383639),(1183,140204713058533),(1184,3383607),(1185,3416445),(1186,1589839396126556220),(1187,131401304367238),(1188,130857387319462),(1189,945894393560868001294238335014),(1190,1153061708313116883),(1191,2150190453584585897409895756611588),(1192,1396183508611162134),(1193,7932928714642126086279),(1194,1035941177416278159),(1195,1013432525396541492),(1196,1540282755446104086),(1197,1121528813467541599),(1198,1396149973036736534),(1199,140754603188460),(1200,140202162667673),(1201,3383679),(1202,3137917),(1203,1013428127551529110),(1204,3121521),(1205,38388006967749042118557776),(1206,981885336094474395),(1207,140204713124076),(1208,16711590057),(1209,1612349146651205702),(1210,2629941),(1211,1333156202632519718),(1212,1026940575633997924),(1213,279805582297442758076450619465),(1214,17114833145),(1215,33249260523596731722121289),(1216,2548021),(1217,1148519072331514006),(1218,1148519072331612310),(1219,1153060609605869629),(1220,15101255833),(1221,8043708265972699529240),(1222,10268082204),(1223,124258908258427),(1224,14094541001),(1225,1148557009912430780),(1226,123709488177287),(1227,1720444884831944759),(1228,140754199945385),(1229,3137857),(1230,38388006967746293205008422),(1231,1992356458997280194564),(1232,833251703238492188),(1233,112713432350856),(1234,1017933926738911410),(1235,140753663434953),(1236,572019282264440880),(1237,3023207),(1238,100065826226228),(1239,16644251700),(1240,262474118076966323544475885574),(1241,1607847196626649136),(1242,262470492037476332793191841836),(1243,109413554995334),(1244,127008760733831),(1245,3416373),(1246,118211594494087),(1247,140204713124024),(1248,118210789007510),(1249,905324691513958553),(1250,1139547610023387289),(1251,123709488152726),(1252,3383655),(1253,11437841561061196996633),(1254,1720444883154198590),(1255,8191322743814277611670),(1256,1607841698397339686),(1257,15369691337),(1258,140754602959056),(1259,1153054011731583152),(1260,38388006967750141026107440),(1261,38387564232372776082063408),(1262,38388006967750141495722032),(1263,999919524336812174),(1264,557130448407167379673374138503),(1265,101166009729078),(1266,16711606441),(1267,3121461),(1268,209460992057394),(1269,1004420927826411592),(1270,37783101282035264676986933),(1271,1391681012522254396),(1272,4612235508163488948260),(1273,14020097521897922011165),(1274,10920801280799883444249),(1275,16711491737),(1276,117658213949526),(1277,14899929238),(1278,3121463),(1279,1612349146651058246),(1280,38388006895665056579993638),(1281,1121498015665127448),(1282,1396185707164614694),(1283,85772108308504),(1284,2531625),(1285,34155880916661281571020838),(1286,76775054650753708889129102),(1287,125909249630372),(1288,1657454962584436784),(1289,1400688211777126460),(1290,37783433282875301464260644),(1291,37783433305389451108974621),(1292,16711606453),(1293,314470321470415540720478142508),(1294,1121496374854353048),(1295,1121496374854221865),(1296,98967590600869),(1297,3449161),(1298,1153061709319880926),(1299,38387896201690914952200230),(1300,10846928735012546469897),(1301,1657456062096048176),(1302,9298240002969432588484),(1303,3449129),(1304,1387141674270367780),(1305,11990861078954968186946),(1306,1603349094557589540),(1307,12618144956902162448454),(1308,1126021967331868829),(1309,1139536614974398665),(1310,1396149973036736550),(1311,7674768858908179153032),(1312,12617996332616565071891),(1313,309519165997544756919495245870),(1314,3121495),(1315,3514711),(1316,26297162157928486757777430),(1317,936859236566179973),(1318,10920927384338698674214),(1319,130307229204685),(1320,1396185707164639270),(1321,1139534965237235890),(1322,1711437685778513980),(1323,12617964804669589348371),(1324,2576121064631516120094526006411289),(1325,11437553330685045284889),(1326,24181209932205710035435528),(1327,34155733401264832295256072),(1328,8523395679379461947524),(1329,12101392913613734617113),(1330,14020088513049064480837),(1331,1333157302144147492),(1332,1121499673590669476),(1333,981897982156111924),(1334,12101573072442572193860),(1335,311992929976338370547801489474),(1336,114861087508179586625601596),(1337,1157562001888608368),(1338,140202431103133),(1339,169876224393224),(1340,828755250437603463),(1341,10920981453922841731110),(1342,7379454324941129851014),(1343,900799097895395409),(1344,1121500773102297238),(1345,16644276249),(1346,1720444882952634419),(1347,3481897),(1348,15237506057473788264470),(1350,8301953676907440742550),(1351,1153061709319880894),(1352,77078245453459833969107097),(1353,125909249327237),(1354,1144052860529279200),(1355,10920927384338228887560),(1356,1711436584052031539),(1357,89464237222577360865640473),(1358,9371909852130196578344),(1359,137454121574547),(1360,16711606425),(1361,125909249663140),(1362,14020088513050473963580),(1363,138548935098465),(1364,140754199847065),(1365,14899372174),(1366,14020088513050473963612),(1367,122057536102550),(1368,14020088513050473570349),(1369,1139547610023362612),(1370,16711590041),(1371,12101573059248230899720),(1372,170978085085234),(1373,140754199961781),(1374,15101255888),(1375,1144046262788145329),(1376,936859236566245509),(1377,169333179736117),(1378,1085481871150817416),(1379,15101255863),(1380,14093884496544566927454),(1381,3137895),(1382,136905372737720),(1383,127008962560166),(1384,1607853794636169276),(1385,1013428127752904902),(1386,123709756727494),(1387,12618036865013211799574),(1388,14430027926),(1389,103915929854108),(1390,1153061709118447799),(1391,1062975421307985957),(1392,60150848751903525773131908),(1393,139104932864184),(1394,13134644792563942072388),(1395,1612345297018077222),(1396,34156213174254881468891184),(1397,1071983720276615343),(1398,8781474434586324025489),(1399,38388006967746293204910118),(1400,1855545176266244144),(1401,101166278189191),(1402,34156213174254881670037540),(1403,1612356293946564678),(1404,140752589529289),(1406,968375087236669593),(1407,140752589643991),(1408,101165338640517),(1409,13209409044479287418887),(1411,8855401035659521876039),(1412,38388006967746292735410224),(1413,37783433377477284535599152),(1414,1153061708313157822),(1415,1067447680156934276),(1416,1013430327111630998),(1417,38388006967749041380261936),(1418,8523224525002509566087),(1419,8301940153461154889864),(1420,13208364209365737611302),(1421,999919526551462038),(1422,828762948898250902),(1423,314470925933248783541657018376),(1424,1612349146651205670),(1425,1040445876621869191),(1426,7748766889280406320438368174661726),(1427,13577375657532561612848),(1428,131951059410985),(1429,8892344050210917417096),(1430,13208332683068834390054),(1431,139104060145787),(1432,8855121781692070961176),(1433,38387564200851427920691238),(1434,1085493419445952713),(1435,130857387729094),(1436,1720444885033402430),(1437,1135007172124975158),(1438,1135033560404377661),(1439,13577312605488041033805),(1440,9445881505701738938530),(1441,138003139313814),(1442,13208364209366676987945),(1443,1153061709117513823),(1444,1607847196626649129),(1445,255046176679795867854066466838),(1446,139102919516317),(1447,1396163717401862163),(1448,9445872475962495828130),(1449,999903580948406407),(1450,7268746828455278141572),(1451,13208332681418425950249),(1452,122060489285767),(1453,7674777890300112208007),(1454,1396163716931960851),(1455,17614218290707897049534109230584750124),(1456,13208440776058035019846),(1457,1396183508611162150),(1458,11437229051169969717255),(1459,1144034165945630846),(1460,779215654804922503),(1461,8707894651362471149736),(1462,208924121587772),(1463,14020097521898996146236),(1464,118211393142934),(1465,1711436584052031547),(1466,9445881522749135487159),(1467,1148557009375576286),(1468,279808000370424893023302664236),(1469,14899929271),(1470,195720251220004),(1471,208915598639163),(1472,1612345298024325127),(1473,9482775003198496850098),(1474,1396220891536703526),(1475,1603340847884836932),(1476,936844941103079560),(1477,1603336998922854436),(1478,210015244607582),(1479,63473212927221098099327446318045315116),(1480,1612345298225651719),(1481,12101424440460527869977),(1482,108312969494662),(1483,9445872508401713111244),(1484,38388006967746293205270608),(1485,10920927381589449711621),(1486,127008023060630),(1487,118207567093831),(1488,1720444884026376251),(1489,2271899778577775274351287710793772),(1490,1085494518957400239),(1491,1445725307562344510),(1492,968389382095954055),(1493,108207052178234428816678950),(1494,9335115446478148223133),(1495,12101519016052702380037),(1496,10920936392636995239944),(1497,4686035998005652791334),(1498,17181712591),(1499,999917328870793417),(1500,115460939186842482959458398),(1501,1117025213370474697),(1502,1477290092405530632),(1503,1148557009912447198),(1504,9408961006405741690977),(1505,2941239),(1506,17114800369),(1508,14430085321),(1509,9408965499558397796542),(1510,8855446076609772716231),(1511,8523395679381877997718),(1512,1040449725516660871),(1513,127008023134343),(1514,1080983771162443888),(1515,4685743240939995267094),(1516,118211594543305),(1517,936859236700397703),(1518,8523413684433464918150),(1519,1085478024403624071),(1520,15436906723),(1521,1080995317645164735),(1522,1387177408666705956),(1523,8707894651363075195048),(1524,9371914346387263750270),(1525,1720444885033402462),(1526,1153061709319905485),(1528,1085481871150817420),(1529,140754199961769),(1530,9335083949870005256360),(1531,792713258406576263),(1532,16980582641),(1533,1144046262788169902),(1534,13134644785966536564809),(1535,981897982155882520),(1536,1067478469435760772),(1537,1396172513025081391),(1538,3456759802610970293228846808983953707041439748),(1539,77380661434355418943291554),(1540,1117012568382750917),(1541,140202431144134),(1542,1148554810150936802),(1543,1711436586065690677),(1544,1076486768202145926),(1545,828762947890700311),(1546,999917328065290393),(1547,140204444491960),(1548,1153060609606951141),(1549,314470925933311835585707646984),(1550,1540298698834763798),(1551,999917328870596761),(1552,1724948484660625468),(1553,15235391689),(1554,7342560826347343609896),(1555,140204444623032),(1556,63778253305456582278062212),(1557,8486470663288422318214),(1558,1657386790648406055),(1559,101166412406919),(1560,101165338599559),(1561,14093884491596093440062),(1562,968375085223182471),(1563,6198786132583686111272),(1564,1661888742552027174),(1565,108211478892378172974243878),(1566,1085493419445756077),(1567,130857387704417),(1569,129757876101316),(1570,1040457421293019271),(1571,130857387728993),(1573,465523892125557326400555437718122614956036),(1574,33249260510085932839911446),(1575,1544791303614152742),(1576,1040449725382860996),(1577,1724940787072729168),(1578,1761476),(1579,15369650377),(1580,314470925933311835585707712529),(1581,314470925933311839435676106760),(1582,1616862093402554430),(1583,118210789040263),(1584,1603340847884836900),(1585,1153054010859307209),(1586,12617964804669589348377),(1587,1126026915805282482),(1588,563012082606710825),(1589,1720453),(1590,14899929286),(1591,12655038445049581330454),(1592,15385147558008279416877),(1594,1878060425019826217),(1595,1085494518957596873),(1596,1148544913740783817),(1597,17114521753),(1598,131957436235919),(1599,61147003104704680988997221355635703874),(1600,140203907621072),(1601,999914030134444182),(1602,1603336997177827369),(1605,1040449724913057928),(1606,1153061708514320574),(1607,122060220809351),(1608,14899929223),(1609,1612420065151172678),(1610,226503556562992),(1611,1153045214564835473),(1612,2924853),(1613,118211594543254),(1614,1148557009912316094),(1615,1040455223679312073),(1616,31133566520765789206003734),(1617,1720444885033271351),(1618,16980582625),(1619,76775645023140106882039943),(1620,1085481323140251784),(1621,17114800353),(1623,1337629569381580838),(1624,968389381894627481),(1625,16712081633),(1626,1720444884832075831),(1627,15101313105),(1628,8892344050210917433480),(1629,118211594215559),(1630,1139543212245663908),(1631,34156213174253781957345348),(1632,1139536614974202029),(1633,71637304344289428509073540),(1634,77380661420845722727334094),(1635,1720444884026613847),(1636,1616862088905768998),(1637,125908242997412),(1638,14093884498192760496183),(1639,2576128491667288936085707345477676),(1640,169328817659957),(1641,1400689311288770622),(1642,1400689311288770615),(1643,138003609215111),(1644,123709957972169),(1645,209461126332464),(1646,127008962543780),(1647,15101190345),(1648,77077802650529023699435670),(1649,14093884498193632993367),(1650,140754468610253),(1651,1657386792661884945),(1652,591805162583386717836973244550),(1653,8523413693230765883526),(1654,1013429776952729733),(1657,1040455772226789511),(1658,110514207260805),(1659,14130777971496369930290),(1660,2515281262251981717995589676318748),(1663,9187550532426693943479),(1664,8412679160296561352741),(1665,262460819745340580137078677510),(1667,13577312605487772540976),(1668,14093884489946423287870),(1669,1008926177124515936),(1670,2150158273491163044391432973639684),(1671,4686022490505305563183),(1672,122060220588179),(1673,1387164214124494889),(1674,140754468831411),(1675,1040455773166313607),(1676,119687567288493311217205314),(1677,12618144960200965808201),(1678,11437373172956055117849),(1679,10920927384338698674184),(1680,130857387704455),(1681,12101424440460393652249),(1682,101165338615944),(1683,11437445230550093045801),(1684,14093884498193834369086),(1685,38388006967746293205024816),(1686,1035949974515990728),(1687,4868347824999004052538741836144681),(1688,272377941692741541310297989142),(1689,38387195256937462955900969),(1690,12101528030949210136644),(1691,18135842874297623232413704),(1692,30527590802285351592599560),(1693,13577366650333441073200),(1694,15385134050510213890067),(1696,4685909891719534927894),(1697,896305396825923718),(1698,1761413),(1699,14093884496544566927407),(1700,123709957939345),(1701,124826276812127629019258942),(1702,169878707732528),(1703,21104030009139818081447655068085469228),(1704,17613609726801645310645872814238875652),(1705,936859236700463249),(1706,10920801280799883427865),(1707,15237474527328594370598),(1708,1035941177416278183),(1709,1121498023382663192),(1710,140754199961753),(1711,33249260523574189116170278),(1712,1441214007326769193),(1713,238052656472117),(1714,210564865777717),(1715,4686036006804967055413),(1716,1711436585126060123),(1717,15089828501747556081668),(1718,1711436585125765173),(1719,517249969098023311461261407400700556984364),(1720,14093884498193834369118),(1721,1441220607819104301),(1722,1657386792661942317),(1723,14905478176593219559468),(1724,1819524075560099884),(1725,945894393560868001294238400574),(1726,115465624213973144219205694),(1727,1612356293946564646),(1728,15237582624166085640230),(1729,124825391327875845084078121),(1730,119989097627488584571437060),(1731,1261055727171215367),(1732,1711436586065633325),(1734,115461750888651257893732446),(1735,1711436585125773371),(1736,13577884562641187070032),(1737,1333127614860410888),(1738,169331569106989),(1739,208915598770235),(1740,1040455772025577607),(1741,169328347815977),(1742,14093884491595489198127),(1743,7305658333200229924999),(1744,132506654630014),(1745,13208364209364596613161),(1747,1657386792527724585),(1748,1819512527802261548),(1749,981897982156128310),(1750,51177428023221085609379972057552691206),(1751,1135026966690889852),(1752,9371959419221405409406),(1753,1085493419445690537),(1754,981897982156013608),(1755,140200551743650),(1756,1711436585126035509),(1757,114859316620739711664037924),(1758,1819512527668027438),(1759,756690507694317608),(1760,12617964804669790674951),(1761,1603338098971279396),(1762,9335083938325132976273),(1763,105015642783906),(1764,1612420065151197254),(1765,9445872513896116764834),(1766,1153060609606852813),(1767,1387164214124494893),(1768,1441214007326769199),(1769,810730955048255540),(1770,1008906931979452512),(1772,14093884491596093481022),(1773,77682376317336683294261384),(1774,13577375657532561162287),(1776,12101482989454908506180),(1777,136351724003460),(1779,1139536614974136489),(1780,13614260143428863828028),(1781,1116976830362042500),(1782,136349710737540),(1783,72846303851796762539081878),(1784,1117016417277452433),(1785,31133049957879182753316889),(1786,136354543165644),(1787,1148557009308385505),(1788,13208440781556264263750),(1790,1121528813467713737),(1791,76773025234156882953797758),(1792,76171182104325591294902436),(1793,9298240002969432326308),(1794,127008760971375),(1796,13208377720165357772847),(1798,1085493418036633764),(1799,1148554259522642124),(1800,72846304045459243500118178),(1801,42374274431835156068955234956596404246),(1802,1657394489444892719),(1803,1261055729318699015),(1804,127004733988935),(1805,108203546837467422882717769),(1806,16644177945),(1807,77078245453459833969164438),(1809,9187302802008508219542),(1810,1143998428126150782),(1811,1135007721545826428),(1812,4685981949314176983088),(1813,140753663434957),(1814,1148557009844174920),(1815,1121528813467279513),(1816,15348154995619142377510),(1817,17181958369),(1818,1148554806459515033),(1819,89162190343223924555874370),(1820,101166882300067),(1821,13245334264205454065726),(1822,13577312605487772336145),(1824,101553310987325458780586009),(1825,10470228065),(1826,1153061709319823535),(1827,76775645023141754538672225),(1828,38387564200843729929641992),(1829,2576145826151499392545709246177286),(1832,1932095923027591238),(1834,51512453186967883894048110856037130293),(1835,1612349146650951731),(1836,1148544913941913775),(1838,9445881510652762808527),(1839,1031448572972146821),(1840,1040455772025315463),(1841,9372026980363782176934),(1842,5152326322786561964699472689766536),(1844,981897982156275784),(1845,1121520012474957848),(1846,762603104460553610464632094726),(1847,10957937988617357402148),(1848,810742502202318983),(1849,8707894651362471190696),(1850,139104060399804),(1851,7748194942240954539450896461873196),(1855,101167351931016),(1856,136901479833736),(1858,9408843893572164190248),(1859,314468809833471633322033012780),(1861,11474446833129337110590),(1862,314470925933343354736255344681),(1864,11363464594523139973161),(1866,4685896367176086364208),(1867,571990141716308016),(1868,9150274191577006022788),(1869,11400551742402673942569),(1870,1130507972356915350),(1871,1387137825644027909),(1872,89767428034296182020153385),(1873,1148554809681158351),(1874,1153057860223770833),(1875,140754133328097),(1876,1153057859149889740),(1877,3023159),(1878,626470203840213424454034014365),(1879,1842034377115516977),(1880,17181712603),(1881,9371770231199187894398),(1882,124809201172684),(1884,1396198906136027189),(1885,8855198339041673674776),(1886,139104327958624),(1887,16980517027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739507,get4 s2739507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225a545c0a50179 0x11d41244afb99a2 0xbec6f881390c1a 0x82c05280c30c0e) (w 0x9c413486b70f82 0xd7411e81c704be 0x1b6c4a086f714a2 0x14cc57d86d71376)) (q (w 0xc4490891503c6 0x24a444b833d051a 0x4d445d89a1062a 0xd406e80e901ce) (w 0x92605582ed03c6 0x29e4430826d1d2d 0x225c45d8809062a 0x3a407389291242))) (q (q (w 0xd4055824901ba 0x3a46f540ab90fa 0x2ac01a824981ba 0xbee0818b648157) (w 0x1202055c0ab11e5 0xfbc36dc36d06d2 0x2686008800b002a 0x14445da878308b2)) (q (w 0x2ac3c1c667134e 0x1b0e36189128157 0xaaa055c0ab11e5 0x14c4d3c1ef1412) (w 0x39c3ff4a09826e 0x39544744a79862a 0x1bdc4a089bb1226 0xa3419e835d0dea)))) (q (q (q (w 0x120c53c8aa11116 0x23c44fb885504da 0x329443888f717f2 0x244a055c0350156) (w 0xa344894afb9a9a 0x2d964e482f8960b 0x1cf25e3c4750901 0x26ec6894bef81ba)) (q (w 0x12ac0b44c418dca 0x12ae053878102c2 0x18e3e0806311a1 0xfbc3c0c4750be1) (w 0x17c2624c18d031e 0x8ac2e842ff85fe 0xc543fa422b8afa 0x8741b682fe8afb))) (q (q (w 0xfbc00a800b0022 0xfb464684f117c2 0xbfe180860b193a 0x31241f584f90b49) (w 0x168431682ff046e 0xc045f6860b127e 0x5400580f285ff 0xd4411b43018afe)) (q (w 0x1b8468943518c16 0x66463087570b4b 0x178451b493f851a 0x1d3c370893d1226) (w 0x261c4894c498eae 0x18b24c3c28d127e 0x3a741458d15117e 0x1d6454b48bf85aa))))) (q (q (q (q (w 0x3fc5a54c73965a 0x226c3f588d5051a 0x240c52c87dc9697 0x1c3a52cc88d1192) (w 0x1c3e52482bd0bba 0x1c3c26385e11c25 0x1a1e1cb81bd0d0e 0x29260c787ab1065)) (q (w 0x321e6f985e10e1d 0xa5a644cc990555 0xd441f6429797da 0xa5c445893f11d6) (w 0x21c4416895f0abe 0xd460de8b2c852f 0x66e0cd83770a45 0x321a1f6c58b0ab5))) (q (q (w 0x321e0de855b81fe 0x156e0de83970ab5 0x3472646c0cb01e5 0xd3414b4ab99572) (w 0xa5e5f98855105a 0x7bc54580650f71 0x4d40cc87850d7e 0xf142fb8871095e)) (q (w 0x9b430581e711d2 0x2d4209ac85511e2 0x23ac69c88711c8a 0x1f6c03380ff0d0e) (w 0x1684474882d026a 0xa24185895f0812 0x4d6478885504da 0x1afc4dd87510d85)))) (q (q (q (w 0x21c4033819903de 0x222c6ae834d0fb6 0x20b442a826d026a 0x257c2af88f111d2) (w 0x86209ac2890616 0x179c240434d8bce 0x18c43168c010813 0x7ba343c2b101e2)) (q (w 0xd32030cb2900c2 0xdb20f3c1e719ca 0x3a6c4c3434d87de 0x200c0b887de8d87) (w 0x2d4607787c69653 0x107647d85d90839 0x130a15ac2b51029 0x66415544c38e7e))) (q (q (w 0x163c1ce897291f7 0x326644e84809803 0x2d9a338c6710e05 0x152a64ec4570896) (w 0x7d416a4cad83b6 0x12ae13b84aa83eb 0x2fba677c58d198d 0x4046c24bef81d2)) (q (w 0x153c2a88d9099e3 0xf0c00f837a99f7 0x1c1468c4cfd8796 0x11bc52b4d0599fa) (w 0x7c034868f000a 0xe5c58183c30796 0x112c1e74a57830e 0x17742428536879f)))))) (q (q (q (q (q (w 0x34560528728890b 0x149269cc11b1d65 0x14a200ec01d003e 0x119c292c40107fe) (w 0x3536005836c9a7f 0x267a6c2c39714c5 0x3a444e4d8b88de 0x29d623a8a749b23)) (q (w 0x36961ed804507a5 0xb52358c6b10fd5 0xfdc2b84dd78242 0x37fa2b8cb870786) (w 0x11540054ddf81ba 0x1745d74de58892 0x3f41cf848e975f 0x29062378a409bd7))) (q (q (w 0x37ce07e839f1511 0x21026eccdd91081 0x258c6ec4acb9596 0x315a6ecc58d1392) (w 0x1741e44dfb9996 0x29bc3a1800506ea 0x11b42a8841909b2 0x31940018a89091e)) (q (w 0x272415b80ff1606 0x136649e882b072e 0x15142a3804f076d 0x15362d8854c8e87) (w 0x29f2581c5eb19e5 0xfe06280c1007e 0x2f9a53ec1db1bad 0x5d43f846278c4e)))) (q (q (q (w 0x243c49f890297cf 0x375e068888099e7 0x24a4370860b130d 0x21f41a880d10ec6) (w 0x234447f88611216 0xcf43614dff91e6 0x2324428886d11aa 0x17cc6ff46c39196)) (q (w 0x1b1c53d89209c0f 0x6f449487630cb2 0x242c43e80d106a2 0x23cc46888ff10c2) (w 0x217c20e88648cb3 0x120c42a8859153a 0xd443ac8a7a953b 0x382e0de890314e6))) (q (q (w 0x34bc474822514f5 0x8960de8e0b01a2 0x28e0f7805f0145 0x40c0808e291d2e) (w 0xcf421b826d1cde 0x243c48484cf0332 0x894475890511f2 0x375c4384225830e)) (q (w 0x89654e822510ea 0x233c267833d1d19 0x231c428886d11aa 0x198c1128a9d9196) (w 0x186470386590cae 0x2fb45ba42258256 0x123c5c88d8a96eb 0x1e14398875b125a))))) (q (q (q (q (w 0x5d44044785872e 0x1e160cd878497db 0x20225a4cb4918c1 0x375e0ba8d2f81ce) (w 0x123c5c8805f1b15 0x352c1aa81ef125a 0x3124363893d1392 0xe5c0cc87570e9e)) (q (w 0x375c4794b91899e 0x10745fc88949893 0x223c443889b099e 0x3124550897d1116) (w 0x33dc4e64225844a 0x5d44064c4988da 0x362e0ba87f499ef 0x1f3c436855b1091))) (q (q (w 0x133c20e4e0790ea 0xadc17589be9c17 0x1f326ffc2251bfe 0x2d2c52c4e1382f6) (w 0x296615b81bd01a2 0x1f7c5a5c0ff086d 0x29667098a59121e 0x23ac42a855b0fb5)) (q (w 0x17f429a4a5994b2 0x231c3eb88d50d86 0x8946ff8a591196 0x198c52c8a9c8d87) (w 0x89436186590cae 0x225a32cc2251c0e 0x1f9a17fc2ff16ea 0x157c4af46c382f6)))) (q (q (q (w 0x1f940cc843d1692 0x257e709817b0fba 0x257c52cc17b0fbd 0xbfe32c822505fe) (w 0x222c14b81351109 0x182c17f88e911e6 0x2e443c241358cb2 0x1f743f58515099e)) (q (w 0xa5e7098a5902f6 0xbfe3f58e0b0fc9 0x22fc3c2c0ed1ba9 0x1454416860f0696) (w 0x1ffc63981b50332 0x7ba442c06702de 0x3af41368e1b0eb2 0x66403388850eb3))) (q (q (w 0x215447b888b0fb6 0x4d414b88eb11d2 0xbfa09ac659044a 0xa5e3f386570cc6) (w 0x296409a822502f6 0x1d6447b42ff844a 0x66403386570cc6 0x23a442a88f30fb6)) (q (w 0x89409a82ff11d6 0xbfe0bd87d6826b 0x4d61128135118e 0x89409a822f0f9d) (w 0x79e0f38510826b 0x7bc41183c1078d 0x272436387510ede 0x9b470d87630eb6))))))) (q (q (q (q (q (q (w 0x24a449081990b1a 0x79c33288ff10c2 0x89609a87831bee 0x8941e0cca51215) (w 0x32944684225826a 0x21f2112c135044a 0x4d609a82251566 0x89647980ef17d9)) (q (w 0x281c3ed4659826a 0x4d40778659078a 0x221607f8d408eb3 0x222a45fc17b10a9) (w 0xe5c643817b1576 0x4d432c8759117e 0x12145e182ba8cb3 0x198c11244858bc2))) (q (q (w 0x369a112c659026a 0x1dbc0f483c30a3a 0x1d844e486c70e32 0xe5c0de83510ec6) (w 0x1b0a28ec89704da 0x19bc21e851d05b2 0x23cc47f88611242 0x8961128659026a)) (q (w 0x1cba14bc2970fb5 0xa5c0bd82d981de 0x4d432c8225156a 0x23ac55a8a58844b) (w 0x89609a82251216 0x3fc29a8c6f1839 0x2ad417f4297899e 0x4d411288d1118e)))) (q (q (q (w 0x14760b787e6844b 0x4d4077880901d6 0x14d43438ae28a6b 0x2cba09ac225026a) (w 0x35e41ae86390616 0x10d42af85650daa 0xf1c2de8cc70872 0x1d7c37f876f0f42)) (q (w 0x163470d87631392 0x242c490892904da 0x245446888ff10c2 0x1994333865b1172) (w 0xd209ac225026a 0x5d46eb880901de 0x2fe4112c8f3026a 0x19662f982248a6b))) (q (q (w 0x19be0ba817d0f51 0x3a8408181010145 0xcf421b828d15f6 0x61c3fd87f51c52) (w 0x133c0cc849304da 0x124e0ba87f28147 0x201a343c1751001 0x5bc3ed475982ea)) (q (w 0x17e411248bf8ffe 0xcf453c8afa92bf 0xb84438888b051a 0x23dc474895f05ce) (w 0x14d4478826d0cae 0x257e112865910aa 0x257c01a82d90fb5 0xcf4425495f826a))))) (q (q (q (q (w 0x3bc7214a5990ca 0x2ace09a8035153b 0x3a0403c80dd002d 0x1ea405182e11862) (w 0x1a1c095817d02ea 0x28e6188bee802f 0x33dc24980170eb1 0x1fc200bc65701ce)) (q (w 0x2d260ba8b2f81ce 0x257c5598ab5002e 0x5e11286590a6a 0x5a112c1750ff5) (w 0x14744044535994a 0x19660f380168a3b 0x196400b85351d4d 0x5bc07788088cb3))) (q (q (w 0x14d409a80350fce 0x196432d80ab01d6 0x5e09a801709fa 0x4d630383410c75) (w 0x67c105830d0549 0x373c0e386bb0d6e 0x28f45a782bb0206 0x14d614686ed0dc2)) (q (w 0x18fc50d83730ae1 0xe5c09a89370c7a 0x352c3a78711083a 0xdcc1bb8d0c826b) (w 0x1d7442285970ae2 0x1d3c6e781350f3e 0x10746a586d70e22 0x133c19e84371892)))) (q (q (q (w 0x4d628a8397051a 0x15c6488843d19f5 0x303a303c17b11d9 0x6645be87550f2a) (w 0xb4a31fc5550a9e 0x153c60746599ab2 0x131c31e45558aaa 0x24de16989cf066a)) (q (w 0x257e4488aa11229 0x23724e7c59f166d 0x2374272889116f6 0x2ba61368ae89567) (w 0x257c3f08ab30c0d 0x11542d985ce8c0f 0x2aba2e7c20d07ca 0x13c15f81dd01ea))) (q (q (w 0x145c2a28547036a 0x2a94263858b10e6 0x258c4a18ca30c72 0x21d437a86f71282) (w 0xcf4136891f06ba 0x19a4440887b0bfe 0xc6c0ba88710cbe 0x1fcc43f88491406)) (q (w 0xb9c17082e90256 0x6de0db8d5092bf 0x1bdc557c9bb19a1 0x257c3c4826d06ba) (w 0x1ffc32f880c9567 0x1ffc334880696eb 0x23d4334892296f7 0x53c34d89b49247)))))) (q (q (q (q (q (w 0x303c250841907fa 0x1e5c651863914aa 0x1b84130826512c6 0x17fc1538e970dae) (w 0x19a448889250d37 0x23da5bec28d0cbe 0x23b4478865d0d36 0x2acc5bd892316fa)) (q (w 0xa343c4812b030e 0x16e4607469b92be 0x1b844b187970c72 0xa341538e970dae) (w 0x219442f8ab38bfe 0x218c42a865f0cd2 0x257c3c482e90d36 0x296465588548d37))) (q (q (w 0x14b42028d0a94b3 0x5a42f5842b0a56 0x44c4b086850936 0x64c0bf88d709ee) (w 0xa3409581870322 0x25a0bfc8e911da 0xa0c69f8d0b00f2 0x387c28c87770422)) (q (w 0x36405380490856 0x5a42f385eb08f6 0x2584342849b02ca 0x25e65584f70226) (w 0x15a411381510c45 0x61c0bf867b1b52 0xcdc19d83350256 0x250436e8c6911da)))) (q (q (q (w 0xa9c37087970dae 0x89a06cc26d051a 0x3262048c5690122 0x2940b484f10342) (w 0x26d420684af021e 0x4ac0c384bb096a 0x6c0f7415191da 0x544310813d02aa)) (q (w 0x65c0488da90d5a 0xcec19a80d90032 0x31a447488ed066e 0x1b7c35086dd150e) (w 0x5cc3dc86e10f2e 0x32ac136828d054e 0x2e5408781648033 0x310c606852b0c8e))) (q (q (w 0x188c475855f0a2e 0x2d7409c814f037a 0xbec00c80c70192 0x5cc3dc809711ae) (w 0x1b7c37089410f2e 0x31a447482a70dae 0x197465588f511e2 0x257c146878905ce)) (q (w 0x296419e8b75066a 0x6617482e10d36 0x5a200dc4df0a11 0x11a409880dd1a2a) (w 0xe340d084df0a12 0x1202048c3830712 0x364424040978bd6 0x36627485f4818f))))) (q (q (q (q (w 0x5cc3e280c70122 0x19a44928c691206 0x296400c88f71256 0x1a6c19a833d16ea) (w 0x257c17382e105d2 0x13a464185088033 0x11a40668b548123 0x137c284816502d2)) (q (w 0xe241c180910342 0x8341a94131871a 0x145c607855f16d6 0x247c37b888f1286) (w 0x226c2ff833506ba 0x212c634888d04da 0x4c609880c6827b 0x31c098838d0495))) (q (q (w 0x2254634888d1032 0x225409e884b1132 0x2264445865f0cd2 0xb9c17082e90032) (w 0x295200cc95f0f12 0x258c3cb8ca30a02 0x772063c6d70dc2 0x4c62a38545009e)) (q (w 0x7ba09ec04f05a9 0x6640338a97047a 0x5463a88b86829f 0x556295823116d5) (w 0x31520bfc4e1176d 0x4400a83ef06d2 0x325a0eec45b19da 0x47c1b4422789c2)))) (q (q (q (w 0x38642444283824e 0xc3c66742fb97d6 0x155c3cf43538632 0x35c42c683330f3a) (w 0x12021f7c5610a2a 0xc74748440d8342 0x17d62f784948aaf 0x1a6e1b5836d0929)) (q (w 0x162c2ce86390e51 0xcf42ff891a8d43 0x296621d8b3e9237 0x2a5e30186011485) (w 0x16ea59fcc391a0d 0x9b448f4b5596f2 0x2a245a3848e96eb 0x131c5f54b47927a))) (q (q (w 0x1d8438c8bae96f7 0x2ae61468ab896fb 0x2e460c5818f0a91 0x244a5dbc8290756) (w 0x31e1468317018e 0x2b343a28bb31059 0x3c55a877f15fa 0x2fe442180130012)) (q (w 0x289c4ad882c95fb 0x1d1419e828d1766 0x210c2ff8afd05c2 0x1cf455a8bf90efe) (w 0x3c00480130b1a 0x14ac1bf858892b7 0x210c63488310a5a 0x63c0c4820f12fa)))))))) (q (q (q (q (q (q (q (w 0x1dfc513cbc51076 0x4c17482e70de6 0x2bf62fc800f0012 0x1d143a681bd12b5) (w 0xba417086f30a32 0x63c00780090026 0x256e57e88470bf2 0x1d3419e8cd31a4d)) (q (w 0x1bcc28c877f0e8a 0x17e417482e705c2 0x24009818f0bfe 0x20ea60ec95b001e) (w 0x1d7c3d28bf91296 0x6f469386e90dda 0x1d1428c833d0e9a 0x63c17382e10efe))) (q (q (w 0x3c00489f70de6 0x307442185f90026 0x256e57e895b108e 0x7f40f080850509) (w 0x62c0c4800f041e 0x380c41841fd842a 0x624107861918d2 0x1cf2142c83b031e)) (q (w 0x2ad43bf8d671966 0x2bf60098009001e 0x1a8460ec4910f49 0x24009833d051a) (w 0x20cc18b85ff001e 0x1d1417089e28d43 0x278e00780090026 0x15242a386a1060d)))) (q (q (q (w 0x8540c7818b1066 0x27dc4084c39908e 0x2bf44168bb3037a 0x1dfc08989e31872) (w 0x3c0048013156a 0x241a57ecc7b108e 0x4644f14907867a 0x3c00480130e8a)) (q (w 0x1fbe07387ee93c7 0x30e6571882d02ea 0xcf457d83150fdd 0x278c075877f051a) (w 0xba4379883b04da 0x1fbe009800f0012 0x8540c58e47159d 0x349c75583c69893))) (q (q (w 0x10f4624874d0b1a 0xcf400780090026 0x20b2624c83b108e 0x1fbc4188c49194a) (w 0x278c075877f108e 0x3c00482e90de6 0x210c61c8bf90026 0x256c3928c7b15fa)) (q (w 0x1fbe00780090026 0x256e6938bc306a1 0x4d46a583171929 0x38e4416825f099e) (w 0x256c40882e91c5e 0x4d641a881f067a 0x1d14170824b0d29 0x92e00780090026))))) (q (q (q (q (w 0x20b437980c71085 0x17ec56688250cc6 0x31e00780090026 0x994186875f05f1) (w 0x349c69989070dd2 0x31c17486f30332 0x3c0048013026a 0x20a4423824b067a)) (q (w 0x3c075877f0fde 0x31e5e280130012 0x211c75f86a11085 0x63c41f85471492) (w 0x31c12588330316 0x3c41f80eb0efe 0x17ca063c0130012 0x14ac0c585470b8a))) (q (q (w 0x20b209ac18f0312 0x211c14681bd1402 0x2f143a286f30cd2 0x4c55089f70be6) (w 0x210c18b800f0012 0x63c0c4852b0aea 0x31c41881350e9a 0x3c41f80eb0efe)) (q (w 0x7f2063c0130012 0xadc299813585d2 0x7f6063883f0496 0x1bb43af87a51295) (w 0x1bcc0de8d270dd2 0x1634125833d03fa 0x2400780eb0efe 0x20fc063883b0026)))) (q (q (q (w 0x92e18b835c83fb 0x2efc34ac4c71875 0x14f42c5824b1086 0x1bd45138725072e) (w 0x1bac4a0875f148e 0x1fbc4148d270dd2 0x3ac3bf81fd0e52 0x4c13681bd107e)) (q (w 0x31c41d800f0012 0x209632b85ae8d43 0x65c3668cf10e1d 0x1af436b81e90aae) (w 0x6f41468835103e 0x241e1cb83370676 0x14f42c586950ca5 0x1a561cb893d1392))) (q (q (w 0x290c49784b71615 0x24b452f84c900be 0x175c2ee882d087a 0x14f429d865f0b1e) (w 0x24f44e4869516ba 0x1c941cb89071282 0xcdc4128843144e 0x9b435083350676)) (q (w 0x20d440f8215037a 0x20a429980c71076 0x1dfc0fe87290fde 0x4c3e5883f01d6) (w 0x204229dc00f0012 0x31c15b853b026a 0x4d641f87cb0a66 0x1ca409a8e350e89)))))) (q (q (q (q (q (w 0x3c41f818d03fa 0x4d63e580130012 0x3c67582e91385 0x398a0c6c18f0316) (w 0x63c0c585f30cae 0x1bcc1428843042a 0x31c09a8833031a 0x20fc3f780eb0efe)) (q (w 0x3c00480130f96 0x4d622d8508818f 0x63c0c5800f19d5 0x7f61fc8de0831b) (w 0x14aa142c3fd0e75 0x26d229dc18f0312 0x10bc67045dd8826 0x283a217c1690856))) (q (q (w 0x27ca34ac18f0312 0x107c1dc46a193ce 0x34a46098a888f97 0x2a8a3f7c9630b1a) (w 0x14ac2c4818f0312 0x132e2658d78903f 0xad615a80ef0661 0x63c0c4820f103d)) (q (w 0x14e41d085368663 0x207e38483788743 0xa3436b80370db9 0x20960bd80c6806f) (w 0x151c414ccab060d 0x20a42a44833959e 0x63c0c585b50a8e 0x856412882d042a)))) (q (q (q (w 0x205410d820f0569 0x86e6558846841f 0x1d1413681bd15de 0x83c17282db0de6) (w 0x8543a68825105a 0x210c00780090026 0x37a42de420f8542 0xad62b0858d0bfe)) (q (w 0x340c4b183351741 0xf43c682df059a 0x2a943a2823d04d2 0x359c4ce82b512e6) (w 0x20d442e858d0bfe 0x204418b82150e9a 0x3c004801318d2 0x1dfc412882d0436))) (q (q (w 0x240098843041e 0xcc4418420f801e 0x20b465285b5041e 0x4c00488bb104a) (w 0x44c4e3420f801e 0x86e2b3861c842b 0x16c2166c3bd0a3d 0xcc62a4854504ae)) (q (w 0x1b6a1d0c70b0741 0x5ec3b546f3841e 0x1d361b684808e17 0x2b2412c58d1081) (w 0x136c64740ad89d2 0x12362ec848c9053 0x28b23c0c6110f01 0x367436744ad895a))))) (q (q (q (q (w 0x4543a048359af2 0x2c379410b8216 0xc0c00a890797aa 0x1c4545492f88a6) (w 0x271e0b7880c9387 0x26ec4a18a991225 0x26ec4a18dba93c7 0x289e2eb86209403)) (q (w 0x297e227845b16cd 0x388a54ccab51101 0x273a577c8471a72 0x156c46a49cf8762) (w 0x29cc2f94afd921e 0x2d9e0bd87ea9617 0x20325d0c9291532 0x2a643f5816f01de))) (q (q (w 0x34da54cc9291102 0x2494495826d062e 0x269a5dfc6690cca 0x24ac492831704da) (w 0x6442f986690cca 0x269e432806710ca 0x2f0e1c1889d18ad 0x2354609c02b0362)) (q (w 0x269e15087eb134e 0x24a44d38b6711ed 0x30e62bb8528934f 0x203261dc26d03d1) (w 0x31be18a8c4981ce 0x7a435f89bb1462 0x21940de892504da 0x2ec06e8d149907)))) (q (q (q (w 0x5f43e28183190f 0xc5c51886dd150e 0x6f464185b514e6 0x13bc342418390ca) (w 0x29cc2fe8a169907 0x11fc2da880d0be2 0xc842d880e7055a 0x145c170889b051a)) (q (w 0x243c6218e25188e 0x8cc11885f30306 0x6bc10682110452 0x226c15081910362) (w 0x1c3a0c1c5f905c2 0x24aa0d8c1bd072e 0xac0c1470f98d2 0x19464387c48307))) (q (q (w 0x8a41188bbf00a6 0xac46a81af0be6 0x219415081911826 0x196146818311ee) (w 0x9b407486171411 0x24ac3348317124a 0x226c4e28d5d05c2 0x60c47b88650322)) (q (w 0x8a6136824a8307 0x24a44d380650305 0x38946ef813680cb 0x19449482e901d2) (w 0x8c628a88388307 0x185e5b480df0e51 0x2e24026845b1519 0x145c567883319d6))))))) (q (q (q (q (q (q (w 0x23dc1dd84d9121e 0x1424473815f0906 0x14446a8abd0186 0x272c473405191ee) (w 0x1ca4052882902ce 0x297c23a814301be 0x7ec0fc80510a0a 0x250438b85f903e2)) (q (w 0x226c51886d70dba 0x185c18b8aef0366 0x19a4332802b1256 0x5dc47b880d0f8a) (w 0xa840c8817b02de 0xa942ed8aa480a3 0x1d5c3aa86e10f2a 0x36e20afc56118c2))) (q (q (w 0x279444d41b38f2e 0x7ee08e8be883f3 0x19449480510be5 0x14654c81830fd6) (w 0x1962a2842d0929 0x60e214842d0935 0x2f72216c0671761 0xec456944d99cc2)) (q (w 0x269e18f82aa8c2f 0x8c21bdc3f306f5 0x136c34242318332 0x272e27781a0938b) (w 0x145441181bd13a1 0x27441bb803693a3 0x2cda4e8c28d1226 0x2632012c517004a)))) (q (q (q (w 0x30846514a098972 0x4ac5018a5f9156 0x116c2278a6a94e7 0xcfc19c8a429533) (w 0x17e4073895e95a7 0x2d124afc5f30cca 0x329443f4aef98ba 0x2efe32f8e5c9763)) (q (w 0x2d825f4c14d1319 0x270416a4c2190ba 0x14e429b81b50722 0xe861d086cc8a6f) (w 0x1bb40de8b6315dd 0x124a4e0cb450ec6 0x257c438849381ce 0x2d160bd87ce95df))) (q (q (w 0x124e0bd84930f9d 0x2984091811d0d35 0x2d8e00380f28d37 0x20f262ec33d10cd) (w 0xbaa41ec6ed0eba 0x79a643c113024a 0xeec5fc8c958cca 0x334e1388c589933)) (q (w 0x2ec62498bb110e1 0x142c28884db1531 0x33ae0b787f299c3 0x3384676c1770f5d) (w 0x29aa670c95f0f9e 0x327c239899102fe 0x32dc2e0417f90da 0x16d445387a1064e))))) (q (q (q (q (w 0x356265bc84904da 0x2a3421582d519b2 0x125c24d81690bde 0xcd419e8867024a) (w 0x336465b8d2899b3 0x1f3c67588751762 0xb344b94cb792be 0x1e343c989c90ea6)) (q (w 0xecc62f42cd8a2a 0x25164a2850299b3 0x1e7a586cb0d187d 0x20f631c87a5107a) (w 0x29aa67dc14302cd 0x99c2e14a6b8286 0x213e267884e84cf 0x15142a3804f03e5))) (q (q (w 0x125c25485f083e7 0x11cc686c0cb019e 0x310a699c5171a2b 0x35060d08d378aee) (w 0x27144148c6b1ba5 0x185e2398617081a 0x20a66058b590771 0x1a1224ec1250939)) (q (w 0x253449d4b598226 0x2b5a605c423083e 0x315c2334ae795ce 0x11d41f483eb09fa) (w 0x136c6964d518b6a 0x3a1a6acc3eb1a5b 0x1c444408dd9082e 0x21bc1b883c31956)))) (q (q (q (w 0x21a443e8d59178e 0x14cc24f843310ee 0x315c43685670ad2 0x15844398d5110e2) (w 0x2b544374d9188ea 0x315c6c88391113e 0x15844398d5110e2 0x220256ac53308ea)) (q (w 0x36462198cab12d6 0x16346ceccab1101 0xd6c3114dbb8b76 0x1d543b887950b86) (w 0x21cc1b88b870ea2 0x36444388d510902 0x11d42198ad510fa 0x9a46cb8b7886b7))) (q (q (w 0x1dc43ca85c30b76 0x15845c387510eaa 0x12041c1837110e6 0x21a44388467096e) (w 0xfa424f83eb0866 0x26ca233c5b508ea 0x1ebc2b08b8704e2 0x10cc62b846110e6)) (q (w 0x376420b8ad295ab 0x255c285865f1102 0x1c4438c87791b76 0x3564437889f0786) (w 0x10cc4348ad510da 0xdc429983e9093e 0x21f42338475178e 0x258c6bd435b86b6)))))) (q (q (q (q (q (w 0x21f21e1c58d1392 0xd6e1ad84179762 0x32d2233c0ed1155 0x204614449f92a2) (w 0x168c2798b76913f 0x254630c84168b47 0x282569c06d1515 0x47c16840a1846a)) (q (w 0x31ec44042358536 0x5460a8877095ab 0x26340a68a730bf1 0x131c4388a0915aa) (w 0x21f45d889fb12be 0x33841174a098226 0x19b2539ca090f9e 0x18cc30c8a7309ca))) (q (q (w 0x32c1f34ad59762 0x12042398c6b071e 0xeec56a8c9113f6 0x11cc40a817f0c2e) (w 0x2ec430c8a730cda 0x395c15d417f8c66 0x1e943cf86ed0eba 0x2794433833d196a)) (q (w 0x27ec65b839101ea 0x21ec2ff8473092a 0x2ec430c8a730cda 0x5fc43a88a70c66) (w 0xdc43a88ae48c2f 0x1034240879d10e6 0x131c26d84e11ae2 0x19b40bf88750c2e)))) (q (q (q (w 0x1864319847310f6 0x8ba0bfca731762 0x1f3c539817f0cd2 0x3b4459417f9412) (w 0x27ec065836a8c2f 0x2d8a459cc6d1922 0x5fc43e4a09801a 0x2b5605280c094e7)) (q (w 0x22025b1c6111989 0x28925bbca7309ee 0x182c328823704b2 0x11cc63588b2846f) (w 0x205640a8b771853 0x1dc43a8894314e1 0x16c2538c5610b76 0x5442de4b7784b2))) (q (q (w 0xa0c5ce41518b1a 0xba43f44c6d870a 0xff436a4cb790c6 0x187c31084d51af2) (w 0x1e5c6638beb0c72 0x17fc36b86e112c6 0x270e22b89c299c3 0x354614686dd0551)) (q (w 0x36ba1bcc01f06f1 0x35ee66f8d5989be 0x2f2e1db84271795 0xf7626283dd0981) (w 0xb52260c3af1b31 0x75e0eb8aeb04b2 0x420c6c6950319 0x17c423a81a11872))))) (q (q (q (q (w 0xedc02682d5060a 0x30f410e82950a86 0x167c0c68517174a 0x76c0d688ba84b3) (w 0x14b45498368860b 0x171455d8304898b 0x9642a481db098a 0x14a40c6851701c2)) (q (w 0x15240ed84c5172a 0x634070851704b2 0xdac0d684c484b3 0x145c2a3854503b6) (w 0x1cf2182c18d01c2 0x13140d685438de6 0x6ac23f852c8e7b 0xc1c32583470be2))) (q (q (w 0x152402681d705aa 0xa5428b873d03b6 0x636182818d01c2 0x11fe2e28abb1175) (w 0x130472f83830a52 0x145c182818d04b2 0x11fc2a2418d81c2 0x6b45ca836b0a52)) (q (w 0x145c07084c50e7a 0x171455d883e835b 0x83c41d853b0a8e 0x62e28b81ad0316) (w 0x62c0d6c3b31b31 0x20ea0c5c517031a 0x11e4529418d841e 0x50c26f8162841f)))) (q (q (q (w 0xc160bb87be84b3 0x11e62ae83eb0b61 0x11fe4298d9311c1 0x13162d487810021) (w 0x2fe054844f017d 0x160c29dc1a10a51 0x1aae355821c8c97 0x145c2a1864b0021)) (q (w 0x76c0c68e590d56 0x1202355c543009a 0x330c66e47818bde 0x20ee28b81a10a76) (w 0x932529c65f1575 0x1b84155424d8532 0x8c0464a938f4a 0x2361e983d708c6))) (q (q (w 0xf5a55dcac1035d 0xf6a575c36b06d2 0x30f61be8c3988aa 0x13ee1f283e909f5) (w 0x19ec15d85e11b81 0x1952661cb4f19e2 0x17f62fe85d71926 0x91e49a824717d5)) (q (w 0x632524ca490319 0x4640854c939b42 0x2d662778b588217 0x2efa30bc0ef0c2d) (w 0x13cc6054bbf89ce 0x10be27c842e9817 0x1920eec44f03b9 0x145c41940658762))))))))) (q (q (q (q (q (q (q (q (w 0x91612288a29067 0x3992451ce6b0fcd 0x4844f04cf1831a 0x33e61fa8cf893c3) (w 0xf626c8c9bb11f5 0xdfc1ed4d938116 0x35ee6bd85089b33 0x277a69bc37f1a6d)) (q (w 0x1261db80110092 0x4fe0a1813f120d 0xdac1b68cb10e89 0x1804250862093bf) (w 0x16b45fd83d29963 0x1f7a6d0cc3f074e 0x17fc5564dbb93ee 0x370618f82a6955b))) (q (q (w 0x373e08681170eed 0x39a24e1c09b1385 0x323a6e9c44f08b6 0x104c5af4ddf89c6) (w 0x24f46328d1d0916 0x142a245c0ff1282 0x30844464b5f89ca 0x86a6f0c8991136)) (q (w 0x5ec035421b87f2 0xf2c1bd83c880d7 0xf262788b1a86f7 0x239258dc4e51851) (w 0xf626f4ca5b09ca 0x131c1f04df783ee 0x3fc19e86eb148e 0xf863f4887f1bd2)))) (q (q (q (w 0x30a2287cc0b0a1d 0x121469848439086 0x1e8424f4485867a 0xcf43b1875f0dda) (w 0x302e5638898893f 0x210a698c16f1015 0x84c058484389ca 0x1c9c69a8b69121a)) (q (w 0xb1463583710c2a 0x234c6d78475178e 0x10cc22d8461089e 0x1ba438b850901be) (w 0x5bc40586ed0f4a 0x21fc52d81770f86 0x239417482e507c2 0xb7c44c833d1086))) (q (q (w 0x2c643185f9196e 0x2c4109ccab1255 0x145c297883a8163 0x210e32f850a87c3) (w 0xbac0b780ef1015 0x1c6c35488a896d3 0x621e6c067079a 0x37a62fc88a981ce)) (q (w 0x2da26ffc4fd0be6 0x1fa405881e3056e 0x248c2f94b699bfe 0x2da65b485f89c07) (w 0x35624e0c58d1381 0x14442858bb508b6 0x37fc3f481770f86 0xd5c35788e49ab3))))) (q (q (q (q (w 0x158c56385db05ea 0x258c6898d950556 0x1afc35e89bb18ea 0x22f448c81991a3e) (w 0x1fa40338b691132 0xbd6058826d1bfe 0x24ac17a8a191761 0x24044698d590cbe)) (q (w 0x356217acb691132 0xbd627e82f51246 0x27d2357cb691815 0xcd40da8dd90d7a) (w 0x2394713893305a2 0x24ac078890d0d5e 0x294c16d82950316 0x9b44698dff0fd2))) (q (q (w 0x2c45b4889905ea 0x131c5a987c28d5f 0x22f61cb841d163e 0x2dac0d78aa30b11) (w 0x22f44868833041a 0xa6c16082c30e4e 0x16d403381e30bda 0x234c35780b104da)) (q (w 0x17e47138dff0fd2 0x1abe5b4889905ea 0x75e0eb81db1065 0x14246ec843315e1) (w 0x107445e84c7066a 0x1c9c0eb890d0b1a 0x19c3578d3101be 0x2c417a826d0b6a)))) (q (q (q (w 0x389c6ff87e911a6 0x2c61098b691132 0x1fa405880ed1a61 0x19c41bd40b19bfe) (w 0x2c456388e483af 0x2b72058cb691132 0x2c470142138cbe 0x270c39340b189fa)) (q (w 0x202c06f80ed1af6 0x11846ff87e902de 0x1fa40bb87c30162 0x11d462b40b19bfe) (w 0x19c645b85ba85eb 0x2f722a0c29b0a81 0x167458646af876e 0x13c432847278cba))) (q (q (w 0x26dc51048bd8c22 0x24ce14a82d09233 0x2202529c3a907b1 0x117c6404aa394e6) (w 0x1a7e369869e95bb 0x1f3a369c66118c5 0x2f0a578c95f02de 0xe8c6764b0d81da)) (q (w 0x254443f82b510ea 0x229c1d78cac963f 0x29ac0b24b538b16 0x2fac25f84c707e2) (w 0x258c38f8aad198e 0x1dbc19a8d791286 0x2d4c69d89dd0ee2 0x2c344398b1f0632)))))) (q (q (q (q (q (w 0x3b43bf8cdf0242 0x13f443b87f301be 0x17cc334887b04da 0x254443f89e51092) (w 0x5fc437895f0f9e 0x2bc443e8cab1102 0x336c6c7417f90fa 0x151a25fc30f0672)) (q (w 0x34ec289858b14ce 0x1d4c19388750a42 0x1e4c3ca82b50d8e 0x206c0ca83190f2e) (w 0x25220cac5ff0ac2 0x1dfc0ae8a7d03b6 0x56e185846702b6 0x914244803b0391))) (q (q (w 0x1b1c49e8b9b13ea 0x56c5b787970f1a 0x128c477809b10ce 0x142439d8ccf12ae) (w 0x1c0421983f50f5e 0x53443a88691b4e 0x257c3e780df09fa 0x20544378e2910fa)) (q (w 0x165436686b90b16 0x9b425f819510ee 0x72201dc4170ac2 0x1ae4477824501fa) (w 0x7f41cc81c882bb 0x57431a83531986 0x288c5cd89f516de 0x1bb43638943127a)))) (q (q (q (w 0x1dec3b8876f0ee6 0x1b3c36686b90076 0x65443488770b2a 0x105c2b0826d097e) (w 0x257c3e7881510de 0xd5c5b7403b90fa 0x34ec4ee87711286 0xee20b826d0076)) (q (w 0x21b42fc817f05d5 0x21f40f1895f0076 0x18642da8a948077 0xec67587ce82bb) (w 0x220443e815d12be 0x24e428f403b882e 0x12e44c68b448393 0x32ac4384245882e))) (q (q (w 0xee43e803b048a 0x19ea122ccab10f9 0x14242638a411b0e 0xc9c5cd8ddd0d9e) (w 0x1e5435486c7127a 0x21bc21987970f1a 0x12fc5398b13155a 0x1f3c1228881032a)) (q (w 0x1584434887712be 0x91643e826d082e 0x21c218cc3af17b5 0xee01d82450926) (w 0x38c692804d0a85 0x2bbc43e4245826e 0x16440dc853886af 0x104c10d86d48733))))) (q (q (q (q (w 0xfbc2ac8d791ad2 0x6545b088a71a56 0x16d443488770bfe 0x105c01d85330ac2) (w 0x15840a8885d04da 0xee136803b082e 0x78c1ab82f31b3a 0x21f20cac49310e2)) (q (w 0xec4408195182e 0xee1ab87cf045e 0x158421c89b317f9 0x86e7158956832b) (w 0x23ba1abc12b143d 0x2b3c1c74413899e 0x2f1c026804b10ea 0x116c54c825906b6))) (q (q (w 0x294003850908c2 0x131c477404b8c2e 0x1fcc65588810096 0x21c40bb816f0f5e) (w 0xd6e5d8886702f6 0x107443a815b06b9 0x304436825f157e 0x1bfc30b80a51386)) (q (w 0x116c04d89350f4a 0x32ac4ab84e91102 0x131c1ad8bb10b6a 0x1eba0adcced01be) (w 0x33ac0ad81770096 0x2b3c5de8cdc82b7 0x7b46aa81b50322 0xd6e0338a23145e)))) (q (q (q (w 0x56e4af815b0f9d 0x279420bcc5d1101 0x105a233c15b1956 0xfa0bfc17f1956) (w 0x10cc2958e7302aa 0x339c2e0855f0f5e 0xec439826d0b7a 0x12c675403f9092)) (q (w 0x316420e87af098e 0x2124136895f0f9e 0x5fc436404b88ce 0x21d40ad804b02ff) (w 0xf94546404b9b3a 0x151c0ed82cb076e 0x1fcc01f858b166e 0xeec1ad877302de))) (q (q (w 0x145c136895f0f9e 0x5fc424803b10e6 0x1f3c1ab83350906 0x212402585f912be) (w 0x86a01dc15b08ce 0x142c01d887b0cd2 0xee01d887b0cd2 0xfe01d8b5f10dd)) (q (w 0x21bc01f865f1545 0x20c1c0403b8076 0x350a01fc00b1bca 0x101c05e404b875a) (w 0x12046098cca82b7 0xee01d822e82ff 0xee01d8aef0f9d 0x28b411984011575))))))) (q (q (q (q (q (q (w 0xca210dccdd1886 0x2f72117c7490bb2 0xd6c3b943299796 0x10f4623858b078e) (w 0x2643c7435b84da 0x1814250859a8703 0x8743098680882f 0x140c1fb861c88cf)) (q (w 0x15a413343f7896e 0x124e25b86ca84cf 0x384211cc239161d 0x12fe28b86151b66) (w 0x1a6a2cac4eb0a11 0xfac5b1461381c6 0xee01d887c8c2f 0x299230ec42b12a9))) (q (q (w 0x10f4035463587f2 0x7bc6d381bb003a 0x2a1c3aa832703d2 0x36f434881991aa2) (w 0xcf4136828d15f6 0x1e9200ec6e311ba 0x164c45b89cd0b4a 0x1a44186806b1a0e)) (q (w 0xcf41468afb1b7a 0x7a40dd81ef0dc6 0xefa035c19904da 0x1ac00080391302) (w 0x22846a88a87064e 0x2bec6de867d0332 0x237419e826d051a 0x147a000c01d0dc6)))) (q (q (q (w 0x484391401d86ee 0x13e44bc403981be 0x13a44bc406b94ea 0x13bc4bc41bb89be) (w 0x5ec47441e989ea 0x236421b888c877f 0x3d401c890311d2 0x58403581bb03d2)) (q (w 0xec0ab809b02ce 0x37c39180a501de 0x6ec1df40398126 0x5ec28488e880d7) (w 0x1f7404d80b900d6 0xe3c5e3406b81ce 0x23a4227846112f2 0x1bb452387a506c6))) (q (q (w 0x257446c80c30dd6 0x58c07a81230082 0x39c3ee81570136 0x1c8c05280ef0076) (w 0x240c19a809301be 0xe46e3888d1b6e 0x1ae03580991062 0x7a44748b4b11b1)) (q (w 0x2234481806b0376 0xec01c8dc71b6e 0x20c407380ef0fba 0x2e8a01cc09b0132) (w 0x150a035c9b504c6 0x37e456440b997a2 0x351406e854282af 0x6ee08b8bd082cf))))) (q (q (q (q (w 0x150a0f4c3c50075 0x220a1b1c0ed01be 0xefe1c18a0f0056 0x16961468c411a4d) (w 0x269a348c59d0049 0x337c5ea46a18d42 0x1b8e26f8a388d9f 0x2fba08ec11d13f5)) (q (w 0xea41e94701822e 0x1dfe1488d3c8e93 0x1e3e093811f0a85 0x1ebe021804105a5) (w 0x353a075c0eb0075 0x30a41db47cf896e 0x314198850508c2 0x7dc0bb87b1017e))) (q (q (w 0x2064336883303aa 0x9ac1068d5b0be6 0x694295822d1b66 0x2fe2fc85171bce) (w 0x2fc02accab00a9 0x337205fc5f91ab6 0x356a3f9c5171c02 0x222202ac5f900aa)) (q (w 0x1e5c614881b19c2 0xaac63386e10c86 0x20640018475055a 0x162c0c888951122) (w 0x145c2a38307042e 0xc5c2f981f1159e 0x17fc2fc82e50076 0xab602a889b1132)))) (q (q (q (w 0x157c60789e70555 0xc5c2ff82ad0a76 0x226c172803b1132 0x2b3c214819100aa) (w 0x145c2fc81f10a8e 0x37c180853a80ab 0x222468b86f31a66 0x151c2148055006a)) (q (w 0xba428b81f1159e 0x6a444a85f905ca 0x1bcc06785f080ab 0xd44448d1708e6) (w 0x15429587f30c4a 0xba42f985170352 0x225405f85f905ca 0x258c671888880ab))) (q (q (w 0xa943a286d70766 0x2b3c2f8828b053a 0x6440f884bf08ea 0x167c295853b0352) (w 0xc5c61f858b0b8a 0x384444d88991116 0x15432e86630cd2 0x145c172803b017e)) (q (w 0x1562fc85f31032 0xf8205fc1af0fe5 0x2dac2c483e507d2 0x7c609582ea819f) (w 0xca214ec64b1b55 0x2e0c1c1829f001a 0xa741f48475145a 0x192432085170422)))))) (q (q (q (q (q (w 0x17cc3368ea3019e 0x222c28b8c3f00aa 0xa7667082aa819f 0x2dac295821f0322) (w 0x33c32e85c51136 0x222c61f858b062e 0x17cc44880030a2e 0x226401d888900aa)) (q (w 0xab645482ea819f 0x17e42f980cf09fa 0xacc38640cf80aa 0x3bc3fa43018bf2) (w 0xa84501832982de 0x2f42067c0cf0bf2 0x20ea1d9c3b309b2 0x1d146998dab01c2))) (q (q (w 0x15423983b300ca 0x33c28b852f0a2e 0xf8607387f4819f 0x222c3e884bf82ea) (w 0x17c606785f30cca 0x28ec6d08bc71b55 0x25f433185170706 0x17cc06786651116)) (q (w 0x221c1ad85f08e8b 0x199444a888b0e8a 0x15442580cf0cc6 0x1340b440558be6) (w 0x17c60bd87e8819f 0x2dec34d47459542 0x28043ce8ce30fb2 0xa743ec4815862e)))) (q (q (q (w 0x1f1c06f8b95035a 0x1f843f588150972 0x62c01d8317030e 0x14ac01781910312) (w 0x12a42ae41898a2e 0x87c0bd81888953 0x17cc2e2852916d6 0x1eac3a289e51542)) (q (w 0x145c61f858b0316 0xd6e1ad88528313 0x150c40ac5170a5d 0x1aac53a8a089037) (w 0x205454f8543188a 0x30fc320818b1542 0x17cc3368ea30a2e 0x206a0c4c4fd0312))) (q (q (w 0x319a355c517153e 0x72a23ec61108fa 0xd1c23381af01aa 0xdfc6218cdd0b06) (w 0x3a8c72c847d002a 0x35614d818b0a2e 0x23120e5c58916d5 0x2fd21a3c9e506b6)) (q (w 0x14bc2a1435b93ca 0x8345b58625153e 0x6b423980650b62 0x145c0c589e50be6) (w 0x1f641a388e088cf 0xd1e0c58189006a 0xd6c1a3897d08cd 0x145c61f818b1542))))) (q (q (q (q (w 0x6245fc80550312 0x11ec633418980aa 0x145c0d68b950536 0xd1e1658498835b) (w 0x28821adc66515fd 0x62c6218cdd0466 0x11ee10681ca88cf 0xe36233838d0f1d)) (q (w 0x11f610789c50cd9 0x6821c5c38b0015 0x17cc2fc82c308fa 0x30342a3838d08ce) (w 0xb0e28b85450762 0x8345a18641060d 0x145c2958b6b035a 0x342a23ec5f30316))) (q (q (w 0x83418345899906 0x199465581cb0662 0x60c23e84050b12 0x119c1c682c30be6) (w 0x1540c4818b0a2e 0x11e462286aa8587 0xe361068211060e 0x62c28b86650396)) (q (w 0xd433644798be6 0x101423c447d91ae 0x10141c68b6a880b 0x17cc28b847d0cca) (w 0x303a1c6c18b1542 0xf243ff44058bb6 0x19243ed81a102de 0x2a841c68ea30cbe)))) (q (q (q (w 0x199423d438d8be6 0xdac06a847d060e 0x1341db837f070e 0xe341658acf0852) (w 0x2a840c6818b0a2e 0x235a06ac5f90be6 0x1aaa1c6c0350cca 0xfac0e582110aba)) (q (w 0x62c28b83b707ca 0x30340ed84670706 0x119c06a85470a8a 0x145c55085f3071a) (w 0x2c447a40d58316 0x62416180d48397 0x279c60740d580aa 0xa0c2548a608587))) (q (q (w 0x14a4295802f035a 0x145c3d582110af2 0xa644d28d0a835b 0x6b45b5821d0aee) (w 0x145c5d2818b139e 0x6b6659882d17f2 0xc242538425065d 0x371c0a486150d02)) (q (w 0x14bc3bb41498532 0x342c213842b028a 0xb2c0bb87b90292 0xa642a3854514fa) (w 0x8746e385770b8a 0x20b428b8ba516d6 0x162c14e41458316 0x37c3bb81db0a8e)))))))) (q (q (q (q (q (q (w 0x644017816f0ffe 0x87c2bc85290a56 0x22942f985f9028a 0x1f6c0d688d711da) (w 0xc5c28b87ab11ee 0xec5508bf90396 0x15406a8cb30316 0x15602a89e50312)) (q (w 0x35607680df0de5 0x1f420a2c9f70fa1 0x222c4fb814982f6 0x11dc1b5418993ca) (w 0xf641ed80c50052 0xa6581808908c2 0x22240c5ce171cd9 0xc4438e1508e6))) (q (q (w 0x6b601d888d1122 0x2e241ec830703e5 0x6b404484610052 0x1b8419381770f62) (w 0x303c3cb87950d52 0x22642ff8561062e 0x356c332889b0076 0x17e42f98cab05ca)) (q (w 0x154446818d0bd6 0xa60c489e5112a 0xa9c2ef86890a3d 0x1e5c3c986e10ea6) (w 0x17fc2b08317181e 0x32ac332889b1132 0x17e4172803b0be6 0x223444a81890052)))) (q (q (q (w 0x7c2014c05513ca 0x222a0c4c0290652 0x31a444c8ca5097e 0x2234014884b112a) (w 0xe1437941ad80aa 0x60408b813307ae 0x280a099cb9d0756 0x6060c487d1035a)) (q (w 0x277a0c4c45b0a21 0x6042fc41ad81ba 0x1f320f8ca190303 0xec63481f39542) (w 0xa0e014818103e2 0x2c5402280ad0a99 0x2c0406e872303b6 0x305c7408697041a))) (q (q (w 0x44402a818105c2 0xa0c3ee80e70302 0xb0c15340ad80aa 0xa0e18b85e10bb2) (w 0x35214ec405054d 0x216c41a867b0062 0x67c6ca8c69109a 0xa9c14782910556)) (q (w 0x38540c542c3862e 0x131c284846110a2 0x216c2b083170586 0x21920c5cc69109a) (w 0x214c0c582c39956 0xc9c0bb87ad158e 0x1e5435486e112c6 0x62e63487970f1a))))) (q (q (q (q (w 0xc5c0c58b6f0585 0x337c008418b98d2 0x17942f58c230dc6 0x26e2161c0d50982) (w 0x1eec53e8a8b0bda 0x131c74a8177066a 0x1bcc65585091206 0xe3c1ff840701be)) (q (w 0xb0c136848118d6 0x33c42a342c3862e 0x29f419683451372 0x17ac2f781db0242) (w 0xb2c07687228597 0x5dc3dd8cab01be 0x1540c588570586 0x62e05681810052))) (q (q (w 0x62c161c0ef0075 0xb2e0b787f08317 0x5bc183cc691001 0xa402a82cb0076) (w 0x2b60f8818b015a 0x2b40c5cca50161 0x118400d86ce815b 0xc120f8c991060a)) (q (w 0xe1401183db08c2 0x17ac23b84c10a86 0x7c655087e503e2 0x295420b8b8b0e75) (w 0x1d543cb84150eca 0x1b8449e8963150e 0x249415586d70dba 0xc5c0cc8911116a)))) (q (q (q (w 0x11cc470816f08d6 0x26ec155430580ce 0x44458a8bee8613 0xc12194c5ef05c2) (w 0x14cc19487e50426 0x1efa109c5e709fa 0x201c182c1730146 0xcbe170832981ce)) (q (w 0x30406280a5011d 0x31ac1c783ff080e 0x355412f80610902 0x23f40cc87e50d7e) (w 0x233c109885f119e 0x329405881f1065e 0x364447e803b10be 0xec65280b1062e))) (q (q (w 0x1f92030c85f11fa 0x286403040c182de 0x6040148055015a 0x2b60bd88f080c3) (w 0x28c0f8c17b0fc9 0x23c4051c17d0f7e 0x1e3c05c421380c2 0x201a05cc0df18d6)) (q (w 0x2b43f2432f82de 0x60410982e1071f 0xd43f4421380c2 0x5ec3ee87d918d2) (w 0xec170821300aa 0xa4709818105b6 0x2e21e4c18105c2 0xb8472180b988e6)))))) (q (q (q (q (q (w 0x264a1e4c3c90302 0x17e21ffc30b0abe 0xce457d43c98792 0x1eea202c28f061a) (w 0x2e4397441782fa 0x10ae2f584a48173 0xd446b80b90fb5 0x31a447a82e105b6)) (q (w 0x21542fc82db0076 0x18410983c911d2 0xa602a80290302 0x11740628023011d) (w 0x2f446858061813a 0x49464184311bde 0x7ac3dc825f036a 0x364435f81771aaa))) (q (q (w 0x66441683bb00ce 0x2a843ed847303c6 0x16d42f98923062e 0x222c02a88e917f2) (w 0x171c62840b98052 0x2e44638c6d19fe 0x222c41680290be6 0x2a840bb87da8173)) (q (w 0x60646384630f72 0x292a109c0871d01 0xf2618c8777070a 0xf24218c1770f71) (w 0x1f6c0b787ff01be 0xa446381811542 0x144c41c41819116 0xe444d88549051e)))) (q (q (q (w 0x53c2998a6300b2 0x66403381eb036a 0x361c07c827280b3 0x1d9402c8377025e) (w 0x14cc35286bf0e26 0x235c0cc88ed114a 0x1f6c0cc830900ce 0x5c0e583171542)) (q (w 0x2e446b888b11d2 0x78c0c083bb00aa 0x1644f2885480b3 0x286401d40599116) (w 0x32cc44580590173 0x2ad40a440598052 0xa45e2889a8293 0x6d41328a4c829f))) (q (q (w 0x1e7420a82fb0b36 0xc5c6c886bf0e62 0x14cc0a785ff099e 0x223402c80290b6a) (w 0x3a40d6414f80aa 0x11cc1758c8717a2 0xa840a788890bf2 0xea0a7c1e31032)) (q (w 0x1640a781498292 0x5260a48058829f 0x6060a482a106ad 0x6043e88a1707c1) (w 0x17842ec81490332 0x1544468059029e 0x5160a2884a8293 0x52602c817b0292))))) (q (q (q (w 0xa40a48bf91131 0x1643b683468293 0xec42a5414f8292 0x5ec02c41818b3e) (w 0x1e9c13e8060835b 0x320c6f7817d17fe 0x11cc0a78181024a 0x6b40638cd90bf2)) (q (w 0x186014814900b2 0x164030817b0fb1 0x53e4f2814880c3 0x5240a78aa100c1) (w 0x198c3a2814880c3 0x99602c80290be6 0x2a4a0f9c1f30291 0x31ac3b542738332))) (q (w 0x30fc2f685eb14fa 0x24d467183350b16 0x1f743e380df04e6 0xc5c0a480551542) (w 0x16403084cf02ea 0x6b40a781f304ca 0xc3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35559425033071141196817581785009692696),(1,1491011),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1139536063473451095),(12,77682782190751096599945312),(13,15101288656),(14,13134568224772871233541),(18,1121527164602982526),(19,98967322140813),(20,136905305677878),(26,1139537711398584407),(27,93393320049403090404974596),(28,1026907036435193956),(29,1474612),(31,8892312541509958574213),(36,549710062575035627372895510678),(37,7933005284632488550553),(40,17047003262),(42,136904701681718),(44,136904700592182),(45,1139547606197469224),(48,9187518990180965335093),(49,1117002668414541833),(50,1040455773166649551),(53,18112881625602677411431079099358388268),(70,72845197114719528650211462),(72,123708951216278),(75,1859780),(80,918838238302544004),(81,131953744281697),(85,9372085527155850346583),(86,131956428636185),(87,113260906021007),(88,138555177050236),(92,16711606324),(95,623994323872435721635712270468),(96,131951596797981),(99,1335320),(100,1932092072588951571),(103,999908531435061383),(104,38387195238940657974698025),(105,7674768869354344947848),(106,10537189489),(107,100067639189659),(108,15101190289),(114,8892253978219175354504),(117,1253428),(123,1396149973036507155),(125,2150098843603716468584700197396484),(131,122060220211335),(133,824242854582845526),(142,14899929235),(148,7379269648765816537155),(152,8781690634856698331304),(153,8523364146487032488049),(154,123709957972113),(158,7342659925882862485639),(159,8855365009064546492550),(160,950363987262095510),(162,1121496366397587480),(164,136904701296694),(165,67103426629301357362954382),(168,38387564223370526038982704),(170,8707894651362471116941),(171,115465624213973144219402310),(173,7674768880898411708552),(174,1144051209583173745),(175,37783101291044111051563044),(179,131955824992390),(191,1031434828741247144),(192,1085494518219399334),(193,131406069620886),(194,13245334269153927553118),(195,548888),(196,140752589529233),(197,16711950460),(198,1966243),(202,37783101282035263670394928),(205,13134536697924534214661),(208,125908712800453),(212,127008962322565),(214,136904700248089),(215,810742502202318980),(216,31133049917338539434254358),(217,1945623765749301301),(219,2150098843603716459575852614696964),(221,1040449725516685447),(226,10846928735012546469894),(227,10847144907794660253702),(228,1661887642906411076),(229,138555176222816),(230,981897982155915292),(231,1769964135472398363),(235,6652877960071084024494451570294788),(236,1040457421494280327),(238,1013429777355907217),(239,1035923583082487942),(240,69520023849408354581545094),(242,130868507639794965915516969),(243,9445872508401713160392),(244,140754199715892),(248,131951596798049),(250,69520245214845787398389897),(252,1144051205892194358),(253,1144032512986611838),(254,1477231810236194886),(261,1769972931565568044),(263,1139534965237276850),(265,1121506820416020625),(266,123709488152729),(268,125358420099272),(269,41875550217527243889223946868826112153),(270,102266259734690),(272,10920963408737201324040),(274,109961632555080),(275,1153045214095073425),(276,11806479219254102499369),(277,77380587593335930254500013),(279,1589839394113216572),(280,3800484180133484576809),(282,968375087236694163),(283,1153061709319749794),(284,130302598029444),(287,14094753694022032130095),(289,1612345298024652847),(290,8855333472872038604936),(291,1720444885033271343),(292,16644251799),(293,1441220604396478512),(294,860288146155643045),(295,72543223797123918272233608),(296,1144046262788169905),(300,1013430323218923662),(302,7010555477762455486575),(307,13577366650331427348521),(309,138554573168781),(317,1085469776657326242),(321,68726725173301),(322,269902968640626434001976442908),(323,131953274978448),(324,140204713124028),(329,9408654724793481052317),(331,4685936918815998140441),(334,14020912673431214325813),(335,837769598330101906),(342,636377351706632997642215686240),(346,38388006967746293205008432),(353,1286196),(354,137453853434013),(357,92369446043673),(358,115154243088435036375621705),(364,123157449801753),(369,101715093651496),(375,139103120875677),(378,15369724105),(380,886396201694690895436865437737),(381,7748727289403400275859065864380498),(382,860291444757594268),(383,109961364119624),(384,1121523316177838261),(385,1013429776953188487),(386,1080965075907248157),(387,68914527665196939723743260),(396,1040445876621942919),(400,1076487318427582614),(401,1139514621721690274),(402,1139514621251829917),(403,3481969),(404,131953744617584),(406,1040432131183337622),(407,131951865233433),(408,9372026980363782439110),(409,38388006967749042118574128),(417,11437553313092724973609),(422,65894242622850078675615876),(424,108202661339699891323461673),(425,2576175536713622981926657091674158),(429,1139547610023682263),(431,4685936917164583174191),(433,16107413638),(434,421967749017621098016838501415330152333316),(435,1612358493171146819),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(444,1459208065542299657),(445,99143871148959455724503044),(448,8892267487368790024334),(453,1031444175261311109),(454,636377653938295084474554318944),(455,131956428963952),(458,13208377720165357969481),(460,13208377720165357707305),(461,13208332681418627137543),(464,487302628465916385529830490323858858819628),(465,1040442027123286151),(473,69823804979455532377374855),(474,1035945575865450695),(475,963883583378350214),(476,1035941177416278150),(479,1031448572972138664),(480,139103657795686),(481,15237582624166085443646),(482,140754199945369),(483,1657386792661942313),(486,26297088384470137962831897),(487,1040445326866129032),(490,936859236700397701),(494,1567320846489067548),(495,69521425950599287018160262),(496,100065826226204),(497,15053020595190753755202),(499,923326993851793540),(502,108211479504872670568833097),(503,38388006967746293205286953),(507,114860939934234693262360653),(511,1148557009911390269),(514,4685927890723740713001),(516,2056388),(518,125908712833230),(520,1657386791655301168),(521,4686035998007800291353),(523,125353990062177),(525,1842030525603495980),(526,4685981958111276752969),(530,67102135271651103778979985),(533,1040456322922389654),(534,89464311009554755215458329),(535,1148536116372553878),(536,123154966773785),(539,4685909891718528278550),(546,2271892347914856037619194541916176),(568,10920936384940078211079),(575,89469366052500624518725640),(578,314470019238983161109105008662),(579,139653010145305),(581,4605248179172709738345306038479912446600773657),(582,1540298698364862486),(584,238048294379570),(585,973058653721318497156032217154),(590,999917328870719671),(591,1616862092596797462),(597,5152328794134201801638031211503752),(598,9298240002969432629444),(599,123155571064928),(607,100065826578486),(609,307041169708493860410606764060),(610,77077839584555615481380999),(613,314468810091802611547632033836),(616,14093884496543895789647),(619,180873689735218),(620,8523413684433464918167),(637,1144037465621446861),(647,9445881507354227957967),(652,8523413693780588937384),(654,16644276376),(658,125909249695949),(663,15369781381),(666,589386673847065438610858651662851745628200),(667,886430054901723552358106718306),(669,1062975421309206734),(671,824256599484973119),(672,1121500773102067859),(673,131951194325124),(682,208915598762037),(683,11363757328498919055401),(684,115154353777909426801123369),(685,3800421132487614603289),(695,13429734148748914294828),(696,1657456611449118793),(697,307042076661112988414421516332),(702,819740898182479925),(707,1540300897656692758),(714,17114603728),(720,140754603188397),(721,1148557009375387855),(722,3800484176835083935785),(727,77380661434356521609183406),(728,1144046262788145326),(729,1144045712428351662),(743,76775681912113108325081253),(750,2150170653798176453410861072367660),(753,226503422304309),(756,124830114095222515898785879),(760,138548666663009),(762,122060220711091),(766,108208269694890482143649862),(771,7181353014),(772,262470492037476336092465086468),(775,9445872508947844579485),(777,8523395679379462004889),(779,9445881515601102094555),(782,126457260597391),(787,77682818994189793674821800),(794,1711436586065436741),(795,1000348642941862232041174974470),(799,563008784071827497),(801,1157563659545469103),(802,1157563659545428159),(805,8449626719135353905325),(807,1153061709319626942),(812,569514685130579030131716055190),(823,10470162529),(824,61146779990768680132836224800051904558),(825,69822882358438749249249304),(826,15237379927543069720595),(827,1787965337157812228),(828,1540282755446136851),(829,1823994134176776196),(830,3318039),(831,1842008532686258180),(833,1878069770264739893),(834,122060489285782),(835,125354795368545),(837,4169450593402741030960),(838,67102135280663800927461526),(840,9408961006405741748350),(841,3350793),(842,15369576611),(843,1040432681274671254),(844,277331515939669825596911108140),(845,1040453574143000708),(847,17614096554156082120619024945135108102),(848,4686035998005518434333),(851,3514649),(854,3318043),(855,571996610354788228586070671494),(856,139646432870424),(857,169328817692725),(858,756691058054692904),(860,3252519),(861,252559716987521837668862312452),(864,123709488226503),(865,16644243553),(866,1013423728363749521),(867,3547433),(868,14352044320389790793794),(869,14499618272979467206722),(870,1783483730447679532),(872,3449175),(873,1148550411231936713),(874,14942340130748496445506),(876,1031448573240713380),(877,89070240841860),(880,3547445),(881,1126023616599310493),(883,3137847),(886,3547447),(887,1878068121400131634),(888,1148550411231936657),(895,3547457),(896,1080982118337798256),(898,3252549),(899,140752589496465),(901,684627416702812257),(902,127008962584740),(903,76776087272057784441937961),(906,1481746407194722384),(907,3481929),(908,3514697),(910,3219805),(911,3318109),(912,14610298737421724516418),(914,900800198816596040),(915,9408961006405741428833),(916,1143994578694602878),(917,210015244632123),(919,123155772080153),(921,3137879),(923,1544804499565822014),(925,262472305979671133941301526556),(926,72543998803576541917888646),(927,12876304794493026664514),(928,963850593599782998),(929,8781690634858846077128),(932,936862535437025415),(933,1661881595122647120),(934,882794597205459076),(936,3416421),(937,3449189),(938,3481957),(940,131951865233505),(942,3449191),(943,3481959),(946,1333121018059104264),(948,2271904730338006202848682145497134),(949,684627416702812184),(954,9482747975546707083364),(955,1008886589873487968),(958,122060220588185),(959,15385134050510213914643),(960,1605811),(961,16980517089),(962,1008906932382261344),(963,8855337958878606925848),(964,138548934582325),(965,6247244621162532862840330510188548),(967,1080982120351064196),(968,6247244621162532862840330510475270),(972,3137845),(973,125908041670792),(981,1148554810352263394),(983,855785096552194183),(985,129757741736132),(996,15053034108739421585474),(997,1035942826683719814),(999,2576175538225075449395465035399212),(1001,1035946125218201747),(1002,136354073264332),(1009,38388006954235494054682697),(1014,4612235513113841639501),(1015,68625127698899583332016240310006505542),(1017,9298240004069145280676),(1020,1116993323170717828),(1031,1117003217700716560),(1033,762609451505731657291058814982),(1034,15504023685),(1035,14430027923),(1038,4612194980714644938793),(1039,1837510434241421316),(1040,4549872033103966266778950729439387015143039042),(1041,13134545706772720951337),(1042,108203546837467422681391177),(1043,981897982156251301),(1044,77077507502626044510847176),(1045,12618036865012607426579),(1047,1085494517682479270),(1049,75264487748623469815120038),(1051,1396185707164614678),(1052,3726683693039764258852),(1053,571997517196726894896272965764),(1054,38387896273771049448300582),(1056,13208364209366475923529),(1057,140204444491998),(1058,13208364209366677250121),(1063,38388006895679900456771609),(1070,13245334270803194994789),(1077,1026935627428962436),(1084,8486011239493997764656),(1090,4685909891719534927897),(1097,309519165702432890982991708228),(1102,8449559153044570308740),(1103,7785431311701242953865),(1105,123705259704344),(1109,98966516506685),(1110,1148518522240155798),(1111,77380587633869428358938834),(1112,1396185707164639254),(1113,122060220416132),(1115,279807395833728110513388732462),(1117,136349240836228),(1118,140754602909886),(1119,123155772538976),(1121,9187325324955051303045),(1135,981902380337037398),(1143,4686035996358532849689),(1149,1387164214594281513),(1155,8855419053362740609158),(1161,11363649245956354228265),(1163,8191282214715092287632),(1164,7342578852842360291462),(1165,38388006967745190941876272),(1167,38388006967746290587762736),(1174,12618036868861838114889),(1175,8855450585157538005193),(1176,139105000063037),(1177,828762948898177174),(1178,1720444885033271358),(1179,945851176566060885467527635054),(1181,1148536116574019782),(1182,3383639),(1183,3984960646211910934569),(1184,3383607),(1185,3416445),(1186,37783433305411993916276796),(1187,131401304367238),(1189,945894393560868001294238335014),(1190,1153061708313116883),(1191,2150190453584585897409895756611588),(1193,7932928714642126086279),(1196,1540282755446104086),(1197,255046176679795871702692831273),(1200,140202162667673),(1201,3383679),(1202,3137917),(1203,1013428127551529110),(1204,3121521),(1205,38388006967749042118557776),(1206,981885336094474395),(1207,140204713124076),(1208,16711590057),(1209,1612349146651205702),(1210,2629941),(1211,1333156202632519718),(1213,279805582297442758076450619465),(1214,17114833145),(1215,33249260523596731722121289),(1217,1148519072331514006),(1218,1148519072331612310),(1219,6247616059698610531864942471454761),(1220,15101255833),(1221,8043708265972699529240),(1223,124258908258427),(1224,14094541001),(1226,123709488177287),(1227,1720444884831944759),(1228,140754199945385),(1229,3137857),(1230,38388006967746293205008422),(1231,1992356458997280194564),(1232,14631420108),(1233,112713432350856),(1236,572019282264440880),(1237,3023207),(1238,100065826226228),(1239,16644251700),(1242,262470492037476332793191841836),(1243,109413554995334),(1244,127008760733831),(1245,3416373),(1246,118211594494087),(1247,140204713124024),(1248,38387564200851425773150249),(1249,923348435066822791),(1250,123709756727446),(1251,139648446742553),(1252,3383655),(1253,1031446924644434117),(1256,255046176163273525740431646761),(1257,15369691337),(1258,140754602959056),(1259,1153054011731583152),(1260,38388006967750141026107440),(1261,38387564232372776082063408),(1264,68009087940328049276493959),(1265,126035128835757662777286697),(1266,16711606441),(1267,3121461),(1268,209460992057394),(1269,1004420927826411592),(1270,37783101282035264676986933),(1271,1391681012522254396),(1272,4612235508163488948260),(1273,14020097521897922011165),(1274,10920801280799883444249),(1275,16711491737),(1276,117658213949526),(1277,14899929238),(1278,3121463),(1279,1612349146651058246),(1281,1121498015665127448),(1282,1396185707164614694),(1283,85772108308504),(1284,98966516727943),(1285,34155880916661281571020838),(1286,76775054650753708889129102),(1287,125909249630372),(1288,1657454962584436784),(1289,1400688211777126460),(1290,37783433282875301464260644),(1292,16711606453),(1293,314470321470415540720478142508),(1294,1121496374854353048),(1297,3449161),(1298,1153061709319880926),(1299,1711436584522055740),(1300,10846928735012546469897),(1301,1657456062096048176),(1302,9298240002969432588484),(1303,3449129),(1304,1387141674270367780),(1305,11990861078954968186946),(1306,1603349094557589540),(1307,12618144956902162448454),(1309,1139536614974398665),(1310,1396149973036736550),(1311,7674768858908179153032),(1312,1540282755445891091),(1313,309519165997544756919495245870),(1314,3121495),(1315,3514711),(1316,140204443983974),(1318,10920927384338698674214),(1319,130307229204685),(1320,1396185707164639270),(1321,936862535436533895),(1322,1711437685778513980),(1323,487341180580489076776048147448436835418128),(1324,13577312605488041173069),(1325,11437553330685045284889),(1326,24181209932205710035435528),(1327,54407417838835188703658039),(1328,8523395679379461947524),(1332,1121499673590669476),(1334,12101573072442572193860),(1335,311992929976338370547801489474),(1336,37783101322569309785456700),(1338,17114554525),(1339,169876224393224),(1340,1008890435613466677),(1341,10920981453922841731110),(1342,1040435979809603719),(1343,900799097895395409),(1344,1121500773102297238),(1345,16644276249),(1346,1720444882952634419),(1347,3481897),(1348,15237506057473788264470),(1349,936828446482432135),(1351,1153061709319880894),(1352,77078245453459833969107097),(1354,1144052860529279200),(1355,37783470270965980770877486),(1357,89464237222577360865640473),(1358,12147949665),(1359,137454121574547),(1360,16711606425),(1362,14020088513050473963580),(1363,138548935098465),(1364,140754199847065),(1365,14899372174),(1366,14020097521898996146268),(1367,229252201373749),(1368,14020088513050473570349),(1369,38388006967723750465134645),(1370,16711590041),(1371,12101573059248230899720),(1372,3210012724991399206937),(1374,15101255888),(1376,936859236566245509),(1377,169333179736117),(1378,1085481871150817416),(1379,15101255863),(1380,14093884496544566927454),(1381,14130701413051953504329),(1382,136905372737720),(1383,127008962560166),(1384,1607853794636169276),(1385,936832844864520327),(1386,936845489248239751),(1387,12618036865013211799574),(1388,14430027926),(1389,103915929854108),(1390,140203907621065),(1391,1062975421307985957),(1392,60150848751903525773131908),(1393,139104932864184),(1394,13134644792563942072388),(1395,886468435086330460110831534102),(1396,34156213174254881468891177),(1397,7416320781044350500996),(1398,8781474434586324025489),(1401,101166278189191),(1402,34156213174254881670037540),(1403,1612356293946564678),(1404,140752589529289),(1405,30527664611779644701933609),(1406,628943060570866151695617171481),(1407,140752589643991),(1408,101165338640517),(1410,11363649245956488470569),(1411,8855401035659521876039),(1412,38388006967746292735410224),(1413,136897654390896),(1416,1013430327111630998),(1419,8301940153461154889864),(1420,13208364209365737611302),(1421,15101255842),(1422,828762948898250902),(1424,1612349146651205670),(1425,1040445876621869191),(1426,7748766889280406320438368174661726),(1427,13577375657532561612848),(1428,1035913686403563617),(1429,8892344050210917417096),(1430,13208332683068834390054),(1431,92369244717084),(1432,8855121781692070961176),(1433,38387564200851427920691238),(1434,1085493419445952713),(1435,130857387729094),(1436,1720444885033402430),(1437,1135007172124975158),(1438,1135033560404377661),(1439,279807698139001512914401493030),(1440,9445881505701738938530),(1443,1022615853111144877463259627542),(1444,92369245184040),(1445,4685909891718528278553),(1446,139102919516317),(1447,1396163717401862163),(1448,99516003090456),(1450,61146779985817524438604509915531132972),(1451,13208332681418425950249),(1452,14698602649),(1453,7674777890300112208007),(1454,1396163716931960851),(1455,17181712599),(1456,13208440776058035019846),(1458,1022569606016082725675769102377),(1459,139648178307169),(1460,1135044010395533367),(1462,208924121587772),(1463,14020097521898996146236),(1464,118211393142934),(1465,1711436584052031547),(1466,38388006967746290587762729),(1467,1144046262788145343),(1468,279808000370424893023302664236),(1470,13245217148622694719493),(1471,208915598639163),(1472,1612345298024325127),(1474,1396220891536703526),(1475,1603340847884836932),(1478,210015244607582),(1479,63473212927221098099327446318045315116),(1480,15503769763),(1481,12101424440460527869977),(1483,9445872508401713111244),(1484,38388006967746293205270608),(1485,10920927381589449711621),(1486,127008023060630),(1487,118207567093831),(1488,139646433239092),(1489,2271899778577775274351287710793772),(1491,1445725307562344510),(1492,968389382095954055),(1493,108207052178234428816678950),(1494,9335115446478148223133),(1495,12101519016052702519301),(1497,4686035998005652791334),(1498,17181712591),(1499,127007083225174),(1500,115460939186842482959458398),(1501,1117025213370474697),(1503,9408961000907780808911),(1504,9408961006405741690977),(1506,17114800369),(1507,1794244),(1508,14430085321),(1510,8855446076609772716231),(1511,8523395679381877997718),(1513,127008023134343),(1514,1080983771162443888),(1515,4685743240939995267094),(1516,118211594543305),(1518,8523413684433464918150),(1519,1085478024403624071),(1520,15436906723),(1521,1080995317645164735),(1522,1387177408666705956),(1523,92369446510632),(1524,10537345076),(1525,1720444885033402462),(1526,16644276321),(1527,131951664087152),(1528,1085481871150817420),(1529,140754199961769),(1530,9335083949870005256360),(1531,792713258406576263),(1532,16980582641),(1533,1144046262788169902),(1535,981897982155882520),(1536,13208377720165559361615),(1537,1396172513025081391),(1538,3456759802610970293228846808983953707041439748),(1539,77380661434355418943291554),(1540,1117012568382750917),(1542,1148554810150936802),(1543,1711436586065690677),(1544,1076486768202145926),(1546,999917328065290393),(1547,140204444491960),(1548,1153060609606951141),(1549,314470925933311835585707646984),(1550,210560503685170),(1551,999917328870596761),(1552,4686036006804967432262),(1554,7342560826347343609896),(1555,140204444623032),(1556,14899929250),(1557,8486470663288422318214),(1558,1657386790648406055),(1559,101166412406919),(1560,101165338599559),(1561,14093884491596093440062),(1562,968375085223182471),(1563,6198786132583686111272),(1564,1085480223628624008),(1565,1333127614860410916),(1566,132504910110856),(1567,130857387704417),(1569,129757876101316),(1571,130857387728993),(1572,139648245415964),(1573,465523892125557326400555437718122614956036),(1574,33249260510085932839911446),(1575,1544791303614152742),(1577,1724940787072729168),(1578,1761476),(1579,15369650377),(1580,314470925933311835585707712529),(1581,314470925933311839435676106760),(1583,118210789040263),(1584,1603340847884836900),(1586,12617964804669589348377),(1587,1126026915805282482),(1588,563012082606710825),(1589,1720453),(1590,8523364146487838040226),(1591,1143998426447847477),(1592,15385147558008279416877),(1593,255046176679795866753950859272),(1595,1085494518957596873),(1596,1148544913740783817),(1597,17114521753),(1598,131957436235919),(1599,61147003104704680988997221355635703874),(1600,140203907621072),(1601,14698602646),(1602,1603336997177827369),(1604,196266852524068),(1605,1040449724913057928),(1606,810733705035440260),(1607,122060220809351),(1608,14899929223),(1609,15503483006),(1610,9335174029560946368712),(1611,1153045214564835473),(1612,1139547610225057865),(1613,118211594543254),(1614,9371927889075674161278),(1615,1040455223679312073),(1616,31133566520765789206003734),(1617,1720444885033271351),(1618,16980582625),(1619,76775645023140106882039943),(1620,1085481323140251784),(1621,17114800353),(1623,1337629569381580838),(1624,1711436584253612092),(1625,16712081633),(1626,1720444884832075831),(1627,9298280511169976664088),(1628,8892344050210917433480),(1629,118211594215559),(1630,1139543212245663908),(1631,34156213174253781957345348),(1632,1139536614974202029),(1634,77380661420845722727334094),(1636,1616862088905768998),(1638,14093884498192760496183),(1639,2576128491667288936085707345477676),(1640,169328817659957),(1641,38387564200843729929707537),(1642,1400689311288770615),(1643,138003609215111),(1644,127008022913159),(1646,127008962543780),(1647,15101190345),(1648,6267579042081335271672296522612780),(1650,140754468610253),(1651,1657386792661884945),(1652,591805162583386717836973244550),(1655,14093884491596093415511),(1657,628943061603883831368224251945),(1658,110514207260805),(1659,139648446742625),(1660,307041169708493862060008423452),(1661,999919526551462030),(1662,99143871148963304418385990),(1664,8412679160296561352741),(1665,262460819745340580137078677510),(1666,446468079699696563647250176208109058965570),(1667,13577312605487772540976),(1668,14093884489946423287870),(1669,1008926177124515936),(1670,1017933926739099795),(1671,4686022490505305563183),(1672,122060220588179),(1673,1387164214124494889),(1674,124259512541331),(1676,119687567288493311217205314),(1677,12618144960200965808201),(1678,11437373172956055117849),(1679,10920927384338698674184),(1680,130857387704455),(1681,12101424440460393652249),(1682,101165338615944),(1684,14093884498193834369086),(1685,38388006967746293205024816),(1686,8486515704233505439944),(1687,16644251676),(1690,12101528030949210136644),(1691,1085494519158907081),(1692,1144014920800567422),(1695,72543998803600184572494024),(1696,8892371100950639263949),(1698,1761413),(1699,14093884496544566927407),(1700,123709957939345),(1701,124826276812127629019258942),(1702,65894242622850079749456006),(1705,936859236700463249),(1707,15237474527328594370598),(1709,1121498023382663192),(1710,140754199961753),(1711,33249260523574189116170278),(1712,1441214007326769193),(1713,238052656472117),(1714,210564865777717),(1715,4686036006804967055413),(1717,15089828501747556081668),(1718,1711436585125765173),(1719,517249969098023311461261407400700556984364),(1720,14093884498193834369118),(1721,1441220607819104301),(1722,1657386792661942317),(1723,14905478176593219559468),(1724,1819524075560099884),(1726,115465624213973144219205694),(1727,1612356293946564646),(1728,15237582624166085640230),(1729,124825391327875845084078121),(1730,99135717629532080812924953),(1732,1711436586065633325),(1733,100066027905078),(1734,115461750888651257893732446),(1736,1878056573977665577),(1737,936859236700594329),(1739,208915598770235),(1740,1031438677636096136),(1741,169328347815977),(1743,7305658333200229924999),(1745,13208364209364596613161),(1746,114362699776135),(1747,1657386792527724585),(1748,1819512527802261548),(1749,981897982156128310),(1750,51177428023221085609379972057552691206),(1751,1135026966690889852),(1752,9371959419221405409406),(1754,981897982156013608),(1755,140200551743650),(1756,1711436585126035509),(1757,1121522762394681368),(1758,1819512527668027438),(1759,756690507694317608),(1760,1387177408264028189),(1761,1603338098971279396),(1762,9335083938325132976273),(1763,105015642783906),(1764,1612420065151197254),(1765,9445872513896116764834),(1766,1153060609606852813),(1767,8265109703064537825376),(1768,1441214007326769199),(1769,8302016732800453058632),(1770,1008906931979452512),(1771,16644251745),(1772,124826276857168573095288894),(1773,77682376317336683294261384),(1775,1148541614467727495),(1776,628949710696143916159818317878),(1777,136351724003460),(1780,1157563659410677856),(1781,12618036868861837647879),(1782,136349710737540),(1784,1117016417277452433),(1785,15237506057473787895815),(1786,136354543165644),(1787,7674750867052342616231),(1789,15369576612),(1790,1121528813467713737),(1794,127008760971375),(1796,13208377720165357772847),(1797,4685981958111478079561),(1798,1085493418036633764),(1799,1148554259522642124),(1805,108203546837467422882717769),(1806,16644177945),(1807,77078245453459833969164438),(1812,4685981949314176983088),(1813,140753663434957),(1814,1148557009844174920),(1815,1121528813467279513),(1816,15348154995619142377510),(1817,17181958369),(1819,89162190343223924555874370),(1821,13245334264205454065726),(1822,13577312605487772336145),(1824,101553310987325458780586009),(1825,10470228065),(1828,38387564200843729929641992),(1829,2576145826151499392545709246177286),(1832,1932095923027591238),(1845,1121520012474957848),(1848,810742502202318983),(1849,8707894651362471190696),(1850,139104060399804),(1851,7748194942240954539450896461873196),(1855,101167351931016),(1856,136901479833736),(1858,9408843893572164190248),(1861,11474446833129337110590),(1867,571990141716308016),(1868,9150274191577006022788),(1870,1130507972356915350),(1871,1387137825644027909),(1873,1148554809681158351),(1874,1153057860223770833),(1876,1153057859149889740),(1878,626470203840213424454034014365),(1879,1842034377115516977),(1880,17181712603),(1882,124809201172684),(1884,1396198906136027189),(1885,8855198339041673674776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec0a7ca190291 0x266c49a406180c2 0x99655087d883e7 0x33645db8c6d0119) (w 0xb7c55084830756 0x2360a480290bf2 0x2f7c139c1770f6d 0x37c0768741075e)) (q (w 0x99468086a10ffa 0x198c02c805511ca 0xb7c0a7803b0be6 0x2340a480290bf2) (w 0x3b41b7405580c2 0x1f1c61f83a301be 0x5f44f9858b0f4e 0x1b844b1879717d6))) (q (q (w 0x18402a84cf0dae 0xec2f986630fd2 0xa45508059029e 0xc5c15581ad0292) (w 0x6b43f487cd0ce6 0xec2fc8aa105be 0x17cc3318149029e 0x1faa02ac0610052)) (q (w 0x5240d680599542 0xa42f9865d00aa 0xf642e38bfa8053 0x2b3c5ee82570086) (w 0x15628b8029056e 0x7ea030c1770f89 0x2365ce8c8b070a 0x1dc04188170e51)))) (q (q (q (w 0x182046c3ab011a 0x27dc030c7eb0112 0xfc6d8866c8293 0x2bac1c28bc707b6) (w 0x17cc42383af074e 0x25c404688e7006a 0x94201fc14913ee 0x7540ff854b0b96)) (q (w 0xf641eb838515d6 0x17cc0288847007e 0x37c4e3403f8292 0xfe4fb87eb007e) (w 0xadc07080dd05d5 0x23601485f9007e 0x1f603e80710e51 0x52614681991071))) (q (q (w 0x2e820a7c1711019 0xcc447b85130292 0xf5c225846106e2 0xa41d7831917be) (w 0x2194028870d1206 0x2f1c64e41ad807e 0x6b4575838507b6 0xbaa0d6c08d108e)) (q (w 0x2bac0fdc0e901e2 0x94642383d7075e 0x6b43e2817d11ed 0x144c0e48da6835b) (w 0x2da449283310ac2 0x6b46528cb3088e 0x2bac1d783d90866 0xadc1288371070a))))) (q (q (q (q (w 0x240c2fc88470052 0xfc43280510e1a 0x26e41b641ad811a 0xadc24081fb0bd6) (w 0x211c1e885f90052 0xfe01f808d035a 0x2040e4c1770fd5 0x1f141e983af0e52)) (q (w 0xfc04681ad00fa 0x1ca403a81c8807f 0x1f43e2803f070a 0x33da01fc08d035a) (w 0x23dc0bd87eb01ce 0x3bc4e386b080eb 0x5c387407d8542 0xab2046c1e31206))) (q (q (w 0x78c2fc85f3194a 0x1d427e8029056e 0x32c40e741ad80fa 0x11bc33c86750d6e) (w 0x17402b86bb038e 0xaf40b7833b066e 0x239c07f8ab9025e 0x24f435387971636)) (q (w 0x1b5c36f86e11282 0x1fac4958317054e 0x6b443289f7194a 0x211c15b80030a66) (w 0xa3403a803f11aa 0xfe014807d0076 0x275a02bc9f70fc9 0x13e41a48bff04f6)))) (q (q (q (w 0x2f0439382e909e2 0x15c32e859d184e 0x1aa02bc5331492 0x188c5bf85610ace) (w 0xadc001850104d2 0x1ae26484cd062e 0x1d625986011289 0xa203ec28d0921)) (q (w 0x13fc24441ad9ac6 0x158455286230bb2 0xf641c183910fba 0x1f5c3d3808907b6) (w 0x71e219843d0882 0x11d463380d70961 0x14ec3238641034e 0x145c0128ea30a56))) (q (q (w 0xadc2af85610fba 0x5ec01f80570052 0x29c44c540d78be6 0x69e1b8858b0b52) (w 0x69c623851f0fb9 0x1ac24441a786e2 0x162c2a485bf0722 0x17ac3b58c3f03aa)) (q (w 0x17640d3848101da 0x71c06b8c0f0bae 0x1ce43ab877b0f2e 0x37c01d8317035a) (w 0x1f1c3f0802912e2 0x5ec01f80570972 0x1ac53a87c680d7 0x1e5c06b8db90972)))))) (q (q (q (q (q (w 0x18cc4b8803b035a 0x33346b2803a80d7 0x13f4014866d1332 0x1ac01f86190b6a) (w 0xd7411e853480d7 0xfc60e8ccc81af 0xc5c014828d00ae 0x1daa02bc2e50076)) (q (w 0x1f1c5e98c6b01be 0x15c3ec847302ea 0x2fe465b40578b6a 0x390a02bc1e300ae) (w 0x1f642398bd301aa 0x6b65e980d4834f 0x1a6a0e3c035034d 0x11cc63581c989ee))) (q (q (w 0x1f642f9866d039f 0x1f940e384fd018e 0x1ac17282e900ae 0x15c3f281c7196e) (w 0x15e17482e503c6 0xc5c035c33d1565 0x72c11ec03f03f7 0x17cc332865f0fca)) (q (w 0xec02b87db1966 0x17e401482e905ca 0x9465588d6e80af 0x3d431e86e71161) (w 0xcf424a8499098e 0x3d40da8bce84af 0x150a132c8b114a2 0x38cc01f427b822e)))) (q (q (q (w 0x3bc3e3831b1236 0x31a401d826d0052 0x1f3465987e50fba 0xc6c5a842ad80ae) (w 0x197c01f891b0613 0xec1368029055a 0x32cc3f287dd18d2 0x1fca156c0570f9a)) (q (w 0x151c10681b512ee 0x28bc31c858b0262 0xadc37a86f912c6 0xd72098c0290a2e) (w 0xcf42ff81310612 0x17e465582eb007e 0x9b465287e9055a 0xa415b8cb30fca))) (q (q (w 0x4c63ed80570f9a 0xab6014833d007d 0xea184c6571bd1 0xc242f94319956a) (w 0x72a156c131055a 0x23a4634830992fa 0xec42a8bc511e2 0x14aa1a3c5f905ce)) (q (w 0xc9c15281911422 0xc5c37b86fb1376 0x25f42c581cb0496 0xa341a38517004a) (w 0x9b42fc82e70076 0xa442a8bc511e2 0x15c15681310c66 0x7920aec15d004b))))) (q (q (q (q (w 0x2bec2b741e5851a 0x1da43b3820704c2 0x12841fe84190daa 0x81e30f8ca30c72) (w 0x7943cb87a514aa 0x14cc55a803b051a 0xab409882b70006 0xa402b885511da)) (q (w 0x574012803f0bfe 0x57418b831882bb 0x29e401d415d8262 0xa2c4614261956a) (w 0x373c45882bb0076 0x15fc621434781ea 0x1a14530838b1a16 0x189c13283470762))) (q (q (w 0xa455a85f30076 0x381431e42658a2e 0x2ad40554347836a 0x131c1a38a508693) (w 0x235c55a82650076 0x250401f85170692 0x9b41ae86f512c6 0x21541308bf911e2)) (q (w 0x2c1418c42658052 0x1bdc4dd826511d2 0x9b4014826106ba 0x72c42a8bf911e2) (w 0x31c02b802502ba 0x81a012c2ad0262 0x1e5c3d28a5516da 0xadc00185ff03ca)))) (q (q (q (w 0xfa0aec317051a 0x14cc0ae82079956 0x9465281cb0052 0x32cc42f4261855a) (w 0x98602b802504c2 0xc62132c27b14c1 0x2aca130c13104c2 0xb9c01d827b862e)) (q (w 0x72c13080290bf2 0x4c41568025194a 0xda2012c025040e 0x315463580dd0376) (w 0x258c5dc413188e6 0x20e436b85d70a26 0xa3424083711a26 0x86a103c1990052))) (q (q (w 0x86e1c18517156a 0x39c2130c211053d 0x28b43578ab50b06 0x145c7518c4319ba) (w 0x2982156c029056e 0x191c40a8265021a 0xd1e14f8c6684cb 0xec41a4c11316e1)) (q (w 0x684686836886af 0x315429783b300ca 0x15c01482b708e6 0xa8450e40658a2e) (w 0xdbe02b8029056e 0x14ac2c18a7517fd 0x16a42d582930356 0x1f1c4b18ccd007e))))))) (q (q (q (q (q (q (w 0x1f5c68381750ede 0x9b43ec8029018e 0x162c28b80570f9a 0xdbc01d8025188e) (w 0xa4e1b7803b0602 0x1f343ee8c690585 0xa4c0128e4300ae 0xc0654e80248527)) (q (w 0xa415b8c2705d6 0xc0401d436f80ae 0xdbc01f833d02ba 0x15c3e686190a66) (w 0xa4e14987e50052 0x3121b7c17516a1 0x33a42f980870b92 0xa415b8517188e))) (q (q (w 0x39ca1c2c02500ae 0x2ad4062824f045a 0x145c6238ce9010e 0x9402b8029056e) (w 0x93e0738800845b 0xcf40ae438b82ea 0xe2e1c580248747 0x2b4c1c583850459)) (q (w 0x1714135422d8526 0x145c2f98ab502aa 0x5560128057188e 0x8b40aa80390d0d) (w 0x55614980250c32 0x2fc116c2610989 0x2ad42f985c50cda 0x15c01482b70a56)))) (q (q (q (w 0x94623851709fa 0x258c6664261801a 0xc5c152803f0dae 0xa7c01d84c5051a) (w 0xa415b82110356 0x340128c470a2e 0x2ad40d743858322 0x15c13083850763)) (q (w 0x15c1d843858c32 0xfa41f285170c96 0xec436c8cdc8763 0xa415b8ce9070a) (w 0x311c28b829300ae 0x26e45914385804a 0x13c4324816a8763 0x3334413803f028e))) (q (q (w 0x1b5c621896306fe 0x6bc08482a50466 0x1c341d3836b0322 0xc5c1d88bdd128e) (w 0x17cc55a803b051a 0x15c01482b7070a 0x311c28b8293018e 0xe1c5604109804a)) (q (w 0x311c084800719d2 0x15c01482b70a2e 0x3032084c293004a 0x51e01482b719d2) (w 0x940aa8109082d 0x5565e2803e8213 0x2f020b5c38b0525 0x171c2f9438589e2))))) (q (q (q (q (w 0x34fa1c3c025188e 0x311c21183870436 0x15c084816b0a2e 0xa4c30c802509fa) (w 0x5ae55a82928213 0x33741308d3f02b5 0x1edc0c88321014a 0x1dec370817d1462)) (q (w 0x341c00389b9021e 0x13f415b88c519d2 0x145c01482930c32 0x9446c8c470b16) (w 0x9b40b5803b062e 0x15c084885311c2 0x15c14986190436 0xfa087c10911b2))) (q (q (w 0x14cc2da87ab0746 0xec08786190052 0x214c46c851702d6 0x237a084c0570212) (w 0x16744eb85d30842 0x97c32e8bc1070a 0x14cc0ae8afb007e 0x214c08480250c32)) (q (w 0xa414685b500ae 0x1c9c01f410f862e 0x940148335067a 0x56c087831882b7) (w 0x31a418c410f8526 0x15c429810f11c2 0x3aa087c1090526 0x15c0518b4918d2)))) (q (q (q (w 0x28e0848293004a 0x1fc437084b90365 0x31a418b80e7054e 0x42401280570ac2) (w 0xb9c01d8029051a 0x303a051c2930146 0x39c3ac416b946a 0xa4c05180250367)) (q (w 0x35a1c2c5b50147 0x5743d2885b0dfe 0xadc0018ccd1766 0x14cc0aa83170c32) (w 0x42401280570052 0xc640ad8385021e 0x2a52051c0a30526 0x31c01284fd0392))) (q (q (w 0xc1a06bc0a30c32 0x1fc4016802b19ba 0x940ba805701c6 0xadc01d8a1d01ae) (w 0xc04015c02900ae 0x2c040e4866c805b 0xb408982e7078a 0x31c01284fd0056)) (q (w 0xea015c0a30c32 0x19b419e83c502ba 0x201c07181c9007e 0x5d401587e510be) (w 0x13f402b80290a66 0x28c30c80c7004a 0xb630c83a28057 0xa415b842b0a31)))))) (q (q (q (q (q (w 0x9455a836e81af 0x2b4c06d83e68213 0x36d4071845d0136 0x1eb43f8818116b2) (w 0x2ecc0ae81b50f9a 0x28c30c80c70a66 0x940be81750b6a 0xac0ad81090076)) (q (w 0xaa051c02900ae 0x28c01f402b978a 0x25f4480402b8056 0x9942f940a38056) (w 0x945e280a3188e 0x3411640a3818e 0xab40a380bf0712 0x2ad44be821b102a))) (q (q (w 0x145c02b8029056e 0x18cc3488025188e 0x2fc3ba85f2817f 0x28e319802b0146) (w 0x26fc2d58dcb05d5 0x1fa4623860b0cae 0xa415b80a30fba 0xac063802500ae)) (q (w 0xfa42bf853a8147 0xac3f4851707ca 0x319c157862e817f 0x2eb2071c60d08ea) (w 0x38c5ff8e430b5a 0x31c29381c71982 0x311c28b802b0fd2 0x136419040e3804a)))) (q (q (q (w 0xadc087c4290213 0x311c28b80570052 0x131c67d4147804a 0x9b421e89db1c86) (w 0x55450787d682ab 0x2ffc2d88b7704b6 0x145c19e80e3028e 0x1fa42f986630fca)) (q (w 0x15c01f87cd0056 0x94623858b0052 0x76448c40e3817e 0x2ddc12d81550fae) (w 0x31c1f585b10662 0x198c3f28517067a 0xa402b803f0f9a 0x33740128c470b16))) (q (q (w 0x38c62185810be6 0x2ffa071c02b0fd2 0x311c05f80e3021e 0x9415b87dd0a2e) (w 0x2fe01480a300ae 0x176c15d80f50641 0x1dbc37689630c72 0xcf415b8d070ef6)) (q (w 0x28c01f802504da 0x422071c58b0052 0x38c46481098a2e 0x10a40148057056e) (w 0xa415b810881c7 0x38c02b88570852 0x38c08488fc81c7 0x15c15b859f0852))))) (q (q (q (q (w 0xd5c46c40e38052 0x38c6238901002e 0x2fc012802b00ae 0x5c09888d881c7) (w 0xac06380571202 0x31c0324109817e 0x2ad441d40658212 0x19435780070022)) (q (w 0x2fc02b8029056e 0x196084851701c6 0x19b2071cbf51b5d 0x10a40718a3b1a6e) (w 0x145c62385f300aa 0xac01284fd00ae 0x19405f8ab50716 0xe2c05f40558146))) (q (q (w 0x15c55a83be80cb 0x38e0328517017e 0x16c423a8217068d 0xa415b8bf90c1a) (w 0x2b4c3e1410987d6 0x9842e3802702fa 0x17cc55a81090cda 0x2fc051802b09fa)) (q (w 0x340128c4707d2 0x145c07186af000e 0x15c02a83eb00ca 0x4c2013c029056e) (w 0x2fc0138055818e 0x5d4073880a804f 0x28e012802b00cb 0xc6205fc657046d)))) (q (q (q (w 0x17cc32b803f0002 0x15400b885311c2 0x15c01280a317f2 0x156013851b0052) (w 0x2fe43f281a70049 0x15c013851b002e 0x15602a802b0fd2 0x9415b8a9d05d5)) (q (w 0x28e2fc802900ae 0x6429800111c1 0x940e68475040d 0x17cc32b803f004e) (w 0x38e0518ab50076 0xdf4084c45707b5 0x19bc04383cf01c6 0x39c0518055004a))) (q (q (w 0x38e051802502ea 0x38c5f380e70145 0x942678057004a 0x38e2f98657007e) (w 0x406b81330e01 0x28c55a803b01c6 0xa45fc8657007e 0x17e4013802500ae)) (q (w 0x92000c0550be6 0xac00087e900ca 0x9603287e88003 0x42013cb9b036d) (w 0x141407085430036 0x1ea2015c0f11322 0x11840bb805582de 0x32cc01580ef0a12)))))))) (q (q (q (q (q (q (q (w 0xae000803b0be6 0x15e65980e10a85 0x10c2a582b70641 0xe9c1ec80570082) (w 0xa4078802b088e 0x3c41b6402b8076 0x10e23b85eb0762 0x114c22383031a99)) (q (w 0x11d423b804300af 0xec659818d0056 0x10e005834c8057 0x1ddc3a088851925) (w 0x2032c39106d6 0x36fc43140a382f6 0x28c16c800081af 0xae01d802b01c7))) (q (q (w 0x1cba087c17b0eed 0x26e4545413182f6 0x83415987f28267 0x145c39e804f1066) (w 0x17e4659818d01c2 0x108c284404f994a 0x13c1988b37194e 0x38428b873d1956)) (q (w 0x13e0718cb3031a 0x9b44fa830f004d 0x1fc44008d7316de 0xc3fd8805100e) (w 0x3dc0b7833d056e 0x1bfc37686c71286 0x9e19e87a50f3a 0x32940e584c71946)))) (q (q (q (w 0xa401f84fd0002 0x25c40278cb30a12 0xec01580ef01c6 0x12042f58d2081ef) (w 0x17fc65a858b06e2 0x32940e5803f004e 0x32cc01484fd0002 0x5560b78000828f)) (q (w 0x1fec3f883cd0ff9 0x131c459843302aa 0x72c01f80271946 0xa427e8001194a) (w 0x51c659818d000e 0x25c402780ef01ee 0x9e01d802b01c6 0x3be20f84230a89))) (q (q (w 0x38401380f10a85 0x9e01d80e31966 0x38c1f28bbf0431 0x8ec5a040f7809e) (w 0x116c2018401050e 0x4415982b10b56 0x21ac2408bc7129a 0x13c0c689710a0e)) (q (w 0x3842a180f70cbe 0x38c27580e31966 0xec015802701e2 0xae18d87fc804f) (w 0x241a013c0270bf1 0x5ec46b404f8022 0x3de0bd88c681c7 0x89c027c015009d))))) (q (q (q (q (w 0xaea0a3c18915fe 0xcf42f085d919aa 0x10e008804282ab 0x56e33b83730e41) (w 0x11cc0b781ad0ffd 0x17cc332838d11e2 0xa84000812b0146 0x4c20aecbf9004e)) (q (w 0x31aa098c00101be 0xebc032800b08ea 0x401481310756 0x7dc67a8aea8017) (w 0x2c5c8854903aa 0xa415b813105d6 0x9c15080010256 0x31e4336400b8bf2))) (q (q (w 0x5742f9800b18ee 0x2f642778eb48017 0x1962f583ab092a 0xbac33680771bb5) (w 0x1e9437082a90322 0xadc2a5858b17d6 0x414682a10256 0x18cc1d7802702ba)) (q (w 0x75417541318052 0xa8409582b70262 0x131c0008029004e 0xbac0ea854a8263) (w 0xadc098803f0c8e 0xa84000812b0052 0xebc2fc85f3004e 0x4c416280f28263)))) (q (q (q (w 0xa84095800d000e 0x3ad42f28001004e 0x3341b440078016 0x13c42408c6b0962) (w 0xa8452f40cd807e 0x1cbc20989f88263 0x1204635836901be 0x1c06680010052)) (q (w 0x17ac0c785e51d6a 0x10c2003c00b00ca 0x152c0fb83cf0146 0xadc175866d0b52) (w 0xa401382a10256 0x17cc2fc815d0002 0x2e2da8007074e 0xe9c41784491bed))) (q (q (w 0xa415b82eb015a 0x9c15080010256 0x1e00580070bf2 0x1c005c17b0395) (w 0x72a003c15d0002 0x3360ae80658146 0x6062ff8cd51161 0xdf421880890211)) (q (w 0x287400080a3000e 0x9c150812b056e 0x8f2003c0010052 0x57400380b11956) (w 0x2382084c029004e 0xc5c19e81091572 0xa46598cab007e 0x57400380b10002)))))) (q (q (q (q (q (w 0x32cc0274109804e 0x327c5e4847317b2 0x30a2003c109000e 0x4262728cb3031a) (w 0x5aa0c6c1a118a9 0x1b7437087550f2e 0x33420b5c317054a 0x131c0c7c9970f32)) (q (w 0xc5c0148d451166 0x20b401f85ff004e 0x20b40e7815d0396 0xfa084c0a30212) (w 0xc5c0148cab00d6 0x32cc47081a7804e 0x6b6084815d11ca 0x6de30f89e719a1))) (q (q (w 0x42400081ad01c5 0x6b6300848a8213 0x3de000800701ed 0x4ac01482b71439) (w 0x71e01382a10002 0x296c0c085b91425 0x17fc07f831717ae 0x28c0d388e88393)) (q (w 0x37c0998776839b 0x6a453a853b04d6 0x32ac69f87ff0f72 0x72401f8ea3038e) (w 0x73428b816f02ee 0x57401380290146 0x408485b5000e 0x6dc0d686d6800f)))) (q (q (q (w 0xadc001828319a2 0x16a402783f10267 0x67401f8a75181a 0x5bc0b581c90ffe) (w 0x16d40148027051a 0x1c2b080010212 0x6a6013831711da 0x6a465581c9007d)) (q (w 0x42401480270146 0x65409941a98002 0x67418b8d1d06b2 0x4ce146856102d6) (w 0xc5c0998aaf0dc9 0x144c05181a711da 0x42400080290352 0x13a003c007004e))) (q (q (w 0x6242858bb509ba 0x1c0d380f68267 0x422003c15d00ca 0xa400080cd0826) (w 0x3de65988ec80cb 0x29520aec0071222 0x250c3b48c0f07fa 0x1b9426984d50482)) (q (w 0x2f5c52d88ef0302 0x3fc15b8003062e 0x1c066815d0bfe 0xa400080270212) (w 0x601f80650a66 0x32ac4784027978a 0x400380a3004e 0x46b388ca8003))))) (q (q (q (q (w 0xea003ccab11aa 0x221c003802792e2 0xea003c8cf13ca 0x1ecc62b402985ca) (w 0x250c607855f0706 0x226c2ff8ac90f3a 0x279401d888f112a 0x2dba01fc00112e2)) (q (w 0x7e44f2888d0636 0x186045806080cb 0x14145c3837107b6 0x226c4818bf30ac2) (w 0x223a051c001121e 0x1d4c0518d7113ca 0x1943c6879312c6 0x131c0588007007e))) (q (q (w 0x2252032c0011956 0x19603280a393ca 0x35c4066c96516dd 0x203450c88ab0213) (w 0x1fd440388031002 0x32ac000803f00ca 0xfe0588007098e 0x359c401816f1b75)) (q (w 0x25c4058803b0002 0x137c0274065807e 0xf6c1ec837d084e 0x57426f8db082bb) (w 0x1c655806500c2 0xc6c66840078162 0x328c3d286e1004e 0xfc0038925100e)))) (q (q (q (w 0x1e05884c71956 0x2f54230808901a5 0x5dc27484df0f7e 0x364a01fc35d04be) (w 0xba455482450a0a 0x18646787e51d76 0xfc032c317004d 0xcf465187a50dfe)) (q (w 0x249403080a3098e 0x1c0588cab119e 0x2246cc8daa807f 0x223427484df08c2) (w 0x250c0bb8b6f0f62 0x223c44d8d710f3a 0x131c00085f905be 0x1860588cab007e))) (q (q (w 0x364a051c9e5110d 0x1f42069c08b048a 0x17ec28280d313ca 0x1c05180611ab6) (w 0x328a030c0b100ca 0x11c58b4065819a 0x97c13881ff0f8a 0xfd45bc40d380ee)) (q (w 0x1dea0aec5bd0b86 0x1804069815d0922 0x27a460786231b2e 0x57c0c8819d01aa) (w 0x42b08065121e 0xc5c14682b70006 0x240c0288dfa80cb 0xfc030802700ca))))))) (q (q (q (q (q (q (w 0x1c65584c70162 0x2c4013831700d6 0x9a003c061007e 0x446580611ace) (w 0x2c4655800711aa 0x3a2c52d4007807e 0x32940034027867a 0x32cc46740079966)) (q (w 0xec00088cb1ace 0x235416f888705ca 0x5dc3da403f9956 0x196332850a80c3) (w 0x13f401f806b8396 0x724051403f800e 0x34e56388868147 0xec0518d67118a))) (q (q (w 0x233c00088cb12e2 0xfc57180b1159a 0x1f5a01fccab11aa 0x356a01fc03f13ee) (w 0x25c401d85f91ace 0x13f403580011b76 0x30bc5f7406b800e 0x1f92051ce2f05d2)) (q (w 0x1c03580a31bfa 0x2bcc0f04007807e 0x455080510402 0x27b2028c08b05d2) (w 0x1443f5406b8a2a 0x1e01f8cab000e 0x15a01fc39f1c95 0xbd462b83db08ee)))) (q (q (q (w 0x67457a40518706 0x30ea051c2690aca 0x1d8c6be415d837a 0xfa45cb41818f4a) (w 0x426e86168313 0x15842b38cfc832b 0x24ec2148a24834f 0x13e474241a989e6)) (q (w 0x17602e812e835b 0x1ad20e3c3a50691 0x14bc61241c981da 0x11dc2f583d307b6) (w 0x1dfa0e6c3830902 0x2cbc3e641cf8c06 0x35c18b82c283ab 0x5ec0ea40d78c32))) (q (q (w 0x2a0401d41d582ea 0xfac276882883b3 0x4d4052813e83c3 0x4fe362816502d2) (w 0x2d412c8aab186d 0x113c22d8db509be 0x7de150829e816b 0xea0fcc2e70075)) (q (w 0xa84079420185b6 0x386070803a81e7 0xea078c0f10075 0xa5401d420785ae) (w 0x6ae0d5803a8433 0xbaa10dc2a105e5 0xa8417642278542 0x6be15081ae845b))))) (q (q (q (q (w 0xea11bca690075 0x2c7401d423d8646 0x916150889c8483 0x2b6a130c9b70075) (w 0xa8417e42658542 0x2ae15080aa84d7 0x323201ac2a10069 0xa8450442838542)) (q (w 0xee499803a850f 0xaaa0bfc2a102fd 0x46c3a042938326 0xd0c07d42958242) (w 0x7aa07dc28d057a 0x3ea14fc58d195e 0x65c0c98a3d0682 0x1b744a08a87085a))) (q (q (w 0x10fc4ed40fb8dae 0x17cc47142a184e2 0x1d02156c8e30cca 0x5cc3e042af95e6) (w 0x1f040b988088563 0xaee223892e8567 0xf4c1ed804504c1 0xc740ce815e84c3)) (q (w 0x26ec4a1829c857b 0xa1c011836a853b 0x14423b805707a6 0x14617a8c570706) (w 0x15e2a18cb31175 0xeb44b38b110021 0x259c4e2801485af 0x15a00acbc90196)))) (q (q (q (w 0x3ca065c99501e2 0x11cc00a80cb18d6 0xda408b82d6802b 0x3a406e80c70902) (w 0x32e5e484730256 0x26542a1845f1579 0x32c00a80df01da 0x32e0a983dc802b)) (q (w 0x143a0a9c4e50c25 0x64c11042d789c6 0x5d407387fc8443 0xb6e19e89c085b3) (w 0x208a172c1bd1765 0x34a20f5c1eb003e 0x33246bf40cd819a 0xb9e19e883d0bb6))) (q (q (w 0x1ba441e875f1afd 0xbae19e8a510b1a 0xbb60de833d1079 0xae18b8be90055) (w 0xb3c169829b055d 0xb84015891f066a 0x163417688890216 0x239c47085ff04da)) (q (w 0x199432f866911ca 0x446d88530be6 0x238c4fb88e301d2 0x42e2c683c68057) (w 0xbe2157c28d1a25 0x25044e48a3d066e 0x24fc582856d0dae 0xb6446b42f3837a)))))) (q (q (q (q (q (w 0x2fb4479402b8056 0x1a5444f879a85b3 0xe643c542fd81ba 0xa9c0c981970bbe) (w 0x107c02143018556 0xe0c29483d70802 0x1a5444f84750bd6 0xbf662b82fd01ba)) (q (w 0x3ca181c44b16b5 0x12042f584770a5e 0x42190c2fd0706 0xdb459a80771952) (w 0x37c2f58475048a 0xe0c34a848101da 0x11243a442458642 0x1a543a643218022))) (q (q (w 0xc8e1c1824501c2 0xc8c19084551b49 0x2f1c12280f10706 0x11d402142458706) (w 0x13409e404388ee 0x13c6e2866a827b 0xaec38380d90b2a 0x23cc40487c105ea)) (q (w 0x9140bd816f02ee 0xc0a190c2fd0fce 0x16dc57b430380e2 0x1222191c6230c42) (w 0xe7449e89c913fe 0x2fc21a0c4cd0b1e 0x6a40c643438136 0x13944088c288353)))) (q (q (q (w 0x2ac21a3c1d510aa 0x17fc3708ce10f2e 0x1241638d9e8693 0x4d406c813f016a) (w 0x4840bb87ad1a92 0x16d41a381c901da 0x218416585090bf2 0x12411382c28093)) (q (w 0x1f3443085f90596 0x212c6b380ea8093 0x218400088591542 0x19a428540498092) (w 0x126024885f10c2 0x2184024884310c9 0x12403280b08093 0x2fe442f404990c2))) (q (q (w 0x1240ea885480cb 0x2d62f988608093 0x21841c1817f0171 0x215415d8260826b) (w 0x4d44258297004e 0x25f45e387cd10ca 0x2164408838305fa 0x131c1a388530002)) (q (w 0x4d643085b50092 0x14420bfc2c31c85 0x62415d88610cca 0x4d40ea88550cca) (w 0x16a09ac5b510c2 0x4d442888651c16 0x442c834710a6 0x15fc0d6405b90c2))))) (q (q (q (q (w 0x124430805b12de 0xd1c4298135002e 0x73202dc86100ca 0x75442a80b50a0a) (w 0x35c08440658092 0x197c432866910be 0x131c0ea8855016a 0x216402d88630092)) (q (w 0x214202dc8610002 0x16c42b8065083a 0x197c334886510be 0x131c0ea8855016a) (w 0x21641a388530092 0x16f2024c8610002 0xc4c13482a50446 0xf601e8d0280b7))) (q (q (w 0x8f410e81ab046d 0x16ea032c2010482 0x13a464b40b5886a 0x4d626d87d481af) (w 0x1f9a0c4c02915c5 0x2a0a0d5c18901d6 0x6260d581890586 0x1e84219872b0ce1)) (q (w 0x7043af876f0a12 0x376426384d509a6 0x10741758e1b0b1a 0x24a4055833d1216) (w 0x1e0c49081e70cb6 0xeec27e82b70006 0x6241568c9911fe 0xeec00b82ac8313)))) (q (q (q (w 0x121420e40178312 0xa820c4c0ff0b1a 0x8e473a41ab8b1a 0x2ec22d8df10142) (w 0x99431640a18186 0x207a0d6c60b0b5e 0x148400f85630cfe 0x6145b041c18a46)) (q (w 0x1ec03788ba830b 0xfa423441c98092 0x133c39d41cd87d6 0x21146c485971cee) (w 0x258c4a541d58bfe 0xe6a11bc58d1392 0xa440cb8301129e 0xa9c15585df051e))) (q (q (w 0xb244a68496847b 0x90632f8c1709c6 0x904164818317c5 0x38f2120c001182e) (w 0xa863f287a71662 0x238c494841d1215 0x14ac2f2862a854b 0x127a156c5750cc6)) (q (w 0x1af46bf847f025a 0x23842c6823705da 0xac3ec800111b6 0x38a096c1e3067a) (w 0x38e01587d9194a 0x193c45e8dcd009d 0x18e211bc6570c16 0x38c47142c798a6))))))))) (q (q (q (q (q (q (q (q (w 0x81610280488593 0x231c3dc826f1835 0x9be47888f711d6 0x122165c2fd11d1) (w 0x6f452e407380e6 0x408687d28603 0xc4e4578628821b 0xd1e44682fd110d)) (q (w 0x1e003881d0091 0xd3627a84ef1a15 0xd5e2b384b712d5 0x374a1b5ce43117d) (w 0x5ec3dc436d88c2 0x5f43ed436f8f4e 0x26c545437d82ee 0x371c21287af1bea))) (q (q (w 0x119441f80a50702 0xb0c2fc851c8703 0x3ac28e438581d6 0xe1616183850402) (w 0x13a1c3c51315bd 0x20fa1c5c4ed09e6 0x43c2a183691966 0xaea087c369018e)) (q (w 0x197c0ca42bb88be 0xa560928294832b 0xdba1a6c4e50699 0xf946a0436986fa) (w 0xdf60008cc486df 0x2e8a1c6c54f0d31 0xd84304439b8a9e 0xa7618b829c86c3)))) (q (q (q (w 0xd9211fc5ff047d 0x5464a4365832e 0xba617480488747 0x9e402443a58bf6) (w 0x68e0d1804884f3 0x12216fc2df0091 0x9d4024427f84fe 0x216042804884eb)) (q (w 0x122044c0890091 0x1fc024408b8116 0x1ee03d804880ff 0x122037c06f0091) (w 0xb74024407780ee 0x81e103804885bb 0x1220e9c1d30091 0x20c02441a5834a))) (q (q (w 0x7460e880488107 0x122014c0290091 0x7fc02442038406 0x77e0f181de8093) (w 0xa020d7c1e3035d 0x78c17841ff83c6 0x23e0f1808e8503 0x89a10dc1e30435)) (q (w 0x78c116422783c6 0x14b411981ae83c7 0xba42fc422d8a52 0x43e08784808467) (w 0x31e09580c70db5 0x1c2a087c473021d 0x15e02b8777018e 0xf6a178c0290bf1))))) (q (q (q (q (w 0x9fc59543a78112 0x3b42a140938126 0x245a05dc0bb014a 0x494456834f085e) (w 0x9e403d80c48757 0x74402b4095812a 0xec62cb8972875f 0xece3d1876102ad)) (q (w 0x2ada09ac4e10269 0xefe46887c100c6 0x75a1e2c0f51511 0x27d40f781bf0042) (w 0xe5c3688a2f1056 0x75e5118d8500ce 0x23a05ac58f0169 0x45402b408f8046))) (q (q (w 0x15a08acd25026e 0x1aca08ac1150f5e 0x82e10583c98622 0x15a06dc0db00ad) (w 0x55a1e6c0ed01be 0x19620abc4c70722 0xf3e2398ad91936 0x46409b895301b5)) (q (w 0xcf42d240db9602 0xf4e14882a887a3 0x19321d5c4f70755 0x13dc089837d0306) (w 0xdf607688b28307 0x30a21ebcbc511e1 0x3221f3c82d09ee 0x67c60286ad0276)))) (q (q (q (w 0x180419d8da90dbe 0x2b0c0af86e505ee 0xa7414681b71572 0xb7c44582bd062e) (w 0x22942b08c690bf2 0x23c400088eb11da 0x25c256413b978a 0x23a41c18da5012f)) (q (w 0x3b406f80570276 0x23cc5e2814d0586 0xcdc1b2413b8c32 0xae45ae8c0302ba) (w 0x1b5c36e8941150e 0x6a20aec1bd051a 0x289c5ab41a988e6 0x1b5c37089c90f2e))) (q (q (w 0x177c5c28654836f 0x27246d18b570b16 0x315217bc1bd1282 0x2eaa19bc34d0712) (w 0x2c9449b84c7036a 0xcee2c689c912c6 0x30e21b2c5cf035d 0x2e7c1e1437f86fe)) (q (w 0x7b21e1c9631866 0x317c02b41ed8d7a 0x38ec5b043e995c2 0x2b644fd8391098e) (w 0x100616f85f887d7 0x1af44dd88130785 0x6640df81ef0d7e 0x100e136858d1abe)))))) (q (q (q (q (q (w 0xb040c28043131d 0x367c50683910752 0x3632160c9c3014a 0x1af46c889630616) (w 0x17ac11643a98d7e 0x10562398c2a8827 0x13602682571115 0x30ac022c04515b1)) (q (w 0x11220bc00108e6 0x94c0ef40418082 0xa6c08f8235059e 0x47e6c081ec808b) (w 0x7b609b8073095d 0xb4c168824d0405 0x260c14d83ae8407 0xabc1654235930a))) (q (q (w 0xa3450286e51376 0xb8444581bd03f2 0x447582330bf2 0x94e63483d6849b) (w 0x2f144c3815d11e1 0x94c47a860b0cae 0x93447b82fd11d2 0x17e417081f91116)) (q (w 0x8cc00088eb11da 0x1d8c3638a4c849b 0x256c1a889d106aa 0x222a129c397037a) (w 0x2b0c18442af9542 0x2f1447880eb02ba 0x8cc00088eb11da 0xb462fe86208597)))) (q (q (q (w 0xab2165c2cb055d 0xaa447a830b0322 0x26ec1468ac3054e 0x294447488f10dca) (w 0x23ac0de825305d6 0xfcc22241918002 0xab62c683488553 0x2c9c2e084390ae5)) (q (w 0x64415743518b1a 0x231c16588f701d6 0x6464798233049a 0x35ac20d848d1a8d) (w 0x1dbc3d088210e56 0x1d844e4875f148e 0x16341cb8e1b0146 0x2fda126c41d09aa))) (q (q (w 0x15c13c809900de 0x2ce2165c0df084a 0xaaa1aac33f0b32 0x3b402b43d794ee) (w 0xbae0de82ea87e7 0x10661c184130901 0x25cc5f582430bb9 0x17fc28a8a1b0c72)) (q (w 0x15b40ce85208487 0x107e18e856d15a2 0x1742211c4cf1bd5 0x7fe2d9822b03fe) (w 0xf7a017c02f035d 0x3ca115c4e31bbe 0x3a7c625429b8536 0xf7e49685e108da))))) (q (q (q (q (w 0x142c27384dd1341 0x9e411d442795f2 0x15a11dc1a50132 0xeba039c07300fe) (w 0x233203fc2030346 0x49c01d41a38ae2 0x235a01dc20703a2 0x3abc1f141d18322)) (q (w 0x335c60884948407 0x81e32886530bce 0x26821d7c1b51631 0x2a44d043e38af6) (w 0x2400780568153 0x186c5aa40098026 0xa72007c4b3096e 0x8ea009c3c9071a))) (q (q (w 0x2724168423b8b02 0x7443ed42d19286 0x26413c80c483a3 0x179c1c882f6818b) (w 0x77a17bc4970936 0xcd470f442984aa 0x2c0408a442b9ac2 0x11e0238428822b)) (q (w 0x4440b48a911d3a 0x10b611483848853 0x2852188c31116e5 0xc5c0f2442f862e) (w 0x1bc03d854283cb 0x10fe6de878a8863 0xee630e80cf0771 0x826104839b1ad9)))) (q (q (q (w 0x31a220c66116bd 0x3c11e40c781d2 0x3e1e4843d04ce 0x2a607280a90185) (w 0x11444d0426784fe 0x2a613f80e50152 0x2a12085c43d0215 0xb52222c28b0a7e)) (q (w 0x5a412a861d0bea 0xe3212ac1190696 0x2fa1c6c5571226 0x1f02223c00909ee) (w 0x99e5dd880f04ce 0x17942d385251341 0x1b0a224c5d50b9a 0x114e5fc845181ce))) (q (q (w 0x7c222ac2df05a5 0x111c3f5445d81ce 0x11543e8444782f6 0x48c1f58335067a) (w 0x11cc65d83890fba 0x30a1c4c0010fbe 0x18745e687a704be 0xcf412b81ab13b6)) (q (w 0xe242fc82df0fa2 0x1f7c3eb858d087a 0x131c239800109fa 0x39c0bd80c38082) (w 0x84410b8eac8357 0x1084027820f03ee 0x10041d68be107b2 0x111c0d58bc913a6))))))) (q (q (q (q (q (q (w 0xf3406f804108ba 0x40738c2918aa 0x106004845108a6 0x13b41f1404f97da) (w 0x242d1896f017e 0x6b42c2826a8357 0x2fc14486570716 0x6ac004800112de)) (q (w 0x26845f08d148357 0x105464d8bc913a6 0x11cc141828701e6 0x1cc61a810e835b) (w 0x31ac0d682e901ba 0x104027800108e6 0x13e07387e68083 0x12e40fbc4511011))) (q (q (w 0x2a52107c041124e 0x2461484fd09ee 0x2d9a108c20f0082 0x8442fc8bc505d2) (w 0x63c3e84211841e 0x131c16f82e902f6 0x17fc18b8c290bf2 0x84610782110012)) (q (w 0x371c10e8299059d 0x32dc2fc42178012 0x83c108817b043b 0x322441140418082) (w 0x39c3ef420f8332 0x93c3ee42119006 0x9ae62487ea849f 0x1f5c136843d1611)))) (q (q (q (w 0x13d44e542838fca 0x844107824f050f 0xc5c6148c5506e2 0x7dc0bd80090002) (w 0x1f9a0fbc0410972 0x84214cc17b1bae 0xb3e000817b02ea 0x2fc32b8dcd0715)) (q (w 0x36a1c4c0090c16 0xb3c14c40db85c2 0xe2e0ba8802859f 0x1014051894f1abd) (w 0x17c21d6c58d04da 0xe2418943e381ce 0xe26239860b0cae 0x5341c4817b04d5))) (q (q (w 0x8c42ed81848843 0x111c0bd824e888f 0x17e41138c5f0722 0x7c41b884c7050e) (w 0x30a462a80e706c6 0x241f18421029a 0x22321f1caa703e3 0xbac22382871542)) (q (w 0x31541b88c29098e 0x43c08b8ad90722 0x242398c6b01ba 0x83c14388fc8843) (w 0x6b42108807062a 0x30a462a8c6b06e2 0x6ac67b800108e6 0x1040f883e30012))))) (q (q (q (q (w 0x6ae167829903ee 0x2c2a0f8c11901b5 0xbc29443e38b6a 0xbe60c85e5197a) (w 0x32ec3a789630889 0x22641188823024e 0xf442638371021e 0x30a462a8c6b01be)) (q (w 0xf8c5fc800908e6 0x1040fb82990356 0xa1c62a410f859e 0x2fe400489011852) (w 0x7dc14c81ab024f 0x31ac0d6410f821e 0x83a0d6c00108e6 0x31541b881490afa))) (q (q (w 0x5263318d5d0a2a 0x1e2462a8371041d 0x43c09381ad0292 0xb3c14c81f70082) (w 0x15d401740418356 0xf04475402f8cc6 0x49e14388e8821f 0xe8c47441498cca)) (q (w 0xfac3c7804c8357 0x23c42c680a31af2 0xe8c0d588f711da 0x31ac1b18389050e) (w 0x43c2398c2918aa 0x1c7c5fc80090002 0x534020861907ba 0x43e6598126809b)))) (q (q (q (w 0x23ac0d5c66916bd 0x31541b8810f041e 0x2418b80011852 0x63e2ff818e821f) (w 0x32cc16f88f71116 0x30a42fc8bc5098e 0x43e0878009062e 0x7de475820f024d)) (q (w 0xf9c47b8109024d 0xc5c00088eb11e2 0x315427284c70396 0x72c08780091852) (w 0xf0a026c041009a 0x43e19e89411d72 0x222a093c32b0475 0x1120f8c2eb03e2))) (q (q (w 0x290a006c001001a 0x163419989d9086a 0x113c22d89a0808b 0x13602681ac841f) (w 0xdc453c800103ed 0x7dc17481ec83ef 0x30a462a8c6b1b9e 0x1fd20f6c00908e6)) (q (w 0x79a0fbc80705d6 0xd6c62a80150342 0x7b20f3c665176a 0x136020804d1312) (w 0x7720f6c66716bd 0x5dc3e08abd169a 0x13402088f30fce 0x113469687d483bb)))))) (q (q (q (q (q (w 0x542998abd08b2 0x8c6026804111e6 0x242c2728c6b0d35 0x10447984730462) (w 0x3872118c009009a 0x18cc118866b028e 0x77402088f30fce 0x11041b14147809a)) (q (w 0x11cc0a389291bbe 0x51e026804111e6 0x952037c06f00ad 0x19ac3178325065a) (w 0x307c2f385ef0756 0x92a0eec0090226 0x18bc4938ac312ea 0x335c0b1833502b2))) (q (q (w 0x225c3e5861d0772 0x248413881dd02a6 0x26843e08459149e 0x1b044e282bb1be2) (w 0x854089850b0a12 0x4d20a9c00909ca 0x199c288850b08b2 0x23cc0a98146826b)) (q (w 0x14740a3c041009a 0x2843e04153809a 0x1dbc1ae8ce704be 0x43c30e858d0dea) (w 0x225c24d890b067a 0x234408b81070376 0x540b3877d1a8a 0x1394490831508e6)))) (q (q (q (w 0x54c0a38809026a 0x41e020804d11e6 0x41c118866b16bd 0x10402688f30c66) (w 0x10463d89288083 0x1122020c04d02a6 0x3ea026cc190aea 0x163416340fb837a)) (q (w 0x43e18e8292820f 0x632026c60d0099 0xd8a08bc4db09c2 0x246144135991e) (w 0x54e70483a0828f 0x23ca0b1c9ef19a1 0x2ea41f941678d86 0xb520c6c47301be))) (q (q (w 0x187424e85ef008e 0x6ee0048c06808f 0x1a320eec0091b8d 0x2430742158012) (w 0x8ee00484248463 0x36da125c0091165 0x2402542558012 0x14600480508097)) (q (w 0x2fa130c00904c1 0x2403240bf8012 0xa4e00482ca80cb 0xfa214cc00906f9) (w 0x45c09a40098012 0x4d628e816708e6 0x351462a886b1579 0x59a09ac13502ce))))) (q (q (q (q (w 0x2b0c44b41ed83da 0x29543cb86e1158e 0x59c02084411252 0x4d40f68927062e) (w 0x103209ac167002a 0x7b62398c9b1906 0x1ca023c04702d1 0xcec3b742c781ba)) (q (w 0x4d2165c58d0b82 0x11a167c2d91312 0x344408c89c50296 0x1e5a023cc150c3a) (w 0xd920a5ca551ac6 0x2061bf8e0d0102 0x4d4167812b009d 0xa640618480809f))) (q (q (w 0x11cc02787e5079a 0x30e0bd87eb140e 0x4d630584730625 0xa661b584f70531) (w 0x30e06182cf89fa 0x7840d4c6570351 0xc4e07a81ec85b3 0x1f4418ec12503d9)) (q (w 0x1f9400087df05d6 0xc9416c87ea864b 0xcd429b42d98002 0x1dbc09289c90786) (w 0x1fac113858d0216 0x1f742fc897d0a2a 0x1f9400087df05b2 0x132c48f42d982f6)))) (q (q (q (w 0x15a413683170506 0x61c3f5835712d6 0x10f400087df0fc2 0x5ec16c87e90fca) (w 0x13c02080c3059e 0xfac19a83ce8187 0xbfa141c1250002 0xc4c45840c38186)) (q (w 0x95c1c881810dda 0x23ac47b833d0b1a 0x17e416f8ca51116 0x2d820c0c4730002) (w 0xfac1c880f5093e 0x1634239833d04ae 0x222c16f828284af 0x23a447588f704ae))) (q (q (w 0x23c400081810746 0x6a409a4181994a 0x40c081e10cae 0x52a09ac0c3009e) (w 0x2a5c6dc414b862e 0x1d6c3cb8c03072a 0x1a0c37085d70dca 0xc5c1468ac302c6)) (q (w 0x19b4272814682c7 0xb344b541478be6 0x6062c68561155a 0x6a64758ac7111d) (w 0xb5a0f0c2df0bed 0x41f3822b0cbe 0x30c09a814708e6 0x10044434135809e)))))))) (q (q (q (q (q (q (w 0x17cc0a48480828f 0xbac445812513f6 0x447588f111ee 0x92a0a4c51b08e6) (w 0x8ae6a28117822e 0xd8c3ff41498292 0x3ec19b8dc11922 0x23ac47688a5051a)) (q (w 0xa1c3c040fb8002 0x2b644fd8415027a 0xc5c48f8125066a 0x23dc07d888b04da) (w 0x72c00088eb11e2 0x1b8411e40fb8292 0x1d6c3cb819306ce 0x17fc341862113e2))) (q (q (w 0x30c11580fa827b 0x100a07dc135009e 0xa7c0de888b024a 0x23dc47481990a2a) (w 0x229447688eb11e2 0x89a0a4c0670002 0x17e40a48193958e 0x13c09a80c301f6)) (q (w 0x52611587da81f7 0x1f741d181810395 0x1f943ed87eb0292 0x30c02080fb0fbe) (w 0x34a07dc04f0002 0x233c46a88c705d6 0x30c07d80011196 0xf9c069c04f026a)))) (q (q (q (w 0x90411340c38186 0x138c32f82070bee 0x4d406980c30002 0x44c09b40c3809e) (w 0x30c174810d00e6 0x39c1c54073809e 0x7b448140d38002 0x6f46378a0b0226)) (q (w 0x34e14680d305d6 0x258c56c815713f5 0x42c3b781131392 0x2a84000889b111e) (w 0xcd408a40d381a6 0xb8419d86f51ac2 0x1ffc44583150232 0x23ac47b81f105d6))) (q (q (w 0x34e000810d01a6 0xc5c0f2879714a9 0x36c02340fb867a 0x11e08c800109ca) (w 0x30c039898901a5 0x6cc47840d3809e 0x79c07d80b081b7 0x13c49280730082)) (q (w 0x2c402388948163 0x13c06180d301b6 0x11e0618c7b00e6 0x29fc6188b010e49) (w 0x2c44c488c68163 0x221c08c82e10596 0x232c08688d505d6 0x2c6467826d0002))))) (q (q (q (q (w 0x10ac32b831711a5 0xbdc2f386f50306 0x232c4f5811312c2 0x221c31988cf0002) (w 0x1cc02380b11542 0x6b2023c04f0186 0x11c23989bd01aa 0x11c00a838f009e)) (q (w 0x2c608e876a80e7 0x23da061c4010fa1 0x89c2fc40d3802a 0x1af41868b6481b7) (w 0x240c2b28a7b1416 0xa341758cf3037a 0x2d645e489a08217 0x54445410d838e))) (q (q (w 0x11c0868072802b 0x1d6c30182f8808f 0x72c0a5888a80e7 0x2fe416f817b11ee) (w 0x1f42086ccb30bf2 0x2fe416f8cb70296 0x46608687eb0bf2 0x4642fc831d044d)) (q (w 0x70c3708dac8233 0x2ecc6878797085e 0x17fc52a841f051a 0xb7c65b87d1062e) (w 0x1f840c385f917f2 0x47600087df0a2a 0x1f7408e8cb30fb5 0x47608c810d0fd6)))) (q (q (q (w 0x4d60278bf9008d 0x5261138acd1115 0x253a0a5cac711d1 0x2f941e9819b190a) (w 0x66428a8a9b0eca 0x1d4c0d481490296 0x1e4c30386c70dc2 0xc5c52a80fb0f2e)) (q (w 0x120c03381350396 0x11c02780010082 0x231c0c98acc8293 0x11c08e81190292) (w 0x5260bd8041009e 0x11c0a481ab11ed 0x27c20a4c17b009e 0x4d43f483170bfe))) (q (q (w 0x1f7408e81990fd6 0x10402381190292 0x13c0238bc5009e 0x190c0ef82d48233) (w 0x3cc14d8a9f0c8a 0x320c4d08c3d0046 0x4945ec818d13f6 0x9145f085f317f2)) (q (w 0x17e41138ba90002 0x104086802388e6 0x3ce02780470232 0x8c2008ac30fa1) (w 0xc5c31087970dc2 0x1fac5fc87e90bfe 0x11c08c804101e6 0x11c0278bc5009e)))))) (q (q (q (q (q (w 0x99405e81fe8047 0x33942408631080e 0x39c00086630af6 0x2b0c0db890e817b) (w 0x1e245538d8b0262 0x4407380bd1d02 0x326c26383910c3a 0x27ec56c8415082e)) (q (w 0x44c119800108e6 0xb4486401196b2 0x72c09882ae81e7 0xd3430e80bd01ce) (w 0x2b6420b8c9b098e 0x44c000847313f6 0x440d5823311ee 0x12c6a9401198f6))) (q (q (w 0x5d43e1880b08c6 0x1cc217404b82fa 0x240c2b6819913c6 0x2d644d0808119e6) (w 0xc5c07d890f038e 0x2fe4000828d0096 0x2232025c2330022 0x1b844d0808111f6)) (q (w 0x18843cb81c716b2 0x226c44c85ff062e 0x41198aa10096 0x34a025c01117f2) (w 0x12c5fc81cb01f6 0x2a8400a82330022 0x8c5e280110096 0x46020804f008e)))) (q (q (q (w 0x16c412d80cf076d 0x3bc3a1833116ee 0x142c2928df4802b 0xebc3f740238a22) (w 0x1061cb858d1392 0xff41fa871503f9 0xff41fc8cbe808f 0x14e2025c4c319f2)) (q (w 0x1e344e48df3038a 0x13e39086b904a2 0x1ce1fc83f5197d 0x17fc1ce84d50309) (w 0x2f639f84bc8103 0x107402384a109aa 0x22e44688e0b072e 0x33e2c688e3122a))) (q (q (w 0x2f2039c3fd00e5 0x2f2069c4a1099e 0x12e039804b02ea 0x110c065871d0e59) (w 0x30b40bd835d02ee 0x2c84681833f04c6 0x1bbc3ae8327051e 0x1e7c3d0839f0dfe)) (q (w 0x33bc0c287a50f3a 0x9c02586050946 0x145403980a301a6 0x176472840bd8b1a) (w 0xe7426a81850766 0x1dfc0e081ee8197 0x1e740df86c70ea2 0x18146778d5f0f4a))))) (q (q (w 0x2f4025826d0332 0xc8447f85150196 0x242c2c680cf0776 0x245445c8927006a) (w 0x24a43f3801111c6 0x2f60b7873a8097 0xe5c20e80470942 0x22e4485858d1c16)) (w 0x4446888e3122a 0x478fce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,1769950938648330244),(3,5050877102110045638707539054338072),(4,7932928714643803881604),(5,138555176222745),(6,9187446923794593243177),(7,33618529911249951626432171977823152676272196722729),(8,1761333),(9,8458527413570010745066762031972396),(10,628946084029563755028989747400),(11,9335079445721493610551),(12,77682782190751096599945312),(13,15101288656),(14,13134568224772871233541),(17,1153057859418472673),(18,138546787393560),(19,314470925933343368480150691865),(20,136901613223976),(21,14362550358),(22,38388006963242140734758953),(23,76473745654667418477699113),(26,1139537709519003701),(27,93393320049403090404974596),(28,1026907036435193956),(29,968374534258720808),(30,262464748901864310168371920935),(31,172882219891467661308025218158220500336679),(32,8377090783555639188407467368964169),(33,14161658060),(34,172884213875438208023717472479437646069806),(35,5030607094575584903014519679860789),(36,792724804889280552),(37,76775939815204833196744757),(38,77380587638373577204826287),(39,421299360238401391228376373718689404301529877346304753770788456562713),(40,8449622206186521821237),(42,85771570847760),(43,9798992004),(44,1144051206831718424),(45,111232539107862523746336813),(46,1261048029516054533),(48,109960827043865),(49,1117002668414541833),(50,76473745600600584188248116),(53,37783101291044113199169589),(55,657605269384101928),(57,4169459612149284053069),(58,4612122919274396909628),(59,110510113611816),(61,79723788017704),(62,238048294395957),(63,455617249196583936362812604456),(64,38388006967746293205229647),(65,110510113595432),(66,84122371432488),(68,110510650499112),(69,110511187370024),(70,628942456107956358676828561449),(71,900803497552822313),(72,123708951216278),(73,72846082373759442292351016),(74,936843839980740648),(75,1135039062862340292),(80,5132063715991929475753107373752452),(81,4169459613248996679725),(84,8892312514568165326888),(85,9372085527150213128245),(86,131956428636185),(87,113260906021007),(88,8191322726218802954264),(90,13577312604388663615561),(92,16711606324),(93,72542043137937111822467208),(94,262472305979671133941301526553),(95,140204713124062),(96,131951596797981),(97,1121479873723170840),(98,7674624743720103247912),(99,10268852358),(100,1932092072588951571),(101,4685981958111746515023),(102,38388006967746293205024828),(104,38387195238940657974698025),(106,10537189489),(107,140752589545617),(108,15101190289),(109,1121496372974362665),(112,1204276),(113,139104932773974),(114,8892253978219175354504),(117,1253428),(120,1089588),(121,623991297720436953685980258345),(123,136905371770976),(131,38387896287284599861149758),(132,38388006967746293205286972),(133,628943061603825281824289366057),(135,1387177408263987241),(138,7010591510956648611986),(139,125909182636164),(143,314470925933343347038734303240),(147,9335083920729994043432),(148,7379269648765816537155),(150,616566683009074722633301696550),(153,1153061708447359121),(157,631417127297740610930993717273),(158,21104030014092485154310310774780108841),(159,72543851211614501198807185),(160,950363987262095510),(162,1121496366397587480),(163,1121506263210311720),(167,1144000075715584025),(168,38387564223370526038982704),(169,3991987216445864939026229294179097435582160940),(170,572017631386066966),(173,17614319690372887953074616392818409476),(174,765081100343942785382335553577),(175,37783101291044111051563044),(177,309519165776192832485456273461),(179,16644833432),(181,4612172462716038299684),(191,10201342004),(194,38387896287281850947977286),(195,548888),(196,38387564200843729929953305),(197,16711950460),(199,4686035996356720910389),(200,123155570753623),(202,1148554810285105371),(208,125908712800453),(209,1657456617690325089),(210,125905692565544),(211,812186593374793230411010482246),(215,774709854475821097),(216,31133049917338539434254358),(219,765084727010671615886188011561),(221,9445881522748464226476),(228,1116972981668618280),(229,138555176222816),(230,1080984321119551632),(231,126035128822244115048996883),(232,123159664394264),(233,127005875298344),(234,2341937568904152678801177276535324404637974842568505573404),(235,8539149489011801589452036743962649),(236,1121500773102043188),(238,12819292332),(239,1035923583015108649),(240,140754199961640),(241,1116994424627699753),(244,140754199715892),(245,7221270710536817952140875106910213),(249,1445725307763671102),(250,69520245214845787398389897),(251,594266230737731162357490851868),(252,136901614051380),(253,572025879736541237),(254,1477231810236194886),(256,136901614297140),(257,279806488733480985624857493553),(258,828759099466383400),(260,63140865378312755687914631901024313397),(261,118788325534494952593408044),(263,123709689569425),(264,126450682527768),(265,1121506820416020625),(266,8191178623127905345686),(267,828762948428464278),(268,12282388532),(269,1116994422614433833),(270,1135044003616849944),(272,10920963413135516311560),(274,109961632555080),(275,833265996822650921),(276,11806479219254102499369),(277,15369773271),(278,8449626707035758698537),(279,1589839394113216572),(280,1153060609002422429),(281,16711360552),(282,9408668240538688847912),(283,9408979025202901721278),(284,130302598029444),(285,8191178622027387027601),(287,14094753694022233456687),(289,4259929638372809800673419578667973449609592876),(290,16175112393),(291,1720444885033271343),(292,16644251799),(294,172882219891467665539855927662374929244164),(295,125351036682264),(297,31133566489232894025179177),(298,17114325164),(300,1013430323218923662),(302,7010555477762455486575),(304,114362699776052),(307,74962293128645767057440784),(309,139646432673816),(311,42207857213996080662117167804149211144),(313,117657408552985),(314,132503030849576),(316,97318390079528),(317,4686036006802215591989),(319,132503030603816),(320,1116994424628510761),(322,269902968640626434001976442908),(324,140204713124028),(329,67102135204090511493201960),(330,100615448461398),(331,4685936918815998140441),(332,140202766688408),(334,229256563884085),(336,911196410071675537309932265496),(338,76775940166535082154901577),(340,2271892347914856037619194072154128),(342,51344007512731205239976233224437727285),(344,16644177949),(345,16644276368),(346,38388006967746293205008432),(349,123709689569481),(350,4612194981816908029997),(352,856071288939399738040929768851856085133891706184581019513273260482654),(353,1286196),(354,137453853434013),(355,10268778536),(356,16980295766),(360,69294386546871570443854339943717978172),(365,4685981958111746252841),(366,101717107744808),(367,136901614297128),(369,101715093651496),(370,38388006922706995309355049),(371,572017632728244262),(372,136901614051368),(373,4685981958108659228713),(374,4686022494356817502249),(375,139103120875677),(376,16710533160),(377,37782732347132897281876009),(378,15369724105),(381,7748727289403400275859065864380498),(382,15369576601),(384,255039829302720546188015509512),(385,932355636938809479),(386,1080965075907248157),(387,68914527665196939723743260),(388,140204443664480),(392,1711436584052023349),(396,16711360564),(400,16644874441),(401,7708202052238864384415947920293948),(403,3481969),(404,131953744617584),(407,131951865233433),(416,15237519568273341603919),(417,8892267504962184126609),(419,819739251532431414),(420,51344007512731205387563696612996251701),(424,4103510000577356596779294784278745862937903148),(425,2576175536713622981926657091674158),(426,1720444885033345071),(431,4685936917164583174191),(432,32039854985043498058162180),(433,16107413638),(436,15033630864),(437,15033663640),(438,1013429776952729672),(439,1085494519159013581),(444,1459208065542299657),(445,99143871148959455724503044),(448,5030634336813416397818489428123783),(450,1499188),(451,1062975412785160229),(453,126454307012705),(454,419248647505930095806747381927993737068585),(460,13208377720165357707305),(461,277331515718263861816842534956),(466,140754199715880),(467,936859236566179880),(468,6024502121275733844040766779203625),(470,21103786607845174016001107705754435588),(472,13208440770560342483014),(474,1035945575865450695),(479,99141067694259250158682137),(482,15237690708907875033158),(483,1657386792661942313),(484,169333179768885),(486,1286278),(490,936859236700397701),(491,2213847999418284032008),(495,31243031957005462884253126987209399862195376168985),(496,100065826226204),(497,136905371926652),(502,108211479504872670568833097),(503,38388006967746293205286953),(505,10537287814),(507,114860939934234693262360653),(511,1148557009911390269),(512,16711606312),(514,4685927890723740713001),(516,2056388),(518,125908712833230),(520,1657386791655301168),(521,8449559153041348141097),(524,1031434824445239337),(525,1842030525603495980),(526,4685981958111276752969),(527,4612235513113841410093),(529,103367843513969610435272711),(531,140754602959049),(532,631421964071222995438592532521),(534,11806740434632982380585),(535,4612235508163019161636),(536,1080944184649654312),(539,4685909891718528278550),(543,8194856082978444074245502141513732),(568,10920936384940078211079),(579,139653010145305),(585,973058653721318497156032217154),(597,5152328794134201801638031211503752),(607,100065826578486),(616,14093884496543895789647),(619,180873689735218),(637,1144037465621446861),(654,16644276376),(672,1121500773102067859),(682,208915598762037),(684,115154353777909426801123369),(685,3800421132487614603289),(707,1540300897656692758),(720,140754603188397),(753,226503422304309),(756,124830114095222515898785879),(760,138548666663009),(794,1711436586065436741),(795,1000348642941862232041174974470),(799,563008784071827497),(823,10470162529),(827,1787965337157812228),(829,1823994134176776196),(830,3318039),(833,1878069770264739893),(837,4169450593402741030960),(841,3350793),(843,1040432681274671254),(847,17614096554156082120619024945135108102),(851,3514649),(865,16644243553),(867,3547433),(868,14352044320389790793794),(869,14499618272979467206722),(870,1783483730447679532),(872,3449175),(873,1148550411231936713),(874,14942340130748496445506),(880,3547445),(881,1126023616599310493),(883,3137847),(886,3547447),(887,1878068121400131634),(888,1148550411231936657),(895,3547457),(898,3252549),(899,140752589496465),(907,3481929),(908,3514697),(912,14610298737421724516418),(917,210015244632123),(919,123155772080153),(921,3137879),(923,1544804499565822014),(925,262472305979671133941301526556),(933,1661881595122647120),(936,3416421),(937,3449189),(942,3449191),(943,3481959),(960,1605811),(961,16980517089),(962,1008906932382261344),(963,8855337958878606925848),(968,6247244621162532862840330510475270),(972,3137845),(983,855785096552194183),(996,15053034108739421585474),(999,2576175538225075449395465035399212),(1002,136354073264332),(1009,38388006954235494054682697),(1014,4612235513113841639501),(1020,1116993323170717828),(1031,1117003217700716560),(1041,13134545706772720951337),(1042,108203546837467422681391177),(1045,12618036865012607426579),(1051,1396185707164614678),(1056,13208364209366475923529),(1058,13208364209366677250121),(1063,38388006895679900456771609),(1070,13245334270803194994789),(1084,8486011239493997764656),(1097,309519165702432890982991708228),(1105,123705259704344),(1115,279807395833728110513388732462),(1143,4686035996358532849689),(1161,11363649245956354228265),(1165,38388006967745190941876272),(1174,12618036868861838114889),(1176,139105000063037),(1178,1720444885033271358),(1182,3383639),(1183,3984960646211910934569),(1184,3383607),(1185,3416445),(1196,1540282755446104086),(1201,3383679),(1204,3121521),(1206,981885336094474395),(1207,140204713124076),(1213,279805582297442758076450619465),(1214,17114833145),(1215,33249260523596731722121289),(1220,15101255833),(1230,38388006967746293205008422),(1231,1992356458997280194564),(1232,14631420108),(1233,112713432350856),(1236,572019282264440880),(1237,3023207),(1238,100065826226228),(1239,16644251700),(1242,262470492037476332793191841836),(1245,3416373),(1249,923348435066822791),(1252,3383655),(1258,140754602959056),(1260,38388006967750141026107440),(1261,38387564232372776082063408),(1264,68009087940328049276493959),(1265,126035128835757662777286697),(1268,209460992057394),(1278,3121463),(1281,1121498015665127448),(1282,1396185707164614694),(1283,85772108308504),(1285,34155880916661281571020838),(1297,3449161),(1300,10846928735012546469897),(1301,1657456062096048176),(1305,11990861078954968186946),(1307,12618144956902162448454),(1310,1396149973036736550),(1311,7674768858908179153032),(1312,1540282755445891091),(1314,3121495),(1315,3514711),(1321,936862535436533895),(1322,1711437685778513980),(1323,487341180580489076776048147448436835418128),(1324,13577312605488041173069),(1325,11437553330685045284889),(1334,12101573072442572193860),(1335,311992929976338370547801489474),(1338,17114554525),(1341,10920981453922841731110),(1342,1040435979809603719),(1345,16644276249),(1348,15237506057473788264470),(1349,936828446482432135),(1351,1153061709319880894),(1360,16711606425),(1362,14020088513050473963580),(1372,3210012724991399206937),(1377,169333179736117),(1378,1085481871150817416),(1381,14130701413051953504329),(1385,936832844864520327),(1386,936845489248239751),(1387,12618036865013211799574),(1388,14430027926),(1390,140203907621065),(1393,139104932864184),(1394,13134644792563942072388),(1395,886468435086330460110831534102),(1396,34156213174254881468891177),(1398,8781474434586324025489),(1402,34156213174254881670037540),(1404,140752589529289),(1406,628943060570866151695617171481),(1410,11363649245956488470569),(1411,8855401035659521876039),(1420,13208364209365737611302),(1424,1612349146651205670),(1426,7748766889280406320438368174661726),(1427,13577375657532561612848),(1428,1035913686403563617),(1429,8892344050210917417096),(1430,13208332683068834390054),(1433,38387564200851427920691238),(1437,1135007172124975158),(1438,1135033560404377661),(1439,279807698139001512914401493030),(1443,1022615853111144877463259627542),(1445,4685909891718528278553),(1447,1396163717401862163),(1451,13208332681418425950249),(1456,13208440776058035019846),(1463,14020097521898996146236),(1466,38388006967746290587762729),(1468,279808000370424893023302664236),(1470,13245217148622694719493),(1472,1612345298024325127),(1478,210015244607582),(1479,63473212927221098099327446318045315116),(1481,12101424440460527869977),(1484,38388006967746293205270608),(1485,10920927381589449711621),(1491,1445725307562344510),(1495,12101519016052702519301),(1498,17181712591),(1506,17114800369),(1507,1794244),(1519,1085478024403624071),(1520,15436906723),(1522,1387177408666705956),(1525,1720444885033402462),(1532,16980582641),(1536,13208377720165559361615),(1537,1396172513025081391),(1540,1117012568382750917),(1543,1711436586065690677),(1547,140204444491960),(1548,1153060609606951141),(1552,4686036006804967432262),(1558,1657386790648406055),(1560,101165338599559),(1561,14093884491596093440062),(1566,132504910110856),(1574,33249260510085932839911446),(1575,1544791303614152742),(1580,314470925933311835585707712529),(1581,314470925933311839435676106760),(1584,1603340847884836900),(1586,12617964804669589348377),(1588,563012082606710825),(1592,15385147558008279416877),(1593,255046176679795866753950859272),(1598,131957436235919),(1599,61147003104704680988997221355635703874),(1600,140203907621072),(1608,14899929223),(1616,31133566520765789206003734),(1618,16980582625),(1621,17114800353),(1624,1711436584253612092),(1625,16712081633),(1626,1720444884832075831),(1628,8892344050210917433480),(1639,2576128491667288936085707345477676),(1640,169328817659957),(1641,38387564200843729929707537),(1647,15101190345),(1650,140754468610253),(1651,1657386792661884945),(1655,14093884491596093415511),(1661,999919526551462030),(1662,99143871148963304418385990),(1665,262460819745340580137078677510),(1666,446468079699696563647250176208109058965570),(1668,14093884489946423287870),(1676,119687567288493311217205314),(1677,12618144960200965808201),(1679,10920927384338698674184),(1681,12101424440460393652249),(1684,14093884498193834369086),(1685,38388006967746293205024816),(1687,16644251676),(1690,12101528030949210136644),(1692,1144014920800567422),(1700,123709957939345),(1701,124826276812127629019258942),(1707,15237474527328594370598),(1710,140754199961753),(1711,33249260523574189116170278),(1713,238052656472117),(1715,4686036006804967055413),(1720,14093884498193834369118),(1722,1657386792661942317),(1723,14905478176593219559468),(1724,1819524075560099884),(1729,124825391327875845084078121),(1730,99135717629532080812924953),(1736,1878056573977665577),(1739,208915598770235),(1741,169328347815977),(1743,7305658333200229924999),(1747,1657386792527724585),(1756,1711436585126035509),(1758,1819512527668027438),(1761,1603338098971279396),(1764,1612420065151197254),(1768,1441214007326769199),(1770,1008906931979452512),(1771,16644251745),(1772,124826276857168573095288894),(1776,628949710696143916159818317878),(1777,136351724003460),(1781,12618036868861837647879),(1782,136349710737540),(1784,1117016417277452433),(1785,15237506057473787895815),(1786,136354543165644),(1797,4685981958111478079561),(1799,1148554259522642124),(1805,108203546837467422882717769),(1806,16644177945),(1812,4685981949314176983088),(1813,140753663434957),(1814,1148557009844174920),(1816,15348154995619142377510),(1819,89162190343223924555874370),(1824,101553310987325458780586009),(1828,38387564200843729929641992),(1845,1121520012474957848),(1855,101167351931016),(1856,136901479833736),(1867,571990141716308016),(1868,9150274191577006022788),(1874,1153057860223770833),(1876,1153057859149889740),(1880,17181712603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739507 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c00ac5e50029 0x1f0406b8df10086 0x12ec4048ea902ee 0x133c47980bd07e2) (w 0x245445c84c70942 0x238c49486190cd6 0x5ec05e40438022 0x2dc05980ba817b)) (q (w 0xcd46f8843119f6 0x5dc49a8d230f82 0x37c75489631446 0x20243c687931bea) (w 0x12ec1fa8c0f11e6 0xfc41fe83f9096e 0x8a059c8d10bfe 0x258c17d40238a2e))) (q (q (w 0x23fc5b7878d127a 0x19ac49081d30046 0x24a447788970c32 0xcd40f982288047) (w 0xd8c0ed812105a6 0x23cc40480230436 0x2f425984b50946 0x10c47788970166)) (q (w 0x238c18b89151172 0x19ac02387e70022 0x2484494804b0c32 0x33bc039804e8047) (w 0x22e4485858d0a2a 0x17fc00888e3122a 0x2dbc3c689630ac2 0x1c1c47940439252)))) (q (q (q (w 0x225c02181d30bd2 0x5dc52d823f0f82 0x1e3437f86ed12c6 0x23fc6348b6f0f2e) (w 0x238c49483170642 0x186433580230022 0x8e490804b0fce 0xe4c24485e1054d)) (q (w 0xc8400888e311a2 0x250c3688aa511fe 0xd245f5879d0f3e 0x17fc011859309aa) (w 0x245445c804b062e 0x4447189291242 0x19dc0cf82aa8047 0x1b8436884231482))) (q (q (w 0x10e26787a50f3e 0x11e21d874b14b1 0x8ea025c12106c5 0x2024025c04b024e) (w 0x80c62c87c102de 0x225c263858d0e56 0x234420e84d50312 0xd448589210fce)) (q (w 0x24a400888e3124e 0x1472027c8b9122a 0x288c1df804b8096 0x131c1cb804f0f3e) (w 0x234420e8189112e 0xd448589210fce 0x24a400888e3124e 0x8ec1e286bc809f))))) (q (q (q (q (w 0x2c9c28e821f0442 0x75c3e0877306a2 0x22e4033826d1c92 0x135426383970b1a) (w 0x234420e8189112e 0x249c01a890b0fce 0x2484027801111c6 0x12a027c8ff1252)) (q (w 0x10740c48897098e 0x242c4688cd30f82 0x238c3f38921006a 0x75c3b9404b8022) (w 0x12c039c26d078e 0x22e447f804f0872 0xd448588d10b1a 0x1f9c4908929124e))) (q (q (w 0x932025c01111c6 0xe5c025884516fa 0x1f9c48a88b911a2 0x249c01a890b0b1a) (w 0x24a4490801111c6 0x133c6a488f28097 0x30b431b404f898e 0x1b4419384431bd6)) (q (w 0x1e7c3d080430dc2 0x13c6198b330f4a 0x1cb46bc81770f82 0x22e439086cb0daa) (w 0x23fc05183bb122a 0x238c494858d0642 0xbbc15d40438022 0x131c26788f30a12)))) (q (q (q (w 0x276c0bd8e40809f 0xc541018809009e 0x10c3968d79061a 0x245445c86cb0daa) (w 0x32c2c680a30776 0x238c494832111fe 0x13c28e40438022 0x2ce6fa8508809f)) (q (w 0x23cc0bb87c108c2 0xfc43f3804f008e 0x1f9c021832111fe 0xd448589290b1a) (w 0x8c025801111c6 0x3742021c921124e 0x11e6c88d03067e 0x157c1b884091261))) (q (q (w 0x11c1518c611b86 0x2c84377839f051e 0x23fc28a80a3030a 0x1bfc3a8875d0642) (w 0x1e943ce879f11a2 0x11b4677841d004e 0x1634021860509a6 0x245449380351216)) (q (w 0x238c49489210fce 0x841b040358022 0x2e645728c610fda 0xc8447f85610a2a) (w 0x13541dd85ff122a 0x1e4c4b187531ae2 0x10e00888e30f1a 0x143410780150589)))))) (q (q (q (q (q (w 0x1864335816f1012 0x5dc3e0817b11e6 0x37c428840158022 0x1864335801509be) (w 0x5dc3e0817b11e6 0x2be46fa850a802b 0x74c2f488f3008f 0x238c19088ff18d2)) (q (w 0x16c681404b8022 0x37cc58c85df0436 0x163441280410e56 0x245446880151216) (w 0xc9c4e486e11242 0x1e344b1823f0f2a 0x1bb452d88970dfe 0xc5c0118a550f2e))) (q (q (w 0x238c49487e7006a 0x33bc02140158022 0x225c00a804b1216 0x1e34376896314b6) (w 0xc5c52a866b0f2e 0x24a401180350c32 0x24843f3801111c6 0x27c2c1840a802b)) (q (w 0x1f0410785088047 0x29d447984eb02ee 0x1f9c36180150a3a 0x32c45228ad6802b) (w 0x1c4c0fe403588da 0x29bc2b38163053a 0xe5c18b80ff006a 0xf942268ea8806b)))) (q (q (q (w 0x12e39985868087 0x38ac6fa82ef0fa9 0x249c28e86670086 0x852021c167002a) (w 0x13e0628ac51bc6 0x16e18b833d1571 0x1f24111823f0835 0xa744b186fd0792)) (q (w 0x1a8c35389bb0d06 0xc5c09783d70d4a 0x8ec04a8292813f 0x225c04f80f5012b) (w 0x245445c84d500b6 0x131c021801111c6 0x1f040b384650a3a 0x2de00a87e702ee))) (q (q (w 0x14c44b8093009d 0x1bc449480b700b6 0x238c0bb87c108ca 0x59c00a87e70022) (w 0x13e28e84c70086 0x187a016c55b0059 0x2de2ff8a55050a 0x9f404c808f1655)) (q (w 0x3d411d8381011f 0x1f040168897013e 0x22e426a851d02ee 0x542da88e3122a) (w 0x131c02181670022 0x86c3f388d100ce 0x1bc470e402d809e 0x1f9c0168929009f))))) (q (q (q (q (w 0xb62638167002a 0x46c6f181c90125 0x39406f81c88127 0x9fc04980951bea) (w 0x225c0bb87c108ca 0x4400a88e311de 0x147401680430fce 0x13ac027409582ce)) (q (w 0x1f9c04a8929009f 0x4a04ac167002a 0xaac1fe82470332 0x1a0c14e8963021e) (w 0xc5c35286a31376 0x37d41a181de8027 0x77411d869705a6 0x23e2328381011e))) (q (q (w 0x3d4009c013025d 0x14740bb87c1011e 0x16d447188ef112e 0x59c3f38011002a) (w 0x25410d802d0086 0x5402787e6811f 0x23c494804f82ce 0x25626f823a811f)) (q (w 0x147405480c50126 0x4447188ef112e 0x19c029802d0086 0x23c031846511a2) (w 0xb600a81670fce 0x14740728e0f0a19 0x9fc01689290cc2 0x14c031806708ca)))) (q (q (q (w 0x1f9c4688167011e 0x117c284402d802a 0x131c47184cf11e6 0x18e0088015005a) (w 0x24a436186d311e5 0xb400a84c700c6 0x99c062809480c7 0x203c04987c108be)) (q (w 0xe041e6408f8f82 0x225c047821b0f82 0x44471892911de 0x10c03187e702ee) (w 0xb428e86c311e6 0x4841e64015802a 0x14744778897002a 0x24a4031801111c6))) (q (q (w 0x5602787e70086 0x17040d3858f1465 0xfdc1c6402d8b86 0x1e3436b87470c3e) (w 0x140c117897a8087 0x375c00a404f887a 0x17fc5d3842c80c7 0x24e06e80c6811f)) (q (w 0x1e474c4095814a 0x266073801480f3 0x24a04fc34b0955 0x37c423440a99862) (w 0x2ee2888bb519ca 0x3ac405d827b124d 0x18c479833d1242 0x16ec1fd8c7e8177))))))) (q (q (q (q (q (q (w 0x1dbc28484331a6a 0x131c26984d50e22 0x242c152858d1bb2 0x186400b80ab0a36) (w 0x22e446880bb0cd6 0x23cc00888e31242 0x5e494833d00c6 0x9c43e080a50141)) (q (w 0x3a40498e9704be 0xc5449080470cd6 0x18c47980151012 0x5c04580479252) (w 0xac200bc897002a 0x23cc75889d51be2 0x6d402440a180c6 0x95451e8279034a))) (q (q (w 0x1f040528169066a 0x2b0c36b894102e6 0x196c49388970126 0x23cc0748ded09d6) (w 0x35da024c01500c6 0x1e5c2e1867b1b2e 0x1b7c37087710192 0x24c561829d0062)) (q (w 0x184423a84b10272 0x13ac2848433041e 0x15840b5819f033a 0x23fc0b987c1051a) (w 0x5449089151172 0x28432d892711c6 0x5c44b80111012 0x12205dc06311e6)))) (q (q (q (w 0x28405d8015058e 0x302200bc0171012 0x1267588511176a 0x5e00a80e7002d) (w 0x2865b789fd106d 0x9fc04280951971 0x19847528c80810b 0x5cc04287c0812b)) (q (w 0x5403188f3002e 0x5c04c8808802f 0xb741638e7e802f 0x78c00bc015002e) (w 0x37403c82b0810b 0x34bc0428015026e 0xe5c1804085802a 0x5412480848177))) (q (q (w 0x144c1b8822c810b 0x23fc4208d3501d2 0x1dcc6c889c91446 0x10cc1e387710ede) (w 0xa942c684c70a12 0x5c47180ab1216 0xc5400a806311e6 0x234449089290022)) (q (w 0x76c19a8140817b 0xa9404780930902 0x19ac2858049098e 0x21400b80bd124e) (w 0x4400a806311e6 0x44446889211252 0x546978085002a 0x29f40e6896c8093))))) (q (q (q (q (w 0x5a42848093014a 0xd3c214811102ca 0x54024801709d6 0x39c042806311e6) (w 0x36447184049802a 0x6d40d7853111fe 0x367c11c809d080e 0x374049807915a6)) (q (w 0x234400b801111c6 0x12423280b301d2 0xed403188f3002a 0xc7c159801101b2) (w 0x242c0248783124e 0x444404806311e6 0x29f203cc015010a 0x18ec19a809313c2))) (q (q (w 0x131c47f8d910f3a 0x17fc059850906de 0x124232831f0036 0x2ac4938929010a) (w 0xac400888e3002e 0x18c479880900f2 0x18c4798095002a 0x12600a80e70092)) (q (w 0xaca03cc2fd11fd 0xb52042c01501ce 0xcd40da809313c2 0x1afc3fc835d14f6) (w 0x11c6c888970dee 0x3a447f826d062a 0x124043801705fa 0x5403188f3010a)))) (q (q (q (w 0x11e04c88091242 0x21c2308c3d0165 0x23cc04280470092 0x1e2023c01500c6) (w 0xeec716892718d2 0x11c03180150092 0x11a00ac0171242 0x23cc024801515ba)) (q (w 0x382c3fd401580c6 0x5e4038803101a 0x742023c1891115 0x5c43ec40498e5e) (w 0x382c3f540638ffa 0x5c459487e50fae 0x40088063002e 0x18e0088049002a))) (q (q (w 0x440158175002d 0xac0c880150002 0x295a00bc01100c6 0x18e49e89c91446) (w 0x5e00a897d002d 0x334203cc2e90151 0x19bc03c808582ba 0xc5c40280011006)) (q (w 0x19ba043c80b0f8e 0x21c3fa82e10152 0x1ff4403817b0f8e 0x5c00a801102ea) (w 0x1f1200bc0110092 0x872043c7eb00f2 0x258c592408f92fa 0xbf447c40959392)))))) (q (q (q (q (q (w 0x3d409b40998fbe 0x22c174880d086e 0x1f1c00887fd011e 0xffc505408b802a) (w 0x22c0de810b127e 0x200c40582fd1002 0xa3400a87c70002 0x8cc17e83068117)) (q (w 0x19bc10987f50116 0x5d4403817b0f8e 0x440248017002a 0x3ac41078510802f) (w 0x22e10789d48093 0x1f6204ec65f032a 0x83c234402b8056 0x3ac42888bb519ca))) (q (q (w 0x72a055c0150cca 0x2ce27e8015194a 0x1e405ec1730f79 0x512062c0010fbe) (w 0x1e9a062c0c51ace 0x197c0ca81730116 0x5cc04340c78fd6 0x31406382e9182e)) (q (w 0x275410780bc818b 0x7ec487865f032a 0x2a2064c001111e 0x5cc3d880490032) (w 0x186427e8d670fa2 0x21618a8084819f 0x1ec2045c65f0115 0x226c0ca808b02e6)))) (q (q (q (w 0x21e406480cf010a 0x2cc062800104da 0x5bc0158017002a 0x5cc3da40858022) (w 0x197c0ca89d506da 0x221c0598d6711aa 0x5400080851196 0x2ac0e54085802e)) (q (w 0x52045c01509fa 0x1b405e40ab8802 0x43ef8e810126 0x12ec667804480db) (w 0xcfc09e810f096a 0xc545ba82ad0672 0x21e4063804584da 0xac13680150002))) (q (q (w 0x1f12059c1870022 0xb8460b81730152 0x1b443c80450166 0x4008802b030e) (w 0x22c055826d002a 0x15040888114808b 0x23545ba833500db 0x232c3eb82e1182e)) (q (w 0x21404580ab008a 0xc5400b80150002 0x5cc3df404582de 0x13f418280190092) (w 0x1f940458619002a 0x6600b816f008a 0x5a022c2e10609 0x240a024c0150316))))) (q (q (q (q (w 0x228a042c88d1ace 0x21417e87d11ace 0x32ac0b780070132 0xc7c00b83bb0002) (w 0x22e0248019002a 0x1efc0b780790fc9 0x100400a808b02e6 0xbf406d4079802a)) (q (w 0x2ae32f84268117 0x31a40b78099010a 0x23f2059c0150002 0x2cc484889505e6) (w 0x5c00a80010116 0x1e4024831f0032 0x40b780988117 0x2a8402840b398d2))) (q (q (w 0x1f74170806c817b 0x1645ba8335017a 0x2cc634831f02de 0x5c00a80190156) (w 0x6603c80490116 0x22c00c80450181 0x32ac4064019802a 0x44018d67008b)) (q (w 0x12400a84010fea 0x16600c8807002e 0x440181f70089 0x5400b801900b2) (w 0x38a467780b6808b 0x1b404e880c80db 0x1e4c3cf817700aa 0x20143fb84fd03ae)))) (q (q (q (w 0x4401880704da 0x39fc3d7809280ab 0x305c4068b75066a 0xc5c02a87c705c2) (w 0x4401880718d2 0x1fec17e805080ab 0x443fe804500aa 0x1640248017060e)) (q (w 0x5e00a8019100e 0x268200cc0e311c9 0x842022cbc70606 0x53400088eb02f6) (w 0x231c20080468093 0x23a2023c04902f6 0x8dc3af8a8f1b92 0x3fc247873504aa))) (q (q (w 0x2fc2d0888b098e 0x23dc20083970cae 0x124023817b118e 0x4400a8019002e) (w 0x2682023c0150016 0xf644d180518896 0x31940bb83910f72 0x55437582ef148e)) (q (w 0x9c07f8a5b098e 0x5ec47b888b0b1a 0x644be80d500ee 0x9e00a84010022) (w 0x1561c1809707b5 0x12402380270015 0x2a3a005c015002e 0x1dbc2dd858b04aa)))))))) (q (q (q (q (q (q (q (w 0x25bc5a385a10abe 0x5f4043860b0cae 0x9e1cb8e0b087a 0x5c023c0e70fad) (w 0x5640b040598016 0x412a8a8f18fa 0x21c32b85a10512 0x9c07a8e0b02fa)) (q (w 0x20dc3738d08804f 0x1e62c6828d067a 0xe0c1c88b610fb9 0x6d44e180451b3e) (w 0x1d740be8a050f4e 0x3d43d2879f0dda 0x163419e80791a12 0x51414682330fd6))) (q (q (w 0x23c20080d500ee 0x64024802700b2 0x2c0e88015002e 0x39c3f440278022) (w 0x5c0058027008b 0x9e07684188017 0x17468f870506f5 0x1a8c35e87110e42)) (q (w 0x316c54484d30872 0xe5c2c6841d1c52 0x1dbc515404980ce 0x16845a3855f0376) (w 0x23dc305865712de 0xe5c2ad888b0092 0x447588ed114a 0x22dc0258cee8093)))) (q (q (q (w 0x32c6af8af50372 0x23a42c68199080a 0x231c184802711ee 0x64452826d0092) (w 0x72c008800111d6 0x347c1a84049802a 0xcd46ec86bd0ede 0x87c06a80a502d2)) (q (w 0x9bc26384d30476 0x9b4319841d1c52 0x19c1dd88eb114a 0x23a428a8ae88097) (w 0x157c54782370b16 0x23dc32b896f069e 0x447583970096 0x333c1d4404b8396))) (q (q (w 0x6e45cd855f0ac6 0x28c6af83ad15ea 0x23a42c68199080a 0x231c184802711ee) (w 0x3fc07c888b0096 0x23b40e5804901ea 0x40bd88eb114a 0x540088019002e)) (q (w 0x842024c00b04da 0x53400a804b8002 0x5341354059802e 0x1dc416082a080bb) (w 0x208c3a78751012a 0x1c140f7837900a6 0x157c2b186cd0752 0x357c57a81b50372))))) (q (q (q (q (w 0x4840cc84050146 0x18cc07387d10fba 0x2f8406a89a90b1a 0x440e88047004e) (w 0x400b82eb04da 0x1640e884cf002a 0x4400a80190016 0x25f402e40798092)) (q (w 0x54024801700f2 0x19ec6cd843e80f3 0x57459f805f0b22 0x6f408180bb0202) (w 0x10f41cb818704da 0x27241f68a8e80bf 0x1a2c3b78335127a 0xc2c263855f0b86))) (q (q (w 0x195c14480bf12de 0x1e4705843d00ba 0x5400c801700b2 0x1240e8800b04da) (w 0x5c02480450022 0x1f92022c0ad0017 0x2c022804981ce 0x2e00a818b002e)) (q (w 0x16ec0d386351465 0xe5c2c685ff1a6a 0x1e3420e84d509a6 0x15a022c76f0e22) (w 0x37c02a808300ee 0x26842258a5280ab 0x48402b40599386 0x25a40d1405d846a)))) (q (q (q (w 0x3b402e40778aaa 0x5416f801701be 0x1043c680b680bb 0x2d2020c4d309aa) (w 0x2b0a03ccc011356 0xd42c78a890dae 0xd61cb8d6701fe 0xb7c020805d11ed)) (q (w 0x5c0a680351116 0x4475800b062e 0x235c47688a5002a 0x1060bd88c70022) (w 0x3fc2478d630e71 0x1744454083872e 0x10420e88f70106 0x4475800b118e))) (q (q (w 0x440bd88d7002a 0x359c09d88f68083 0x235c02084011116 0x4008817b11d6) (w 0x2b400a800b002e 0x10e42b38da68083 0x32c4208806d14de 0x75c3c987730f3e)) (q (w 0x53418b826d18d2 0x447588ed114a 0x24f41ef405d918e 0x1c442c785670dc2) (w 0x2e4c0398da70e36 0x9b40eb8773072e 0xe1c420406d98d2 0x1c5c3af81ef1b0a)))))) (q (q (q (q (q (w 0x16dc39c87350d8e 0x11b4607892d0abe 0x21e13680670c02 0x17643b08a471259) (w 0x21c39d86210646 0x1e4c03684350872 0x9b463481d711d2 0x231c1cb805d062e)) (q (w 0x23ac47688a5029a 0x9c474405d8002 0x4446b805d18d2 0x5c005804102f6) (w 0x12a020c0ad002a 0xc444da404b829a 0x1bb44a18c711806 0x1c1467e871b0e26))) (q (q (w 0xe5c26684c91a32 0x18c3c9405d851a 0x1742b38db90f1a 0x28a202ec43d030e) (w 0x2cb452b83cb0b22 0x24f44e48a23108a 0x14046dc878d0f26 0x158421e839702fa)) (q (w 0x1b611987d680c7 0x1c1467e86830e25 0x2b9a043c3171a32 0x1adc0348a290066) (w 0x98c134820b0d1e 0x29b41e585c306ea 0x24f44e48a23064e 0x1e343c987950dc2)))) (q (q (q (w 0x21c2b38db90f2e 0x10f40be850100ba 0xce0c3806d072e 0x224c1b98e3700c5) (w 0xe5c0c380330a2a 0x1760a6824e8067 0x12c02380770065 0x4401581d1002a)) (q (w 0xce00580170082 0x1a2031c28d09ad 0xf2c384801f0d26 0x18c0188a6d19fa) (w 0x100407687d100ae 0x5f407380df087a 0x1cc40e78b78803f 0x24b44bf819d0cee))) (q (q (w 0xd8c235815f0062 0xdc41bb87210902 0x14542b0889300f2 0xe5c25b8077003e) (w 0x10f403a804b009e 0x540238317030e 0x744005802b002e 0x7e01980110082)) (q (w 0x13241b0850100d5 0xa340b5819f099a 0xdc41d340318ac2 0x268403583690896) (w 0x29d401883f1096e 0xeec3f087eb0fa2 0x12c02e8233099e 0x104015840103a2))))) (q (q (q (q (w 0x2c30c801f00aa 0xc600a8011002e 0x5c044805901a9 0x1fac53a83690067) (w 0x15402e81090466 0x12c01883170c32 0x5400b8041003e 0x17c0d8401f8016)) (q (w 0xb443884031851a 0x25a46dc40478e26 0x11c68285671b4e 0xe5c21e84c70a02) (w 0x1b22023cc69062e 0xb4381876f0682 0xb61cb843d19fa 0x1b844e48779001d))) (q (q (w 0xb438d87110e32 0x11c03a804f096e 0x1fac21e8187069e 0x31a413683171c16) (w 0x1f5c3f080310fa2 0x39c00580110056 0x10400881d10096 0x3e00b8015003e)) (q (w 0x1f72016c3470fa1 0x3c0738c69004e 0x1040058017003e 0x3e00b80410092) (w 0x236c6b38cab11cd 0x3c00a80010022 0x27f405b401f8016 0x23bc26984d514b6)))) (q (q (q (w 0x44828cab121e 0xc18b84fd029a 0x247401a4031856e 0xadc00184fd1956) (w 0xc404180311ace 0x10665588d4806b 0x7c0188d67006a 0x2c00a8017001e)) (q (w 0xcfc19c803c8063 0x442008888806b 0x1004447403d802a 0x35d468140478002) (w 0xc9c29e83550e56 0x1e544e489631be6 0x16341cb80b7008a 0x11620e84d509a6))) (q (q (w 0x4a402284011121 0x107426385090866 0x226a022c4fd029a 0x11c0228cab0802) (w 0xc400b8317007a 0x51c0058015001e 0x39aa01ec0150062 0x11600087df1ace)) (q (w 0x5401e80e70186 0xf6007800b002e 0x6d4023c78105a9 0x131c26f811f0342) (w 0x2bc0d08046809f 0x5940b4813f0286 0xcd414a8091009e 0x19c136831716ea))))))) (q (q (q (q (q (q (w 0x31a446c80ed118a 0x197c0998272808f 0x236c444804711ce 0x400780170022) (w 0xf40058031002a 0x10340d08412808f 0x1ef406c80a504b2 0x3b402b812102ee)) (q (w 0x5c06f888f11f2 0xc400a8001001e 0x16601e800b18d2 0x1424219812900e5) (w 0x17e2c6841d098e 0x18e1138c171135 0x1e0456a81f51515 0x83c4d081a10136))) (q (q (w 0x2941148259066a 0x36469c80570df2 0x23043e280ed03ae 0x5dc02f826d011a) (w 0x17c0318cab18d2 0x31a4095800101be 0x26840298a3e80c7 0x4fc12c804f041e)) (q (w 0x13e0908091014a 0xc5c5ba833500c2 0x10463488c904da 0x18c44380ed00ae) (w 0x2c018804700b2 0xf4007801701be 0x39c0224031802a 0x116550888e8083)))) (q (q (q (w 0x2da023c0010fbe 0x1dc426984d51286 0x1e9c3c38ce713b2 0x16345ba8335009e) (w 0xc5c0c384fd029a 0x39ac63487dd04da 0x37c3e880ed00ae 0x413688790082)) (q (w 0x10402380e70fae 0x4401e80310056 0x5c00780150016 0x23e4050890e8063) (w 0x118400d8032807b 0xf46b381770f8a 0x4146801f01fe 0x186402a8cab062e))) (q (q (w 0x5400b800f0062 0xaf401a401f8016 0x226c6f080cd133a 0x7c4478891111a) (w 0x100402a8cab062e 0x2c30c80170002 0x7e0188015001e 0x118403880391515)) (q (w 0x9c63481770f76 0xc406a800b003e 0x21200fc017001e 0x5c20080551956) (w 0x3c00380990c32 0xc400583170776 0xce00a8001003e 0x1c019802700b9))))) (q (q (q (q (w 0xc41dd801f062e 0x5c00780150016 0x16c6558924800f 0x225200fc0e70fca) (w 0x44470801f0802 0x5400b800f000e 0x7740fa401f8016 0x1e040118ad51516)) (q (w 0x268410781a10136 0x1efc06c80a504b2 0x156c44a812102ee 0x8e1f988fd1212) (w 0x20ac68d83b102b5 0x1d6c0df8d85175e 0x364463987130e62 0x19c65589250046))) (q (q (w 0x242448888b501be 0x7c02483170002 0x3c0058b07119e 0x540008909002e) (w 0x2e008800711c2 0x11844e1801b1341 0x15c0bb87bf19be 0x2c02480df01da)) (q (w 0x1e00b800f000e 0x2e0bd8cb311ad 0x3e0088007002a 0x81404f807f042d) (w 0x1ec037401784fe 0x13460c4017802e 0x7e2f980148037 0x8e44c8b4b0395)))) (q (q (q (w 0x8c0bd805b1115 0x1c00f86690cc6 0x19742438015001e 0x1c00a801f0cd2) (w 0x37c3c280168047 0x440bd836b06d2 0x7c334865d0256 0x5401182df000e)) (q (w 0x23541228902803f 0x9e65988ea8047 0x54003800102f6 0xce0bd88ea8063) (w 0x198c318832b005d 0xbe0038575002a 0xb5451b81b5189d 0xd614585df0bc2))) (q (q (w 0x15442a98acb1719 0x1c5fc80148073 0x36141548b92807b 0x135405b87931446) (w 0x27a2020c39709a6 0x346c49680b70bc2 0x8fc3c84047862e 0x1b8414e87a30442)) (q (w 0x1cc452386ff0d8e 0x2faa024c3170e72 0x17842cb82a70f32 0x3f4024892d008e) (w 0x5bc18b817b00ce 0x5bc0bb80410026 0x5401e81cb062e 0x5ec03380070b6a)))))) (q (q (q (q (q (w 0x4e007801f0062 0x1c020ccb31149 0x3dc0094047802a 0x54003817b008e) (w 0xf545ef80568027 0x32cc463404788c6 0x32cc4744049848a 0x15ac630404d8092)) (q (w 0x258c3a98be50486 0x1e343c986e11392 0x134c26a80b70f2e 0x145420f8199062e) (w 0x2e6c33d404f8bfe 0x290449a83591af2 0x1afc398879d08e2 0xc5c0b7804f1b22))) (q (q (w 0x7c20f8199001e 0x1c009804d0a2a 0xf40e585ff0062 0x10431f801502f6) (w 0x5ec01e81cb009a 0x5400f80070026 0x4e65988f6801f 0x4a00fc391008d)) (q (w 0x54003800f178a 0x12c1c5400f82f6 0x4e00a800f0002 0x18c433d855f0039) (w 0x1454668830b1b7a 0x8c413a801b0fba 0xe943e387e1030e 0x6e0078015000e)))) (q (q (q (w 0x1d3c00d8ac30fd1 0x352c08081030dae 0xcf421b835f02ea 0x7843e884cf051a) (w 0x4c00a83a50fd6 0x6e008800f0056 0x54331800f0049 0x352c2f1401d800e)) (q (w 0xac2678317067a 0x1f42018c011001e 0x3c0ba803107c2 0x10611987ea8063) (w 0x6c00e80150062 0xaaa018c00f0026 0x12cc10489b50446 0x187c1fb84d1047e))) (q (q (w 0x250c3a387a314aa 0x24f452386ff0dc2 0x1c2da87390e62 0xac2678317030e) (w 0x11e2ff8011001e 0x123c07a801706d1 0x5e267839709fa 0x29541fb84b303a9)) (q (w 0x250c3af87470f46 0x1cd449e8a47008e 0x1f1c06f80170e62 0x1fac26785ff02ea) (w 0xc455082df0fc2 0x61c00d801d062e 0xac0098015000e 0x226a00bc011001e))))) (q (q (q (q (w 0x281a00dc7eb1542 0x97200ec00f005e 0xe5c6508c4d036a 0x6d4576402f8a2a) (w 0x50c4d08c730b4e 0x27c0b084fb00a6 0x29c01780f50476 0x8c4106834b04ee)) (q (w 0x743ee81750f8e 0x1f4427e80070cc6 0x1f7c0be87a701a2 0xac26780150002) (w 0x2e3a00ec00f0022 0x15ac36b84b312c6 0x61c0b58913085e 0x44007802b099e))) (q (q (w 0xbe0cc85ff062e 0x28dc3e789e30e61 0x107c01785e1051e 0x3c01581870a2a) (w 0x16642ff83170022 0x366c1cd40318b2e 0x188430f83f70966 0x24f437089430e8e)) (q (w 0x16d424787390e62 0xc5c2678187000e 0x1f8c01885970bfe 0x44007802b072e) (w 0x1a74249842e808f 0x61c4cf8105032e 0x10c1fb82088097 0x6fc6ab878d0e8e)))) (q (q (q (w 0x346c51b846f0096 0x133c0c380070b6a 0x16642ff831701a2 0xe5c3f180310b2e) (w 0x11c008800f0056 0x1e8c19c89348097 0x12c49e8a470086 0xc5c26780070b6a)) (q (w 0xac3f185990bfe 0x1cda021c011001e 0x178401a8a37066a 0x1fa402380f50086) (w 0xe5c06887d1003a 0x5400087df0fc2 0x3c01584cf002e 0x34425f401d8022))) (q (q (w 0xd6008800f0056 0xb8433180a90f85 0x5400380351aba 0x12cc34f403582fa) (w 0x1d1c52a83f71702 0x1cd449e89430ebe 0xa442cb8a370e62 0x10c3f185df0bc2)) (q (w 0xd418b85ff008e 0x4c1cb80d10072 0xac2678017030e 0x4e00e8011001e) (w 0x7600a83e3000d 0x12dc6c184ff1a09 0x1b5c36e81b70e2e 0x24740c3825319a2))))))))) (q (q (q (q (q (q (w 0x54000890f072e 0xc5c008800f0056 0x5e00b8013003a 0x5f43e282e10151) (w 0x4c3f580171136 0x1a009c00f002a 0x4e00a8013178a 0xac00a84cf0081)) (q (w 0x1f7200bc011001e 0x9200ec7d7048a 0x1faa012c00f007a 0x8cc18b800f031e) (w 0x5e00b8025002a 0x5c0618aa1097d 0x545e2800f002a 0x3cc4874017800e))) (q (q (w 0x1c2da80150002 0x1d5c35f81ea806b 0x2c1403e8d91006e 0x6f417280230332) (w 0x18640038317006a 0x1e9c00f80308047 0x1e7406f817d17d6 0x133c0ba8d910f8e)) (q (w 0x1f843eb87eb003a 0x4401580010fbe 0x54003800f062e 0x7e0008044803b) (w 0x2562016caa10059 0xe7c33e8291020a 0x13440188d79005e 0x107c11f8beb126a)))) (q (q (q (w 0xac18b84cf0bfe 0x18fc28a8011001e 0x1bdc398879d0036 0x7400f802d1b22) (w 0x540128023062e 0x2f1400b800f0026 0x1a009c015000e 0x4c0e880151966)) (q (w 0x742003c011001e 0xb24472400f9966 0x4e22b80508023 0x2e200ac00701d5) (w 0x1c1614017800e 0x7600382f08037 0x249c0e580150be1 0xb0c115836a803f))) (q (q (w 0x1472011c007002a 0xb600a80258036 0x742017c0070709 0x3294011801502fe) (w 0xc6003801f005a 0x1fd201ac01d0059 0xa5c05c801b02e2 0x5e43de4037800e)) (q (w 0xe0c1308bc70026 0x1c00080371196 0x4c0b687b8806f 0x98400d8bc70ffe) (w 0x329401b88c70706 0xd140324013800e 0x222c0788dd503b2 0x4c0bd88eb0ab6))))) (q (q (q (q (w 0x640188001006a 0x7c0168ca50046 0x25f40a74013800e 0x25f447b40198036) (w 0xc40098019194a 0x1f9a009c02d003e 0x16341764019802a 0x8e00380f0803f)) (q (w 0x2c2018c12b0049 0xde49a84c71922 0x177c56c839116ad 0x1d7415f82b901ea) (w 0xdc3d2879f0dda 0x280c3ef833d037a 0x1c00085f90632 0x1fac33681e8806f))) (q (q (w 0xdc0094039800e 0xde016801d0046 0x1f443ef801f0fc9 0x2f1418c87ea807b) (w 0x5414c4041800e 0x10400986190072 0x8c08b802d006e 0x6c3ff40378056)) (q (w 0x8c08b817b02de 0x2e005802c8073 0x239c0bd8cab11ad 0xd40de800b025a) (w 0xdc01c88db1112 0x892005c02d0002 0x400d838b01a2 0xb2007c483001e)))) (q (q (q (w 0x156c01340378092 0x3c4278001006e 0x4c0168035048a 0x200a007c33d0016) (w 0xbd415d402782de 0xde003838304c2 0xf400f81f90651 0x17fc01a802d0002)) (q (w 0xe6003800f0026 0x401c83190fbd 0x23c201cc007005a 0x1e9469488cf006e) (w 0x156c0de82bf0dda 0x106009884f01fe 0x1040b782c31005 0x1c19e802d0002))) (q (q (w 0xd4005800f0072 0x6c00a8a06801f 0x74400a88a28073 0x3c00584830072) (w 0x156c0bd80488073 0xb400580350072 0x91457e8cab0066 0x3c01a802d0002)) (q (w 0xe2019c00b0072 0x25c130404182f6 0x1c00986190706 0x2bf465588c68027) (w 0xb400080410026 0xe42ad8033001e 0x23aa009c0350016 0x3c48780411956)))))) (q (q (q (q (q (w 0x3e01680010026 0x1c00780eb0fa1 0x5ec659888a8027 0xce009802d001e) (w 0x226a01cc17b0025 0xdc4438cab00be 0xcc44a80391116 0xd4007888f0026)) (q (w 0x2c01680010a36 0x382005c007070a 0x1c10c400f800e 0xce00389ac8027) (w 0x280a01ac007135d 0x1c18c4037800e 0x10600382008073 0xa2021c00703f1))) (q (q (w 0x1c1714029800e 0x1e003803a808b 0x15a01dc1cb124d 0x1e003800f0046) (w 0x2600980230011 0x3e24d81230799 0x4e00a801b06d5 0x1f7a004c00d0011)) (q (w 0x3600587dd05b6 0x8e2c681bd05cd 0xd2022c0450fcd 0x248201ac0131966) (w 0xcba01ac0350072 0x6c40440478036 0x32cc01640498636 0x11c3f2404b8026)))) (q (q (q (w 0x8c01ac04b006a 0xac4c480128047 0x23e2023c7e70057 0x12e005888d0046) (w 0x9b40118b3d1235 0x3400e4023806a 0x401a802b0fa2 0x5e0238017008e)) (q (w 0x4a015c01b1506 0x7401540478316 0x223400f88f8809b 0x8a00fc00b006a) (w 0x13e30c80238036 0x13943fa8391001d 0x13c447816f1842 0x401a804d003e))) (q (q (w 0xac02385ff0026 0x24003400f802e 0x1e015800f0082 0xef457240098022) (w 0xc3c207875102a6 0x33408382690f3a 0x308442e8d2b1a52 0x446d858d0a2a)) (q (w 0x242ff85610056 0x1c46e88d9006a 0x1c444800b067a 0x40254007805e) (w 0x23fc00e800b11fe 0xa402240098016 0x2c57180188017 0xa4012400b8026))))) (q (q (q (q (w 0x92007c00b0256 0x4ac007801195c6 0x12005c0130016 0x2b94290872d0042) (w 0x1bb43a88443169e 0x1e943ce82710fda 0xcf465a8d2b020e 0x15842ff801309fa)) (q (w 0x386c28a858d0102 0xd4610839f10ba 0xcc3e84005800e 0xec0048003000a) (w 0x3e00984fd0016 0x3c00080150fbd 0x5e018800f8032 0x13f401d8005004d))) (q (q (w 0xfc06640058026 0x223c4ce82b51842 0x6c0028b3b1122 0xec00780170002) (w 0xd400984fd0016 0x160048003000e 0x4021800d006d 0x12448d400b806a)) (q (w 0x17fc00a803c801b 0x40058ae30076 0x4c2da84fd0032 0xa02005c035000a) (w 0x4c0088013194a 0x2e005812b000a 0x427e80230075 0x18d41a9400f8026)))) (q (q (w 0xfbc15a85590732 0x163428a885d02a2 0x40078891111e 0x242b085ff0006) (w 0x9b427e800b0076 0x4c0028007006a 0x400688968003 0x14136800b0076)) (q (w 0xd400984fd0012 0xe43f54001805e 0x5bc00d880c8007 0x32ac0008002800b) (w 0x12001c02d0026 0xb400980011956 0x6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h110 h116 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739507 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u116 116),(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨⟨Z182,Z4049,Z182,Z182⟩,(R Z1229 u96 96),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3328⟩,⟨⟨Z528,Z4146,Z528,Z528⟩,(R u85 Z1481 85),(R u16 Z2439 16),Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),Z1751,Z2797,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1288,(R u37 Z2278 37),Z3428⟩,⟨⟨(R u79 Z555 79),(R Z4162 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1532,(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨Z906,Z1787,Z2839,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4013,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2031,Z3239⟩,⟨⟨(R Z403 u80 80),Z4101,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1368,(R Z2352 u42 42),Z3510⟩,⟨(R u79 Z647 79),Z1566,Z2636,Z3747⟩,⟨Z954,Z1831,(R (R Z2884 u52 52) u64 64),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z158,(R Z4031 u60 60),Z158,Z158⟩,(R u32 Z1187 32),Z2055,Z3298⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4129,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,Z1430,Z2413,Z3570⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 (R u1 Z1666 1) 37),Z2764,Z3791⟩,⟨Z988,(R u37 Z1882 37),(R u57 Z2928 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3958 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1046 21),(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨⟨Z186,Z4055,Z186,Z186⟩,(R Z1234 u96 96),(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨⟨(R u79 Z539 79),Z4150,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1496,(R (R (R Z2483 u80 80) u108 108) u110 110),Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1755 106),Z2803,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u79 Z335 79),Z4087,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u101 Z2316 101),Z3439⟩,⟨⟨Z562,(R Z4166 u60 60),Z562,Z562⟩,Z1544,(R (R Z2588 u116 116) u122 122),Z3680⟩,⟨Z925,Z1798,Z2849,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1154,Z2043,Z3246⟩,⟨⟨(R Z429 u10 10),Z4106,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1373,Z2383,Z3517⟩,⟨(R u79 Z660 79),(R u79 Z1595 79),(R (R Z2644 u116 116) u123 123),Z3759⟩,⟨Z962,(R (R Z1842 u44 44) u52 52),Z2894,Z3920⟩⟩,⟨⟨⟨Z162,Z4036,Z162,Z162⟩,(R u32 Z1197 32),Z2060,Z3307⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4133,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1440,(R u79 Z2417 79),Z3577⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 (R u65 Z1692 65) 101),Z2768,Z3820⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1891 101),(R u121 Z2941 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z3143 121)⟩,⟨⟨Z264,Z4059,Z264,Z264⟩,(R u57 Z1245 57),(R Z2196 u59 59),Z3357⟩,⟨⟨(R u79 Z544 79),Z4154,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1507,(R (R (R Z2487 u80 80) u108 108) u110 110),Z3652⟩,⟨Z883,Z1765,Z2813,Z3875⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u85 Z1108 85),Z2009,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u16 Z358 16),Z4091,(R u16 Z358 16),(R u16 Z358 16)⟩,(R u74 Z1326 74),(R Z2325 u110 110),Z3456⟩,⟨(R u74 Z594 74),(R Z1550 u96 96),(R (R Z2593 u116 116) u122 122),Z3718⟩,⟨Z933,Z1808,Z2856,Z3902⟩⟩,⟨⟨⟨Z139,Z4022,Z139,Z139⟩,(R u85 Z1159 85),Z2047,(R Z3260 u123 123)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4111 u60 60),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R Z1391 u123 123),Z2390,Z3525⟩,⟨(R u16 Z686 16),(R u79 Z1599 79),(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨Z970,Z1857,Z2909,Z3924⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,(R u32 Z1202 32),(R u57 Z2083 57),Z3317⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4137,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R Z1445 u96 96),(R u79 Z2424 79),Z3593⟩,⟨(R u16 Z790 16),Z1712,Z2777,Z3827⟩,⟨Z1017,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3986,Z35,Z35⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z3158⟩,⟨⟨Z287,Z4063,Z287,Z287⟩,(R u121 Z1274 121),(R (R Z2220 u108 108) u123 123),Z3403⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,(R u32 Z1515 32),Z2537,Z3658⟩,⟨Z898,Z1774,Z2824,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),Z2023,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z395,(R Z4097 u60 60),Z395,Z395⟩,(R (R Z1363 u28 28) u59 59),Z2345,Z3501⟩,⟨Z618,(R u32 Z1557 32),(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨Z943,Z1814,Z2863,Z3909⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,(R u85 Z1170 85),Z2051,Z3292⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1423,(R Z2406 u15 15),Z3564⟩,⟨(R u74 Z703 74),(R u32 (R u16 Z1614 16) 32),(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨Z981,(R (R Z1869 u108 108) u116 116),(R u57 Z2924 57),Z3930⟩⟩,⟨⟨⟨Z178,Z4045,Z178,Z178⟩,Z1220,(R u121 Z2102 121),Z3322⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,(R u21 Z1467 21),(R u79 Z2428 79),Z3616⟩,⟨(R u16 Z795 16),(R Z1734 u42 42),Z2792,Z3831⟩,⟨Z1026,(R u37 Z1910 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1040 u116 116),(R u101 Z1935 101),(R u57 Z3112 57)⟩,⟨⟨Z183,Z4051,Z183,Z183⟩,(R Z1230 u96 96),Z2170,Z3331⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,(R u85 Z1487 85),(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1752 106),Z2798,Z3841⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3993,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4084,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1293,(R u37 Z2281 37),Z3432⟩,⟨⟨(R u79 Z556 79),Z4163,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1533,(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨Z921,Z1788,Z2840,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),Z2033,Z3240⟩,⟨⟨(R Z404 u80 80),Z4102,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1369,(R Z2354 u42 42),Z3512⟩,⟨(R u79 Z648 79),Z1571,Z2639,Z3752⟩,⟨Z956,(R (R Z1839 u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3916⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,(R u32 Z1191 32),Z2056,Z3301⟩,⟨⟨(R u74 Z496 74),(R Z4130 u60 60),(R u74 Z496 74),(R u74 Z496 74)⟩,Z1434,Z2414,Z3572⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 (R u1 Z1672 1) 37),Z2765,Z3792⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1957 u110 110),(R u121 Z3132 121)⟩,⟨⟨Z187,Z4056,Z187,Z187⟩,Z1235,(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨⟨Z541,(R Z4151 u60 60),Z541,Z541⟩,Z1500,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3645⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2806,Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3999,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R Z3206 u122 122)⟩,⟨⟨(R u79 Z343 79),Z4088,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u101 Z2317 101),Z3443⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,Z1546,(R (R Z2589 u116 116) u122 122),Z3689⟩,⟨Z927,Z1799,Z2850,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2044,Z3252⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4107,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1375,Z2385,Z3519⟩,⟨(R Z669 u69 69),(R u79 Z1596 79),(R (R Z2645 u116 116) u123 123),Z3762⟩,⟨Z967,(R (R Z1843 u44 44) u52 52),Z2905,Z3921⟩⟩,⟨⟨⟨Z163,Z4037,Z163,Z163⟩,(R u32 Z1199 32),Z2064,(R Z3312 u96 96)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4134,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,(R Z1441 u96 96),(R u79 Z2418 79),Z3578⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1698 65) 101),Z2770,Z3823⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1895 101),(R u121 Z2942 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z3144 121)⟩,⟨⟨Z284,Z4060,Z284,Z284⟩,(R u57 Z1251 57),Z2207,Z3359⟩,⟨⟨(R u79 Z545 79),Z4155,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1511 32),Z2488,Z3653⟩,⟨Z894,Z1770,Z2814,Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),Z2011,Z3211⟩,⟨⟨Z383,Z4092,Z383,Z383⟩,(R u74 Z1328 74),Z2332,Z3488⟩,⟨Z599,(R Z1552 u96 96),Z2594,Z3719⟩,⟨Z934,Z1811,Z2858,Z3904⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,(R u85 Z1166 85),Z2048,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1392 u123 123),Z2394,Z3531⟩,⟨(R u16 Z687 16),(R Z1601 u96 96),(R u37 (R u21 Z2719 21) 37),Z3778⟩,⟨Z971,(R (R Z1865 u108 108) u116 116),(R Z2910 u116 116),Z3926⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,Z1214,(R u121 (R u106 Z2093 106) 121),Z3318⟩,⟨⟨(R u74 Z506 74),(R Z4138 u60 60),(R u74 Z506 74),(R u74 Z506 74)⟩,(R Z1446 u96 96),Z2425,Z3613⟩,⟨(R u32 (R u16 Z791 16) 32),Z1724,Z2778,Z3828⟩,⟨Z1020,(R u37 Z1906 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3989,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1069 85),(R u37 Z1974 37),Z3178⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,(R u121 Z1277 121),(R (R Z2221 u108 108) u123 123),Z3408⟩,⟨⟨(R u79 Z550 79),Z4159,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1516 32),Z2541,Z3660⟩,⟨Z899,Z1775,Z2829,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,Z2025,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z400 u80 80),(R Z4098 u60 60),(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1364 u28 28) u59 59),Z2349,Z3505⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1558 32),(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨Z944,Z1818,(R (R Z2880 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨Z155,Z4028,Z155,Z155⟩,(R u85 Z1171 85),Z2052,Z3293⟩,⟨⟨(R u74 Z486 74),Z4126,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1424,Z2409,Z3566⟩,⟨(R (R Z721 u80 80) u110 110),(R u32 (R u16 Z1620 16) 32),(R u101 (R u85 Z2745 85) 101),Z3786⟩,⟨Z982,(R (R Z1870 u108 108) u116 116),(R u57 Z2925 57),Z3931⟩⟩,⟨⟨⟨Z179,Z4046,Z179,Z179⟩,Z1221,(R u121 Z2106 121),Z3325⟩,⟨⟨Z520,Z4143,Z520,Z520⟩,Z1470,Z2429,Z3617⟩,⟨(R u32 (R u16 Z796 16) 32),(R Z1737 u42 42),Z2793,Z3832⟩,⟨Z1029,(R u37 Z1911 37),(R (R (R Z3104 u108 108) u116 116) u122 122),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1041 u116 116),(R u101 Z1937 101),(R u57 Z3117 57)⟩,⟨⟨Z184,Z4052,Z184,Z184⟩,(R Z1232 u96 96),Z2181,Z3333⟩,⟨⟨(R Z533 u15 15),Z4148,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u85 Z1488 85),Z2469,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1753 106),Z2799,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z1988 101),Z3186⟩,⟨⟨(R u79 Z331 79),Z4085,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2296 37),Z3433⟩,⟨⟨(R u79 Z557 79),Z4164,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1536,(R (R Z2567 u52 52) u58 58),Z3668⟩,⟨Z922,Z1796,Z2841,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2035,Z3241⟩,⟨⟨(R Z405 u80 80),Z4104,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1370,(R Z2355 u42 42),Z3514⟩,⟨(R u79 Z656 79),(R u79 Z1591 79),(R (R Z2641 u116 116) u123 123),Z3756⟩,⟨Z957,(R Z1840 u44 44),Z2887,Z3917⟩⟩,⟨⟨⟨Z160,Z4033,Z160,Z160⟩,(R u32 Z1193 32),Z2057,Z3302⟩,⟨⟨(R u74 Z497 74),Z4131,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1435,(R u79 Z2415 79),Z3574⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 (R u1 Z1677 1) 37),Z2766,Z3810⟩,⟨Z990,(R u101 Z1889 101),(R u121 Z2939 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),Z1958,(R u121 Z3137 121)⟩,⟨⟨Z188,Z4057,Z188,Z188⟩,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨⟨Z542,Z4152,Z542,Z542⟩,(R u32 Z1501 32),(R (R Z2485 u80 80) u110 110),Z3649⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1758 106),Z2811,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4000,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u79 Z344 79),Z4089,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u74 Z1317 74),(R u101 Z2320 101),Z3447⟩,⟨(R u16 Z570 16),(R Z1547 u96 96),(R (R Z2591 u116 116) u122 122),Z3690⟩,⟨Z929,Z1800,Z2851,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2045,(R Z3258 u123 123)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4108,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1389 u123 123),Z2387,Z3521⟩,⟨Z671,Z1597,(R Z2646 u123 123),Z3763⟩,⟨Z968,(R (R Z1844 u44 44) u52 52),(R Z2907 u116 116),Z3922⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,(R u32 Z1200 32),(R u57 Z2076 57),(R Z3314 u96 96)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4135,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R Z1442 u96 96),Z2420,Z3579⟩,⟨(R u16 Z788 16),(R u101 (R u65 Z1703 65) 101),Z2771,Z3825⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1898 101),(R u121 Z2943 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨⟨Z285,Z4061,Z285,Z285⟩,(R u121 Z1265 121),(R (R Z2217 u108 108) u123 123),Z3385⟩,⟨⟨Z546,(R Z4156 u60 60),Z546,Z546⟩,(R u32 Z1512 32),(R u57 Z2490 57),Z3654⟩,⟨Z896,Z1771,Z2815,Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),Z2017,Z3231⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,(R Z1336 u122 122),Z2339,Z3491⟩,⟨(R u74 Z605 74),Z1553,Z2613,Z3721⟩,⟨Z936,Z1812,Z2859,Z3906⟩⟩,⟨⟨⟨Z149,Z4025,Z149,Z149⟩,(R u85 Z1167 85),Z2049,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1393 u123 123),Z2399,Z3540⟩,⟨(R Z696 u10 10),(R u32 Z1608 32),(R u37 (R u21 Z2720 21) 37),Z3780⟩,⟨Z972,(R Z1866 u108 108),(R Z2911 u116 116),Z3927⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,Z1215,(R u121 (R u106 Z2096 106) 121),Z3319⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R u21 Z1452 21),(R u79 Z2426 79),Z3614⟩,⟨(R u32 (R u16 Z793 16) 32),Z1725,Z2790,Z3829⟩,⟨Z1021,(R u37 Z1907 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1983,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z289,Z4079,Z289,Z289⟩,(R u121 Z1280 121),(R Z2222 u123 123),Z3424⟩,⟨⟨(R u79 Z551 79),Z4160,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1518,Z2560,Z3661⟩,⟨Z901,Z1782,Z2837,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4011 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),Z2028,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4099,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1365 u28 28) u59 59),(R Z2350 u42 42),Z3508⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1560 32),(R (R Z2619 u52 52) u59 59),Z3743⟩,⟨Z945,Z1819,(R (R Z2881 u52 52) u64 64),Z3911⟩⟩,⟨⟨⟨Z156,Z4029,Z156,Z156⟩,Z1180,Z2053,Z3295⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4127,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,Z1428,Z2411,Z3568⟩,⟨(R u79 Z766 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3787⟩,⟨Z983,(R u37 Z1875 37),(R u57 Z2926 57),Z3932⟩⟩,⟨⟨⟨Z180,(R Z4047 u60 60),Z180,Z180⟩,Z1224,(R u121 Z2109 121),Z3326⟩,⟨⟨Z521,Z4144,Z521,Z521⟩,(R u85 Z1475 85),Z2435,Z3618⟩,⟨(R u32 (R u16 Z797 16) 32),(R u106 Z1749 106),Z2794,Z3833⟩,⟨(R Z1037 u116 116),(R u37 Z1913 37),Z3105,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3957,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u101 Z1938 101),(R u57 Z3118 57)⟩,⟨⟨Z185,Z4053,Z185,Z185⟩,(R Z1233 u96 96),Z2188,Z3335⟩,⟨⟨(R Z534 u15 15),Z4149,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u85 Z1490 85),(R (R Z2482 u108 108) u110 110),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),Z1754,Z2802,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1102,(R u101 Z1995 101),Z3199⟩,⟨⟨(R u79 Z334 79),Z4086,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u101 Z2313 101),Z3437⟩,⟨⟨Z558,(R Z4165 u60 60),Z558,Z558⟩,Z1543,Z2586,Z3670⟩,⟨Z924,Z1797,Z2842,Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),Z2042,Z3245⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,Z1372,Z2382,Z3515⟩,⟨(R u79 Z657 79),Z1592,(R (R Z2642 u116 116) u123 123),Z3758⟩,⟨Z959,(R Z1841 u52 52),Z2893,Z3918⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,Z1195,Z2058,Z3304⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4132,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,Z1436,Z2416,Z3575⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 (R u1 Z1678 1) 37),Z2767,Z3816⟩,⟨(R Z1010 u28 28),(R u101 Z1890 101),(R u121 Z2940 121),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨⟨Z191,Z4058,Z191,Z191⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),Z3352⟩,⟨⟨(R u79 Z543 79),Z4153,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1504 32),(R (R Z2486 u80 80) u108 108),Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),Z1761,Z2812,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1319,(R u101 Z2322 101),Z3449⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z1549 u96 96),(R Z2592 u122 122),Z3716⟩,⟨Z930,Z1801,Z2855,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),Z2046,(R Z3259 u123 123)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4110,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1390 u123 123),Z2388,Z3524⟩,⟨(R u16 Z675 16),(R u79 Z1598 79),(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨Z969,Z1845,(R Z2908 u116 116),Z3923⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,Z1201,(R u57 Z2080 57),(R Z3315 u96 96)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4136,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R Z1443 u96 96),(R u79 Z2421 79),Z3589⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 (R u65 Z1704 65) 101),Z2776,Z3826⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u37 Z1971 37),Z3155⟩,⟨⟨Z286,(R Z4062 u60 60),Z286,Z286⟩,(R u121 Z1268 121),(R (R Z2219 u108 108) u123 123),Z3401⟩,⟨⟨Z547,(R Z4157 u60 60),Z547,Z547⟩,(R u32 Z1513 32),(R u121 Z2516 121),Z3656⟩,⟨Z897,Z1773,Z2823,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),Z2019,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z389,Z4096,Z389,Z389⟩,Z1341,Z2343,Z3500⟩,⟨(R (R Z616 u80 80) u108 108),(R u32 Z1554 32),(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨Z941,Z1813,Z2862,Z3908⟩⟩,⟨⟨⟨Z150,Z4026,Z150,Z150⟩,(R u85 Z1168 85),Z2050,Z3291⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1422,(R Z2404 u15 15),Z3563⟩,⟨(R u74 Z702 74),(R u32 (R u16 Z1609 16) 32),(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨Z980,(R (R Z1868 u108 108) u116 116),(R u57 Z2923 57),Z3928⟩⟩,⟨⟨⟨Z177,Z4044,Z177,Z177⟩,Z1218,(R u121 (R u106 Z2100 106) 121),Z3321⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,(R u21 Z1462 21),(R u79 Z2427 79),Z3615⟩,⟨(R u32 (R u16 Z794 16) 32),Z1728,Z2791,Z3830⟩,⟨Z1023,(R u37 Z1908 37),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z293,Z4080,Z293,Z293⟩,Z1282,Z2276,Z3427⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1519,(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨Z903,Z1785,Z2838,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),Z2030,(R Z3237 u59 59)⟩,⟨⟨Z402,Z4100,Z402,Z402⟩,(R (R Z1366 u28 28) u59 59),(R Z2351 u42 42),Z3509⟩,⟨(R u79 Z645 79),(R u32 Z1562 32),(R Z2620 u59 59),Z3746⟩,⟨Z946,Z1822,(R Z2883 u64 64),Z3914⟩⟩,⟨⟨⟨Z157,Z4030,Z157,Z157⟩,Z1182,Z2054,Z3296⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4128,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,Z1429,(R u79 Z2412 79),Z3569⟩,⟨(R u79 Z770 79),Z1659,Z2753,Z3789⟩,⟨Z985,(R u37 Z1878 37),(R u57 Z2927 57),Z3933⟩⟩,⟨⟨⟨Z181,Z4048,Z181,Z181⟩,Z1227,(R u106 (R u74 Z2152 74) 106),Z3327⟩,⟨⟨Z522,(R Z4145 u60 60),Z522,Z522⟩,(R u85 Z1478 85),Z2437,Z3619⟩,⟨Z830,Z1750,Z2796,Z3835⟩,⟨(R Z1038 u116 116),(R u101 Z1932 101),(R u57 Z3106 57),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
