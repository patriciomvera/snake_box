import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2743048 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 69825498701903) (lf 3408201)) (node (lf 1155085) (lf 68723570810909) (lf 1117024664621465828) (lf 3187075)) (node (lf 10268893319) (lf 1794253) (lf 1007667) (lf 10470015004)) (node (lf 29139809902597) (lf 5839151123) (lf 3449251) (lf 2031670))) (node (node (lf 4630585349) (lf 62125695639569) (lf 12986944728738600452128) (lf 3424599)) (node (lf 792713258540826760) (lf 17248526513) (lf 62129722662989) (lf 83572547584016)) (node (lf 10268885140) (lf 14027432133) (lf 17181909224) (lf 15435874339)) (node (lf 125906229502117) (lf 52232641470487) (lf 3293467) (lf 2031811))) (node (node (lf 4764803079) (lf 3691405331) (lf 1603340847750594628) (lf 3539297)) (node (lf 29138736029715) (lf 15369609413) (lf 139104127393965) (lf 85772107743256)) (node (lf 51129505521685) (lf 100949364644900102929432590) (lf 1153060609606910172) (lf 117659019165736)) (node (lf 88859811120685952352403462) (lf 16846151899) (lf 3195179) (lf 15033262176))) (node (node (lf 1140924421) (lf 846776247694688404) (lf 128108608413863) (lf 3342701)) (node (lf 12147957909) (lf 127008023044231) (lf 131957436268750) (lf 10201579544)) (node (lf 53328528777241) (lf 62128917192781) (lf 141303956250849) (lf 126455917625396)) (node (lf 1044931881915957412) (lf 14832853149) (lf 3359031) (lf 138553901154406)))) (node (node (node (lf 1204357) (lf 15906218149) (lf 123710025195735) (lf 3539273)) (node (lf 112710479126669) (lf 12685058221) (lf 1117024664621449384) (lf 3416479)) (node (lf 14429642887) (lf 1925327) (lf 1666398938913718322) (lf 12080930868)) (node (lf 55528357404677) (lf 14698602707) (lf 3211535) (lf 14362894422))) (node (node (lf 78582687194285503361908741) (lf 97318390276241) (lf 141302345490653) (lf 3440987)) (node (lf 936845489248256136) (lf 581699) (lf 62129722466349) (lf 92368640737296)) (node (lf 1269787) (lf 14832738501) (lf 8389615675) (lf 16107044899)) (node (lf 8412526037914533249156) (lf 1540282755446259734) (lf 3178789) (lf 1597566))) (node (node (lf 11208302727) (lf 33538661834789) (lf 128108474179749) (lf 3391845)) (node (lf 29138736029701) (lf 1630279) (lf 1957999) (lf 98966247473176)) (node (lf 85837127663781805736230924) (lf 14027448463) (lf 1153060608667254972) (lf 11275165736)) (node (lf 1384489) (lf 68725987057755) (lf 3326251) (lf 138553498501216))) (node (node (lf 22541666230281) (lf 1396146124410372118) (lf 1071984270166769830) (lf 3375473)) (node (lf 12147925125) (lf 4765294601) (lf 62129722499121) (lf 98966515908636)) (node (lf 1335331) (lf 62128917192721) (lf 1157563659344281824) (lf 16644472884)) (node (lf 483375) (lf 15101304989) (lf 3506487) (lf 2031723)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 15101321423) (lf 3260747)) (node (lf 1216014783430647814) (lf 16980091053) (lf 876643) (lf 3539325)) (node (lf 18143619751945) (lf 1679437) (lf 1859795) (lf 1335363)) (node (lf 88255274414894044026257412) (lf 14161584277) (lf 3277077) (lf 15302418532))) (node (node (lf 13221568645) (lf 16174686377) (lf 140752589668560) (lf 3211615)) (node (lf 82814444134824463330082835) (lf 1630403) (lf 110016824868412175078228012) (lf 123154966773776)) (node (lf 10537361555) (lf 15906480269) (lf 138555311341786) (lf 16912449571)) (node (lf 56628003282983) (lf 122060220711062) (lf 3309863) (lf 14362173526))) (node (node (lf 11208417415) (lf 1387137825643986964) (lf 1044961022799544484) (lf 3539301)) (node (lf 10268876947) (lf 5839052807) (lf 69826572574799) (lf 123155503644696)) (node (lf 990895282651873428) (lf 16040845519) (lf 210015244730462) (lf 138549740404776)) (node (lf 10920688686960707141640) (lf 53332555702301) (lf 3309873) (lf 15772450916))) (node (node (lf 84122371432583) (lf 8254873627) (lf 128108608659625) (lf 3482023)) (node (lf 47830433718291) (lf 180324605132808) (lf 1657386792527724592) (lf 123155772080156)) (node (lf 811043) (lf 132506252353741) (lf 3227907) (lf 1597494)) (node (lf 15704883362) (lf 14832738461) (lf 3277117) (lf 1032299)))) (node (node (node (lf 873787397950718084) (lf 11142328842871013425166) (lf 53332690051153) (lf 3359055)) (node (lf 13892706439) (lf 139100905906333) (lf 1925347) (lf 3441023)) (node (lf 1261025489527685128) (lf 6241755205) (lf 17181909224) (lf 15033172003)) (node (lf 99517145063557) (lf 14094467220) (lf 3473689) (lf 1925315))) (node (node (lf 13221666949) (lf 3691421747) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 12013756563) (lf 6778626117) (lf 139104396091597) (lf 131951059927056)) (node (lf 1286173) (lf 7449731143) (lf 1711436586065690684) (lf 98967321215016)) (node (lf 56628540203047) (lf 8255135771) (lf 3457321) (lf 138552827412566))) (node (node (lf 1122313) (lf 99517816152213) (lf 1612349146651181126) (lf 3457383)) (node (lf 86321931657349) (lf 98531217821735768159698950) (lf 69826438094895) (lf 15771828248)) (node (lf 1269903) (lf 7583965263) (lf 17249050873) (lf 13087703092)) (node (lf 1333091880732491784) (lf 12839492372788972978204) (lf 3424565) (lf 15301853284))) (node (node (lf 92918464454789) (lf 68723570860085) (lf 136905372803301) (lf 3391859)) (node (lf 47832446984211) (lf 876635) (lf 9445818464106941382832) (lf 15771861020)) (node (lf 1859747) (lf 1080987069898670284) (lf 3326211) (lf 15435874358)) (node (lf 7315267629) (lf 53332690034775) (lf 3227973) (lf 16107159664))))) (node (node (node (node (lf 548869) (lf 15906250925) (lf 69825364451415) (lf 3424585)) (node (lf 15944059559941) (lf 68723570745373) (lf 1080992019110461608) (lf 3219847)) (node (lf 14429659287) (lf 1925325) (lf 811091) (lf 11274616867)) (node (lf 55528894308389) (lf 1761491) (lf 3514795) (lf 16912449590))) (node (node (lf 2483200005) (lf 11215841098488869093392) (lf 1585320401457348640) (lf 3473751)) (node (lf 936828446616682632) (lf 17181409456) (lf 62129722662957) (lf 85771570872336)) (node (lf 84122707067016) (lf 14832771277) (lf 2056315) (lf 15436374118)) (node (lf 125906229436549) (lf 1540282755446358086) (lf 3326235) (lf 16912449603))) (node (node (lf 2617434119) (lf 12148170899) (lf 1603340847750594596) (lf 3228003)) (node (lf 29139004465171) (lf 13758931077) (lf 8855504637150434525356) (lf 10200834072)) (node (lf 51131384602653) (lf 14027448519) (lf 1153060609606910140) (lf 123156577386536)) (node (lf 127004935774343) (lf 14967070875) (lf 3244331) (lf 15772418144))) (node (node (lf 22541666164741) (lf 103366241058964) (lf 1071984270166999238) (lf 3285391)) (node (lf 99516339626117) (lf 963883583311200390) (lf 1974385) (lf 10469269532)) (node (lf 53328528777233) (lf 7584096337) (lf 17249018097) (lf 12080472116)) (node (lf 1044931881915957384) (lf 139103053766813) (lf 3408183) (lf 15436071014)))) (node (node (node (lf 1335429) (lf 15906349229) (lf 15101321435) (lf 3162443)) (node (lf 112711552966797) (lf 12685058205) (lf 1925227) (lf 3441021)) (node (lf 1253401) (lf 1794243) (lf 2056419) (lf 442403)) (node (lf 55528894275589) (lf 14430134419) (lf 3490065) (lf 15033172035))) (node (node (lf 9463472261) (lf 11879686289) (lf 123709958095056) (lf 3178845)) (node (lf 936845489248239752) (lf 680003) (lf 68726792429645) (lf 9664118800)) (node (lf 1270064574820999186) (lf 15906480325) (lf 8523833435) (lf 16107462768)) (node (lf 8412526040113556504708) (lf 122060220809414) (lf 3227941) (lf 123159664394326))) (node (node (lf 13355786375) (lf 33538661720085) (lf 130307497435301) (lf 3424613)) (node (lf 29139004465157) (lf 5839118407) (lf 69826572574823) (lf 10200989720)) (node (lf 121506572230797) (lf 14966972615) (lf 69827243663455) (lf 15771959336)) (node (lf 26940786663461) (lf 53332555816989) (lf 3506479) (lf 15033417824))) (node (node (lf 1677860873) (lf 170427993604118) (lf 1071983720075411622) (lf 3408241)) (node (lf 6641530511650192507012) (lf 5436383241) (lf 1657386792662171728) (lf 10469425180)) (node (lf 303139) (lf 132506252353743) (lf 3162371) (lf 138550545711156)) (node (lf 876591) (lf 139103322218701) (lf 3522871) (lf 2031851)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 14967070935) (lf 3293515)) (node (lf 9731956871) (lf 16980091037) (lf 1007723) (lf 3359103)) (node (lf 10330320810210796666888) (lf 5436448837) (lf 1859763) (lf 1597603)) (node (lf 99517413531813) (lf 14832672917) (lf 3375385) (lf 15435874371))) (node (node (lf 11074117765) (lf 132503030800529) (lf 140752589652176) (lf 3318163)) (node (lf 10134659219) (lf 1728707) (lf 139104396091621) (lf 125353990062096)) (node (lf 14698127515) (lf 8707854109071898083468) (lf 2072701) (lf 16912769148)) (node (lf 30239321546759) (lf 999917328870719638) (lf 3375401) (lf 15772336214))) (node (node (lf 13355901063) (lf 11363464594523139899412) (lf 1062975421309026468) (lf 3359079)) (node (lf 99516339626131) (lf 6912794631) (lf 69826572574767) (lf 125354526933016)) (node (lf 990895282651873420) (lf 8781650092566125265038) (lf 210015244632158) (lf 11275321384)) (node (lf 1333091880732508196) (lf 68725987057693) (lf 3326257) (lf 131956697071716))) (node (node (lf 92918464454791) (lf 11585104750433446281242) (lf 136905372803303) (lf 3506545)) (node (lf 30238247673863) (lf 180325276237832) (lf 141303419363565) (lf 125354795368476)) (node (lf 1351843) (lf 123709085556881) (lf 3252619) (lf 14362001462)) (node (lf 1417261) (lf 16980353181) (lf 3350935) (lf 1925246)))) (node (node (node (lf 1089541) (lf 1450033) (lf 53332690051105) (lf 3457359)) (node (lf 26939175854089) (lf 1135011022027194524) (lf 2056427) (lf 3473791)) (node (lf 1261025489527668744) (lf 7315497029) (lf 17181909224) (lf 15033720928)) (node (lf 125906229469349) (lf 120960373522580) (lf 3490073) (lf 16107044931))) (node (node (lf 13221798021) (lf 3959857203) (lf 15504023779) (lf 3473761)) (node (lf 7748434236364146507923) (lf 5167947781) (lf 139104396091565) (lf 16644177936)) (node (lf 18143888236565) (lf 5302181903) (lf 1711436586065559612) (lf 11274731560)) (node (lf 56628540137479) (lf 104576584825608357357961242) (lf 3506473) (lf 14362329174))) (node (node (lf 22541666164743) (lf 103366241173668) (lf 1612349146651181094) (lf 3506535)) (node (lf 10537345173) (lf 127008023109831) (lf 110620845065368920025317422) (lf 131951596797976)) (node (lf 1826971) (lf 62128917192783) (lf 141304224686305) (lf 117659824472116)) (node (lf 128104447385737) (lf 15101305051) (lf 3473717) (lf 15772467302))) (node (node (lf 92919001325701) (lf 68723570860061) (lf 132506789388457) (lf 3506547)) (node (lf 47832446984199) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 1351717) (lf 1080978823360118928) (lf 3350935) (lf 876598)) (node (lf 4094009381) (lf 69825498701915) (lf 3211591) (lf 16913465468))))) (node (node (node (node (lf 9518817198302440767492) (lf 12684992677) (lf 69825364418639) (lf 3457353)) (node (lf 86321394720901) (lf 11658617006051033448476) (lf 1117020816129425576) (lf 3375485)) (node (lf 118207768879239) (lf 1695939) (lf 811059) (lf 11275624488)) (node (lf 55528088969221) (lf 1794259) (lf 3547567) (lf 1032246))) (node (node (lf 4630683653) (lf 11216124826914795126800) (lf 1585320401457250336) (lf 3490135)) (node (lf 7674638247921714299016) (lf 1597507) (lf 68727060930637) (lf 9663963152)) (node (lf 10268885128) (lf 15906513101) (lf 8523849851) (lf 1335403)) (node (lf 6641602578041397330052) (lf 1540282755446358038) (lf 3490077) (lf 16913031292))) (node (node (lf 4765048839) (lf 98968060313746) (lf 1603336999258325028) (lf 3309923)) (node (lf 15944596496389) (lf 15369543813) (lf 9298240007368015970476) (lf 10939990040)) (node (lf 33537050976269) (lf 14966989007) (lf 1153060609606779068) (lf 125355600674856)) (node (lf 92370185240710) (lf 9224371956933029675162) (lf 3260715) (lf 131956428636256))) (node (node (lf 1677795333) (lf 170427993702438) (lf 1071984270166999206) (lf 3309935)) (node (lf 10537312389) (lf 1035941177349128326) (lf 62129856946225) (lf 10940022812)) (node (lf 53328528744465) (lf 6510223377) (lf 17249018081) (lf 15772057652)) (node (lf 1044931881915941000) (lf 15101305037) (lf 3424567) (lf 16107044971)))) (node (node (node (lf 1597573) (lf 15906218125) (lf 123710025162959) (lf 3195211)) (node (lf 918828891648401540) (lf 16980091061) (lf 893035) (lf 3473789)) (node (lf 18143619768341) (lf 1925339) (lf 2056403) (lf 1335350)) (node (lf 88253503491431971867082756) (lf 14832787653) (lf 3358995) (lf 15033983072))) (node (node (lf 10000343173) (lf 16174686381) (lf 140752589668572) (lf 3244381)) (node (lf 1543675923) (lf 811075) (lf 68726792429613) (lf 13087408144)) (node (lf 1270064576834273307) (lf 13758931085) (lf 8523833403) (lf 2031651)) (node (lf 1368103) (lf 122060220809366) (lf 3309861) (lf 125358687682646))) (node (node (lf 11208351879) (lf 1387141674136125476) (lf 1062977070778040516) (lf 3457381)) (node (lf 10182836931262867980292) (lf 6912860231) (lf 62129856897103) (lf 13087473688)) (node (lf 846763051944411276) (lf 16040714439) (lf 1720444884832075870) (lf 131952670539816)) (node (lf 26940786663433) (lf 68725718605853) (lf 3178801) (lf 126459138850916))) (node (node (lf 2751602697) (lf 4094124083) (lf 132506789404901) (lf 3441009)) (node (lf 1237015) (lf 180325276237892) (lf 1657386792662171696) (lf 13087506460)) (node (lf 319523) (lf 123709085573265) (lf 3187075) (lf 12080627764)) (node (lf 10994736881380318609442) (lf 123709890863261) (lf 3391803) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 3154436111) (lf 14967038159) (lf 3342667)) (node (lf 113809185431687) (lf 103915996946589) (lf 1941739) (lf 3383707)) (node (lf 1261025489527685140) (lf 6241787981) (lf 1728691) (lf 14362001443)) (node (lf 95119098552453) (lf 14765670596) (lf 3408153) (lf 15436636262))) (node (node (lf 13221601413) (lf 16174686353) (lf 1859683) (lf 3375457)) (node (lf 12013707411) (lf 1859779) (lf 132507057823949) (lf 126453501706256)) (node (lf 14698111123) (lf 1695823) (lf 68726792364093) (lf 1032227)) (node (lf 56628540153895) (lf 6376104027) (lf 3408169) (lf 131955757547606))) (node (node (lf 13356032135) (lf 1387141674136010772) (lf 1062977070777794724) (lf 3408231)) (node (lf 10537312403) (lf 56630687948871) (lf 69826438291535) (lf 126454038577176)) (node (lf 990895282651824268) (lf 1712209) (lf 141304224751857) (lf 12080037940)) (node (lf 1333088032240467976) (lf 68725718491165) (lf 3375413) (lf 16644866148))) (node (node (lf 92919001325703) (lf 1548349) (lf 132506789404841) (lf 3539313)) (node (lf 47830433718279) (lf 180325276221448) (lf 9445818464107210014896) (lf 126454307012636)) (node (lf 1368227) (lf 132505178579089) (lf 3260675) (lf 15033172022)) (node (lf 3288703013) (lf 9298167940976811278492) (lf 3547567) (lf 16644964464)))) (node (node (node (lf 872488965) (lf 62125695688745) (lf 53332555735073) (lf 3359063)) (node (lf 82209907429028706310520840) (lf 2105533) (lf 1941613) (lf 3506559)) (node (lf 84122707067016) (lf 7315628109) (lf 2097401) (lf 15301640227)) (node (lf 125905424130181) (lf 14765555860) (lf 3522841) (lf 16107724912))) (node (node (lf 1105927) (lf 3557187603) (lf 8634112179769926238370) (lf 3490145)) (node (lf 1220629) (lf 6778560517) (lf 139104127590605) (lf 138548129792016)) (node (lf 18143888187405) (lf 7449862223) (lf 14020088513050138345532) (lf 11274838056)) (node (lf 88858040197222780681601030) (lf 14967087323) (lf 3522857) (lf 125359358771296))) (node (node (lf 1677795335) (lf 103366241173652) (lf 1612345298024710182) (lf 3539303)) (node (lf 99516071190661) (lf 118211393151111) (lf 110621361574202983892762670) (lf 16644243480)) (node (lf 122056126677134) (lf 6510223437) (lf 17249050865) (lf 123157382692916)) (node (lf 128104984289417) (lf 139103322218715) (lf 3506485) (lf 131956831289446))) (node (node (lf 92919001391241) (lf 33538661785629) (lf 136904835899561) (lf 3252619)) (node (lf 10268893331) (lf 1695949) (lf 1007715) (lf 16644276252)) (node (lf 29140078370853) (lf 1728595) (lf 3391749) (lf 1925174)) (node (lf 7315234853) (lf 53332690001999) (lf 3227975) (lf 2031742))))) (node (node (node (node (lf 1106053) (lf 11611185293) (lf 12913288357382577635406) (lf 3490121)) (node (lf 95118293082253) (lf 11658900734477227884572) (lf 1117024664621465768) (lf 3391869)) (node (lf 14429642899) (lf 1794255) (lf 679987) (lf 12080021539)) (node (lf 55528894341157) (lf 1728659) (lf 3383707) (lf 14362001475))) (node (node (lf 4630814725) (lf 11879686313) (lf 1585320401323032608) (lf 3539287)) (node (lf 936845489248256140) (lf 565315) (lf 68727060930605) (lf 10939924496)) (node (lf 10268868744) (lf 14027432077) (lf 8389615707) (lf 1925283)) (node (lf 8412490009117514285188) (lf 1540278906820018198) (lf 3211553) (lf 1032259))) (node (node (lf 10134560903) (lf 1482805) (lf 1603340847750348836) (lf 3375461)) (node (lf 29139004497941) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 92369177608216)) (node (lf 85837127663781805736280084) (lf 16040730831) (lf 1139548160517701820) (lf 126455112319016)) (node (lf 126455045701766) (lf 1810525) (lf 3309867) (lf 16644833376))) (node (node (lf 2751537157) (lf 170427993702422) (lf 1044962122311188646) (lf 3342703)) (node (lf 12147990677) (lf 5436399685) (lf 62129856716849) (lf 92369446043676)) (node (lf 1297054836503805968) (lf 7583965201) (lf 17248952545) (lf 131953475846196)) (node (lf 483373) (lf 16980386013) (lf 3473719) (lf 16108052592)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 15101321431) (lf 3244363)) (node (lf 918828892453707908) (lf 12684992669) (lf 909419) (lf 3506557)) (node (lf 13745439023113) (lf 1053962173398220994) (lf 2056371) (lf 1597475)) (node (lf 88255274378863047984037892) (lf 14832787605) (lf 3178773) (lf 15301640259))) (node (node (lf 11074084997) (lf 11879653521) (lf 1153045214564942032) (lf 3277149)) (node (lf 1812127763) (lf 1614019) (lf 110016382146554406048989228) (lf 117657408552976)) (node (lf 1270064576834265106) (lf 15906611405) (lf 16980599003) (lf 2031779)) (node (lf 30239724216359) (lf 118211594469526) (lf 3211559) (lf 126458199326806))) (node (node (lf 13355835527) (lf 1387141674136125460) (lf 1062977070778040484) (lf 3506533)) (node (lf 99516071190675) (lf 6912925767) (lf 62129856897071) (lf 117657945423896)) (node (lf 990878240020267148) (lf 13893165199) (lf 210015244730478) (lf 16644374568)) (node (lf 26940786647049) (lf 68725987057741) (lf 3211569) (lf 15301697636))) (node (node (lf 2751668233) (lf 8254890043) (lf 136904835916005) (lf 3457393)) (node (lf 30238247673875) (lf 1477224662940811272) (lf 1657386792661942320) (lf 117658213859356)) (node (lf 417827) (lf 132505178595473) (lf 3195139) (lf 548918)) (node (lf 1417379) (lf 16980353229) (lf 3178813) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 1843297) (lf 3490125)) (node (lf 13892722831) (lf 139100905971869) (lf 1958123) (lf 3408255)) (node (lf 1261021641035644936) (lf 7315529805) (lf 137454121795762) (lf 14362632278)) (node (lf 125905692598437) (lf 14765670548) (lf 3424537) (lf 1925187))) (node (node (lf 11074183301) (lf 1466419) (lf 6913040483) (lf 3408225)) (node (lf 12013723795) (lf 1613893) (lf 132507057823917) (lf 15771762704)) (node (lf 119857237680274) (lf 6375989319) (lf 1711436586065690716) (lf 1335422)) (node (lf 56627600613383) (lf 6376087579) (lf 3424553) (lf 16644751446))) (node (node (lf 7305658333200028598407) (lf 103915996995749) (lf 1892455) (lf 3424615)) (node (lf 12147925139) (lf 56630687883271) (lf 69826438291503) (lf 10201423896)) (node (lf 1269911) (lf 6510223439) (lf 141304224751841) (lf 12080144436)) (node (lf 1333091880732508168) (lf 12839366271999406604316) (lf 3391797) (lf 138553766936676))) (node (node (lf 84122371432581) (lf 33539064504349) (lf 136904835915945) (lf 3359091)) (node (lf 47832447000599) (lf 876621) (lf 9445818464107209818288) (lf 10469859356)) (node (lf 1466531) (lf 132506252353681) (lf 3293443) (lf 15301640246)) (node (lf 4094042157) (lf 1826911) (lf 3178821) (lf 138554572243056)))) (node (node (node (lf 1409359877) (lf 62125695672361) (lf 1585320401457348688) (lf 3408215)) (node (lf 82209907429036952849055752) (lf 2105521) (lf 68727060930661) (lf 3539327)) (node (lf 84122707067016) (lf 100344827939109294114897932) (lf 2040040) (lf 15302156388)) (node (lf 99517413499013) (lf 1761367) (lf 3277083) (lf 2031683))) (node (node (lf 2617319431) (lf 3959873587) (lf 1876069) (lf 3514795)) (node (lf 15944596496403) (lf 11953940561512599404548) (lf 139104127590573) (lf 9664708624)) (node (lf 33537319477269) (lf 7449731087) (lf 1711436585126035516) (lf 13087604776)) (node (lf 88859811084653856798556166) (lf 16846135515) (lf 3162411) (lf 126458870415456))) (node (node (lf 2751537159) (lf 99517749035156) (lf 1612349146650951718) (lf 3309933)) (node (lf 10268876933) (lf 127007486173319) (lf 132507192058063) (lf 138548666662936)) (node (lf 18143888220177) (lf 7583965261) (lf 17249050849) (lf 125356405981236)) (node (lf 792726454291169416) (lf 16980353243) (lf 3522869) (lf 16644882534))) (node (node (lf 756683911430455428) (lf 68723570810925) (lf 136905372803241) (lf 3449251)) (node (lf 118207768879251) (lf 1679555) (lf 1007699) (lf 138548935098396)) (node (lf 55528357437477) (lf 6107619411) (lf 3416479) (lf 16107044918)) (node (lf 7315365933) (lf 69825498701911) (lf 3375433) (lf 16912466044))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18e2400c2cf0745 0x165e2cb88038cfe 0xa5413148058846 0x1542403c0e3033e) (w 0x81c0a648098a4a 0x13fc2a8480b840a 0x19263448648901b 0x18741d4480f8cd6)) (q (w 0x464408c5930b0e 0x2056196808c9027 0x17fc40bc6950c39 0x178240dc3a91033) (w 0x99c2c9881d8d2a 0x8e4410c115103f 0x209634486869047 0x20a629b88278c6e))) (q (q (w 0x18c002482b8846 0x6bc132482d80b6 0x16a42e1818f03da 0x15ac2b8856d0ae6) (w 0x132c2a7482f800a 0x12cc01c82c69063 0x14bc2a08395072e 0x205c2c94833870a)) (q (w 0x14041334835874a 0x1a642f488378aa2 0x188431285810b06 0x1044205830e9073) (w 0x20f628383a49077 0x150441fc50d072d 0x210e11c82669083 0x1a14422c6950d25)))) (q (q (q (w 0x4c4069814c908f 0x3f408080189093 0x2136412866a9097 0x93a427c4eb0a6e) (w 0x15943e44851818e 0x10dc22c48538ab2 0x215e2ac87fe90ab 0x162442cc6830c19)) (q (w 0xc000809105f6 0xe34a86348003 0x162621280918d26 0x19de2c386770a11) (w 0x1ff22ecc67f0bb1 0x19c4311485b90ae 0x20742ea485d8cb2 0x2186281844490bf))) (q (q (w 0xe8c001c0030c39 0x18f631f863c90c7 0x4be1dc8271025d 0x1532138c40f0759) (w 0x21961d183b989fe 0x7c2433c0e10dd1 0x8541324869844e 0x21ae34a8668842b)) (q (w 0x1da2436c0e10ea9 0x12cc2a4486f81c2 0x21ce287854290e3 0x1db22c1c5830b49) (w 0x1a2433545a581c2 0x21de31a842490eb 0xbec2e386330c25 0x90c12e487983da))))) (q (q (q (q (w 0x6243ec0d710f7 0xcfc432487f81ae 0x15ec2e4433b8676 0xe0c1cb433f83da) (w 0x219614b85448b93 0xe5a433c0db10cd 0x8040f8488187e6 0x220e34485d68403)) (q (w 0x1e8639787a10031 0x194a442c49d0a91 0x222632388878d2a 0xf12445c52b0aa1) (w 0x171c0f6488d8a5e 0x21ae43586928b8f 0x22462a9888f89de 0xe92449c86b0a9d))) (q (q (w 0x18743498895901a 0x1e24425461d8b0e 0x522349c1030e2e 0x1784134414987a6) (w 0x176434545878b0e 0xa0429d824f0bb3 0x1a2a425c0c707a6 0x176429d48978cfe)) (q (w 0x21fa44dc2551133 0xf4c29d487f81d2 0x227e33584f0913b 0x16d2450c3830759) (w 0x49a451c5d70d12 0x226412648a581b2 0x1462453c28107a6 0xf1c1ca48a98ab2)))) (q (q (q (w 0x188633f86209157 0x180a456c3a30d32 0x22c631c88af8cfe 0x22d621288b385e6) (w 0x179634c867f0bc9 0xbca45bc55104ca 0x15c22c0c5810c06 0x22e600285c30cfa)) (q (w 0x113422882090989 0x80c10481e49177 0x19fc2db48bd898a 0x20a420f48bf8cda) (w 0x15fc343853a9183 0x2316413853a9187 0xb1445d48c7884e 0x232e11c824c9193))) (q (q (w 0x110a466c67d0c1d 0xffc1d148cf89fa 0x4cc1f183c491a3 0x235611c826491a7) (w 0x111246bc29903e1 0x15ec2bc48d98306 0x1a7431e841e8af3 0x189631f86248af7)) (q (w 0x34c43d48db8bd2 0x23760c181d290f7 0x108a46fc827084d 0xd8c213486390c6) (w 0x238e462842291c3 0x181a46dc8db04d1 0x239e2dd88e58c7e 0x46c2cec5850b39)))))) (q (q (q (q (q (w 0x23ae14781f091d3 0xda421248ed8546 0x15cc2b8800491df 0x23ce2ca811a91e3) (w 0x131a402c8050235 0x131e27a84f9064a 0xbc247ac0690231 0x3b408a48f780de)) (q (w 0x23ee18d853691f3 0x16f22dbc8030b6d 0x16142f545bd8b0a 0x127c2b187668bd7) (w 0xd8c17948038ebe 0x177a47fc06f11fb 0x22e40f645858b0a 0x240624e85369173))) (q (q (w 0xbb2481c8b1084d 0x170c0f6490586c6 0x241e28282648b87 0xbea484c4fd0881) (w 0xa540f8460f8c1e 0x19be338866e9217 0x109c278890d8c76 0xd8c48188fc921f)) (q (w 0x244e45882ec9223 0x16521e2c1330789 0x180248ac5d70d12 0x19242da49178c92) (w 0x246e102825c9233 0x1664302c6710c09 0x2e605c8244923b 0x552122c087041d)))) (q (q (q (w 0xde4055491f810a 0x1bc03586a89243 0x46c2cb84269247 0x249e25f844e924b) (w 0x15ae2b6856b0009 0x16642b6c6710b71 0x24a60b084228b73 0x462495c8db074d)) (q (w 0x20b4002892d81e6 0x9422b8c5730ae2 0x20b608d8573922a 0x1092497c23904d1) (w 0x1142489c3631226 0x141c1d34931858a 0x24d603781189267 0x75249bc0c90235))) (q (q (w 0x4c40a849398306 0x24f602c80a89277 0x14ea49fc087014d 0x175c343824f0a02) (w 0x175e31b857f8afe 0x25061d480030849 0xe724a1c91d0231 0x1bc49c4945858a)) (q (w 0x1d041ff8752928f 0x23a647486409293 0x147a4a5c423017a 0x1a542d9446188c2) (w 0x5422f0c5e1129b 0x127c29b494f8266 0x129c13f853892a3 0x2556001841e92a7))))) (q (q (q (q (w 0x101c17d88590c61 0x18c614481f0880f 0x21662a6886b09d9 0x93a4abc4d3043a) (w 0x103c215485f90be 0x3b420788a092b3 0x1144195844e92b7 0x257e45f81d692bb)) (q (w 0x110a4b0c3830731 0x259612889638a0a 0x17d433f85df0c96 0x46a2efc6910d16) (w 0x1bc0eb45f58b72 0x224e44984ec92cf 0x11624b4c3ab0eb5 0x25b61d3896b8a06))) (q (q (w 0x15324b7c36705e5 0x223c2a649718996 0x25ce33f8698911f 0x119a4bac5650a39) (w 0x192a4bbc46f0876 0x10341d54897912e 0xe2420483aa92f3 0x25f61c583ae92f7)) (q (w 0x196a4bfc383075d 0x1482303c6070c7e 0xd3427049818aca 0x261610381549307) (w 0x261e26a84d710f1 0x21fa4c4c50308b9 0x19fc336487f8562 0x263632b84ed1317)))) (q (q (q (w 0x116a4c7c66909dd 0x10dc265849f131a 0x49c017825e931b 0x2224221499181ba) (w 0x264e27e84589113 0x192a4cac0e104bd 0x18fc327464b8cfe 0x25ce4b98656932f)) (q (w 0x20ea447c525111d 0x7c241dc7590eca 0x266e1518999845a 0x10c232cc6710cb1) (w 0x103c218499d86d6 0xdac2068430933f 0x194e4a686529343 0x111a4a6c49f0a71))) (q (q (w 0x19c432649a385d6 0x49401681208c9b 0x26960188398805b 0xf1c1ce49a7824e) (w 0x26ae018839c9353 0x14824d6c46f0a3d 0x38412e49af88e6 0x13c44c586029363)) (q (w 0x180e036836705ea 0xa8c4c5c22b03e1 0x119a4dac6311367 0x15224dbc1ad0592) (w 0xadc22249b987ce 0x26f616787b49377 0x98a4dfc04b08cd 0xe62100c2a30402))))))) (q (q (q (q (q (q (w 0x213427849c181c2 0x144c12d49c38a6e 0x271e15b82f4938b 0x97a4e4c36705e9) (w 0xc9421949cb8a26 0x15e62bc8004939b 0xbd24e1c5251385 0x88435f49cf80da)) (q (w 0x24c05449d18ff2 0x275621b845a93a7 0x13b248dc91b04bd 0x552343c68710ea) (w 0x10dc22e48758066 0x148c2a349d7859e 0x88436d49d9893a 0x265c2cd49db8d42))) (q (q (w 0x12402680a0932f 0x195e33f8656809b 0x19fe0b981771329 0x118a4eec29103e1) (w 0x14942a749df8876 0xbec46685f893c3 0xa2411682a2919b 0x2796285845293c7)) (q (w 0x12542a149e78a82 0xa3412e82010a1e 0xcc10381a68403 0x205601a881493d3) (w 0x14c24f4c17313d1 0xac417245318936 0x10f615a843c85cb 0xb1a171c2b105c5)))) (q (q (q (w 0x5d40e242c7855e 0x71e0ba81c6838b 0x130a270c49709c1 0x125426244c3892a) (w 0x69e0b981a6898b 0x6a20d2c1730349 0x5cc0d541a982e6 0x125e24b89828357)) (q (w 0x12ba258c48d0961 0x5b40de44af891a 0x7060b681c0837b 0xafa0dfc16d037d) (w 0xaa416c42bf854e 0x6360b5818c85b3 0x136a26ec48f09b9 0x124421c44db891e))) (q (q (w 0x63e0b5818e8873 0x14720c8c16b0321 0x125445e49838aae 0x20ce1858832892b) (w 0x180a19dc4050675 0x123c4c346038442 0x20be0b5882e917b 0x122bbc5770009)) (q (w 0x15d4002456f8ade 0xa62be8028800b 0x7b2058c58d0161 0x17040f645758b7e) (w 0x7b62e281ec8afb 0x9ca10cc5cb0431 0x182c17d42738bda 0x16fe30682fa8b1b))))) (q (q (q (q (w 0xbea2e0c61105f5 0x185417d45c58c26 0xc7e30b831e85f7 0xd022e5c6190681) (w 0x18a41dd43418c36 0x17b632184388777 0x142221cc6450871 0x19ec284460b8cf2)) (q (w 0x2c634a80b08a13 0xa22e5c6950b95 0x1a2413940298d12 0x182e344860a84e7) (w 0x162a1a0c6710681 0x18fc2cd458b8c7e 0xc7e31f831e8b37 0x16322bac6810ae9))) (q (q (w 0x1a0c2b7458d8d02 0x15f6341857c8adf 0x16aa2dfc6830b7d 0x19f42fc45ab8cfa) (w 0x17f633e85fc8bf3 0x122f6c67d0bd9 0x198c0f640058cc6 0x170633185c083db)) (q (w 0x15da2d0c6330b41 0x18cc2e245778c66 0x168e2f985a28b8b 0x622e9c5f30ba5) (w 0xc1400c45f38f32 0xace1598018860b 0x62157c2af0031 0xa9400c460d8e1e)))) (q (q (q (w 0xac61588018854b 0x6215ac2b50031 0xc2c00c42ff85fe 0x184639f80188617) (w 0x62309c7910031 0x1ea400c46158f4a 0x18663ce80188c2f 0x6230dc7890031)) (q (w 0x1e5400c46298ee2 0x18fe36680188c67 0x62321c78d0031 0x1ab400c46458eb2) (w 0x6637680188cc7 0xc3a00bc017061d 0x3418746718e26 0x4e009830e801b))) (q (q (w 0x17ca187c7270ce1 0x5e421e45f38e4e 0x2e60bb80b8887b 0xa920b4c1690c19) (w 0x5e415a42a58e22 0x10e60b88438856b 0x18422f6c1710bd9 0x1c7c309460d8e0a)) (q (w 0x184e39986148c23 0x186230ac7370c2d 0x1c5c30d46178e56 0x186e38686288c33) (w 0x18fa314c7230c65 0x1c6c32146338d8a 0x190e38486448c7f 0x62322c6a70cc5)))))) (q (q (q (q (q (w 0xc0441940198dca 0x19c60c189648cc7 0x111a33cc49d08a5 0x8ec45c467b8306) (w 0x5c3d0467d847a 0x1a063f5800d0026 0x192c341c9630499 0x14e4348868b0b0a)) (q (w 0x99a344c183093e 0x1a9e34f86958bd6 0x1ab6261820b0a89 0xe5c1ce832b0a1a) (w 0x97a366c3e71082 0x23c2376c19b0486 0xe941d4838105a2 0x1d9c26587608e1f))) (q (q (w 0x1ab635685408e27 0x13f42ed864d0885 0x127c0c18689049a 0x153a344c6890a02) (w 0x3b41d747278992 0x1d6616488fe8e7f 0x1dc613189e902a9 0x209422184fd0a6d)) (q (w 0xd8c17a47898c92 0x1e4648182f48f1b 0x7c23cac2090985 0x22e23ccc5490406) (w 0x69a3cec1b1036e 0x96c12e80370412 0x1e962a485450a1e 0x116a3d4c0ef11e1)))) (q (q (q (w 0x20ce21b84cb036a 0xbea420c3fb1115 0x4aa1adc35b06c2 0x143c2a340af815e) (w 0x21c04482610986 0xcfa095c15513d2 0x139c1ad854f0a5a 0x31408d43619082)) (q (w 0x104c1c488d289cf 0x167433a488b8a5e 0xe2c08380ba9173 0x34c09882430177) (w 0x1fac4c586ba81a7 0x197c25848d38e5e 0x3cc2bc49038b8a 0x18c02d857892cb))) (q (q (w 0x8fc0778266930f 0x6cc0d7833f0af2 0x7640eb818502fe 0x27b6120826693d7) (w 0x261c4f549ef81de 0xfec211498793de 0x4ac106881493d7 0x39c2a381550736)) (q (w 0x27a4130412b87e6 0x27a61f980e702aa 0x4ae4f4850f0255 0x27aa2c8c0050b21) (w 0x39c1cb49e98796 0x4524f8c3f313d7 0x11724f9c0ef017e 0x4ac37e49f5836a))))) (q (q (q (q (w 0x16f44c349f782c2 0x1d641d549f98bd6 0xfdc4fc860913f7 0x1cb44f4842505f6) (w 0x12841c1879f0fd2 0x13bc26887d509e2 0x21044fc82fa93fb 0x27f43208635108a)) (q (w 0x13c427784a109a2 0x1f543cf87e90e5a 0x10941fb89fa93fb 0x19b433988af0c7a) (w 0xe0c4fb836313fa 0x1bf24fec1c909c6 0x1ff44fe838313e2 0x27fe074839693fb))) (q (q (w 0x280620a84130d01 0x27f63db89fd0f01 0x1162501c0bf0aed 0x281e21b8a058996) (w 0x15324fec28d13f9 0x276626884eb13b2 0x9a2504c50104c9 0x4c30a4a0b8366)) (q (w 0x282506c7f3001a 0x28460498a0f810e 0x5ac0b884430e39 0x1ea607987a89427) (w 0x27cc08c80c512c9 0x6cc16c49658236 0x1814132883311fe 0x164c2cc881d110e)))) (q (q (q (w 0x171c11f806f12ca 0x183c2e282fb0bfa 0x109c21283d10802 0x27a43cf87e90e5a) (w 0x9940e6896493e7 0xcfc2f5859d047e 0x8741b0835b0d3e 0x8744f489f3043e)) (q (w 0x1e7c3f4872d043e 0xecc1f78a0093e7 0xadc05e80ed0736 0x1bc17a811b0232) (w 0xd843ac8a158706 0x18e42ce8845115e 0x87c10e86410c6a 0x285e3cf87e90e5a))) (q (q (w 0x27ca095c28d0255 0x20da4f9c7b7142e 0x190431a85eb108a 0x27dc4f987d4906f) (w 0x4ac37e8781051a 0x138c4fe87b70706 0x1102095c7fd0392 0x1e3c3d189f3893e)) (q (w 0x1fb23c7c2a7055a 0x27de24684930a72 0xa124fec5251299 0x9bc2ba82858bde) (w 0x9be29f85370926 0xe6c1968035058d 0x14da2f7c0e702aa 0xe0c4f54a178926)))))))) (q (q (q (q (q (q (q (w 0x286e20a83b09433 0x9ec50ec5290a75 0x28861f08680943f 0x27bc06680f3022d) (w 0x20cc2c785fb05b2 0x17ac203858d0b7e 0x1a1444386910b3a 0xfec3fe433d867a)) (q (w 0xbd415e82b9067a 0x107c275806f11fe 0x22bc3c0879f0fd2 0x18f4346866f0d16) (w 0x874396826f0d1e 0x1f540b0849f043e 0xf1c123812b0ff6 0x58437e83631432))) (q (q (w 0x14943fe426f8f6e 0x18dc412833d8a6e 0x1fec3ea849f11c2 0x1bf2137c26f0256) (w 0x101e1e383d31432 0x4ac3fd87b704de 0x1f5424f833c84df 0x19bc1b184f0867b)) (q (w 0x1fec24f833d0d1a 0x9be09587d504de 0x1e8219ec3f10d01 0x9ba2c7c1070212) (w 0x4ac3db87fb080e 0x9be109854e8257 0x46a203c5230e4d 0x282413745bf817a)))) (q (q (q (w 0x15d42e64a098422 0x101c27b4a23844a 0x124422144078a86 0x2896108826a8923) (w 0x75250bc48d142d 0x332513c16d02d6 0xa2c37f40cd8b22 0x1bc0ea4591851a)) (q (w 0x28ae1ab860e9453 0x28b6249848f0a99 0xadc517c3830735 0x28ce03782f29463) (w 0x14e2248c48d0921 0x14e251ac4ad03ee 0xd5c1794a379212 0x28ee05680cc9473))) (q (q (w 0x28d251ec03b055d 0x24b2256c4ad119e 0x8c0ea48cf80b6 0x5c0098610925b) (w 0x3a43094a35801a 0x29062dc81d8947f 0x2f45184a438236 0xe0c073839a9463)) (q (w 0x28f60b98a3c948b 0x291e3bf82350d55 0xfd2524c52d0a9d 0x29a525c3990652) (w 0x10541b7815d0296 0x52e08480930026 0x293604b836f014d 0xdbc26f82db06a5))))) (q (q (q (q (w 0x1af2527c415012e 0x12ba528c6a307e6 0x136a257c5c50cbe 0x4c30c465f8cce) (w 0x294e3d98017001a 0x109452ac8b105e9 0x29661c183b294af 0x28ba459c8b3084d)) (q (w 0x190415b859d0b7e 0x296e2128a570b7f 0x167430789ef0ae1 0x190415e82b90bd6) (w 0x15c603784270f22 0x27be2c78a010761 0x29762cc860505e9 0x297e14583f10bdd))) (q (q (w 0x7dc22184fd0a79 0x209432481f903ea 0xe0c14585ee8a7b 0x29861e383d30dfa) (w 0x14f44228a090449 0x182430085ff0bd6 0x299615e82f094c7 0x14f440e8a250449)) (q (w 0x14f608c85950b26 0x6d4222891903a9 0xaf417882d9086e 0x3bc07988f1030a) (w 0x17f42e98a630a7a 0xd941ae860f05f6 0x261a29ec06f0ae2 0x164c2cc881d0ada)))) (q (q (q (w 0x1e841f0814a8ba7 0x34c52f85ef0036 0x1bf451d83830516 0x233c08d811912ca) (w 0x1aec17d82350ba6 0x14f42b8836506ba 0x10041fd878114c2 0x1fac3f4872d048e)) (q (w 0x4ac3fa87b70f3e 0x14f63fe806f0faa 0x18d42e9c8451011 0x29844b2c4231233) (w 0x14f63fe87b70a7a 0xf1c2a484bb03e1 0x261e2ae87eb0e5e 0x28961fd84010ae1))) (q (q (w 0x261c3cf87e90e5a 0x1fec14687fd0f02 0x1f5409587f50a7a 0x298e1f7868094c3) (w 0x13dc297848509be 0x12ec2a1854909f6 0x29841aa8a6783e2 0x1fac39781c90436)) (q (w 0x14f43fd855d051a 0x15c2530c12b0fea 0x1f543cf87e90e5a 0x101a2b8c3fb0802) (w 0x7c44fc84bb0d3e 0xd7435d82fb046a 0x29842b8835506ca 0x10041fd8781130e)))))) (q (q (q (q (q (w 0x1fac3f4872d0e5e 0xa343fe87d50f3e 0x1fd429e87fb0aba 0x6d40ea44078256) (w 0xbcc1648a148ae3 0x190431c859d115e 0x299a210c06f0842 0xd541b286bb046a)) (q (w 0x157420389870842 0x72429e87fb051a 0x1fd43db87eb0e5e 0xc4434044078256) (w 0x14dc44b84408843 0x153229ec4ab0626 0x297c51049878992 0x27e614583830bde))) (q (q (w 0xdbc1828085014d 0x297c1f0814b012e 0x1cbc1c185ef13f2 0x8d4069828b0fd6) (w 0x5840b286fd0d76 0x4ac3db87f5080e 0xdbe239851e8257 0xe5c1cc8329058d)) (q (w 0x27e600480d7080f 0xbc24cbc9970235 0x3a43028399056e 0xb2408c82b10b32) (w 0xeb41d580ed0212 0x54a50ac38313f2 0xf1c4a54a21878e 0xb1a4a5c3950732)))) (q (q (q (w 0xe641948a5f801a 0x17ac32e4a61872e 0x10041fd85c494cf 0x10041fd860e94d3) (w 0x1fcc00b8a0c94d7 0x252e1c1894a941b 0x46439fc2c90e7d 0x1cac50a4a6d91ee)) (q (w 0x4642cc860511fe 0xeac1d682c901da 0x16e408c4a158706 0x252c15b8a568b73) (w 0x29c624f84f094df 0x96a539c34306f1 0x147253ac17702e6 0x29e60958a778ac6))) (q (q (w 0xb6250ac06f1429 0xb241d945fb8bf6 0x29e450a4a7b81da 0x29f62cb8424942b) (w 0x28944604a7f8236 0xb841d74a258a4a 0x1bea541c1091503 0xf1c1e985c901ce)) (q (w 0x16744578a6c950b 0x2a1421186410c72 0x252c1b182b70fee 0xfdc1c1806f14de) (w 0x29e450a851d0ab2 0x295420f494b8256 0x39c0748018942b 0xc405586a294ab))))) (q (q (q (q (w 0x29cc14582a1006a 0x28f41948263058e 0xb8452a83990b92 0xa861c189f90ac6) (w 0x98a351c10914a9 0xfd401d8a558516 0x172419483bd058e 0xeac1d786a30732)) (q (w 0x147c4fc84830542 0x105c2ac85630706 0x5940b0812b0392 0xa2c53a42a19296) (w 0xa8428e46a38dca 0x149c29b42a18256 0x252e0e284668dcb 0xaca21ec4990879))) (q (q (w 0x2442a64a6d8716 0x42430a4a6f8846 0x2a16292854c94e7 0x5521b0c36109d5) (w 0x242c12e4a878112 0x24c050490b81ce 0x2a2e1c982609513 0x752546c5550a31)) (q (w 0x18f44704a8f8bc2 0x156428e4a918d1e 0x17ba54ac7b91527 0xa2c073825d0a2a) (w 0x28941e383d30dde 0x1ec43c3871506c6 0x1eb453c87b5093e 0xd82512c2a10ee6)))) (q (q (q (w 0x87410f86690d36 0x20cc4c688870cb2 0xd8624f81b50996 0x242a4c6c34709c1) (w 0x12c4c6846b0a26 0x24c02680a70142 0x201c04388490c32 0x1abc145898b03e2)) (q (w 0x28940b081650dde 0x1ecc3dd83610f5e 0x1ec43c387150e2e 0x29e43da87730f5a) (w 0x4ac1508a950542 0xae42558440809b 0xaa415382ec8257 0x2a401580a68543))) (q (q (w 0x118c2308464854f 0x2cc00682b086c3 0xe541cc83e507b6 0xf4c415480780a6) (w 0x242e2b185209093 0x594512c3650849 0x2a4015808e94f3 0x1494427402b814e)) (q (w 0x149442c408f8996 0x34409048598996 0x127c2928892952f 0x2a6625985409127) (w 0xc454dc5151381 0x12c1724a9d9322 0x9c60818270953f 0x22d24dfc049137d))))))) (q (q (q (q (q (q (w 0xc1d24aa1859e 0x1102551c4230007 0x230c34b4aa5893a 0xf4c14088090a4a) (w 0x2aa603b8126954f 0xebc1d6834b05c9 0x4921c5c38b1557 0x2abe0388aad8202)) (q (w 0x2ac626682cd08b1 0x109a559c4cb0aa5 0x69a55ac4ef121a 0x49a55bc03b0892) (w 0x49a55cc121008e 0x237c29f4abb8062 0x246e48d81a691bf 0x12fc2a34abd84be))) (q (q (w 0x2b061c2839a957f 0x113a4c4c9891001 0x113a561c4b70342 0x11e428d4ac58876) (w 0x36403b811c958f 0x11bc21d844c9593 0xea2566c49d1597 0x262c4764acf859e)) (q (w 0x11bc21d836095a3 0x2b56237851a95a7 0x1c3c07880f50af1 0x172a56bc60f05f6) (w 0x205c26882cb0676 0x217422c433b908a 0x27ca56cc3a90b97 0x217422e49f3886e)))) (q (q (q (w 0x21ae43584ea95b7 0xe5256ec4cb12e2 0x1ac4e44adf8706 0x205c443896c95c3) (w 0x2b8e2ff82f292db 0x110a572c9730a9d 0xdfc5514ae7886e 0x14fa551c3c907f2)) (q (w 0xf3c25288e1104e 0x2bae07b83a695d3 0x2bb61ca8039072d 0x109a452c07b1149) (w 0x90c51e4aef82c2 0x2b4a51ec26304ba 0xddc2174af18992 0x2bd6149854895e7))) (q (q (w 0x27d615682a913e9 0x151a57bc2930a89 0x16143284af987e6 0xeb41a583ae95f7) (w 0x2bfe2ea824e95fb 0xe62580c5b503b1 0xe5a581c3970652 0x19342224a4b9496)) (q (w 0x27d439e4b058bb6 0xfa4216473d8f26 0x9c61c182708f27 0x1e7a4fac97308b1) (w 0x239447b4b0792ea 0x189428448f78cb6 0x2c261f2839c8a13 0xeb2585c3830755))))) (q (q (q (q (w 0xec2029c3ab00a6 0x14a586c10905ba 0x4241d94b0f8706 0x2c4e259844e9623) (w 0x22d258ac051075d 0x203c2754b1780de 0x1ac08c480f8882 0x2c6e2ac87a29633)) (q (w 0x93a58ec239049d 0x5944774b1f817a 0xb7616e83b29643 0x93a591c0db1101) (w 0x27342a44b258502 0x2ca61458150964f 0xe5a595c3870565 0x8342624b2d870e))) (q (q (w 0xe542868540965f 0x54a598c321064a 0x82c2624b338112 0x2cde23b851e966b) (w 0xa82598c3231661 0xaac1b188011032 0x11f4237873c9033 0x17fc32488870f1e)) (q (w 0x1dbc28f82a10c02 0x2c1c3c583630a66 0x154a150c51d1636 0x29dc3cd473d8b12) (w 0x40c45042a18542 0x2c1e06d85c88edf 0xdd458dc0890155 0x2cee23f890a9673)))) (q (q (q (w 0x2cf627d834709e9 0xeaa150c2a10f3d 0x3842e44b3f85ca 0x2d0e1c483ac9683) (w 0x48a5a2c3e70729 0x147a091c0310072 0x11cc5464b4788f2 0xab41548a04951b)) (q (w 0x2d2641e8268940b 0xec41d682e114d9 0xfb4044814e94db 0x2d2e01d81a487db) (w 0x116422e82170379 0x4c00b8632837b 0x99a5a6c6d9001a 0x205c40e80f7107a))) (q (q (w 0x31c1f986fa969f 0x19f633e824e96a3 0x227209bc13702b9 0x14ea44ec5250502) (w 0x282c0c74b5384fe 0x170c2bb85ab01f6 0x7f429f418f8b8e 0x2094441827f049a)) (q (w 0x22561ff889496ab 0x7425abc49f0885 0x1a94381856d0442 0x9a403b807b0bce) (w 0x49c385816900b2 0x5bc0b680fd0202 0x1ca409080ed02d6 0x239c17a41d18ac6)))))) (q (q (q (q (q (w 0x275c42e83a88d4b 0x194c22d485d859e 0x5b4167845c8ca7 0x2d5c38e4b5982e2) (w 0x2d5e5ac872108de 0x14da5adc649110e 0x1c7424f8a13112e 0x1c84265845a912f)) (q (w 0x265422489c096bb 0x5ac0b68a2896bf 0x26ee4dd839a9453 0x8021dcc3b90749) (w 0x145412f420181c2 0x2d8e02c8a2696c3 0x1c825b2c47d0a41 0x14743964b6796b2))) (q (q (w 0x2dae514870296d3 0x2da65b485590e59 0x153a477c16311dd 0x11f428f4b6d8bca) (w 0x132c3298a2696df 0x11bc381872100de 0x194e0b8816d08fa 0xf4c2e480e70dc5)) (q (w 0x289e5b48731078e 0x1a6c58783f712e1 0x2aec121865902d2 0x3844e08b5f08b6) (w 0x194c39086c30996 0xe0c513889708de 0x1cd4292817102da 0x1ca428f8b690e62)))) (q (q (q (w 0x1c620b4c51d0ac6 0x2d5a0b4c16912ea 0x178c2f386490cb2 0x492329c17102d6) (w 0x9a407b86c301da 0x1c54385816f02da 0x2d6c2d9470b82d2 0x1c2c02c81d50b6a)) (q (w 0x5c40b5816d0ca6 0x5a438a8b690e62 0x16f45b1870a8ca7 0x1c845ac865d0bd6) (w 0x1c54329872908e6 0x22245ac465382d2 0x1ca438e8721093e 0x1c0c23f847d08ee))) (q (q (w 0x1cc40b8816b0ca6 0x5a60b4871516d2 0x15344b88af10e41 0x5a60b4851e8ca7) (w 0x1c2e29283ff0a99 0x1cb2444c3d3084d 0x584371416982d2 0x1c7424f8a12944f)) (q (w 0x2d5e0af811a95e3 0x36c12982810dc5 0x1c1c0b5816f017a 0xd34171425382d2) (w 0x74428e4b5b88ca 0x2d7e44182530e5a 0x1c7432983630af5 0x1c64222872907fe))))) (q (q (q (q (w 0xfa415b85630e6a 0xe5c1cc851d078e 0x13aa329c17102d6 0x194c3714b638992) (w 0x5ac12880bd018e 0x182c1be86491106 0x5bc0b881690e0e 0x284c24f87288ca7)) (q (w 0x284e23e847f0e3a 0x2d7c36186530e59 0x194c29287348ca7 0x2d7e192844c8ca7) (w 0x19dc1e3837d072d 0x94c39a8525112e 0x2bc432886470b0a 0x147c5ac872108de))) (q (q (w 0x194c32a817102de 0xdbc5b348978e5a 0x194c32a88970e52 0x147c39648978e5a) (w 0x1c8423b8b6a96cf 0x225c3618b6716b2 0x1cb432986550b6a 0x221613a88848ca7)) (q (w 0x225e198820d0985 0xe6a5acc5570a31 0x2a4c3984b678a1a 0xd1421946538ca6) (w 0x194e329872c96d3 0xd8c03786a51451 0x1b8c15b83e90e32 0x2f40638399072e)))) (q (q (q (w 0x29dc39481690e0e 0x94432987150706 0x5a4383816b02de 0x176c2b68a2882d3) (w 0x289c470416982d2 0x2d141e383f30e32 0x111439882b7072a 0x196c324863d1426)) (q (w 0x1cd4265845b0caa 0x11f423b871d0e42 0x5b40b487030a3e 0x29dc394817102d6) (w 0x5a632987150706 0x1934578846f16b9 0x5b42ea85db110e 0x5ae53b872902e2))) (q (q (w 0x1cd40b5825303a1 0x1b0c54987310a3a 0x49a0b4c51f02d2 0xfac593416b80f6) (w 0x4cc298851682db 0x25cc4b840b98172 0x5a60b4872c82df 0x17b20b8c2ad0871)) (q (w 0xcc459741d1855a 0xab61ef866284a7 0x240a1c5c00f0715 0xc5429e4439891a) (w 0xe601c8aba8a7b 0xcea256c1f50959 0xe1c4fc433b880a 0xcee1ac833a8bdb))))))))) (q (q (q (q (q (q (q (q (w 0x2362329c0b312f9 0x3145014663886e 0x20fc43246a582d2 0x552361c3f301ce) (w 0x1c0e2a486e3912e 0x1c1e0da85eb11a9 0x1c1c32882e90889 0x10dc0da845d03aa)) (q (w 0x1c560c5825085d3 0x1c660db805b03a9 0x2d2238ec32b0a91 0xe9a390c81d102e) (w 0x1ca6167838101e2 0x782396cb0504a1 0x9b4132473188fa 0x2196483845a8e6b))) (q (q (w 0x112416348d98426 0x127c46f49038076 0xb3c22c490786c6 0x45a4bec43708b3) (w 0x1f4451a49f981ee 0x23843c486369407 0x3fc30a4a13893e 0xb3c1d34a27820a)) (q (w 0xae425084409453 0x299c1344a358a06 0x7d40c84abb93ae 0x37606e8aa88323) (w 0x33e07f80cf0241 0x246e070891b1329 0x10b20edc1db024d 0x85c2774aa996d2)))) (q (q (q (w 0x19243384af18422 0x13bc0fc8438960b 0x16244b84b2789d6 0x35c37685ec965f) (w 0xc6c25188788ddb 0xc6e0b484450886 0x2d2629584030a99 0x5a4201840510f1)) (q (w 0xdcc1b6800c96bb 0x109418a842296d3 0x22f60b488bc96d7 0x15aa3cec1690f39) (w 0x5a4002456b82d2 0x15be0b4856e800b 0x23c22bcc1690af1 0x5a42bb48f182d2))) (q (q (w 0x171e0b485c68aef 0x170a19fc169067d 0x5a42ba45c382d2 0x15f60b4857c8aeb) (w 0x1c3a0f6c16903d9 0x5a443c470f82d2 0x288e0b48a2290f3 0x28ea066c1690199)) (q (w 0x5a43d44a3b82d2 0x2b5e0b48ad68f53 0x63a33ec1690cf9 0x16c40df416982d2) (w 0x1704317418f8aee 0x18be2bb85c68b83 0x1d025b8c2d308b9 0x22425b9c7ad0306))))) (q (q (q (q (w 0xd8c277489186c6 0x34009863e96eb 0xbea5bbc7c3002e 0xb2c1764b798af2) (w 0x2db446a4b7b86ae 0x1c725b6c1b909ae 0x60c128471d8652 0x834105815496fb)) (q (w 0x163431583d696ff 0x8e407b82669703 0x7160e2846a9707 0x2a6a5c2c18303b1) (w 0x38455c825d147a 0x2a6e1708b10947b 0x49a55dc1b51575 0x2352588c1250166))) (q (q (w 0x14944184b87836a 0x224e26588929063 0x2c4409281050be5 0x2c3c1c18b3e9623) (w 0x2e262538878967f 0x2c425c5c50508b1 0x2e1a5c6c12701be 0x49a5c7c5b3103a)) (q (w 0x2e3c0e94b9181be 0x2e5616782ec9727 0x9325cbc8a303b1 0x60c11c81d91146) (w 0x2e6e07b87209733 0x271a5cec0f70751 0x5ec2274b9f80de 0x9a42838aea9743)))) (q (q (q (w 0x2e9601882c69747 0x1be406d839d024e 0x149446083c707a6 0xc0c1868a03093e) (w 0x2d2c226430d8612 0xb142294ba7889e 0x2eae07c83a49753 0x2bb25d6c3831689)) (q (w 0x20344004baf8706 0x2e4a5d8c817108a 0x1e725c9c1b50306 0x26225d9c23b047a) (w 0x39c1ce4989859e 0x6342d585c2976b 0x16ae03781d8831b 0x262258ac0551629))) (q (q (w 0x199a4c4c817110e 0x1541724bb7867e 0x2eee26788789773 0x18d427e888708b1) (w 0x132c1b18425165e 0x15dc2d84bbd87fe 0x9520dec1bd177f 0xaf417a4bc182f6)) (q (w 0x205c19d88af15ae 0x1e5c24586850d16 0x10fc1ff830c9787 0x1c4588430d86c6) (w 0x37606780dd0be6 0x8844e183c71681 0xe6206ec0dd0d6e 0x1be406d8b8d174a)))))) (q (q (q (q (q (w 0x1d9434482810706 0xc0c18687b301ba 0x2a4c3f7849f087e 0x14541cb40dd86c6) (w 0x39c2f9c25d061b 0xb2c2ff88fe8d6f 0x9fc13c88790676 0x253413a86b70eca)) (q (w 0xf4c1e786f91786 0x255c46083c70792 0x127c3cb848b07fe 0x122e037852506c6) (w 0x1e241fb860113f5 0x1ade1b1849f1182 0x2bb437cc2c70729 0x60c1c186b7078e))) (q (q (w 0x122c3d9804d0eca 0x1fcc29280dd0db2 0x11dc239874b0fce 0x2a4c3f7851f0606) (w 0x72c22d40dd887e 0xc0e324865715ce 0xd8c56e83f7167d 0x127c29287db0612)) (q (w 0xd8c56e448b8f66 0x1f9c24f852507fe 0x1f9c24587f30ac6 0x1f6c28e85630fe6) (w 0x37654987ef01ba 0x37606e89750f85 0x195c400850308b1 0xffc38586990c42)))) (q (q (q (w 0x117c39f82688917 0x17ac32b877d036a 0x8dc4b8869f0d32 0xe0c59f851707ee) (w 0x1d2c24c83090936 0x122c3d9852508fa 0x1f0c23c87e70996 0x1f6c28e87f30aca)) (q (w 0x1fbc06e87d108de 0x22da06ec51f1526 0xc2613c85c714d2 0xd8c24cc3ff083d) (w 0x1ade06d81208937 0x1b6625184a110f1 0x1a9e41c883d0d4d 0x11623a5c8ad12e1))) (q (q (w 0x1d2c34c85030cae 0x116616784cb12e2 0x26a23a5c0710249 0x60c1264765856e) (w 0x1e5e47488e08efb 0x1ea2027c04f05c9 0x1ea42e147b380ca 0x1f4613a824e8f87)) (q (w 0x2de23edc3ff1739 0x8ec12647e78182 0x100426a854c8fdf 0x18be256862e8fe7) (w 0xb3c1bf84030745 0xbd418c8426907b 0x1bc17a48ad86ba 0x170c0d988f091d3))))) (q (q (q (q (w 0x10941e4835a92af 0x3d42bc49a98846 0x6d413549fb81e2 0x14a413c85389623) (w 0x170a5c6c8791683 0x14944b84b9d89a6 0x13bc0fc84ea974b 0x24a61e989289787)) (q (w 0xbb25e2c2d111e1 0xfc5d14bc78572 0x16ba01fc0f70082 0x1faa2bec1bf0afa) (w 0x3944a240dd81ba 0x2e8e01a81548fd7 0x25c45e4c4fd08b5 0x6d44c44bcb8996))) (q (q (w 0x2f3607d88f09313 0x107a0ffc1ff09e1 0x3d408b4bcf86c6 0x3ec2bc4bd180b6) (w 0x76410881c097a7 0x1a40ec41c183aa 0xa342af87a497ab 0x2f66294853897af)) (q (w 0x75a5edc4eb0fc9 0x17c20c8c1d50322 0x171a0f6c28703da 0xa2c3b84287847e) (w 0x24b600f892c8be3 0x154419c852b05f5 0x5f441743398aa6 0x12fc229482f8472)))) (q (q (q (w 0x20be0c1882e97bb 0x154202bc09300ad 0x5c433b4bdf8a5a 0x2f8e14986ea97c3) (w 0x2f9610f821d0b85 0x14da3f7c2790fdd 0x2f044f34be78a02 0x279e259887104ea)) (q (w 0x2f060be827d04a9 0x2f825f4c1b508bd 0x11322a5c54b0996 0x3e44f64be188da) (w 0x2f8621d8be093db 0x23220f8c0dd03e1 0x37447648c981ba 0x131e06e84c691db))) (q (q (w 0x22ea46bc0dd11ad 0x37431848bb81ba 0x23ae06e88ea8c63 0x26ca4cdc0dd1335) (w 0x3744ee49b381ba 0x3606e800c93bb 0x262a3ccc0dd0f31 0x374009498b81ba)) (q (w 0x5e06e80168027 0x29820a5c0dd0295 0x37452f4a6181ba 0x26d606e89b494bf) (w 0x201a4ccc0dd1331 0x374568480781ba 0x21a606e886895a3 0x19da06ec0dd16d1))))))) (q (q (q (q (q (q (w 0x8742784b69847e 0x184a5f5c4eb09ba 0x14a45b44bed81fa 0xa162ba828496d3) (w 0x151c1988b7f0985 0x3400b861a8663 0xcc619881548987 0x3400b80130c51)) (q (w 0x3400b860c97df 0x40404c813697e3 0x4de280824c8133 0xb441d345018a76) (w 0x127c2234bf381f6 0x55404381f0888f 0x8142a44bf591ae 0x2fc60098bf097ef))) (q (q (w 0x13ba261c0130985 0x21a41514bf9899e 0x2fee269854e90d3 0x13b25fec1fd0499) (w 0xc541764bff89a6 0x2d6e5ad84669803 0x125c2324c0388ee 0x146e23b851a980b)) (q (w 0x3f4603c1010f41 0xdb41b986809813 0x2b6e56d8aea9817 0x1a02606c0f70229) (w 0x1243d04c0f8822 0x28460398a109823 0x2b8e19d82cb15c5 0x7c24c9c4cb1325)))) (q (q (q (w 0x24244a84c13897e 0x305603a86149213 0x184260bc9b50d79 0x27342a04c1981fa) (w 0x9bc5ff49cd8d5a 0x13b60fa84ec97ff 0x116a508c2291421 0x2e2260dc4cf0372)) (q (w 0x85c2a74b89894a 0x307623487de842f 0x185a52eca5d0231 0x4045f64c1f81fa) (w 0x3086264846897db 0x2b62611c2cf140d 0x2de256cc40505aa 0x3f430a4c2585a2))) (q (q (w 0x245408a4c278202 0x275657289d49853 0x542572c17b15cd 0x25544004c2b82ae) (w 0xadc566495586c6 0x13f42e54acd89d6 0x172e22c82cf1002 0x109a616c4cb07fe)) (q (w 0x10ca617c16506d2 0x4cc0a74c3186e2 0x30861648c209867 0x216c2af83ff0f8d) (w 0xfac3404c358a66 0xd1c3404c3787ba 0x125e24b8ad29873 0x10922e5c4cb0b95))))) (q (q (q (q (w 0xd82486c4eb121a 0x221c1744987930e 0x20be0c0882e9877 0x76246dc8db0749) (w 0x11bc3bb45b78b6e 0xd944e74c3d8ef2 0x191c2de8c3a987f 0x10dc0c184430ca2)) (q (w 0x23d60b288f49877 0x202a520ca41022d 0x22143384c418262 0x20bc128467184aa) (w 0x310e48a8116910b 0x236e07d81b311b5 0x119a622c4d310f1 0x21145e5405180a2))) (q (q (w 0x30142334c47910e 0x301601b81a888cf 0x1512624c91504a9 0x12ec0f843e387c6) (w 0x4cc04586809897 0x3082045c15102aa 0x14bc5f84c21835a 0x2b162368ac4989b)) (q (w 0x261a627c20d0299 0x1ab24c3c50b0a46 0x2b4c36a4c4d989a 0x2e9a628c4c90996) (w 0x2aca5d3c5410a16 0x462559cb870bca 0x2b4c3af4c5380b6 0xc943564c558992)))) (q (q (q (w 0x235c609854898af 0x150662b854091af 0x2fde25f8bf7124d 0x263a096c3b70259) (w 0xede1ac833b09a2 0x2eea473c8e70f19 0x224199498f899a 0x2eee0be824c8667)) (q (w 0x1e8206cc0d9123d 0x3c04c491f80e2 0x2e262468b888133 0x263a36cc48d0db1) (w 0x6e446c498f891e 0x2b8e1ac8ae291b3 0xce2174c18305d1 0x124418d43398552))) (q (q (w 0x39c1f985f28637 0xc1c04c45f3852e 0xce651683388133 0x118a4fcc06f13f1) (w 0x312c2a44c138686 0x14bc1ee89cc9897 0xba62b682e898af 0x102c6074c59910e)) (q (w 0x299e533845c981f 0x137262dc5870b25 0x60412844dd976e 0x2b6c282892a976f) (w 0x303c4ce4adb81ee 0x303a1f5c3eb186e 0xfac219842d06e2 0x30de607842e87d7)))))) (q (q (q (q (q (w 0x179a62ec36d0d01 0x20540aa4c5f8cde 0xf74205842c98c3 0x1bc0c1882c87bb) (w 0x220c3248670905b 0x20d408a46718306 0x3c46148250906b 0x3c441a4c63847a)) (q (w 0x204408a48358702 0x31965a488789023 0x1d0a582c8831609 0x280a5acc74f16b2) (w 0x10cc5548b3107ba 0x2cc41ee8bf098cf 0x20ea634c4331552 0x20ee219842d1662))) (q (q (w 0x10aa356c52f0d59 0xf1c4704c6b86da 0x31b62ce86710c82 0x70407882bd177d) (w 0x18045e881170f1a 0x3c603785950b6a 0x1bac0c183f30ce2 0x46a5dfc2a10eee)) (q (w 0x60c03780f118da 0x3c62ac82a10eee 0x3c40b08559177d 0xffc3b640f18efe) (w 0x11cc0788754977f 0x1462078c4571152 0x23ca5e8c53310a6 0x130a636c06f0ce2)))) (q (q (q (w 0x10cc5548b310d5a 0x14cc429877507ce 0x3c60788bd108e6 0x22a2261c5970229) (w 0x3c639d80f108de 0x1b2a356c3f315e9 0xd8c53f40f181e2 0xdc1ce4af580de)) (q (w 0x31be162893117a3 0xafa078c0f10f01 0xaac4684c718632 0x3940aa4c738552) (w 0xb042294c75810a 0x7d42784c77897a 0x1e6415141fd83fa 0x31e644a87fc8f33))) (q (q (w 0x13aa531c3df14c5 0xd45b34c7b86be 0x31fe2ac851a98fb 0xeea078c0f10f02) (w 0xeee201837f0a56 0x2d2417d84a118f5 0x9dc13e85c69693 0xdfc51a860e98f7)) (q (w 0xcec51ac3a50e1e 0xb1a640c81707fe 0x8ec1274c838642 0x308661083b8990b) (w 0x24ea643c7db0e42 0x2114643493b81aa 0x321e1ff80f7102e 0x8342608c5d0155))))) (q (q (q (q (w 0x26e42a281f10a5e 0x8361f3872f0abe 0x13062f5869f0aa1 0x1aec11789dd0419) (w 0x3dc08b80590e5e 0x146c07b811700d6 0x20745c1420d8abe 0x83462ec5931373)) (q (w 0x32263348b62841b 0x24ec3d08a1103e1 0x1aec14983f318ea 0x4540b081650dfa) (w 0x8343e3872f01ee 0x32365a785929917 0x8343e383ff1916 0x8360788c7f0ffa))) (q (q (w 0x8361068c7f0ed1 0x1d3c2f4859b13f1 0x31744fc4c8b9706 0x3c41068c8a991f) (w 0x2aa41b98c4c9917 0xf9c23784730866 0x27e40358b590d52 0x2d6620b80f7022e)) (q (w 0x31362ac83e718d1 0xf9c56a867118cd 0x16546458c4d0ab2 0x8340788b59041a) (w 0x2e0a338cc8b0ab2 0x15142918b598982 0x584373829307e6 0x32341ff80f7022a)))) (q (q (q (w 0x1d0c3a9855907fe 0x322c078820d191e 0xf9c41d46718ce2 0x2efc5a7483b8ab2) (w 0x27e42c9883b0eba 0x83433887690e72 0x19c636e820d81e2 0x2aa42198b311699)) (q (w 0xf762ab83e707ba 0xaf41d185790671 0x175439688170572 0x20bc56982510da6) (w 0x13f429688db0992 0x1544406855313da 0xffc11c86d70542 0x2df456a86d29077))) (q (q (w 0x175440e883a91b7 0xf74368823911b6 0x1b240788c7f0d8e 0x20ee10686710ab2) (w 0xf1c24e8bf7174d 0x1b6c1b1849b09d6 0x11bc5698a8d0992 0x18f45be86d30876)) (q (w 0x1a6c34e85850cde 0x1564363883b0d3e 0x1b44364823918fe 0x834078867107ba) (w 0x1a0a078c20d0dc2 0x5c157420d8306 0xb14160830f0026 0x5c159839a87bb)))))))) (q (q (q (q (q (q (q (w 0xc3c009800d14be 0xbcc15c8c248ce3 0xaac1d1468385ea 0x60c0e042a98552) (w 0xe6c1af8b9e8383 0x1c3c1be837f0c1e 0x17dc15f42ab874a 0x236e07a8c529077)) (q (w 0x5a60c1817d02d1 0x31e25a6c3ff169d 0x2e0c41c85eb0d3e 0x2d3e3e383ff01ee) (w 0x2d3c149855f0f31 0x1e0437e872f07e6 0x2d3e3b480f1018e 0x2b543664b9f98fe))) (q (q (w 0x70415f4ba78aae 0x15ac2b785f70b5e 0x1e3424d82d10632 0x17fc2d9806f11fe) (w 0xfcc3cc4bbf8c6a 0x1564378871b0526 0x211444a4bf7974e 0x30965fb8895902e)) (q (w 0x7042a28c3d130d 0x1bac39d8be307e6 0xd8c21286410b7a 0x1dfc1ff855908ae) (w 0x43c086856f0b5e 0x21146398c2501ea 0x2fdc06080c9102e 0x1cea0e0c0bd018e)))) (q (q (q (w 0x1dfc22b82a1177e 0x31c05e8bf70382 0x2d3c54680c10192 0x7c20e0cb9f01e2) (w 0x1bc438d85af96fe 0x2f429988530d5a 0x2d3c06386f107e6 0x2f45a78ba701e2)) (q (w 0x20e41554b9f81e2 0xffc15080f70bfe 0x1bdc5a6806f15c6 0x11bc37942ab8dce) (w 0x18d43248c871902 0xaac1e3849b0c6e 0xaae15080f70dee 0x1564643846f0e05))) (q (q (w 0x4443c64bbf8526 0x2efc2ff8635084a 0x1514286839b056e 0xd8c15583f30526) (w 0xffc06480c7017a 0x1ab2155c55918fe 0x1cac37d8b510b5e 0x31c05e85590556)) (q (w 0x7040788b4f173e 0x2e9a0e0cb4f151a 0xa4c3cc42ab951a 0x1ba41f985590b5f) (w 0x31541dc4b518e12 0xffc3ab87631902 0x18d43248845102e 0xffc1b184250c6e))))) (q (q (q (q (w 0x3dc5a880c502c2 0x2f4155875d0eaa 0x18742c9811896a3 0x2d445468766973f) (w 0x7060e080f1169e 0x5a6150823902d1 0x1c0a5a7c1c10ff9 0x14cc42b829311ae)) (q (w 0x2f45a783f30e6e 0x70407880c70e02 0x4625a7cb4f151a 0x2d3c3b64b5194fa) (w 0xdfc1d241c18382 0x2e725d3c403169f 0xd7c27884ef0952 0x2eaa254c60f17ca))) (q (q (w 0x27a45154bab8702 0x1b72515cb6b084a 0x11bc4c34b6b8382 0xfcc14985450e06) (w 0x31442a949878ab2 0x16143be8bbf8da6 0x4fc0a0849b0c82 0x31ea5f1c23907fe)) (q (w 0x2efc5a4877d09a6 0x190431d85850cde 0x15e42bb8be3084a 0xd8c1ff86d70542) (w 0x1c825dfc0cb0472 0x1b045df80fb0366 0x211419d8bab130e 0x1b4436d83ff102e)))) (q (q (q (w 0x13aa4c3c0bd0556 0x1ab4381849d18a2 0xf1c0a086c10526 0x18d4334849b084a) (w 0x31fc3638559130e 0x1b441b186e107fe 0x1b2c36d80bd0556 0x2dac0e086c901e2)) (q (w 0x7060d788d481e3 0x3c65b58a8d01e1 0x301a155c0930145 0x4a4c3c0d101be) (w 0x282a546c321068e 0xeec2544a0b81f6 0x15441d0854a96d7 0x15dc2968a4904ce))) (q (q (w 0x8e45058845105e 0xacc1578b448a97 0x4c0068017061e 0x10cc55482ad06e2) (w 0x197a2adc55b07ce 0x32c2bb465f867e 0xb1c5a24bbf8186 0x764451825497c7)) (q (w 0x4940908059017a 0x2efe5df8c7a97ef 0x2df2603c2390ef9 0x34430b4c25977e) (w 0x313662d8114987b 0x314608a89151639 0x2772629c0c70dd5 0xfcc6254c558e5e)))))) (q (q (q (q (q (w 0xd0c04c81c498cf 0x150c27b850b068a 0x71626f81f10976 0x26ea5e3c35d178d) (w 0x114a4ddc37d0a06 0x1ac35d4a8b9516 0x5846148b7c98d3 0x312408d4c29818e)) (q (w 0x2bde1f98af69893 0x299a4a1c94305e5 0x24ae49582690a06 0x150a533cadb0a0e) (w 0x2b6e131850f0f2a 0x2efa639c2b70cf5 0x6d44eb4c799416 0x61415e844493af))) (q (q (w 0x11164ee8c4a830b 0x2f8a633c29318cd 0x299a5f1c3e715da 0x322e0da8a6781ee) (w 0x323e0da82cf14cd 0xc3c00982af0729 0x143406f80d11662 0x2734366843318ae)) (q (w 0xdfc5bc46cd87ce 0x28a43948ab1139b 0x315e05980ea9453 0x1b361f38aa90d99) (w 0x27e242fc85f1705 0x14345f145738ae6 0x15061f385411662 0x2c0611080691601)))) (q (q (q (w 0x1b525f1c0bd022d 0x109a648c6f502c2 0x1b02649c35d07a2 0xa343d24c9581ce) (w 0x30360b08c0c992f 0x116622c84ff0b95 0x1c222e5c1b5188d 0x8ec6324a7594ea)) (q (w 0x8343be84a109ca 0x26c2106c21f043a 0x2c8a272c0e115b6 0x36c3718af90a1a) (w 0xf62371c29307e6 0x50412a43d98b82 0x1c408e45c18286 0x19c15e878c95b7))) (q (q (w 0xcc61f983309647 0x2f4a4fdc06313f5 0x32045e9c2a91756 0x2c8c1e883cb05f6) (w 0x205c154849b0676 0x139a516c845145a 0x10ec24344e780c6 0x12740bd845308aa)) (q (w 0x273c27881d9056e 0x2caa22ac22100da 0x8bc0ef49cf80ee 0x311e1ae82fa9657) (w 0x28d261ec0df1879 0x3e45e64a358596 0x12342478bda979b 0xbb401082be97b7))))) (q (q (q (q (w 0x142c235402185e6 0x324060857898cb 0xc94190844c9903 0x234640688d09933) (w 0x1b8264dc0db072d 0x3a43194c9d8b4a 0x30560688c14993f 0xea2532c06514c9)) (q (w 0x6f2650c0f505ae 0x7c20dec2cf0e52 0x8845ea419f833e 0x328e11b826697ab) (w 0x118c232805505c5 0x28d651a83a880ab 0x1e562a3879504c1 0x2ea2225c44b04c1))) (q (q (w 0x1c1c32e4ba98346 0x1f7c3b4870793ae 0x329628c87d50e9e 0x1f7c3fa8c3508b1) (w 0x15642ae853310b6 0x1df2652cca5186b 0x1e025dfcb7d177e 0x329661a8ca50a42)) (q (w 0x12166528a930909 0x1732652c3ff08b1 0xb5c4094ca78aea 0x80202dc0f500b6) (w 0x121436e82018e5e 0x322c3c042d78a3a 0x147416b82cf0e9e 0x13941f787a485af)))) (q (q (q (w 0x30d416b4485851a 0xb5c28e87de85af 0x16dc21242d7986a 0x1aec1b2816300da) (w 0x298c0e2821b046a 0xffc6338c4b0dfa 0x3c439787fd18aa 0xb5c3a787690306)) (q (w 0x3dc5cf41c58faa 0x1b743c0806f02c2 0x1d3c3fe83ff0402 0x7160e286c30dfa) (w 0x80636186e301e1 0xd8c24d85c10849 0x211446844e587fe 0xb242728635102e))) (q (q (w 0x161446e81ad08d2 0x224426481830b7a 0x14b418d45b787fe 0x1a7c2a8884109fa) (w 0x224426985b70ca2 0x1da40c183b707fe 0x321c3c045b78f3e 0x1b740b084250c6a)) (q (w 0x1bf43fa8363090a 0xa8a242c3ff0402 0x211419d820d04ea 0x18dc31a85850c92) (w 0x86c3f4879f0c82 0x19345168780841b 0x13942ea85db0c0a 0x1da42db8183041a))))))) (q (q (q (q (q (q (w 0x1fd43ea83ff090a 0x1ff43a782010dfa 0x1f1c16b81c50912 0x806299885a838b) (w 0x2eac59185791691 0x2114457866f0992 0x18e431d8463102e 0x126c19a82df0c6a)) (q (w 0x8242a383c714c6 0x1e7c3d081a7007a 0xffc3a787d50fd2 0x143c2898243033e) (w 0x21bc4d8878104c6 0x67e14682470e5e 0x205c422884115ad 0x109415c82bd0c6a))) (q (q (w 0x1bc0b08a5715c6 0x17cc37e819f0dba 0x1fa43cf820107fe 0x1fd41b1874f0faa) (w 0x18f4516419f8f8e 0x176c2ee86050c9a 0x31e2100c3ff0baa 0x2df432085eb0382)) (q (w 0x8e410084e50efa 0x1f1c37186fd0f02 0x3c43fa87e90f3e 0x8063ea87690306) (w 0x216a104c9bb0749 0x14cc244819f0402 0x15740e2874f05ae 0x219c093419f838a)))) (q (q (q (w 0x2be41958794838b 0x27c41ce850d0a2a 0x8061f980e7052e 0x49c0908077183d) (w 0x67a106caaf187a 0x67e0cf851d0ab2 0x2f5c07842df9306 0x1b340cf83e705ae)) (q (w 0xb7c0cf83eb033e 0xa216bc19f0abe 0xaf4065808300c2 0xd8c5ed40298316) (w 0x137c4ef40618fca 0xfae2b3842e8107 0x2cba217c6490921 0xa04471448586c6))) (q (q (w 0x6bc4ab44e587a6 0x102c1ed842a8b6f 0x1b0e2088c6a8b83 0x2b9c4be8187131d) (w 0x187c31186490cb2 0x2f6427f8527074e 0x4ac167849f0a72 0x9a2366c6850c8e)) (q (w 0x30406485b70f52 0x6e44ea46e38472 0x1e964f181f08f2b 0x145a437c0ed022d) (w 0x1522468c17702f2 0x76246ec4bb0522 0x60c03789390422 0x25f61a684f692af))))) (q (q (q (q (w 0xb924ddc51108d5 0x2eb24eac3430026 0x4c00b830f055e 0xdea06ec37301ba) (w 0x102406e855b1662 0xf9c219842d1552 0x13442a940dd8abe 0x7c08a430f8802)) (q (w 0x624221401f8232 0x1a5c18186988313 0x10dc5d284cb10b2 0xf941ca4303893e) (w 0x9fc5dd49df87ba 0x68c4e5893093c7 0xc540fd88789397 0xa120e9c4f103a6))) (q (q (w 0x74c10f887907aa 0xac415983aa83a7 0xa162c2860883f7 0x62516c561135d) (w 0x2d261e383d3148a 0x12c222ac36708a9 0x1142258c33f0cc2 0x86c44f466188de)) (q (w 0x2e7e4c784ea913f 0x1252366c4370d99 0x8e442f44958062 0x2eb6026874090bf) (w 0x5d424bc49712ed 0xb3c1b189409777 0x5d40088c0297af 0x445ad4bd982f2)))) (q (q (q (w 0x30025adc17902ea 0x5cc2274bdb8632 0x2c0c1634c0182f2 0x30d61c18aaa983f) (w 0x30d2512c1631449 0x1864349801108ae 0x1b14008800b002a 0x2c965928018987b)) (q (w 0x2c92625c2810031 0x2c00a80bd01b6 0x176444e4b258022 0x2a4c3994c55964a) (w 0x6439b823918aa 0x2c00a80110d6e 0x183262ac6c50242 0x77440e8c6b970e))) (q (q (w 0xa6c59282a30baa 0x260c2b289810e66 0x4840928c550e36 0x540f7872f0d6e) (w 0x8e412380110016 0x329439541dd8d8a 0x2c964ba871a8537 0x183262ac737194a)) (q (w 0x11e423f86111576 0x2c00a8c550c2e 0x543d082390022 0x77407680110016) (w 0x158c14d41dd987a 0x260429087370e36 0x77661e81dd0e5e 0xb2420f83f70755)))))) (q (q (q (q (q (w 0x14861b188888537 0xb92444cb8909d5 0x77430d4abb8686 0x776008800b002a) (w 0x29d233fc67f0e11 0x1c2261ec709051a 0x5cc0bb81dd132a 0x5cc4ae41dd8d8a)) (q (w 0x257622784c502f2 0x1ece08a87b30235 0x11aa62ac2cb0751 0xd8c0bc817516c6) (w 0x183c39184a116c7 0xb2416782cb0cd6 0xea4387864906fe 0x1c943888a35074a))) (q (q (w 0x23f41a7893c8e23 0x191416482e30686 0x13c410d822116c6 0x183416f8733093e) (w 0x4400580151806 0xe7c1b1817902ea 0x188c3378605087e 0x16459542e38e5e)) (q (w 0x59417987050c8a 0x18a40ee82cf13ae 0x2c00a842505c6 0xd8c0ba81730022) (w 0x18d431186590c0a 0x1cba171c70d102e 0x5d400882d71806 0x2d8a392c39f02f2)))) (q (q (q (w 0x127c22086490cd6 0xaf439187250e66 0x1c4428182c9059e 0x10fc17183a50752) (w 0x1c14117873085c7 0x2f5c0b28c8b0c8a 0x2eec31481dd059e 0x44005801509c6)) (q (w 0x1c7c386817502e6 0x7bc4ae42e385c6 0x1e820f7c17902e6 0x44005801505c6) (w 0x31fc5dd82de85c7 0xa0434442df8e5e 0x1adc32180190c8b 0x18340b98177132a))) (q (q (w 0x184400a80110016 0x2c00a8bbb17b2 0x1b14076839f0022 0x77439182df0e66) (w 0x138c38682e301ee 0x4400580150f42 0x4444e38a2e82ef 0x329c1114111817a)) (q (w 0x1e3403781dc85bf 0x11f415b86290c1a 0x1c7c0f7845308de 0x22bc29f849d093e) (w 0x107c31b8639104a 0x29d4399827507a6 0x138c3848c3d0d46 0x5cc008800b002a))))) (q (q (q (q (w 0x5ce397836302f2 0x11bc23e8c6b0c51 0x2c00a84e303de 0x2e1c31441798022) (w 0x5447f82c912ee 0x5d60ba80110016 0x15640ba8b650e09 0x18e42f588af02f2)) (q (w 0x1c341b1841f0c82 0x18a20bac72f02e6 0x2eec24e852315ba 0x15642a485450e6e) (w 0x44005801509c6 0x18242f5817885c7 0x1bc1ca82b70f1a 0x7bc23e860d0706))) (q (q (w 0x1c341b184e305c6 0x5400581770c32 0xf1c39781730022 0x93c142878c82f3) (w 0x1bc1ca80bd056e 0x11f430683830b92 0x5dc30c84e303de 0x8e400880150016)) (q (w 0xf1c0b9870d0e5e 0xa4c07585c883df 0xf1c0bc827503de 0x5400581770c32) (w 0x42c0b982470022 0x26b4391417382ea 0x5ce397817303ba 0x5d62ac82930e39)))) (q (q (q (w 0x14c418083bf0df1 0x2a4c0bcc38311a2 0x5dc30c872f02e6 0x5ce008800b002a) (w 0x1cdc1ff81790c31 0x5cc008800b002a 0x2344183853082ef 0x1e820bcc383167e)) (q (w 0xffc30c81791776 0x5427181770e6e 0x5cc1fb80110016 0x5cc54987a082e7) (w 0x5ce008800b002a 0x1c520bbc3c90dc9 0x62c441864912c6 0x175462c85da82f3))) (q (q (w 0x5ce0b98b2483bb 0x10ca0f7c3230859 0x10b2142c3e70a82 0xfa450c42e387b6) (w 0x2c0b987a08647 0x111a0b9c011002a 0x5cc0fd45318496 0xb9c2204541881e)) (q (w 0x1a8e1fb81fa85cf 0x184a362c4e108c5 0x1a7c5e546e59526 0x1c362f385eb0cb2) (w 0x1832372c8090dc9 0x26b423e86291622 0x2d2428f89511406 0x184c29288430c86)))))))))) (q (q (q (q (q (w 0x1a5c2f588251526 0xebc07686e50d3e 0x186c15982b1055e 0xbfc182854116ee) (w 0x5cc35181730616 0xe522a0c6150f42 0x61c09b46a387d2 0x28a209bc95304fe)) (q (w 0x22ea372c817110e 0x2544501871188fa 0x25b43428395078e 0x184c30a85250996) (w 0x18a416782b509c6 0x270431980f7166e 0x150452982af0566 0x5cc18582ff060a))) (q (q (w 0x1c8e65286148e3b 0x18a438e898316ee 0xc142a08a53166e 0x186c0b9830b05fe) (w 0x1834647861a8e3b 0x127c5f382668e4b 0x164c3088825103a 0x3dc4fc846f0b2a)) (q (w 0x1c94314861b1296 0xe641e38613017a 0xac415a8395168a 0x2704319871d0c1a) (w 0x150452982af0566 0x5cc18582ff060a 0xe6407383f48c67 0x252c23782d7072a)))) (q (q (q (w 0xacc38e82b1056a 0x18cc2a08a53055e 0x5cc18582ff060a 0x1c8e39186288e3b) (w 0x294c3198b770e3a 0xc2c17f83050a82 0x2b2c501463382e6 0x261238ec49d093e)) (q (w 0x2dfc2298725840a 0x2b9c12485388e5f 0x195432488250c16 0x10dc24f85251846) (w 0x150452986290c2a 0x18cc321830b060a 0xbfc29987110c22 0x138c15a8173055e))) (q (q (w 0x92423b86c48493 0xad40b983050562 0x30b430a424989c6 0x2cdc314898316ee) (w 0xbfc182854114a6 0x92430981730616 0x1cc65a28b768493 0xe8436686a31895)) (q (w 0x122c22c888716ee 0xabc15284cb1846 0xc142a08a530566 0x190c0b9830b05fe) (w 0x1c4430886150c66 0x92430984e3056a 0x9260b982ff055e 0x9261248b370c51))))) (q (q (q (q (w 0x15045298b370e45 0x5cc18582ff060a 0xabc18582490e62 0x5cc15982ff060a) (w 0x221c5c5824e8493 0x14ec34886850b0a 0x18a430a85250996 0x1a2450188bb08de)) (q (w 0xf1c05e86130502 0xe541cc8b450032 0xabc15a84e30d46 0xc142a08a530566) (w 0x190c0b9830b05fe 0x66124860d0c66 0x149438e88ab1181 0x1b1423782d70c26))) (q (q (w 0x185465283ff0c52 0xac415782b509c6 0x150452982490566 0xc1400c8b7706c6) (w 0x1e840b9830b05fe 0x92620480528033 0x22ea152c4ff074d 0xdfc5b442ff96be)) (q (w 0x2bb406a86148617 0x1c041c18b0f0b92 0x15ba1d0c3c707a6 0x2ed43b643a78182) (w 0x2c0c48183988a83 0x1402319c2630c23 0x318a280c883104a 0x147a351c0c10306)))) (q (q (w 0x26c4362c5150c66 0x95c4c88abc8d9b 0x2ae430a42578d9a 0x2adc28f4711870e) (w 0x95c0d187111382 0x2702102c6cd040a 0x76c28f4257983e 0x76e3b685a5040a)) (w 0x23945758a650379 0x191c3278817110e 0xdec2cf086e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,1589822351347433494),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(15,1261025489527685125),(16,12102523333613684621382),(20,15385039450175134900229),(21,62871669684270893469147278),(22,10268885125),(28,13221699717),(31,103374594950219900188172295),(38,8412530502476195242009),(39,126457663250575),(40,8560329705973257265287),(41,122060220809351),(42,8781695141208057888974),(43,7305658333200229924999),(45,31133308234798268361678855),(48,202326246514785),(65,8892375605650516467910),(69,74961518311344329976946836),(71,38388006967749042118557776),(72,3137889),(76,999912927199961223),(87,1270064574820999191),(88,124824616366432827151122451),(92,9298176942126201544859),(93,968371786755506323),(102,19949194611137382822494212),(103,118209647943827),(105,118209647976595),(108,8117414155484079988869),(110,16980386007),(120,1139537711398584407),(136,99140034744109927093182485),(145,108312164221061),(149,1603350193599430733),(150,1270067325613342747),(151,155039394127890),(155,114859316620751259287593005),(164,703187724824897537175839735820),(165,4888607949871806898032869645623431),(180,421967749017621098016838501415330152333316),(181,92919001415813),(182,1153060607928934588),(183,13245334269153927553118),(184,222108194734179),(185,1335409),(186,1139547608681324701),(187,1711436585126076507),(188,15385071001762416197637),(194,1603336999258103813),(196,13134568224772871004165),(198,262460819671553603842240454660),(199,252559716987521837668862312452),(200,732948758531360015135107252228),(207,1139536065084063831),(210,810742502202318980),(211,1026915284316102788),(212,1026919682362613892),(213,1026919682631049348),(222,7241075274680326177755466064666630),(223,10847144907794660253702),(224,1396146124611772457),(226,84121766756380),(227,15436406918),(232,218259904036963),(233,18481602077245201230016832510028347267060496730882332172820518),(237,1121487027193233460),(238,11400551763843150684201),(246,37480611392548597035008028),(247,1153045214564851917),(248,1409186),(253,8191322731717166416004),(254,1657386790648389669),(255,13577312588992682000429),(256,1139542662422372509),(260,7221384636383246640998920344600598),(262,131951664177264),(266,1396146124410445839),(267,1720444884831559719),(268,15790908349445820432398),(290,71333560125763489279221905),(292,1013430327111729287),(297,138554573168781),(299,8412661153049374523524),(311,1720444884831576111),(312,15101255833),(313,15385134029617613914138),(322,1153060608935756001),(323,14905446623357811671084),(333,106393405171848316717760583),(336,67),(338,1540298698364862486),(339,936845489248256133),(340,188022797295683),(341,936828446482432135),(342,140754468872411),(343,887298196832829572),(344,896305396087570564),(345,950348591616016516),(346,124804368744580),(351,1459221259950268420),(355,125358017388676),(363,139103523110999),(364,12027736550504854511622),(366,8191322758109539254407),(367,32038674262801896899411984),(369,140752589668571),(370,126457663250566),(371,13134568224772871299143),(372,128461576666737416499273769),(381,15053020595190753755202),(383,76171182117838041390915780),(385,38388006967746293205286953),(386,932334193106534532),(388,95044101807836031984698433840992288207065899008884774),(389,124826203002631686776643639),(390,14765416596),(391,1720444884227989583),(397,59152937974807478921969944492704645156),(399,129661279064764051601522700),(401,123709488013469),(408,76473782543651417588211860),(409,71334740861516989099909265),(412,15054263609029946867783),(413,1860056472676393039),(414,1117014218254172317),(415,1842030525603495980),(416,128452427041132916653998094),(429,123314603042287727034376258),(432,1121527164670107874),(439,16712081639),(453,126458266828947),(464,8191322711924547526749),(467,118779396986059571631013892),(475,572019280922140720),(476,115465033918161135642271766),(477,15495837029652341907482),(482,9224371956933029675165),(492,307041169708493860410606764060),(494,125908712800453),(497,9445872513898667016349),(501,1085491220154384592),(502,8301958157414907936913),(515,125358419640452),(528,136354073264205),(535,229255355867172),(540,307042076661112988414421516332),(542,15436906723),(546,1153060609002799266),(547,13134644792563807584292),(549,71637304308265030409142420),(554,61151141169391593414703981282243977233),(556,572019281996005463),(560,136904701436071),(563,1080991469421740198),(578,38387896287281850679541792),(581,4686036005155699957847),(584,195720251220004),(586,623994324093810174514926264453),(587,1121528264114610342),(588,12987079838376689066064),(589,12987079847173117673559),(596,65804250032558405567460275649184743465),(598,14021128846212858257453),(599,2271899778577775274351287710793772),(600,307042076882518952194490089516),(608,170982581944414),(609,1589788262325731348),(610,1135039063399170220),(611,633901471333153050184327233708),(621,13503521126143398363182),(622,311994441502579288907440308268),(624,16108085454),(626,37783433305411991298637853),(627,10330361346456203501573),(630,13577312605488510509093),(640,15385147558008749203492),(644,1544801748974714930),(653,140754200354985),(656,12987070839973862440989),(664,881451091072472774498098520085),(670,4612235513113841639501),(672,990899680698155060),(677,309071608233917839066560810585508399901809738808180740),(685,16980517089),(693,1751936540138848260),(694,3481897),(695,1769950938648330244),(696,10920936392636995239944),(697,215418191521255943320585314324),(698,1751958533056086060),(699,1823994134176776196),(700,1842008532686258180),(701,1724931989905834064),(702,262474118076930293647676858374),(703,15385147558008749203476),(704,231452566929416),(705,3514653),(706,3547445),(707,1860016886029533206),(708,1724931989905735712),(709,3514641),(710,14352044320389790793794),(711,136353871487108),(712,103915996545052),(715,2892057),(717,3514649),(718,3547417),(720,3318043),(721,3350811),(722,84122639777844),(725,1333091880732491801),(727,1153060607593037981),(731,2150098843603716459575852614696964),(732,1337586683192983560),(734,3547433),(735,106695821116695312054034440),(736,15101288656),(737,1783483730447679532),(738,14942340130748496445506),(739,1819512527466643500),(740,14765711508),(741,124826276857168573564903465),(745,227057674985566),(747,13023964316573926596628),(748,3121461),(751,14056905428455328612372),(752,2548009),(754,3137847),(757,3547447),(758,15302303891),(759,8412706204990915911837),(760,8412706189046654935188),(761,16980025501),(762,1337586683192967176),(764,3252549),(765,14462706768234515324934),(766,3252551),(769,508966136084504593),(770,3481929),(771,2941257),(773,1878068121400131634),(774,756685010740740136),(775,14610298737421724516418),(776,128107198849172),(777,1134987379439861884),(778,80273342496894),(779,1080944183911415920),(780,963850593599782998),(781,80273342496822),(782,1860056471401324566),(784,3449175),(786,3514711),(788,1035908187637710950),(791,4237626170582651432904893260144566382616428548),(792,12685058210),(793,1049454174516191380),(798,3514721),(799,1008886589873487968),(801,810728206269186100),(802,4612194980714175078429),(804,3416421),(805,3449189),(806,3481957),(809,118210788761747),(811,3449191),(812,3481959),(815,277332120402588641210264829996),(816,9187519006130528878756),(817,13134545706772720951337),(823,3481969),(824,8412706209390170570900),(827,1860053722890649650),(828,1031448572636463213),(829,13134568224770857803817),(830,51177427936563469212387987540404125700),(831,10939998260),(832,136354073264332),(833,446468079719961639672241948649216935002116),(835,1715933587817988144),(836,4612194980714644938793),(841,84122774044758),(842,238047958810646),(849,30528586917451534510006291),(850,14942159953224739758086),(851,14130777969297078018070),(854,140754468831389),(859,10537345174),(865,123709823770769),(866,1121499673456435348),(876,279807395833728110513388732462),(881,540419908405385789073630399235132445892629),(882,4605257708740782217914467347367058515221856260),(886,12148088979),(892,1026941675414061188),(897,633901773527669423098173825172),(899,3800484190578979282985),(901,14093884498193632993367),(902,11474446833129337110566),(903,119998505593084561080893444),(904,950343643947892862),(905,8855473082259450224692),(906,11363649242107861958661),(908,10920936384940078211079),(912,15237433991081509568534),(914,990887036851560596),(915,210022760964218),(916,1540287703248216083),(918,30528992813381748808515604),(919,69219342092158518741409940),(922,1396149423549374502),(926,4685968444013859700768),(927,118211593429015),(933,84122707042439),(940,12101960390808229453849),(946,9932873797),(951,14899929241),(952,68916889132202542184505492),(958,11363649245956354228265),(964,15385147566807594008612),(966,1477242806694608904),(967,1603420021110743107),(968,3579082725450399875080),(969,140752589668509),(970,38387896273771052065546287),(971,34155733486812333420478472),(972,1153060607593250978),(974,2150190453584585897409895756611588),(976,136349240836228),(978,140753663074466),(980,14647012062339038109700),(985,119996218070701037062397972),(993,2150098843603716468584700197396484),(1000,1387212592636117012),(1005,103367843486942513972305945),(1011,17614096554156082120614521895129235460),(1013,125908846616709),(1015,1387177408666705956),(1017,14093884496543895789647),(1024,1540287703718486098),(1025,77682671415708311308050484),(1026,29319919527889374464344072),(1027,68009825913684786888851607),(1028,210015244755038),(1029,779213455781740692),(1030,210015244501075),(1031,34156213174253781957345348),(1032,28412966809682178847457300),(1033,28412966809682178847457288),(1034,108313439240333),(1035,3383639),(1036,4169428084752600719427),(1037,1481735960290443286),(1038,3383607),(1039,154485075099670),(1040,2029367045683283148820),(1041,2029380556482165260308),(1042,3416445),(1043,3121505),(1044,1589839396126687324),(1045,37783433354953239219109920),(1046,30527332525343723378384916),(1047,51509734935509093791522631834990166022),(1048,1720444885033427047),(1049,108203546837467422882455593),(1050,3468379716618840866835),(1051,1589840493758832662),(1052,1544804497485127702),(1053,1747451636101980164),(1054,1540300898462031959),(1055,16846127252),(1056,210015244525659),(1057,170427993726998),(1058,3383679),(1059,3137917),(1060,37783433354953239218618397),(1061,37783433305389451108917273),(1062,3121521),(1063,37783433377478385121067088),(1064,11363464594523139842073),(1065,141303955292256),(1066,1612349146651205702),(1067,141303955308668),(1068,38388006967749042118574128),(1069,17248010364),(1070,3800484194429417340950),(1071,3210003715043230949396),(1072,1603336998251692068),(1073,29319919527919614859722784),(1074,13209264933140576002086),(1075,84122639171612),(1076,140750106206370),(1077,1724940787072729168),(1078,84122639188020),(1079,1261090910469521416),(1080,9445872508951536042172),(1081,1153060608666992819),(1082,8117414159882394960005),(1083,1855536379099480096),(1084,262470492037476332793191841836),(1085,103366241001619),(1086,12617949331),(1087,896315842521899142),(1088,139102315061396),(1089,3416373),(1090,3457034751261902909926668778704163414525231110),(1091,3383655),(1092,61147023387114284271687726732105170990),(1093,139102919516317),(1094,9335052421375286984858),(1095,38388006967750141026107440),(1096,4685981961959768834096),(1097,4686036006804967432240),(1098,1860056471602651158),(1099,131957302001805),(1100,1391681012522254396),(1101,37783433282875301464145940),(1102,14020097521897922011165),(1103,1873594759349370960),(1104,14899929238),(1105,2531625),(1106,92919269892229),(1107,37783433305389451108974621),(1108,16980582632),(1109,14094467165),(1110,12987985061900783452168),(1111,3449161),(1112,2892105),(1113,3579082725450534092808),(1114,3579091732649788833800),(1115,4686022485557503213606),(1116,3023129),(1117,76171182117838041390874820),(1118,314470321470415540720478142508),(1119,3023145),(1120,37783433354953239219109968),(1121,1878069772278267964),(1122,1589839396126556220),(1123,37783433305410893599178784),(1124,76171182117838041390874757),(1125,1387141674270367780),(1126,11990861078954968186946),(1127,10330424401798990340103),(1129,16644448272),(1130,170427993727014),(1131,9445872502353861820573),(1132,13209264929289064030255),(1133,10330568516987066195975),(1134,1153060609002799277),(1135,37782916796576829731733536),(1136,1585329197751697440),(1137,37783433305411993916112928),(1138,3514697),(1139,1337631218246123528),(1140,1477224662806372377),(1141,12684902557),(1142,140749300842653),(1143,12987016787982039621649),(1144,1787965337157812228),(1145,1873515038850056200),(1146,10330613552982870114321),(1147,1616830753696718873),(1148,1261090910939324436),(1149,14020088513049064480837),(1150,1477242806694625288),(1151,12101573072442370629657),(1152,1711498158918287452),(1154,1477242806694625348),(1155,37783101282034714921107488),(1156,940942028867029695485570678852),(1157,16712081640),(1158,34156213174251582665654304),(1159,34156139337732942207516704),(1160,4169401060404446363656),(1161,4169401061503958286368),(1162,2531609),(1163,2924873),(1164,194072326152286),(1165,8412530547011920011396),(1166,2695449),(1167,9150274191577006022788),(1168,594278926303858340644437196936),(1169,92368640614409),(1170,29319845686869884097691656),(1171,9335097462319832473764),(1172,12987070831177568067609),(1173,31133049903827740552118294),(1174,1333088032240345093),(1175,1396146124611698710),(1176,1044961022799282309),(1177,1540278906014556182),(1178,1261030437799796758),(1179,10330415389651463372805),(1180,10920927384338228887560),(1181,120958896808083),(1183,7674638263315883761806),(1184,29319919505397767626555414),(1185,2951794321361308139528),(1186,125908846542981),(1187,10920927384338228887577),(1188,963862685744357416),(1189,8560329705973257404550),(1190,14020088513050473963580),(1191,990912327162503316),(1192,14020088513050473963612),(1193,14020088513050473570349),(1194,34155954870293305429254226),(1195,10920927384338631565337),(1196,123709823836368),(1197,15101255703),(1199,1661854653530554376),(1200,14430011540),(1202,4686035998008270356512),(1203,1333091880732508185),(1204,8191300233512520171572),(1205,1612349146651058246),(1206,15237506057473788264470),(1207,1477242804882251784),(1208,14093884496544566927454),(1209,3137895),(1210,2040033),(1211,1121523316177813670),(1212,1013428127752904902),(1213,123709756727494),(1214,77380144848943670346965168),(1215,14430027926),(1216,16712007905),(1217,16980582625),(1219,136349710737557),(1220,15237474527328594223145),(1221,11879596177),(1222,16108085457),(1223,279808000370424893023302664236),(1225,13208440781556264263750),(1227,1607802660835196936),(1228,16174686370),(1229,140753663131810),(1230,1153054010859307215),(1231,140752589611216),(1232,1153054010859249871),(1233,13134568224771730079753),(1234,115458654150789),(1235,115458989785221),(1236,8276094665860639745236720700375072),(1237,120956212289669),(1238,16711999717),(1239,140754200436967),(1241,140750106149009),(1242,140749636386961),(1243,1044962122310148135),(1244,1860034478551244825),(1245,1071983719068778662),(1246,1080981565830127687),(1247,1044962122310688903),(1248,115461875736729),(1249,38388006967749041380261936),(1250,124807187701924),(1252,1477242804748034056),(1253,1044961019779252357),(1254,2150150844642001512495151921020932),(1255,7785255666367436234886),(1256,1080943083862237225),(1257,936845489248206983),(1258,1035947775090065607),(1259,13208332683068834242601),(1260,63478101351928034480901814416608723023),(1261,8855121781692070961176),(1262,16980091042),(1263,8449622215535994978509),(1264,210015244755054),(1265,11363757328498919055401),(1266,1130533264211607716),(1267,6247616059698279057990599152410644),(1268,12987079838376621506589),(1269,120960373399709),(1270,170430141227027),(1271,1117010918779699332),(1272,139102315258013),(1273,13134644792563942072388),(1274,1724939137335443526),(1275,208924121587772),(1276,10330568524684251570196),(1277,123615875086324775648419849),(1278,14020097521898996146236),(1279,120960373399685),(1280,136354408882380),(1282,1612358493171146819),(1283,13208440776058035019846),(1284,14094708658021262041135),(1285,11437373169107428777991),(1286,119860593524862),(1287,6494033123002691993736),(1288,779215654804922503),(1289,37783101282034714920910880),(1290,3579091739247529984008),(1291,208915598762076),(1293,118211393142934),(1294,1711436584052031547),(1295,1711436584052023325),(1296,846763051944345693),(1297,33853833920188962826453008),(1298,1585320401456832529),(1299,968358042658701438),(1301,8032705751221024315005588545470493),(1302,136905372786913),(1303,120960709066900),(1304,120960708026389),(1305,1477224662940590105),(1306,59157582676319694354885823030234365956),(1307,114861087508179586625601596),(1308,1477234009393643528),(1309,19949194611138482535448580),(1310,12617949337),(1311,9297974246605583335548),(1312,14508622630532926236950536),(1313,14508622630536774728974344),(1314,990910128676315293),(1315,97314295693328),(1316,210015244632123),(1317,9298167939327006572692),(1318,1085481321462112396),(1319,1085494518219399313),(1320,995374690807808016),(1322,99516809453716),(1323,3579091732649654616072),(1324,122060220711062),(1325,544758600627463339920993755144),(1326,2951785314162053398536),(1327,1026940575633998021),(1328,1026940575902449812),(1329,139104865722574),(1330,1477236207812550661),(1331,3800421130838347137049),(1332,122408425186410819356295234),(1333,119688342092277903713206338),(1334,8523395679379461947524),(1335,38387896273767753061204000),(1336,13577366650332836921392),(1337,968356942811529342),(1339,2040049),(1340,1585320401456799761),(1341,999917328869679127),(1342,1265564827913945120),(1343,29319919473846178935898120),(1344,1040449725516660871),(1345,127008023134343),(1346,1720444885033402462),(1347,8117490733720443977873),(1348,792713258406576263),(1349,584376917884796147473245946020),(1350,1076480171736342663),(1351,1400642026651025416),(1352,1715933586945441824),(1353,2072825),(1354,136903559970902),(1355,10268885139),(1356,9445872513900143747292),(1357,1040453574143393927),(1358,99516071092357),(1359,126457663250569),(1360,31133418946813199999303688),(1361,4612122917624860639254),(1362,1603411766250586180),(1363,4686035998008270037021),(1364,140752589652175),(1365,1035946125889290374),(1366,10268770439),(1367,10268844167),(1368,1612350795918622799),(1369,38387564200847577012674601),(1370,34156213124709237045723168),(1372,10268868743),(1373,126457864577158),(1374,8412530547011919970436),(1375,9335178527112722612397),(1376,120960977502356),(1377,8892375604550803300525),(1378,1085497268072390820),(1379,140754200436965),(1380,707149264204210309),(1381,1121526065091354820),(1382,911199133069738041490151178309),(1383,1540287703718486038),(1384,140748361277585),(1385,136905171460325),(1386,140754200355045),(1387,56826646987983072070380302455355416580),(1388,38387453520385335926317078),(1389,689133216293068935),(1390,38387896287284599861264464),(1391,14765711556),(1392,1477242804748099601),(1393,572019280922140680),(1394,1603372184301789285),(1395,1603340847884836900),(1396,4612194978516762591264),(1398,14765670533),(1399,12986944727638283100185),(1400,1657386790648406055),(1401,9445818456959444811921),(1402,34155733495824480947347476),(1403,140754468946077),(1404,1139548160517439645),(1405,2924853),(1406,118211594543254),(1407,1855516035382657044),(1408,15348199998626644303889),(1409,14094540948),(1410,15385071001762416369684),(1411,120960708747417),(1412,123708817047700),(1413,14899929286),(1414,122060220784775),(1415,14899929223),(1417,9335137996365948010660),(1418,118211594215559),(1419,29319919473867070730666009),(1420,1261025489527685137),(1421,7674768869354344947848),(1422,1387141674270367764),(1423,1387190602873348146),(1424,12987016787982039588881),(1425,12101573074643205824517),(1427,61147003104704680988997221355635703874),(1428,990891434361176212),(1430,14765162643),(1431,314473646385412920766806753312),(1432,140754468610253),(1433,8117490733720444027025),(1434,1135039063399170237),(1435,16711999657),(1436,8892253978219175354504),(1437,16712081577),(1438,9445818463007429746864),(1439,126458737123534),(1440,1711436585125765173),(1441,122060489285782),(1443,16712081637),(1445,887308094182588581),(1446,15237582615368918556697),(1447,1540282755714834454),(1448,29319919473846178935914504),(1449,14020088513049064284205),(1450,15385147558008279416877),(1451,10330307299411780313096),(1452,38387896201704658847571993),(1453,127558852722851),(1454,2576128491667288936085707345477676),(1456,116010624778388),(1458,140754200338601),(1459,138003474841748),(1460,15237573608719084118071),(1461,38368834028402258560458010998061378164864372252698),(1462,4686022490505305563183),(1463,16711983273),(1464,1612345298024448007),(1465,8412679160296561352741),(1466,1657386792662081584),(1467,1008926177124515936),(1468,262470492037476332790507159556),(1469,1477234009930588228),(1470,11363649242107862130708),(1472,262472305979671133941301526556),(1473,1396163716932083737),(1474,10920927384338698674184),(1475,1396172513025105961),(1476,309519165997544756919495245870),(1478,517249969098023311461261407400700556984364),(1479,1337625717869289513),(1480,10268770437),(1481,3800484172986658979881),(1482,1477237308465479748),(1483,1391638675888308232),(1484,30527590802285351592599560),(1485,15237433991081509568537),(1486,119688342123810798424244268),(1487,61146779985817524438604509915531132972),(1488,1062977070778040357),(1489,8117454704923425013893),(1490,14093884498193834369118),(1491,1540300897656692758),(1492,1062975421308903557),(1493,1540282755446136851),(1494,68916667739741308687400985),(1495,14765711493),(1496,1860056472005361751),(1497,2150190453584401461496005454520324),(1499,11363433067675876753413),(1500,126457663250599),(1502,4685981958111478079520),(1503,51177428023221085351112044226535464966),(1504,11363433064927097757716),(1505,1657386792661942317),(1506,14647106646730057334788),(1507,1477236209624916038),(1508,1612356293946564646),(1510,14647106643980540108804),(1511,1585329197751713884),(1512,120959433744517),(1513,123625283051928447866822660),(1514,10920981420936351916049),(1517,180326148710470),(1518,9335083949869669654692),(1519,210015244501051),(1520,1085497268072390852),(1521,1261089810957910024),(1522,14610330271413866733609),(1523,1711436585126035507),(1524,13208364209364596613161),(1525,7464832944337904382840132212473897),(1526,1134991228871409788),(1527,1035947774888738918),(1528,981897982156013608),(1529,1540278906819895303),(1530,9335043382286033780881),(1531,46246946893726796719923236),(1532,13577312601638340788271),(1533,1720444884832100399),(1534,11363685274753373192237),(1535,115465993148859566883962927),(1536,129757943210147),(1538,1026919682362613909),(1539,11363649245956488470569),(1540,136349710737540),(1541,1117016417277452433),(1542,84628386433217747979804692),(1543,136354543165644),(1544,1116984526607818884),(1545,8781695141208057848015),(1546,6235688629579627397246),(1547,9445867972362062757904),(1548,8412404431376664789092),(1549,13208377720165357772847),(1550,9150657044827889516646),(1552,63477573957288180182837350397078986774),(1554,419245490366227133614272204014627229769734),(1555,84122774044798),(1556,250093206342352544623625445398),(1557,990895282651848852),(1559,12987016787981905371153),(1560,1153054010859290829),(1561,990912325082054796),(1562,126458266828934),(1563,9445849982156702089420),(1564,1117024113858846924),(1565,3984960646211910934569),(1567,1477234008655208465),(1568,779213455781691539),(1569,1391626030229389320),(1570,21103786620225480697445307646606786604),(1571,123314344747334449559617602),(1572,18135842811238431282331656),(1574,16624574865262901811396628),(1575,8744603462786566275220),(1576,18135916674775919785852948),(1577,702591232240721941),(1578,1540282755446333462),(1579,6641530511650326749316),(1581,1265541735216627734),(1582,1265559327738339353),(1583,3023159),(1584,66498188942740944655122576),(1586,1130534363857469606),(1587,1153060609002324125),(1588,136349105725449),(1590,5192923322689352590770411611037716),(1591,1044961022799741061),(1592,1459221261091119108),(1593,13134969048988199067689),(1594,990895282651799685),(1595,1139536614974398628),(1597,14905446626656480772125),(1598,1130524462682316933),(1600,15089733919008555704326),(1601,125358352932996),(1602,1387141674538803220),(1603,1022608598670229528097451335705),(1604,1855614445700350032),(1605,3800421130838347161625),(1606,1265563178176536601),(1607,463918594066292761),(1608,8486204919017993150497),(1609,1585320400316006429),(1610,815235105437220888),(1611,9445872501804106162344),(1612,1044961022799651021),(1613,120960373203097),(1614,81922072412184),(1615,6678405983749633261592),(1616,12618036868861837647879),(1617,170436315242518),(1618,572019281996030039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743048,get4 s2743048 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743048 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f4221849f10ad 0x1e9c1be83830f76 0xf4203851d086e 0x11fc3fc86ed0c2a) (w 0x2cdc3f187d90392 0xf5443c41bd8a3e 0x2f6c3724205879a 0x3dc1528a6512a2)) (q (w 0x1b3640b8437059e 0x254413d82830409 0xe0c28b85230a72 0x306c55886cd0f76) (w 0x221c472868d0f0a 0x110c323864f0c9a 0x11fc3fc8857093e 0x5ec3d387f10a3e))) (q (q (w 0xf459b87e3086e 0x96438086150a3a 0x10f40de80e701ae 0x1f640cc817b166e) (w 0x76c370876d0336 0x1cdc31841bd8ffa 0x9662dc81d8840b 0xd74366c3cf084d)) (q (w 0x181432088ac8dcb 0x1c760378b508ddb 0x1f8a391c2db0105 0x29dc3fc4731991e) (w 0xf4c2a0870091a3 0x297450982b7078e 0x67c03783630ffe 0x323c3f189ad0fb2)))) (q (q (q (w 0x1d4c3fe80f711a2 0xfdc57a419f882e 0x18543fc80bd161e 0xe0c0d184790c66) (w 0x21f43dd804d0a3e 0x15040cf87848a83 0x8143a986e102f6 0x1ff43b681db037a)) (q (w 0x6f628a8632833f 0x1c0407386c504b9 0x814370819f02c2 0x67e3fe876d03b6) (w 0x1ff40cf89750f95 0x76e42b851c833f 0x23f2102c1b5125d 0x127c3c4429b8536))) (q (q (w 0x25dc34187d88a83 0x32416482cb07f2 0x23f420f81ad0182 0x180431b826913f2) (w 0x1e9c3f885e30b2a 0x1f8c07b823900de 0x9a2362c363191e 0x30406485b7151e)) (q (w 0x14045aa825104f2 0x158c3fc86c51106 0x1f8c07887ff0a3a 0x1e9c3f880f7191e) (w 0x1b84037824702f6 0x752362c2390ea6 0xe642db82b711ce 0x9e405e80c10192))))) (q (q (q (q (w 0x220c2808b5504a2 0xa6a473c23900de 0xd8c47386010c6e 0x301214dc38300de) (w 0x158c28c861108f2 0x31c0b0892491cf 0xa6c3ff83f30e02 0x1bc1e387a70fe2)) (q (w 0xe0c47387f906c6 0xf1c3c286c50f76 0x1b843a9824702f6 0xa6e3fe89750f96) (w 0x1e34304858504a1 0x17241ca80bd056e 0x1b16037817b0706 0x2d2a2b9c2390ae5))) (q (q (w 0x31c1ce87010e4a 0x1b143dd8573017a 0xa6c123817b0472 0x1d4c3fe89750f96) (w 0x2f42362c7850dc2 0x2d1c3fc47258076 0xa6c39281a90d8a 0x28214dc7fd048e)) (q (w 0x4621a4c0ab0692 0x1b1607b88cb122a 0x263c22d81b50f09 0x287c27e8527094a) (w 0x1614348853b0a7e 0xa0428082550caa 0x69438081f307a6 0x1e9c05e80df01b6)))) (q (q (q (w 0x14063a9824702f6 0x1c4638886110a3d 0x1c44473c02f024d 0x14742b187f90a02) (w 0x2a4c3ff89ad0fc6 0x91c4ba87cb0352 0x140606f88e68353 0x104c5a141a98352)) (q (w 0x6d4167892a8e23 0x1ff40d4829a91cf 0x49460a81208353 0x49214dc501184e) (w 0x140609380df184e 0x1cb214dc29b0351 0xd5c4a04903886e 0x316c08c492f87fa))) (q (q (w 0x284a49ec05d0376 0x94405e8155078e 0x288450949419106 0xe0c59b843d0172) (w 0x25042f18b830f76 0x65c10382390fb2 0x5ec39b81f10f0a 0x1f2c2ac86e1048e)) (q (w 0x14742b187f90aca 0x7c01f87e6887b 0x3dc36283fd022a 0xf241fb83a10f76) (w 0xd8c4708ae9084a 0x205c40e87a70fe2 0x177431e859b0baa 0x23ac21e401f9196)))))) (q (q (q (q (q (w 0xa0400f403f8e6e 0x5ec01f87010f0a 0x1fe42b287cb0dc2 0x7c200fc51d0ac6) (w 0x354620403f832a 0x6aa0caca110c2a 0x1afc01f819516de 0x7c0b081650e02)) (q (w 0x1cdc42d85650f96 0xa6c28e86e1048e 0x29ca00fc7fd0352 0x7c0cf403f820e) (w 0xf6c1f289d4803f 0xf720cac42d0862 0x29b41d783bd0696 0xd441d5419f8706))) (q (q (w 0xd441d841a988c6 0x1bc2b841ab869a 0x17402181188537 0x146028894a8697) (w 0xd3603785b91271 0xfc41f083490019 0xfc41f0800c86a3 0xec616d89788743)) (q (w 0x16da21ec3e51861 0xf6c560446384f2 0xa0c253853e8ae3 0x1b161c383988b73) (w 0x229635b88a5184d 0x240a4a0c313057d 0x10ec33049038306 0x257620983dc8cc3)))) (q (q (q (w 0x1df24b1c161162d 0x27320eec23903ba 0x35c1cb477d8702 0x7d412a4977870e) (w 0x214c28e497983ee 0xfd24c7c417130b 0xea21fac2fd060e 0x3dc40b8b9b136e)) (q (w 0xf4c43383969323 0xb045844995878e 0x26de42388309363 0x86c15182750a72) (w 0x224e292849f1126 0x1daa327c63d0c9d 0xfdc3b7476b9526 0x42408381fa8edf))) (q (q (w 0xb244a141fb94da 0xe0c45083ab01da 0x1c7439f88b4938f 0x3aa39fc9c707ee) (w 0x195c43249c7800e 0x23dc22e48658bd6 0x155c142445d886e 0x192c1738854850b)) (q (w 0x10dc342868b110e 0x1144195849485cf 0x2b7224ac19d089e 0x181c22f4557893e) (w 0x231420f445f91fe 0x23d41b48a7c8c0f 0x8fc2db485582ca 0xb2422e875e918b))))) (q (q (q (q (w 0x42420983af07ba 0xadc1c181b5082a 0x1174541876088bb 0x2bb406a8643161e) (w 0x1ba41c185c9072a 0x11763b583c707a6 0x153c34f88650d31 0x6d43b585250c87)) (q (w 0x1c4a374c76d0ed2 0x1da422b86e914ee 0x22ac4a846e98eda 0x178c3ad88250706) (w 0x8fc45b826507fe 0x110c15b817f10f2 0x199426d849f0882 0x14943b187570b8a))) (q (q (w 0x136e3af876b0256 0x25444a6873503a5 0x17ac2de866b0d1a 0x136c32886490c9a) (w 0x127c29287630eae 0x74e268876b0ebe 0x7ec4a883c7175d 0xffc2f1875b104a)) (q (w 0x141445b826507ee 0x1d84292870903a6 0x74e3b5875f09a6 0x74c1e483fb1181) (w 0x1dac3af849f0a4a 0xdbc3b3876d06c6 0x1da43748761135a 0x1a2c0e6858083a7)))) (q (q (q (w 0x136e29285371386 0xfdc1ff88a10eb5 0x2114133880901da 0x18242ff823f0bd6) (w 0x73410f82f310f2 0x134c26887630eae 0xd8c26d83c9079e 0x1640e241cd8ed6)) (q (w 0x22bc47f88fd0d92 0xf4c0e684f10cda 0x1d7c24f876d09b6 0xd8c0e9876b135a) (w 0x1ba43b0836f0ece 0x25a20e2c2c90ed2 0x23a20e6c3f707fe 0x1b2415b8441122e))) (q (q (w 0x23041e38995072a 0x11ac2888435039a 0x74c1b181ad038a 0x13241b78767093e) (w 0x26b43af876d0a4a 0x1da43b586e90ec2 0x200c4d78766838b 0x26b43af876b093e)) (q (w 0x1d9c1b184ea839b 0x1a6c337851d0ac6 0x1b220e9c769039a 0x213a22ec45d0ede) (w 0xdbc3b3845d06c6 0x74c3858a850eb6 0x1ba43b081c5039a 0x1da43b5876d0a4a))))))) (q (q (q (q (q (q (w 0x41c18241c58eaa 0x2c3c1d68b3f15da 0x1d6c1fb83c70706 0xd8c2458add109e) (w 0x127c59b87610e26 0x1db429287090ebe 0x71439c87690ed6 0x1ce43b48b6f09c6)) (q (w 0x2cec3b341cd838a 0x1da40e28739039a 0x7363538808838b 0x13c20e9c8eb1335) (w 0x3dc0e6445d843e 0x1d722c0c3ff09b7 0x7163b481c512ea 0x2d41d683c10a2d))) (q (q (w 0x2dc28b40b58166 0xe5c1cc83bf033e 0x2d621d8383016a 0x2de1ee84b517c1) (w 0x2d20cfc4c3084d 0x17447840098012 0x16dc13443bf80ca 0x576049815c8783)) (q (w 0x2cfa261c3431615 0x1c8a28bc3070812 0x10416c466588da 0x107a020c2ed05ea) (w 0x111216cc40106ae 0x37c4d242ed8aba 0x19b606f89aa888b 0x2c3c45080b30561)))) (q (q (q (w 0xe0c54146a79616 0x1ba62b3843c8d93 0x271a1e2c3e10789 0xf84619400f801e) (w 0x1c4e0b28b188e13 0x2ea391ca6b1455 0x24c05340bb826a 0x1d5603589428e73)) (q (w 0x17223abc2c5145d 0x1d6e1c18aed0d4e 0x139216ec10905b9 0x209451b44e58a4a) (w 0x3241d3475d8c92 0x1d7e0818124874f 0x1d8657e8a9f075d 0x1bba3b1c923022d))) (q (q (w 0x21e23b3c6cf018e 0x35c130476984f6 0x114449882ae8ed7 0x185e00c8616855f) (w 0x1caa157c2af0346 0x6845ee417382e6 0x1db61ee844c8e57 0xe641ca83e1001d)) (q (w 0x37c182476f870a 0x35c64f480381a2 0x34406f87a090cb 0x23d60638b569157) (w 0x2fca47bc10115b5 0xf9434049178a0e 0x384432496987b6 0x265607489ca90cb))))) (q (q (q (q (w 0x922041c46d0105 0xe141e242498712 0xf162ae8c668713 0x6a2258c48d0961) (w 0xd1426141a985b6 0x197e247865e8987 0x1e924d2c4d515b1 0x38412b47a58ace)) (q (w 0x24be165892e84af 0x1dc2387c2a90e1d 0x3cc49e477181ce 0xaa61548a34927b) (w 0x185a22ac1c908a9 0xed429d49ab801a 0x14944a849c78a4e 0x214614088509397))) (q (q (w 0x54a136c26d04cd 0x7c447589cd810e 0x280e06a8b2c93ab 0x7be20781ef133d) (w 0x2506179894105e1 0x45a171c40b05c5 0x102e0358ae1123a 0x9aa48ec4cb0c85)) (q (w 0xba22f0c9670bc2 0x1af2174c5e70cb2 0x32943f0499f82ca 0x224626488909423) (w 0x4840938a9d17d9 0x95c28a891a9433 0x38450c4257935a 0x28661f98a449237)))) (q (q (q (w 0x46a402c06f1009 0x1b324fdc11513f6 0xff41fc82fb06b6 0xffc404435b9352) (w 0x133c0d8845a8d9b 0x133e1658a3888b7 0x207440b893304cd 0x26a6161839c9267)) (q (w 0x28861c186a7080d 0x13fe31b84ff1185 0x218e1fc837f10c5 0x1092461c3d315dd) (w 0xc5c29b4a2986ae 0x117218bc3cf083e 0x1240e34a35894e 0x28e65fd8878838f))) (q (q (w 0xb7a529c21b054d 0x29ce27584ef03f2 0x262027c34f009d 0x2841938379068a) (w 0x1c604980710152 0x99204cc525114d 0x712193c1af0bd6 0xa340e243458c62)) (q (w 0xd3e18c88fa851b 0x28fa453c3cf1385 0x11b456148fb81ae 0x8fc1394a3f8876) (w 0x245c50542738a5a 0x19a456682f4922f 0x1fdc64383630bfe 0x11bc5a384c910b6)))))) (q (q (q (q (q (w 0x263c3e48ad315aa 0x20dc24d4a758ff6 0x164437f8771078e 0xffc1b1871d02c2) (w 0x3dc2b1885b0fee 0x1f8453a898f0f92 0x1d443fd806f191e 0x1dc648d86df0f06)) (q (w 0x1ccc1ff8855182d 0x1ffc48d86df01ee 0x205c15447338fee 0x26bc39948558c92) (w 0x1d4464787e10ee2 0x263c3e4891b0dbe 0x332399c7830ff6 0x45c14d82410046))) (q (q (w 0x164c2d9816104d2 0x3b42e5871d0e1a 0xb4c58583af07ee 0x132c0da845f0592) (w 0x1fdc3f0806f06c6 0x147c5a387ff08de 0x1ccc3dc804d0706 0x1e0c3fd898f0f92)) (q (w 0x1e8c48d87510dbe 0xf844a740cd848e 0x21c38f81f08b97 0x354475814c8e1b) (w 0x1c36098870d0e3e 0x2a12052c0850149 0x264c4b8471f908a 0x1dc60828a808e67)))) (q (q (q (w 0xc22120c2411189 0x7745b681f90956 0x8e45c981b51876 0x2c7c09043098a4a) (w 0x3f430b47a38472 0x253e4ba87c4918b 0x185a4b8c0691445 0x25c24c9c0e501aa)) (q (w 0x12340fc81c10e6a 0x2e3c17481dd03aa 0x6d40c18c3b1726 0xba62ef853683f3) (w 0x177e4f185d916a5 0xe724b8c1071141 0x29d61e3853518e6 0x138253ec91b0dbd))) (q (q (w 0x82c6274a858ac6 0x2a02105c80b089e 0x1f9a405c2e100a2 0x2b343c647e78192) (w 0x10ec1b084c906c6 0xcbc5654a8f88de 0x10ec63788c9058a 0x19bc547432f88de)) (q (w 0x1a6434d88af1193 0x232630288c8951f 0x623e4c98f0f91 0x1e3255bcc751276) (w 0xaf406481790c02 0x167447c417980ca 0x2c1405e8a7491f3 0x29d60c186490f12))))) (q (q (q (q (w 0x20aa560c3730865 0x186a415c52707f2 0x2b0e1c1840701a2 0x2b0c09180df12c1) (w 0x40c1c189ad1502 0x269e4d384068247 0x1e243c286370931 0x36c0c186eb07a6)) (q (w 0xaca436c49f10da 0x49c55c86ab00ee 0xf1c1ce82b70c06 0x1e141ff85251182) (w 0x21b44d3838706c6 0x1dcc16b8783093e 0x26b43bb81730246 0x1dd41b18b370e76))) (q (q (w 0x174c2ff41238efe 0x2c140e242b391d2 0x2b5c05e80e70c3e 0xacc15b82bd073a) (w 0xf4c1e483cf0dd6 0x149457188c1078e 0x1e0c24f878507fe 0x1ddc3bd82a105ae)) (q (w 0xace39d806f06c6 0xfdc45787591615 0xd8c4e588c10d16 0x186a355c525093e) (w 0x2bb43758a031506 0x1e1435583c707a6 0x1dcc1c1873b0eee 0x1dd409186cb0566)))) (q (q (q (w 0x48e4d68b370efe 0x147409185590f05 0x9ec10e88788247 0x243c15c82cb0506) (w 0x1e4448888df1056 0x1bc1b183d302c2 0x21ac38542b3893e 0x48e4ba81228c37)) (q (w 0x43c1df892f0c1d 0x10541d9470b8182 0x1cfa3acc2db0e77 0x20ae1b1873f80de) (w 0x1392436c04d0389 0xdbc09148df82c6 0x243e1d08aec8247 0x1daa28dc5650a35))) (q (q (w 0x60c396476b8486 0x2d841cb472d8472 0x2b0e1fc8b4e934f 0x2dec19f866717d5) (w 0x1944300866b064e 0x111c53a827f04f2 0xd8c0c1849f0d12 0x26b43ec46678472)) (q (w 0x48c22b87ff0cce 0x25d43e58a930fe2 0x1c0407385f08ccf 0x7243f882a10566) (w 0x32744d345f18fb2 0x2a4c4d687ff0be2 0x1f2c00f8667038a 0x17c615b87f912ea)))))))) (q (q (q (q (q (q (q (w 0x17c4333cb370ea5 0x13a447445f186de 0x2df457d8446934f 0x258c37044478306) (w 0x280c06882c90e02 0x2a0c01f8615075e 0x1f2c1b18b370ea6 0xdbc3fc851d0aca)) (q (w 0x17243ad8aed07ee 0x1cdc2f887bb0706 0x111e11c8446807f 0x17c616d84151615) (w 0x127c32488251211 0x24861fa89209213 0x258e2b2855914aa 0x86c4e883511241))) (q (q (w 0x127c1b1866b09e2 0x216c3a987cb1212 0xd459b85590aca 0xadc3ec84070062) (w 0xca41c9838d078e 0x26b41b787f9007e 0x39c52a403f8a3a 0x18521a8c1c50653)) (q (w 0x34406f8a271502 0x1614428438d8706 0xfbc21187ff0c82 0x1c0411c8a0d02c2) (w 0x2cc06a81c515fa 0x1f2c36486150bda 0x28841fb83bd0852 0x7c33087370246)))) (q (q (q (w 0x2b7c1e383830a3a 0xfc4b0838d0dc2 0x108c14085d68167 0x1f2c1f781610ffe) (w 0xfdc1de8429141a 0xf1c1c18afd1142 0x8e461486668727 0x3b400f86610fb2)) (q (w 0x39438081230726 0x1b8405980e9038a 0x2b7c4b080bd071a 0x2832059c51d007e) (w 0x1f2c1d883db07ca 0xfc1c18adf0166 0x178c06083c08167 0x29d413f82790ae6))) (q (q (w 0x8e4344818302f2 0xacc3808329038a 0x2cdc3fc8753093e 0xa8407b885b0ac6) (w 0xfc33087d90fe2 0x1f2c091851d003e 0xace05987bb12ea 0xe6455c89cf024d)) (q (w 0x1c0427880db13a2 0x1a2453a82810cd6 0x1fe424f87530e6e 0x2d844e043298ffe) (w 0xd8c19481c50b4a 0x1b8400f85630ff2 0x1f2c1598b3705ae 0xfc33087d912ea))))) (q (q (q (q (w 0x2cc3dd851d003e 0x18144f68682807f 0x4642c98599103a 0x3dc150892f1546) (w 0xd844c88c888167 0x215433442b38246 0x315456b43298cd6 0x12b45a082de871b)) (q (w 0xe3430f8649104a 0xca427884eb0426 0x20821c6c49f02f2 0x3dc11c82a10e16) (w 0xf0648784068727 0x108e00683a11351 0xea2214c8c50241 0x181a256c0fb05a2))) (q (q (w 0x2e322d2c3c90a4e 0x203433b45d792a6 0x10d42eb8685108a 0x132426984d106c2) (w 0x23041e483cf0c36 0x48c11c82a106c6 0xd8624f83ff0a4a 0x185a2fdc56f0bf5)) (q (w 0x3b41334607820a 0x29d437885e30d6e 0x1d0c11c86890502 0x2a740934661893e) (w 0x714070c25701c2 0x25d436887bd0cc2 0x147c239846f129e 0x19864c28b370246)))) (q (q (q (w 0xa84133824104d5 0x181e3038a6c8483 0x16141938a0b177d 0xc9e11c82a10bd6) (w 0x118e150827f08c5 0x3fc5364667849a 0x1adc37346078c0e 0x161411c8aa716fa)) (q (w 0x26ea341c8090d3e 0x185c1708a830092 0xfdc34181c5019e 0xb40908607017a) (w 0x13840b981030ebe 0x1984091836f166e 0x181e0688018819f 0x1a0e16d81031435))) (q (q (w 0x181c09040cf819e 0xe0c0818a83005a 0x26b406787d30c0f 0x1fda067c03f06de) (w 0x2a4c1b780cf0c0e 0x3b45f28bf6819f 0x2f7c15488f10286 0x12b45d58499084a)) (q (w 0x1904328869f1646 0xffc19386090c4e 0x7140c1885b06c6 0x1bfc3fb87d70a3a) (w 0x1ee43a8891b0fda 0xa84549836f135a 0x33c3308b370246 0xdf4001849a864f)))))) (q (q (q (q (q (w 0xe3368445078e 0x3b409383ff17da 0x147435b80db10b6 0x2a4c1b787b90fee) (w 0xc9e0678661064e 0x14942eb85d30d09 0x123c26884d307fe 0xe722e9c2a10c36)) (q (w 0x71443382570072 0xf4c1e483cf0ba6 0x2cdc1ff88c1078e 0x19841b1803f0a4a) (w 0x1aba01cc327093e 0x884349812700ee 0x19ac35b80db09e2 0x1a2404c8a750dde))) (q (q (w 0x3840e2823916e6 0x48c24f80390e82 0xfc4d680cf166e 0xe6193866106c6) (w 0x48460c80ed0005 0xe1ff81271572 0x185c46f8aaf0d65 0x37c06d80d10de6)) (q (w 0x3841ff81c50006 0x33c59b80390f5a 0x198401f89ad06de 0x18d424c4003864e) (w 0x1fc336861d078e 0x3b4080812706ca 0x83435b80db0d72 0x8e40c180990df6)))) (q (q (q (w 0x1d341ff80e1038a 0xfc00187b50fa6 0x33c193836f135a 0xe3308b370246) (w 0xa2c07381bd04b9 0x1b042e981c50073 0x23041e983c9079e 0xfc24f852507fe)) (q (w 0x26b428f86df0da6 0xdbc36d86611526 0xdbc36d83630006 0xe5a067c6610006) (w 0xe0c1e383d3192a 0xd44b140e18d9e 0x17243088b030062 0x2a0c432801912c2))) (q (q (w 0xfc4e1821b13b6 0x17b4070851f0a3a 0xe0c24f843f06c6 0x198459b86c70db6) (w 0x38600180cf0d9e 0x2f43258c7312c1 0x14944e582e90d16 0x2ada0dec183093e)) (q (w 0xfc0de83c71506 0x1b0433584f113b6 0x1a2413a828114ea 0x127c1c180e1038a) (w 0x19841b180cf0d9e 0x2cdc00186c70db6 0xc54986de819f 0x6f62ac8c9681c3))))) (q (q (q (q (w 0x1b4a067c0cf01c1 0xdbc00180cf135a 0x33e38686168007 0x132070c49f0e89) (w 0x11941cf84f31802 0x118423989af16b6 0x183415a86170562 0x95e59b80030c7e)) (q (w 0x27fc074872516c1 0x95e4bb82570563 0xad430b84731295 0x25dc59b82570562) (w 0xac61ff81cc84af 0x33401f85811759 0x2cdc0018123037a 0x145455e41bd88de))) (q (q (w 0xa0c51c42b5880e 0x25341e683d504f6 0x164c41288450a6e 0x2b8c29281170b2a) (w 0x3dc3e4849f007e 0x1f14378806f05ae 0x1f043a187ab0f7a 0xc09182a1037a)) (q (w 0x11bc15a80bd08e6 0x39c59b8257000e 0x1c59b86c9056a 0x112a0dec46f04ae) (w 0x147a12bc5150722 0x6f60e28975037a 0x1eaa15ac0131355 0xa7412e42d7975a)))) (q (q (q (w 0xa174c515071e 0x18ca193c1230b02 0x27e405e838f8c62 0x1ef44e586910b3a) (w 0x48c19387430f8a 0x2a4c59b80cd0006 0xfc1b78173135a 0x3a41c743918a3e)) (q (w 0xb5c0b98a830c7e 0x14742f682e90722 0xdbc59b80030a3e 0xb5e4d68975078e) (w 0x1b9c4e581611521 0xb5c02687450e9a 0xfc01c82e90722 0x3344d6851f0a3a))) (q (q (w 0x2cdc001836f1526 0x2c2a01cc975078e 0xe40de404d87ee 0x5c15a4039838a) (w 0x6f6268873c819b 0x6aa15aca6b0c1e 0x21e2028c2db00a2 0x5fc2d541ab879a)) (q (w 0xd9435c417f843e 0x5fc45f845c85af 0xf2429388c082ff 0x206c26742e987f2) (w 0x6fa1c7c3fd0596 0x39c0e241bf81e6 0x24dc48a871481cf 0x136439e439180ca))))))) (q (q (q (q (q (q (w 0x29ac30785c306ae 0x17a42cd811687ab 0xe4606483908897 0x117607981b30699) (w 0x20745be810d04d1 0x24e42da85b31106 0x183a232c06f0472 0x2c8c47488f10572)) (q (w 0x21143028841061e 0x4345be85d50bb6 0xd8c11c82a101de 0x13666218b7c861f) (w 0x13ce1ef83ef0199 0x1f4c1b1873f0e89 0x32403184d88a4f 0x19ec18984f080c7))) (q (q (w 0x161433382688627 0x212a2e9c2390bd6 0x74002859f025e 0x5240a380ef01e6) (w 0x166c2c1811b022a 0x214414083d30bba 0x31c09182390542 0x1600181610072)) (q (w 0xf6c1f283dd14bd 0x2c2c450875b100e 0xe0c1d88a2d02e6 0x159456a401d881e) (w 0x1ed44fe87ad025f 0x21442c28691003a 0xa0400181230472 0x51e01f8a2d0072)))) (q (q (q (w 0x28dc15b83c715bd 0x1934140849f0a7e 0x21442c286910bb6 0xe411c8a930f92) (w 0x1db20a4c0030246 0xcbc24e81fb0826 0x1ef429c843b08de 0x1a4414084e30292)) (q (w 0x17c4292871b0b0a 0x2a4c3e48851007e 0xc01c81230472 0x5241b787c48293) (w 0x2a4c3e481470f56 0x2a4c00287b8828f 0x1cfc3a84149828e 0xc0b08363166e))) (q (q (w 0xcbe54980050706 0xcbc2c1c36f0fed 0x2a4c0a38149000a 0xe0c2f8890e800b) (w 0x3545418612828f 0x51c1c18a93080e 0xdbc0d484e08293 0x52421d846f15a6)) (q (w 0x158c0e941498706 0x2a4c0a486fe865f 0x280c1f880168293 0x3b454040b5816a) (w 0x2f406a84d90c2e 0x1d340a3806f080e 0xe411c86fb0fa6 0xdbc1c180030246))))) (q (q (q (q (w 0x1bc26c459f966e 0x2c1430088fe89b3 0x35432986e70592 0x101c05e8a830c2e) (w 0x127c1c180390006 0xcdc26e45d78292 0x255c47f841f09d6 0x16d430086370cd6)) (q (w 0x1a240bf878904f2 0x1b9c35583630306 0x2bb40a383c70dee 0xe422b849f0bae) (w 0x5260a483830006 0x51c3598a83019d 0x52429386f302ca 0xdbc1c180030b3e))) (q (q (w 0x14454240cf966e 0x10ec2378ad315aa 0x1362028c0cf166e 0x6cc231830f0182) (w 0x1460028050819f 0x202c0d480b50c7d 0x1bc41c18147166e 0x10ec237812f0e36)) (q (w 0x354541863e816b 0x1bc41c18147080e 0x14028801d016a 0x1abc5828b00803b) (w 0x4c1ce8ac1017a 0x42c30c8c830ede 0x1eb41f48a03048e 0x3941c2842280a3)))) (q (q (q (w 0x1eb424f805115da 0x2aa43a08b730f6a 0x2cdc5168ad50866 0x1ee4001803907d2) (w 0x1400e86ef1526 0x2a3c2a740518aca 0x149426480830f6a 0x1bc54987b9007e)) (q (w 0x2cdc23080030e82 0x7402887ab15a6 0x20c5a384e08107 0x2d1c233408395a6) (w 0x20e237843b0106 0x2d63778717065d 0x1d02002c01d000a 0x48c01c8465166e))) (q (q (w 0x7400180830f5a 0x1d040678688828f 0x1ec411c8147166e 0x2a4c3dc849f02f2) (w 0x1ed409180830f5a 0x1443d58039000a 0x33e01f801d0006 0x51e1e483cf07a9)) (q (w 0x284c060827911e2 0x20b4344817f08ba 0x8e4150874116e6 0x127c0bc83630f62) (w 0x51c50941498f5a 0xa8413f82790496 0x1a14268871e828f 0x14e41e4860f14d6)))))) (q (q (q (q (q (w 0x23c40a3890715d2 0x127c0bc82a10182 0x176458e41478a4a 0x21ac5fd417f8a72) (w 0x1ea462641a989a6 0x9fc13c85c30afa 0x8e4150814702fe 0x127c29281a902f2)) (q (w 0x1142c3414786c6 0x17408c89430b26 0x5240e4814701e6 0x8e422b803f019e) (w 0x2a4c3dc81230072 0x1eac1b180030f62 0x1eb400287b500a2 0x171a002c01d0106))) (q (q (w 0x2d0427584f10426 0x220c412866f026e 0x7624f85e30bce 0x8e41c883930165) (w 0xfa022c0f71546 0x146002848f0c36 0xae447089090c6d 0x1440224083879e)) (q (w 0x127c00280390246 0x116001808306c6 0x9e42db842f0b29 0xd34351811904fe) (w 0xa8403781830d12 0x20e11c839101ee 0x2ce13a856510d1 0x1674134834b031d)))) (q (q (q (w 0x5fc34880c10bd6 0x1f043a480b313ee 0xa8422b849303d6 0x48c07b8a930472) (w 0x2ce00180050072 0x178c00e82eb0eb9 0x46402e857704ce 0x8e41c8849f0542)) (q (w 0x3dc62e81150182 0x4de0608822819f 0x178c00e86491345 0x174125857704ce) (w 0x4dc62e8119022a 0x11404180b3019e 0x3dc11c82a10722 0x5cc0918003000a))) (q (q (w 0x11624f803909c6 0xfc64383ff10ed 0x14001812308ee 0x23841e7870a8107) (w 0x166c31e8119022a 0x125c0d682690bd2 0x2a8c04187450e92 0xe411c82a106c6)) (q (w 0x114271812301ee 0x1d0a059c003000a 0x51e3a280cf825e 0xc0028b830071) (w 0x65c0f841498246 0x11dc358822f03ca 0x16403581730a36 0x5242f4859b0232))))) (q (q (q (q (w 0x14271812301ee 0x11405981470006 0x52428d87bc8293 0x2ce02280b3028e) (w 0x1c3c1c0812d0161 0x16842b9818102d2 0xa842e185c70dc6 0x207413481af102e)) (q (w 0x1f02058c23901ee 0x1f3c030812d825e 0xd6c18583d6825f 0x15dc2bc862d02e2) (w 0x14ec25280c111e2 0x14a45a08c510302 0x4bc05882790fde 0x190442889e31416))) (q (q (w 0x220c412881d0cde 0x16542c985990b3a 0x114059806f0232 0x3dc11c82a108ae) (w 0x138c0918003000a 0xb2c5c040458072 0xafc4a0837f0f1a 0x15ac0b885f716d2)) (q (w 0x14ec25280c10aee 0x14a45a08b1d0302 0x282c05882790fde 0x209440e860513c6) (w 0x16542c985991106 0x2ce03782390542 0x1e34097c58d1075 0x14220a3c38f0792)))) (q (q (q (w 0x271c2bb83a502e2 0x25041eb82d106fe 0x52629d85f70c56 0x6cc51984e903ad) (w 0x51c0a4856b05a2 0x17fc5a0853b094a 0x14a44dc86850b66 0x1bc11c82a104f2)) (q (w 0x27e406480c101ee 0xb444a041478166 0x75c5f285f911e2 0x2c42db85b30bfe) (w 0x16aa0a4c06f0542 0x87c0be89e31146 0x31c621885082e3 0x324060814882f3))) (q (q (w 0x5c4059814713f2 0x8e407b806f02f2 0xacc20d884e8167 0x114002800306c6) (w 0x1f3c21d846f025a 0x2cc2468493091e 0x14001812308ae 0x160401f40b38072)) (q (w 0x4b600180050246 0x51e09689750f79 0x2e406a820b03e1 0xe1c44188510de2) (w 0x70c13486170bc6 0x159424a8467035a 0xe411c824716ca 0xc00280f71526))))))))) (q (q (q (q (q (q (q (q (w 0x11bc21d81730246 0x2cc0968147019e 0xd8401f40b389c6 0xe41b180510173) (w 0xaca028c49f000a 0x26043a183631292 0x141cf8003166e 0xe32067c0b3093e)) (q (w 0x2e401c412d879e 0x2e63a480b3000a 0x2e605c89810e85 0x19440a3c5eb1705) (w 0x5fa0a4c49f0882 0x146c05c417f8502 0x19bc34f8bfe8173 0x7342f385eb16ba))) (q (q (w 0xa8413f82791706 0x6a629287c101ee 0x6a44fe81470d21 0x48c01f81490572) (w 0x127c00180050072 0x14405c80cf086a 0x31c0bf40518166 0xe7419080cc8173)) (q (w 0xfa417184331552 0x32343b140cf817a 0x2aa41fb80cd06e6 0xfa43c982e30866) (w 0x1b9c06784e301ee 0x159401f85250172 0x1427181230072 0x11dc059849f0006)))) (q (q (q (w 0x4b446040cf80a2 0xd8c174852507fe 0x1140b2803f093e 0x2cc3a480cf0e86) (w 0xc01c800501ee 0x14423b81230542 0x1841eb8a1680a3 0x1924326866b0d1a)) (q (w 0x18b417b82f90922 0x6cc06088f10b6e 0x18c26c817904f2 0x60c344846502e2) (w 0xa84059805100de 0xc00280f70472 0x11401c84e30246 0x9a446485e6808b))) (q (q (w 0x8e40378497035a 0x138c09180f70072 0x1143e480050006 0x23ac55b40519526) (w 0x1af41e381c30167 0x59424c84670dfe 0x321c041863502c2 0x11bc0288751007e)) (q (w 0x138c0b981230876 0x1f241b18003000a 0xaa2028ca93008a 0x33e32380839072) (w 0x21145618bdf0951 0x6cc47880cf102e 0xffc38e832908ca 0xd8c3f682a1007e))))) (q (q (q (q (w 0x304037838f00c6 0x3dc59b875109b2 0x1f2402887d7000a 0x48c11c8a93008a) (w 0x160a022c0030072 0x1d32028c0451526 0x33e022847308ee 0x4b613f8bfd0a71)) (q (w 0x51e02883270009 0x1143f28a2d0f81 0x21444f180b08293 0x26043e240b18472) (w 0xfc0a3804506de 0xfa41fb820882e3 0x1bec31386510f26 0x2f406085d30aca))) (q (q (w 0x1364031818302f2 0x33c3e287d300de 0x5240b8847308de 0x1407b80390472) (w 0x14402281230006 0x27f2001c03f028e 0xfa45014005908e 0xfe14581c48073)) (q (w 0xe52022ca930ea1 0x654585405187ba 0x15ec5d240638006 0x127c2528020819f) (w 0x48e1f88ade8043 0xf8449f809717e1 0x28f40e2414787e2 0x58444e86c70293)))) (q (q (q (w 0x252408186b682e3 0xda40b280cf0d8e 0x29dc3a680030e8e 0x5fe3a989750e86) (w 0xd5426184990e81 0x2fc40bf86a9028e 0x5c437383f107c2 0x1a5c34e88250c7a)) (q (w 0xa740f8829f1062 0x1d0c00187470e0a 0x1d4c53b874d12ea 0x1d020a3c51d078e) (w 0xf740704171994a 0xfdc20a841315ba 0xd8c65287410eb6 0x1d3400187470e0a))) (q (q (w 0x1d0c3a981470a4a 0x5c2070ca7712ea 0xc3a380e115be 0x29dc3a689750e86) (w 0x2cfa070c1470ea6 0xfdc4a4875b07ea 0x1c1437383d314de 0x1d1c26587430a66)) (q (w 0x51e3a985250006 0x6455a8a531245 0x41c1b188b30d8e 0x14c164804f0206) (w 0x130c4508b0b0706 0x29bc5f883f71292 0x1d0c1e383f107c2 0x149400187470996)))))) (q (q (q (q (q (w 0x25d407081470ea6 0x1d0200cca770e9a 0x1d340018747177a 0x1d4c4ba874314ee) (w 0x1d6c1fb8484828f 0xc3a38705028e 0x643a187530a4a 0x29dc3a6897501c2)) (q (w 0x3861ee8ade8033 0x48200cc0190089 0x8d458d40458206 0x5c60968878828f) (w 0x23200cc0190e9d 0xc042e58709051e 0x128c276844282ff 0x2840258aba832b))) (q (q (w 0x2860278087127e 0x1d5c16187090ce1 0x6a61d08085145e 0x218a0f5c3230389) (w 0x90c0e242098792 0x134c13784ee8417 0xa2e2ae88dc8487 0x8ac49f815913a9)) (q (w 0xd7c17a415983e2 0xa540e2422b869e 0x64e0c981c4852b 0x71212dc25b0389) (w 0x9740e2425f84be 0xa2614481c484bb 0x712130c2610389 0x91c075426384c6)))) (q (q (q (w 0x38e07181c481d7 0x71206bc0d70389 0x6640e240e981d2 0x66e0cd81c48333) (w 0x7120d0c1a10389 0x91c0d241a38346 0xa5e14b81c4834b 0x71214ec9c50389)) (q (w 0x34c0e2429f93e2 0xace52281c481a7 0x712161c5ef0389 0x26d40e242e98b22) (w 0xbde59481c485d7 0x71217cc87f0389 0x17cc0e2430b90f6 0xc8654581c4861f))) (q (q (w 0x712191cba90389 0x1e940e24327932a 0x3c612380f08653 0x7121a5c24718ad) (w 0x18cc0e242018402 0xd8643e81c4869b 0x3a157c2af0389 0x1cac0e2400f848e)) (q (w 0xda650c81c4848f 0x7121b7ca7d0389 0x23ec0e243818ed6 0xe3e51f81c4871b) (w 0x71212bc2570389 0x5f412a41c593d6 0x12bc4ab88788727 0xf5603588f48743))))) (q (q (q (q (w 0xf5e1f083f10199 0x1f0a217c06f0f2d 0x10ce11c82690382 0x2eda21ac44b04d1) (w 0x1d9c12744418192 0x2472225c2750526 0x119e3dd84618a4a 0x1ebc0da85590f72)) (q (w 0x20c43dc446f8006 0x259c10d82a30896 0x179c2f5856d0d3e 0x6d411c810b11aa) (w 0x1eec23780030f5e 0xa8c5a387b48547 0x23c2151c1c916e6 0x179c2e1856d0e32))) (q (q (w 0x1eec292843316da 0x1ebc0da87870f62 0x110412880c10006 0x2a4c3dc89e30fde) (w 0x2352151c2390546 0x212a219c5d5103a 0x2aa4066444b8a4a 0x25120b6c55f02da)) (q (w 0x2fc41a446f81be 0x11de576834a88e7 0x205c3908c210751 0x9c0c64485908a) (w 0x20943c48909143e 0x234c507418d893e 0xc3db448f8d76 0x1a4c09044918f5e)))) (q (q (q (w 0x127401784528927 0x1eac1b1884f024e 0x15943da85250996 0x2d1c3d787bb0f72) (w 0x1edc0018a930a3a 0xb141e383990a22 0x266a249c49308de 0x20c224ac55d13ba)) (q (w 0x25d43db4005800a 0x190c32c8bc8892f 0xf4c04744a98bce 0x1eac06d86ef06c6) (w 0x1ebc24f87bb092e 0x1edc2b187b50006 0x1edc5b787ad0a3a 0x13765b787b689b3))) (q (q (w 0x203a274c51d0f6d 0x132c1b1808f0eca 0x2cec3da849f0f76 0x136426e87ad086e) (w 0x125c3d580030f5e 0x13663db8a950f6e 0x137638b83450291 0x1eec00188310f5d)) (q (w 0x29dc3da44ed8f6e 0x2274342884509da 0x1eec26e84970f56 0x12a45c344ed8f6e) (w 0x13b454a44a9836a 0x36c24944ed8f6e 0xc243d684ed0dde 0x13a42ac87bb0f72))))))) (q (q (q (q (q (q (w 0x125c3d587870f62 0xc3d784d90e82 0xc263b984dd0f6e 0x604282845b0cf9) (w 0x116e12a824f02fa 0x15fa249c21d17f1 0x1b7a24bc28107a6 0x6d460e44d9933e)) (q (w 0x21141dc44dd835a 0x87463d43b9902e 0x27ec46d8c8089d3 0xe8a1adc35b09db) (w 0xb5440b888712d6 0x9821d1c3fd099a 0x2f7c2e343fd8342 0xfc454344cd8aee))) (q (q (w 0x14260768a5889df 0x84613782111791 0x151a137c0030a2d 0x145e29184fd154a) (w 0x2fba28dcacf0f6d 0x5b2293c6810006 0x156c2af85450a5e 0x156c0b989dd07ce)) (q (w 0xd1e1a38c1282db 0x23520b7c16f140d 0x85e40e8845042e 0x6403c80730f41) (w 0x6a607281a88a53 0xc1e183830106f5 0x60422d879d16e1 0x954282823b047a)))) (q (q (q (w 0x3cc2b5423b849e 0x17d414d423d81de 0x1ea4391445b80de 0x46c08a8c9300ca) (w 0x153a2a2c59b0c7a 0x79400c455f90d6 0x66e0cd801883cb 0x1e8216bc36305ad)) (q (w 0x6207fc0ff020a 0xbc30b410596de 0x7c2017cab9024e 0x5260a482890cfe) (w 0x14fa144c0750031 0x239c00c45738d1e 0x25cc5f4457b8472 0x1f2a2c1c4cb174a))) (q (q (w 0x25d43ba45878aca 0x40c3b0875e8b1b 0x167e1c185918006 0x158c2d0cca50fed) (w 0xc243ff80030fc2 0x2a4c28e87c90b3e 0x185c03a8aac8baf 0x10a22ecc0d101be)) (q (w 0x138c2ec816b1572 0x524254858c8853 0x10a621480190996 0x10a465285910611) (w 0xe0c65283088b23 0x25fa214c4290b22 0x167c18445918592 0x1a3c31e849b0bb3))))) (q (q (q (q (w 0x175c0a4889d07a6 0x144433c88c08bdb 0x111428f8483078e 0xffc0b5866d0062) (w 0x3f41848629005e 0x175c27185250206 0x2ae409386b706c6 0x10a42f686f501b6)) (q (w 0x277c293402f8006 0x14464ba87be888b 0xbe0018429005e 0xc0178a770fb9) (w 0xc240b5857a8853 0x404081877f0c2e 0x1adc06d80ed01fa 0x3f6214802f0292))) (q (q (w 0x3f435c88df0df5 0xffc2eb8149041a 0x29dc017859f0612 0xbe0178a77129e) (w 0xa043d140fd91a2 0x9a407686b70e02 0x175c0a48239036a 0x179c001802f0fc6)) (q (w 0x1e12080c0190bb6 0x2dbc080416b805e 0xf4c29f420d82d6 0x229438044298502) (w 0x52428e85870852 0x8343ec849f0d1a 0x8362eb80fd005e 0x406106810102d5)))) (q (q (q (w 0x75c30a874b13a1 0xb4090805901a2 0x4042b684e3024a 0x1f8c0b581b501fa) (w 0xb600c8003005e 0x1f8c01680ed0af5 0x5ac01781490006 0x3f60178500805b)) (q (w 0x1ec30a8c27152d 0xbc01680fd00ea 0x132c254402d8bb2 0x10542098b76805f) (w 0x3f6116820e80eb 0x4061e98161118d 0x19a40b5c8451061 0x132c1b1849f09d6))) (q (q (w 0x12941e7808e841b 0x10a62608842845b 0x1fe43ec89f30fc5 0x27942a344a98ffe) (w 0x140653b86168983 0x1f8a293c02d0f41 0x1054586457b8006 0x1d620780748b3f)) (q (w 0x2cfa1c5c0030715 0x39421145d78006 0x2de17e80b68847 0x1e520a3c375028d) (w 0x5cc15745d989ae 0xabe24684ae82e7 0x5a2108c2130421 0x128418941698302)))))) (q (q (q (q (q (w 0xc4e23f80188427 0x62113c2270031 0x64c00c42298452 0x8be11780188327) (w 0x62118c2310031 0x11ec00c447d88fa 0x11c6238801888f7 0x6223ac4750031)) (q (w 0x1f400c42338466 0x1ee03d801880fb 0x6203cc0790031 0x66400c407380e6) (w 0x70e0e180188333 0x620cbc1970031 0x78400c419d833a 0x77e0ef801883c3))) (q (q (w 0x69a00cc1e30031 0x7240d241a78392 0x78e0e48488834b 0x120a23fc1c9090d) (w 0x72403f44838392 0x4de077813680ff 0x11420e4c4e308a9 0xc4c48544518336)) (q (w 0x1fbc021862e88ab 0x60c4a38957170a 0x14043d0404380de 0x23c41398b6a890f) (w 0x31409f813b017e 0xc641ec44898542 0x128625b8ac4891b 0xf8e297829307c5)))) (q (q (q (w 0x100420c824310f1 0x1b52121c525079e 0x21c2257c003005a 0x51404f44b78aba) (w 0x15043fd409f82c6 0x23c20a2c3c707e6 0x29ac0d980ad0002 0x2f7c39a826d1082)) (q (w 0x70425184d103da 0x216c2788b750426 0x27453887fb0e06 0x1bf40a281550102) (w 0x19d45be80bd013e 0x192440e88450b16 0x16ec2de82751106 0x2e145cc85b50b66))) (q (q (w 0x1e7c3f484e30442 0x10fc1b2806d0472 0xa4c37e40018306 0x196c399408182c6) (w 0x34243409d8d3a 0x25ba006c0170026 0x1ce2009c6bb18d2 0x50424440179316)) (q (w 0x19dc21f81d0813f 0xcb401a837d058e 0x9e40aa83970b86 0xf345c440ad84ea) (w 0x6ce03d8b90828b 0x121a0e8c2890ebd 0x39435341ed81a2 0x9b608384868427))))) (q (q (q (q (w 0x12261f882c10739 0x11c421d819d1261 0xebc1648582833b 0xe0c587810907ee) (w 0x150616289608947 0x29dc2c1c4830a3d 0xb24026458b8006 0x1d41608122809b)) (q (w 0x1d611c88510de2 0x25fa091c2890249 0x1f1a023c0470096 0x1f408e42c1805a) (w 0x17b613c8c848b6b 0x2a222f7c5f9057d 0x22f42a745f180e6 0xffc65045f38a4a))) (q (q (w 0x18361a1897c8beb 0x6922a1c28d0a85 0x323c3c1403b8076 0x4424341a58fc2) (w 0x32005c0150016 0x10f4216836b07b6 0x268400640118862 0x2b5a00ac1ef05c6)) (q (w 0x2004283837f0882 0xb8c208800c83df 0x10460cb84a086ff 0x65e25f8197089d) (w 0x1ee144807b090d 0x7fa144c0bd0b69 0x66c24041ff83ee 0x33200cc1df0032)))) (q (q (q (w 0x1ce40548089012a 0xdcc1b680cc812b 0x25c0064095812a 0xf3c29a8b9e819b) (w 0xc941bc436d8792 0x21c0558349041e 0xb0616086d0841f 0x70c039810900ad)) (q (w 0x21d4130405785c2 0xa541fe40e381c6 0x68425f8244852b 0x16a40c84245852e) (w 0x43e496823d021e 0x3f211ec1490d95 0x52436940fd810e 0xc9613c8a1c85c3))) (q (q (w 0xdce03784cf03dd 0xde603980790c2d 0x17c21efc3df0019 0x6a400684870112) (w 0x2ee4025801887fb 0x3943ab401985ca 0x79c1578b4081cb 0xabe06f852683cf)) (q (w 0x8ea172c3dd145d 0x17b41b18a3506da 0x2ce406680a886db 0x1252054c07d0466) (w 0x6dc0ea40cd8016 0x8745ba405f80be 0x10040de41b789a6 0x1aea0dec73d188a)))))))) (q (q (q (q (q (q (w 0x2a61aa83650152 0x1aec634836514b5 0x25fa119c05703ab 0x1094164864111f2) (w 0x121a216c3631226 0x10c61c180d10ee2 0x3e1a5800f1869 0xd2e1c18c9b0db9)) (q (w 0x1ea2240c471089d 0x2dc34044a18722 0x10544ae40b78cca 0x1e1411c8902899f) (w 0xec22645278fb2 0xee54c850b1626 0x11363ad84cf15bd 0xe0c2e48aed001d))) (q (q (w 0x12cc01d400f8006 0x83a01dc55508f2 0x4c41bc8487006e 0xa645fa81530be2) (w 0xde00580870452 0x216444783591711 0x21424341538996 0x2161bc8349012a)) (q (w 0x21405580890019 0xe5a042c3791816 0x2094021409588ee 0x3042de85850c92) (w 0x1c7432086370192 0x10e1b28a7914fe 0x32055c1b50865 0x15640ba83e3082a)))) (q (q (q (w 0xf1c3ad8adf001e 0x239447f41758016 0x2aec051420f813a 0x132c2af40a3809e) (w 0xa660358a568453 0xd263c183030eed 0x1f743e981f90efd 0x240c25187d687c7)) (q (w 0x1de21a4c3490472 0xd243f087cd088e 0xfdc00184cf07c6 0x2f456f82b70eb6) (w 0xf1c00785c91326 0x19bc1b643498016 0x1a6434d85850cae 0x1b7c36d8ba50d3e))) (q (q (w 0xd2415086d50dae 0xfdc53b81750006 0xf1c2e480bd0eb6 0x1d43ba43498016) (w 0x2e943de869f0b0a 0x1efc3e487c50606 0x5d400183490da2 0xf1c53b875b07ee)) (q (w 0x59414c43038016 0x239448242998d72 0x5942164349813a 0xc14c83490d6a) (w 0x834369429985ae 0x1b5436f86db05af 0x5ba14cc0030532 0x1f243e287bd0a4a))))) (q (q (q (q (w 0x25fc16482990f7e 0xb1c19681090556 0x11c18181051906 0xfdc15b80bd1326) (w 0x2b7c2e48aed001e 0xc1e383830eb6 0x5d60058a7702ea 0x2c742f6827f10f1)) (q (w 0x29245e182428533 0x17542ed88450cde 0x132c49e8c810532 0x2db420d84190472) (w 0xfec1e782fb0a4a 0x9fc1c942438802 0x88c04d82f28557 0x17341ac82cd0682))) (q (q (w 0x132c0a9857510f2 0x2e9434c88af0d36 0x254c4bc86868137 0x17b404d4153894e) (w 0x2e9434f858502a6 0x76a04dc5250996 0x1bc4cb41538a66 0x149c3f142f38cc6)) (q (w 0xcb6005844c8607 0x172415b80bd0606 0xc0e00183c715be 0xd0616682d30fcd) (w 0x127c3248363113d 0x12a40238b1503be 0x1fe400f87ff0fb2 0xadc22a81051326)))) (q (q (q (w 0xe0c56f85c9001e 0x22e4275400f8006 0xf1c181800e808f 0x5d43e5817502a6) (w 0x5d600583c482a7 0x16ba181cc6d0fa9 0xeca1a4c00b078e 0x133c2c783598c1a)) (q (w 0x279c29782c507ba 0xe0c25989991532 0x72c624436d8016 0x10e463d84f104ca) (w 0x23fc57a833714d2 0x7041b687f506c6 0x2074302866f1782 0x16542c985991106))) (q (q (w 0x1fa421f806f0236 0x58411c85330f3e 0x5840638303018e 0xd2437e83d10796) (w 0x1b743e383c70f02 0xb7424341cb82a6 0xcde26782e50607 0x16642ce86ed07b1)) (q (w 0x2bd408d83fb0802 0x124632434980de 0x123c55f87df0096 0x5640f88ab3131a) (w 0x59435d8ab70126 0x1fa41e383490836 0x4e43fa85330f3e 0xd2600587810526)))))) (q (q (q (q (q (w 0x1d5c445893b066d 0xf1c1a480bd145e 0x2cca19bc2930706 0x2adc54d8a0102b6) (w 0x20cc5ea87df0d76 0x17542ed88870ada 0x60c3fa82930706 0x2f42e443498faa)) (q (w 0xcdc3ea834916fa 0x1f1c1e387810472 0x54c0e5855d0dba 0x312453484e8866f) (w 0x5840378af51486 0xafc0204349818e 0x17e42fe81b50c0a 0x29ac0c088d50b32))) (q (q (w 0xd2408d85e90802 0x1bc1b1854515ea 0x5843cf87e9087e 0x1fa41a44041818e) (w 0x1043ea81830f3e 0xcdc37e83d10f02 0xe7c0e5855d0fea 0x1060a986dd0f8e)) (q (w 0x12320e5c00b11ad 0x10dc40783fb0802 0x75219bc4cb165e 0x1f7c02b8a9b07ee) (w 0x1e7c3f483c7066e 0x234c2f843378706 0x264c19b81650d76 0x4e41e3836302aa)))) (q (q (q (w 0x1fd43ea8523093a 0x1ab41498533112e 0xf1c0e5817515ee 0x264c3ab84868397) (w 0xb7421083d8866f 0x1fa41fb83fb0802 0x7c21a4c3830f3e 0x75201bc00b006e)) (q (w 0xdc35d834902ca 0x4e429987c7078e 0x2e8c51741d59116 0x24ec0ea8993090e) (w 0x72c2ae83c70526 0x2c17641cb8f8e 0x23540df884283ab 0x29a459385b10996))) (q (q (w 0x134c59341bf8802 0xad20dfc401037e 0x1942ce81150f52 0x6fc2128a7f0c82) (w 0x15142f4867306c6 0x584299879f0fd2 0x1f1c3fa843f018e 0x1bf41e583d10f02)) (q (w 0xf1c0ea87c70396 0x8545788218822b 0x17a443c84d31412 0x27620dfc69d0ce6) (w 0x9d413b81bf0802 0x1774128824f030e 0xd8c2a286730d3a 0x31c0b0879f0fd2))))) (q (q (q (q (w 0x1e0411c87f50faa 0x1bf41e583d1078e 0x1b7402081150396 0xf1c17681530f8e) (w 0x1060a987fd0016 0x2a6c19b88eb1275 0x99a08ac00b0706 0x1f5400e83910f52)) (q (w 0x8e412187df022a 0x106c20c87f5078e 0x1e7c1e78a6914d6 0xfdc1e986fd0fd2) (w 0x2db404d401d8f02 0x264c172409b8a4a 0x45402b84150826 0x1a644578110822b))) (q (q (w 0x4543ef8ba50136 0x1bf41e38363084a 0x246459086bb07a6 0x1fa43cf83cf0792) (w 0xd8c3fa409b8fea 0x2c02b80b28223 0x2cc10687de8167 0x2c8435d809b0faa)) (q (w 0xf4c37e83c71232 0x1fec00e87810fea 0xcdc00087d4803b 0x1f7c5688a9b0d76) (w 0xe0c3cf87e90486 0x1b742b4801d0fea 0xf4c37e83f71406 0x54c3e380410ff6)))) (q (w 0x54c3c0800b078e 0x26e56886ba803b 0x2c36e89191642 0x161432b823a8167) (w 0x1a641a08535094e 0x2e941078add0d3e 0xd8c29283c9079e 0x22b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,614052415366631911917462298641),(1,2040039),(2,4686036006804967432252),(4,8523427206779433664659),(5,163),(6,14631420108),(7,5111783780758637929584325906833448),(8,140753663434974),(9,12102181084233474818073),(10,140753663434967),(11,936837792666845319),(12,614090803521155618943298601000),(14,594278926635665519849195151413),(15,1351806),(16,99143871261571439259156550),(20,15385039450175134900229),(21,62871669684270893469147278),(22,2039961),(23,4685981958108659228713),(27,76473413536707949232267304),(28,15100780691),(29,626472924403035518565576253481),(31,12684861492),(32,9335061425821265403957),(33,1393940871415209497523284587530430737476100104),(34,14429659284),(35,1265573625080938576),(38,14429184071),(39,15436669071),(40,1031445275578351822),(41,122060220809351),(42,8781695141208057888974),(43,1040449721154461736),(45,31133308234798268361678855),(47,1333122117302255623),(48,202326246514785),(49,1153058408905818327),(56,72543814110942078954512519),(57,79723788034088),(58,51179923064183040486280488901413347353),(60,79723788017704),(61,84122438541352),(62,84122371432488),(63,648593671881523241),(64,9335169497914979655697),(65,59153221958254909245744674370469675012),(66,5030631860934592174129754219356200),(69,74961518311344329976946836),(71,38388006967749042118557776),(72,3137889),(74,8117513234126059266101),(76,38388006895661207953637405),(77,1153057854921613328),(78,15790984946377372188742),(79,2574904578716223888894788862364388765182078527462892019718),(80,8486398587000874836113),(81,8486398569956229841030),(82,62870636581019528467644549),(84,614091105309667963155753082920),(85,1391668913397735465),(86,309063388067793831361749934760437430991754424201101356),(87,1270064574820999191),(88,68627642574071256218709179482255990809),(89,5192910924250259979245328842629214),(90,1121528812728401948),(91,9150670555079096615127),(92,37783433354930146722947097),(93,986406527840714899),(102,2072817),(103,314474553079777631738687881296),(105,118208037281844),(107,10000425012),(108,8117414155484079988869),(110,16980386007),(112,1031445275578392782),(113,8117414167029220417588),(114,1031445275376590981),(115,10537312308),(116,10000310324),(117,5756068780064155664437),(120,1139537709519003701),(126,72846488341756047393005713),(127,1117010915356762244),(128,37783433305404295186980889),(130,16711983144),(135,49183464248426962298819205536252354581),(136,136355548766289),(138,1416267480067650669644141591768848271719866393),(145,84122706960424),(149,1603350193599430733),(150,114859316620756203868667949),(151,262473514794756239832709087236),(155,247727118711201811),(162,2535581007851997329148947311476765),(163,1085480220675416200),(164,1253428),(165,4888607949871806898032869645623431),(169,9187487473231588991029),(172,990906278103720081),(174,999883789739106439),(180,51509734987502575441508606129801043986),(181,1860056473481912423),(182,2072801),(183,38387896287281850947977286),(184,34714098371530974360864533747380914579881737994286),(185,72544109497576520995094580),(186,16980517021),(187,1711436585126076507),(188,37780887443024900887068680),(191,986374639990210692),(194,1603336999258103813),(196,13134568224772871004165),(198,567611759503734255397161606097245829398557),(199,252559716987521837668862312452),(200,732948758531360015135107252228),(201,95118829191208),(202,111234309995293603084910637),(203,9335097462319832473640),(204,90718635196456),(205,125905154768936),(206,127008962027560),(207,29319845686869884097708052),(208,125905692565556),(209,125905155432500),(210,9298194909239468957721),(211,1026915284114505769),(212,968387180119597189),(213,20771337599837721755952508793843449885),(217,10268745768),(219,13577375657531822956585),(222,1416251145350781404314624252056479037401694240),(224,1396146124611772457),(225,127004801294376),(226,120960373202996),(227,15436406921),(228,911223011752837792163388792849),(230,4686035996358532849686),(232,118207768748072),(233,140753662918813),(234,16980517084),(237,16711139452),(238,3800484175735572308009),(239,792724804889280552),(240,1044931881714614312),(241,1117024664621449257),(242,1044931881580167208),(243,63140865378312755687914631901024313397),(245,123709487816756),(246,84122639843460),(247,3813846674439143418487930540430831094952435737),(248,1409186),(252,33853723433382603550695449),(253,1040453574143000708),(254,1657386790648389669),(255,1657386790648520749),(256,1139542662422175796),(258,11437445226701668032534),(260,4612122917624860950560),(261,12013690932),(262,4686036006804967432289),(264,14094924830806597050415),(265,999917325649158293),(267,15237582629110666403887),(275,11879686184),(276,4686022496006420881488),(277,114860054490519156277485576),(278,38388006967746292936736845),(279,11879456808),(280,16174686248),(281,41210753650709437625315358702657863705),(285,487335527000796358573901588477979444715540),(286,3624304664),(288,93695661977599558977503236),(290,76473007492139706985095220),(291,9335083949869669654580),(292,123709756727431),(297,138554573168781),(299,8744788131264694026292),(300,14508622630536774728990728),(301,103366039732276),(302,103366039601204),(303,97867541938228),(304,846774597487591476),(305,103365100077108),(310,118207634522244),(311,136904298946775),(312,15101255833),(313,15385156547615750807578),(322,1139547611030388961),(323,14905446623357811671084),(324,689133216090882069),(325,139104395952301),(326,16980090932),(330,8449410521610939695156),(331,139100905775156),(332,419248647384188597068397756581434087555092),(333,10920936392636995239961),(334,124807187562548),(335,139102315061300),(336,67),(337,762646327727659063359754805273),(338,1540298698364862486),(339,936845489248256133),(340,7221384604042931439805398318759940),(341,11363757328498583478292),(342,140754468872411),(343,84122639941766),(344,4686035998007800291350),(345,990910128676118580),(351,1459221259950268420),(352,15033171992),(353,8412706204990915715124),(355,125358017388676),(363,564546601781314768067606880280),(364,1585336894333091919),(366,999917328870793351),(367,32038674262801896899411984),(368,125351036878872),(369,17181712603),(370,8449599697538193670292),(371,14056914439506230026321),(372,103912170749980),(373,140748361179188),(374,139104395952290),(377,255046175978729513362766635028),(379,990878240020267060),(380,896305396288897076),(381,15053020595190753755202),(383,76171182117838041390915780),(385,8191322758109539221636),(386,932334193106534532),(387,131956093886608),(388,14362550358),(389,103364630306868),(390,14765416596),(391,16979828788),(393,136905372803112),(395,114860939934234693262360653),(397,59152937974807478921969944492704645156),(399,129661279064764051601522700),(400,584376917884796147473044504628),(401,1062975421308510260),(402,1711436584052023349),(403,127558717841460),(404,132506251968564),(406,15369732311),(407,136905372221597),(408,76473782543651417588211860),(409,71334740861516989099909265),(412,15054263609029946867783),(413,1860056472676393039),(414,1117014218254172317),(415,1842030525603495980),(416,2150190460838805019495259122638869),(418,12684902452),(419,1044962122311278799),(421,1117013668296630296),(422,1049454174515920948),(423,1711436586065436741),(424,11007139892),(428,5192893616968577861844228554227862),(429,3925312291963820732886496538083335138504343577),(432,12617670708),(436,1139528916379344948),(439,138546787024920),(441,31243255239406099305667690236011009838287191089177),(444,1080944184649654312),(447,140752589676748),(448,103365100068916),(452,137453853434013),(453,136903627292819),(454,1134989028707237940),(455,1085494519158644788),(456,3726481021159518445573),(464,27039029280733547775747421557626470067417999810585),(465,15237519568273341603919),(467,14499438108649850052614),(472,1040455223410835663),(475,572019280922140720),(476,15237582622516214161430),(477,15495837029652341907482),(479,1787965337627672585),(480,1026936177587101844),(482,139104395477149),(490,1261037034668236817),(491,131956228079773),(492,307041169708493860410606764060),(494,125908712800453),(495,139103053660364),(501,1085491220154384592),(502,8301958157414907936913),(506,1135030266232430748),(510,539806844492081364398372954152),(515,125358419640452),(517,4169270419178391765009),(520,1085494519158644776),(529,119860593139845),(532,4686022485557503238166),(535,34155733486817281692606484),(536,1040449721691447428),(538,16624574865259053319356424),(542,140753663434957),(544,11363433067675876794373),(546,8449622215535994978406),(549,38388006895661207953580057),(552,8560320698773867495464),(554,16712081448),(556,572019281996005463),(557,31131869181592187378540564),(558,30527406325830817098702855),(559,279807698139001511263187812377),(560,4686036006804967055398),(561,2535563662182935433296210846433284),(562,30527406325830817501421593),(563,64682143544364476748193830),(567,125908846583941),(568,128108608659496),(569,3468379716619109343251),(570,132506789404712),(573,132506789388328),(574,136904835899432),(575,1117024664621465641),(576,8707903660214080274472),(577,1080992019110461481),(578,1022608598670229526448183894038),(579,9798992004),(580,125907839983764),(581,4686036005155699957847),(583,9150364269616666050576),(584,14362132566),(585,13577312601638340780073),(586,16980517026),(587,15385147560757058314260),(588,12987079838376689066064),(589,12987079847173117673559),(592,8052366696486954209330348005990423),(593,532355022825161518746236805161),(596,107603696185705515870830660),(598,1540282755446136839),(599,16710942744),(600,37480722248663321169739820),(603,1139543212245614780),(608,76473265985273360310304932),(609,14430118095),(610,1135039063399170220),(611,633901471333153050184327233708),(614,63473212927221097213739597996503384068),(615,125909048418501),(620,9297843639466133823521),(621,4686035996358532849689),(622,74962182511230063470780455),(624,16108085454),(626,38388006895683748143300637),(627,10330361346456203501573),(630,1012719580152844824450391343129),(631,923341288241266833),(633,139104328851662),(639,1589839394113216572),(640,136898996650116),(644,122060220710935),(648,136904633532512),(651,107603732989098573951705156),(653,12618689956779578343446),(656,12987070839973862440989),(660,1116972981668618280),(664,881451091072472774498098520085),(670,4612235513113841639501),(672,125908510998661),(673,1153060609606910004),(674,71282427402458384661454701247846359060),(677,309071608233917839066560810585508399901809738808180740),(683,314474553411864064360738177104),(685,16980517089),(693,1751936540138848260),(694,3481897),(695,1769950938648330244),(696,123709756571796),(697,1927609367239819324),(699,1823994134176776196),(700,1842008532686258180),(701,16711139430),(702,262474118076930293647676858374),(703,15385147558008749203476),(704,4686035998007800291353),(705,1121528264047493161),(706,3547445),(707,141303955308640),(708,1724931989905735712),(709,16711974953),(710,16710893622),(711,136353871487108),(712,14429634631),(715,2892057),(717,3514649),(718,3547417),(719,14430101639),(720,76171181644902347901247575),(721,3350811),(722,4612122919274396909628),(725,1333091880732491801),(731,2150098843603716459575852614696964),(732,14020088508101261893661),(734,3547433),(735,106695821116695312054034440),(736,15101288656),(737,1783483730447679532),(738,14942340130748496445506),(739,1819512527466643500),(740,14765711508),(741,120409140994196),(745,71947000835518941093781409164471451652),(747,136904097587406),(748,4686022490508392587311),(751,37783433282871452972195881),(752,2029358043432703172630),(754,3137847),(757,3547447),(758,1387177408666705940),(759,1787984032748314628),(760,792713258406567976),(761,7748194943147648886139772580872236),(762,103367843513969610435272711),(765,252565762797351157964002607108),(769,508966136084504593),(770,3481929),(771,127008022667377),(773,1878068121400131634),(775,14610298737421724516418),(776,128107198849172),(779,131951194325124),(782,1860056471401324566),(784,3449175),(786,3514711),(798,3514721),(799,1008886589873487968),(801,4686022494356817502246),(802,4612194980714175078429),(804,3416421),(805,3449189),(806,3481957),(807,2924897),(811,3449191),(815,33854018585804027250196524),(822,120956547833989),(823,3481969),(829,13134568224770857803817),(832,136354073264332),(833,127008023109785),(842,238047958810646),(850,14942159953224739758086),(859,10537345174),(865,123709823770769),(866,13154549907),(870,1720444885033295959),(876,279807395833728110513388732462),(882,1585335794821341216),(884,16175079629),(892,1026941675414061188),(899,3800484190578979282985),(900,120407060545676),(904,14698602646),(905,1261061223655587857),(906,11363649242107861958661),(910,29319919473851127208026134),(912,15237433991081509568534),(913,8032705751221024314995692940820509),(915,210022760964218),(916,1540287703248216083),(918,30528992813382848521510932),(919,69219342092158518741409940),(920,8486069775291889557529),(921,115465624213973144219402310),(924,936845489248239751),(925,968389382498730134),(926,4685968444013859700768),(927,64987510873690423223910425),(938,2951794321361308139537),(939,1031445275376517253),(940,1040449725517127830),(941,122060556394658),(942,15385147566807593812028),(948,20771337592410081520240228793716146205),(952,1040449725516685447),(958,262469585527588075255755751428),(966,1477242806694608904),(967,1603420021110743107),(968,3579082725450399875080),(969,140752589668509),(971,34155733486812333420478472),(972,1153060607593250978),(976,136349240836228),(980,14647012062339038109700),(985,119996218070701037062397972),(996,138555176222816),(1000,1387212592636117012),(1005,103367843486942513972305945),(1013,125908846616709),(1017,14093884496543895789647),(1024,1540287703718486098),(1025,932334193576419462),(1026,29319919527894322736472084),(1028,210015244755038),(1031,34156213174253781957345348),(1032,28412966809682178847457300),(1033,28412966809682178847457288),(1034,108313439240333),(1035,3383639),(1036,4169428084752600719427),(1038,3383607),(1039,154485075099670),(1041,2029380556482165260308),(1042,3416445),(1043,3121505),(1044,1589839396126687324),(1045,64987510945757363110674457),(1046,30527332525343723378384916),(1047,51509734935509093791522631834990166022),(1048,1720444885033427047),(1049,108203546837467422882455593),(1051,1589840493758832662),(1052,1544804497485127702),(1054,1540300898462031959),(1055,16846127252),(1057,170427993726998),(1058,3383679),(1059,3137917),(1060,37783433354953239218618397),(1062,3121521),(1064,11363757328498918924313),(1065,141303955292256),(1067,141303955308668),(1070,3800484194429417340950),(1071,3210003715043230949396),(1072,1603336998251692068),(1078,8412152194057900466201),(1079,1261090910469521416),(1081,1153060608666992819),(1084,262470492037476332793191841836),(1088,139102315061396),(1089,3416373),(1090,3457034751261902909926668778704163414525231110),(1091,3383655),(1092,61147023387114284271687726732105170990),(1093,139102919516317),(1094,9335052421375286984858),(1096,8818115686514759024688),(1097,9445304991619027361893),(1098,1860056471602651158),(1100,1391681012522254396),(1101,37783433282875301464145940),(1102,14020097521897922011165),(1104,14899929238),(1107,314474553079800149735885086768),(1108,16980582632),(1109,136349710721158),(1110,12987985061900783452168),(1111,3449161),(1112,2892105),(1113,3579082725450534092808),(1114,3579091732649788833800),(1115,4686022485557503213606),(1117,76171182117838041390874820),(1120,37783433354953239219109968),(1121,12987070831176628543513),(1123,37783433305410893599178784),(1125,1387141674270367780),(1126,11990861078954968186946),(1127,10330424401798990340103),(1132,13209264929289064030255),(1136,1585329197751697440),(1137,37783433305411993916112928),(1138,3514697),(1139,3800421122591674408982),(1140,1477224662806372377),(1141,12684902557),(1142,140749300842653),(1143,12987016787982039621649),(1144,1787965337157812228),(1145,1873515038850056200),(1147,84122572824711),(1150,1477242806694625288),(1151,12101573072442370629657),(1152,1711498158918287452),(1155,37783101282034714921107488),(1158,34156213174251582665654304),(1160,4169401060404446363656),(1161,4169401061503958286368),(1163,12618969110134265290759),(1164,194072326152286),(1166,4686022496006084943910),(1167,9150274191577006022788),(1170,29319845686869884097691656),(1171,9335097462319832473764),(1172,12987070831177568067609),(1173,31133049903827740552118294),(1176,1044961022799282309),(1177,1860034479557894166),(1178,1261030437799796758),(1179,10330415389651463372805),(1181,120958896808083),(1182,3800277004653611393031),(1185,2951794321361308139528),(1187,10920927384338228887577),(1191,136905304703072),(1192,14020088513050473963612),(1193,14020088513050473570349),(1194,34155954870293305429254226),(1196,123709823836368),(1197,15101255703),(1199,1661854653530554376),(1202,4686035998008270356512),(1204,136354543149262),(1206,15237506057473788264470),(1208,14899929235),(1210,2040033),(1213,123709756727494),(1215,14430027926),(1216,16712007905),(1217,16980582625),(1218,16711123040),(1219,136349710737557),(1220,15237474527328594223145),(1223,16711950460),(1225,131951932645510),(1228,16174686370),(1230,1153054010859307215),(1234,4685936919365754150934),(1235,99136086663489996751970329),(1240,125909182554260),(1241,140750106149009),(1243,1715941285406056551),(1246,1080981565830127687),(1247,1044962122310688903),(1249,38388006967749041380261936),(1252,1477242804748034056),(1253,14020097521898996146268),(1254,8117414164280441520273),(1257,936845489248206983),(1259,13208332683068834242601),(1264,210015244755054),(1268,12987079838376621506589),(1270,170430141227027),(1271,1117010918779699332),(1274,1724939137335443526),(1276,10330568524684251570196),(1278,14020097521898996146236),(1280,136354408882380),(1281,14765236371),(1282,1612358493171146819),(1288,76170812710020874381303895),(1289,37783101282034714920910880),(1290,3579091739247529984008),(1297,33853833920188962826453008),(1298,1585320401456832529),(1300,1585320401457242144),(1301,8032705751221024315005588545470493),(1303,120960709066900),(1304,120960708026389),(1305,1477224662940590105),(1306,13577366650331427348521),(1309,19949194611138482535448580),(1312,14508622630532926236950536),(1313,14508622630536774728974344),(1315,97314295693328),(1316,210015244632123),(1317,9298167939327006572692),(1318,1085481321462112396),(1319,1085494518219399313),(1320,995374690807808016),(1326,2951785314162053398536),(1328,1026940575902449812),(1329,139104865722574),(1330,1477236207812550661),(1331,3800421130838347137049),(1332,122408425186410819356295234),(1333,119688342092277903713206338),(1337,7464206541842064321420503518871568),(1339,2040049),(1340,1585320401456799761),(1341,999917328869679127),(1350,1076480171736342663),(1353,2072825),(1354,136903559970902),(1356,9445872513900143747292),(1357,1040453574143393927),(1359,126457663250569),(1360,31133418946813199999303688),(1365,1035946125889290374),(1368,1612350795918622799),(1370,34156213124709237045723168),(1371,8117414155483543027825),(1375,9335178527112722612397),(1377,1540284404982276118),(1379,140754200436965),(1380,707149264204210309),(1391,14765711556),(1392,1477242804748099601),(1393,572019280922140680),(1394,1603372184301789285),(1395,1603340847884836900),(1398,14765670533),(1401,9445818456959444811921),(1402,34155733495824480947347476),(1404,1139548160517439645),(1405,2924853),(1406,118211594543254),(1407,1855516035382657044),(1409,14094540948),(1411,120960708747417),(1413,14899929286),(1415,14899929223),(1422,1387141674270367764),(1427,61147003104704680988997221355635703874),(1431,314473646385412920766806753312),(1432,140754468610253),(1434,1135039063399170237),(1438,9445818463007429746864),(1440,1711436585125765173),(1443,16712081637),(1446,15237582615368918556697),(1452,38387896201704658847571993),(1454,2576128491667288936085707345477676),(1459,138003474841748),(1462,4686022490505305563183),(1466,1657386792662081584),(1468,262470492037476332790507159556),(1472,262472305979671133941301526556),(1473,1396163716932083737),(1476,309519165997544756919495245870),(1479,1337625717869289513),(1481,3800484172986658979881),(1482,1477237308465479748),(1483,1391638675888308232),(1484,30527590802285351592599560),(1486,119688342123810798424244268),(1487,61146779985817524438604509915531132972),(1488,1062977070778040357),(1490,14093884498193834369118),(1491,1540300897656692758),(1493,1540282755446136851),(1495,14765711493),(1496,1860056472005361751),(1497,2150190453584401461496005454520324),(1504,11363433064927097757716),(1505,1657386792661942317),(1506,14647106646730057334788),(1507,1477236209624916038),(1510,14647106643980540108804),(1511,1585329197751713884),(1513,123625283051928447866822660),(1517,180326148710470),(1519,210015244501051),(1521,1261089810957910024),(1522,14610330271413866733609),(1523,1711436585126035507),(1530,9335043382286033780881),(1531,46246946893726796719923236),(1535,115465993148859566883962927),(1539,11363649245956488470569),(1540,136349710737540),(1541,1117016417277452433),(1542,84628386433217747979804692),(1543,136354543165644),(1544,1116984526607818884),(1549,13208377720165357772847),(1554,419245490366227133614272204014627229769734),(1557,990895282651848852),(1559,12987016787981905371153),(1562,126458266828934),(1563,9445849982156702089420),(1564,1117024113858846924),(1567,1477234008655208465),(1571,123314344747334449559617602),(1572,18135842811238431282331656),(1577,702591232240721941),(1583,3023159),(1584,66498188942740944655122576),(1588,136349105725449),(1592,1459221261091119108),(1594,990895282651799685),(1595,1139536614974398628),(1598,1130524462682316933),(1600,15089733919008555704326),(1601,125358352932996),(1605,3800421130838347161625),(1606,1265563178176536601),(1607,463918594066292761),(1608,8486204919017993150497),(1609,1585320400316006429),(1612,1044961022799651021),(1617,170436315242518),(1618,572019281996030039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743048 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c37e801d0165 0x1042b487f50ff6 0x121a00ec1530f8e 0x61e1c18a9b033a) (w 0xa642ee859b0f65 0x24f45b681bf9902 0xbec29281870fbe 0x61e11c87e90f3e)) (q (w 0x4620e5c81d04cd 0x208c06083bf103e 0x83e11c83910f52 0x280c3c081870faa) (w 0xfdc20d840114d6 0xf3c3cf87e9078e 0x61e1e986fd0792 0x8561ab85890fe5))) (q (q (w 0x85417d81bf0c1d 0x8e4292893d16da 0x2c20881f0837f 0x74e00581d28433) (w 0x161441281e702e1 0x1fa4404869f0d2e 0x5c611c85250f3e 0x163c243813302b9)) (q (w 0x5c419a81a907fa 0x10fc11884e31406 0x149410c87df16da 0x12d41ba83328267) (w 0x1aec0998a01099e 0x8643ef81bf02ca 0x183a099c79f0fd2 0x1ea408c415d841e)))) (q (q (q (w 0x170c0dfc3bf02e3 0x85c0968bdf026e 0x16742c28825108a 0x109432086370c6a) (w 0x14941c8815d06ae 0x23ac63a41e78472 0x7c210cc00b041f 0x121c0498073091e)) (q (w 0x59435d82191406 0x1fa409987d503ce 0x2732049c00b0f3e 0x24c3c04133851e) (w 0xf1c0c387fb0f8e 0xf4c37e83c9079e 0x1e02049c7c70ff6 0x17b415588790382))) (q (q (w 0x16542c98883103a 0x1bc01e8c810236 0x1e7c17d80e5090e 0x1e020c3ca030fd2) (w 0x1f543cf87e902ba 0xf1c20d8401030e 0xf4c37e83c9079e 0x14940da88b6830f)) (q (w 0x104c54d41e78472 0x5a121c383016e 0x5e00583750112 0x90c3ef81e70f01) (w 0x79e50184868113 0x22d2044c0e50112 0x5741ab871d14f6 0x83c35d40e580de))))) (q (q (q (q (w 0x1e7c3f480e502ca 0x2c04487d50706 0x7e43c040e58f02 0x3942438a9b0fbe) (w 0x2243ea84e30706 0xf241e986fd030e 0x108a072c3c7079e 0x10a0aec413082a)) (q (w 0x5c35d806902ca 0x394500815d090e 0x2243ea879f0fd2 0x1bf400e8093030e) (w 0x1b7402087fb07a6 0x280c0a983c70f8e 0x1fec1e986fd078e 0x760a987c70082))) (q (q (w 0x10602c814718d1 0x760a9801d0ff9 0x10e204840d01c1 0xe0c1cb80531325) (w 0x562b3801480a7 0x103c00583c70eb5 0x2c3ad401d803a 0x2bb40e881ec80d3)) (q (w 0xf1c044c383072e 0x1ff2070c01d0127 0x1e043fa87df005e 0xe0c1cb8aed0862) (w 0x396070801d078e 0xe541ee80ff15f9 0x2a64286852f15da 0x1e0207fc55d078e)))) (q (q (q (w 0xadc3ef84370e5a 0x2bb41ca80bd0862 0x741e38383072e 0x39404980ff0faa) (w 0x1bf2049c01d0ff6 0x1f1c04983d3160e 0x2c72049c01d078e 0x10c43ef87810156)) (q (w 0xa0407080bd01be 0x24c00e80dd0ff6 0x24e1e38383072e 0x24c37e83c7160d) (w 0x7600e802d003a 0xadc1fb82c91225 0xe5404a83ad075e 0x1b7437e81610706))) (q (q (w 0x2382049c7c70fea 0xf5453940958c6e 0x196c46c859d1492 0x19042f486730d3a) (w 0x132c4708545156a 0x1fa41b180c702c2 0x1f7c00e87fd0f3e 0x1b7437e87810fea)) (q (w 0x3b439d40dd8f8e 0x58400e8363033e 0x13cc16d8383018e 0x1bf43e380dd0fea) (w 0x252049c0930dba 0xa0406381610afe 0x7437e80930ff6 0x24e3fa87c70dba)))))) (q (q (q (q (q (w 0x59461785bf0f21 0xd8c01b86bb18d2 0x1f1c1f987f5003a 0xc9201bc0930dba) (w 0x100443c8831108e 0x23c06784a707f6 0x1fa400e8111045a 0x14943fa8b6d0f3e)) (q (w 0x24dc0b840958fbe 0x85c09b85c3077e 0x18d413c827f0b3a 0xd8c47088c70c82) (w 0x8640f340dd8a4a 0x163c03c848e81c3 0xb6c04b83b303e2 0x3841f883d71402))) (q (q (w 0x2c1c186bb00ae 0x3940b280dc81cb 0x1fd43cf87e9003a 0x1fec04980950dba) (w 0x2e7a01bc7c7006e 0xdc3fe409382ee 0x1f442a440378f02 0x10545008a630972)) (q (w 0xd6453140958aba 0x208c17684bb01da 0x15142ee809503e2 0x584118879f0fd2) (w 0x1bf4063855d0472 0x298a04ac00b0706 0x75423d84b3167a 0x1ff206ec55d0462)))) (q (q (q (w 0x112c3fe4095812a 0x8e437e80950ff6 0xdc36e87c70f02 0x2541e28036812b) (w 0x226458e40e58016 0x8e4250882281ff 0xfc41f0800c8223 0x31a41b28924826f)) (q (w 0x5c07041478d76 0x284284401787e2 0x5c50081f11046 0x2c118801d028e) (w 0x341f080e08143 0x21c52685f101c3 0x59435d801703e2 0x25400582310142))) (q (q (w 0x28636e87c7006e 0x293c02b801701c1 0x1b7400e814700af 0x2843e38037012a) (w 0x15e02b86ba81c3 0x1f1c04a80e102ca 0x28601b80a10dba 0x38613c827f0b85)) (q (w 0x238c463835d14d5 0x2db449e88f101c2 0x3820a3c5250472 0x85c38981538f52) (w 0x109c32086350b3a 0x5762928365118e 0x740a387df00ae 0x15e3fe879f0fd2))))) (q (q (q (q (w 0x172c0438a4d0d01 0x1aec00b88eb03e2 0x324060805702ca 0x1f1c36e80a1017a) (w 0x3943fd80370462 0x5e3c0800b012a 0x1bf40b080c7085d 0x5c3e386dd003a)) (q (w 0x28c43c840378fea 0x15e1b1806f085e 0x56c54d802f0fbd 0x1e0400581f10266) (w 0x15c0b286bb156e 0x1b7400e829307e6 0x15e00b83830f8e 0x16ac11585ef17c9))) (q (q (w 0x16f441288af1426 0x18dc31c82790496 0x1e4446380c90c82 0x1bc3f4842f11c2) (w 0x59404d409586c6 0x1fec2b48525012a 0x5c00e87fd00ae 0x1b743e380370fea)) (q (w 0x12543fd40378016 0x1bc08d8595092e 0x1f1c0b08037002e 0x1bf400586dd018e) (w 0x14dc37283a080af 0x15b432082ab0bda 0x16642ce8883104a 0x46c1fd84010b2a)))) (q (q (q (w 0x256292806f100a 0x1e0204dc00b1365 0x3bc44240a19086 0x1e04050823901e6) (w 0x28636e879f0fd2 0x149400e80ff0f01 0x5ec07e40e58ffa 0x1e0411c825103e2)) (q (w 0x209429b849d0016 0x1ff4292801d1106 0x153a077c0e504ea 0x2840e080ab0cbe) (w 0x18dc34b82d90f02 0x9e413f80ef0bc6 0x2540b286bb01ca 0x1e7c3f487fd0a4a))) (q (q (w 0x15c0ba87fb09c6 0x1b743e38017006e 0xf840f340a1803a 0x293c05b82430352) (w 0x251c10b85b281df 0x30406485b70b86 0x9e41128b9881fb 0x23c42e780fd03d2)) (q (w 0x3bc3ea845d074e 0x51c2ef86bb0fbe 0x1fa400e823902ba 0x30406484e30f3e) (w 0xf143fd852500de 0x3f63c0800b0ffa 0x15b41928a2303ad 0x2db42f185e7104a))))))) (q (q (q (q (q (q (w 0x8e42ef81b5040a 0x1a4419241338a4a 0x60c23285d30b6e 0x4cc3ef80ef0faa) (w 0x1fa400e82390bbe 0x149403784e30f3e 0x1aec3fe83c50ff6 0x59408687810016)) (q (w 0x1f1c06080c901fa 0x5c36e80570142 0x31c0724017806e 0x5b43fd82810dba) (w 0x14a01bc6fd002e 0x1ea442140538086 0x3fc10b871501c2 0x14943cf87e90472))) (q (q (w 0x1a442c285eb0d0a 0x1b7402987d51396 0x743fa801707d2 0xe745d78c8280af) (w 0x1e0402b80bd12b2 0xfa40b687fb00a6 0xde3fe8037002e 0x23b2029c00b03e1)) (q (w 0x2c1a240578016 0x39600588ea8143 0xbe2077c00b0609 0x2c5fa40fd8016) (w 0x576005879882b7 0x220b8c00b03f5 0x2c4cc40098016 0x61e005880282ef)))) (q (q (q (w 0xcba0acc00b02b1 0x2c17541a98016 0x79e005832883ab 0xda005c00b0425) (w 0x11200bc017002a 0x2240e884f3030e 0x257c5ba4037802e 0x142044c4cb036a)) (q (w 0xe0c57e871109e6 0x121a028c0170206 0x2bb421840098012 0x1c44279818794c2) (w 0x746081838315fa 0x197410e85851849 0x20cc5c98b8f00be 0x17e11c818303ba))) (q (q (w 0x1fa402f81d10fbd 0x1f543fa80170f3e 0x6da028c0510f02 0x1ff202fc1c118be) (w 0xde37e803700a2 0x49402280d100f5 0x14600b80458206 0x211430388310fbd)) (q (w 0x1fec37e889d0d0a 0x15020dbc0170f8e 0x6dc3fe40df81be 0x77a01bc7f5006e) (w 0x9c400b41b7845e 0x7060668037806e 0x47c4f783f5153d 0x2f406f8b03072e))))) (q (q (q (q (w 0x1140ee8b1d0faa 0x227434885850206 0xe0c0e087fb0502 0x1e043e386fd002e) (w 0x61a022c7fd0fbe 0x2dc341838314c6 0x157401b8017055a 0x37c004411f806e)) (q (w 0x261c18771016e 0x1f540c180990ff9 0xdc37e80170012 0x47c3fd82390f8e) (w 0x543c0804500a2 0x8840444009806e 0x2b243d0403780da 0x2bf419e404591ee))) (q (q (w 0x42c38883830696 0x2600b81030012 0x14a00bca490b8d 0x15e02b8051844e) (w 0x257a04cc2810201 0x37e249821d0362 0x40e0d8821103ad 0x130c02782a7080d)) (q (w 0xeac00585d70d6a 0x18f410d83f7185e 0x1a3c4e188c10dea 0x14944e5849f0132) (w 0x1f843e683630706 0x26600187dd0fc6 0x101c00783d701d5 0xb241fb80070e66)))) (q (q (q (w 0x2bf4450838b186a 0x3b4443884512fe 0xc470819f0c6a 0xd8c1c181051526) (w 0x101c1bc80a481d7 0x175c4b884c3009e 0x41400183ab0016 0x1bca005c22f0706)) (q (w 0x1afa027c701041a 0x3a052c6b3041a 0xfdc20a80cf07ae 0x2a4c02780a50016) (w 0xff2007c363020a 0x105420983d71406 0x1bfc027c22f0016 0x5940078a9309b2))) (q (q (w 0x3ae075800f82c2 0x3fc2ec811101c1 0x1dfc29287e50f36 0x1fdc3fc81050fa6) (w 0x1ae207fca9301d6 0x5840b286fb009e 0x88a027c0eb01fe 0x173c55a8bc30422)) (q (w 0x1e3c254856f0996 0x192444388450cde 0x18d431d805d00d6 0x3c21387910c6e) (w 0xadc06480c106c6 0x26402780bd0732 0xc5498383020a 0x3040a3877e801f)))))) (q (q (q (q (q (w 0x1763f2879b0192 0x59435c84150015 0x1fdc37d83c100ba 0x2f4063800f0ff2) (w 0x2a4c04c8383009e 0x2e004801d020a 0x1b6c37082d70dbd 0x2a4c082800b0daa)) (q (w 0x24a005c0090006 0x1924412866f0256 0x18dc31d827904fe 0x10dc1b188e1120e) (w 0x13420f400f893e 0x1674302864111fe 0x3ba026c3630b32 0x1764b8804f8b3e))) (q (q (w 0x107a035c4831151 0xb241fb88ff1162 0x24e1b1897f1142 0xfdc58781070a01) (w 0x15041cc82b7142a 0x24c0768117017a 0xe0c1b1806f009a 0x13443780928133)) (q (w 0x29435a404d80de 0xfdc58580a314a2 0xc401a8007142a 0xe642e48407056e) (w 0x1cfc05e80c702ca 0xd8c1c18099009a 0x54a018c06f0006 0x2c745b681330882)))) (q (q (q (w 0x149403782390156 0x1f7404a81650efe 0x24e3f2879b0006 0x1bec267805d07ad) (w 0x31c2a083990b92 0x1fe41c18093017a 0x2a4c018858b0fee 0xc01786d48063)) (q (w 0xc436d86e10d96 0x2e004801d0016 0x23a017ca930011 0x132c24f89cb05ce) (w 0x1efc3e587bd0063 0x1f24082800312ea 0x74005802f129e 0x264c2a0402f8012))) (q (q (w 0x2c3c37889710c7e 0x8e4055807510a2 0x1f243ba80030f7e 0x1594031405d9526) (w 0x10c1f2800c80c7 0x240318043881a 0x28142c2823a80c7 0x226c32a869102fa)) (q (w 0x1d6292857f0a76 0x2c02e826f00c5 0x214a02ec02f0012 0x1f143e587bd0062) (w 0x14642b280030f7e 0x2c00e805d0906 0x1760048003005e 0x1a442f582050d95))))) (q (q (q (q (w 0x1f2414085250a76 0xfa41f380ed0d82 0x1b4402180691142 0x1f22021c0030daa) (w 0x10c36982850062 0x1b6c36886e104de 0x2c00e805d0daa 0xb40048003005e)) (q (w 0x27d45d2400b8012 0xebc1d682c907ee 0x71c0f2401d8996 0x29dc004402f83c2) (w 0x15b44a340098016 0xaf40fb85991766 0x3124521811b105a 0x2e037818305e6))) (q (q (w 0x1e0400485810f6d 0x32943ef80f10ff6 0x243db87fd0fea 0x2f6c5c040438dba) (w 0x10142ea85ff10a2 0xb3c22c896d076a 0x1fa43cf87df0996 0x243db80f70472)) (q (w 0x18e063885e80bb 0x1561a384e100a9 0x1d72031c28100c5 0x102c30086490a62) (w 0x3dc35d8c691392 0x24e24f80090f6e 0x2565c084030399 0x18c07b80930632)))) (q (q (q (w 0x1e7c3f480090f6e 0x243db8c6915c6 0x2a341a184688127 0xbfc64c830706f6) (w 0x164c5f140998876 0xfdc60784850912 0x3dc63480990856 0x2663f580390c2e)) (q (w 0x8bc04280550b81 0x11c430b81c30132 0x1fac02e80390876 0x1fec03186fd078e) (w 0x1fd43fe87c702da 0xfb201cc0090f6e 0x21434080d50262 0xc041c286f880bb))) (q (q (w 0x8bc10c86c300ba 0x18c37e83c70126 0x1fd43e3816d0ff6 0xe43ea80090f6e) (w 0xe63fe80430dba 0x1aec634815f0225 0xe601c87808087 0x5b43ef8ca50f8d)) (q (w 0x17600487b701e2 0xf4c2b480b30df9 0x1743fd841707fe 0x243fa87b70ffa) (w 0x20945a080b0810b 0x182430085ff0b0a 0xc7418c831511d2 0x2b8c07b8063012a)))))))) (q (q (q (q (q (q (q (w 0x1fd43fe878100de 0x1e7c3f480090f6e 0x1ff402e87fb010a 0xe636e80390fea) (w 0x21618c8315101d 0x149416a840502dd 0x2e0c2f289e08127 0x21618e8084812b)) (q (w 0x1ff43fa805d0ff5 0x1edc5c1878080bb 0x1b7434885eb0012 0x1ff402e85250a76) (w 0x2543c040998072 0x1ff426980090f6e 0x6bc2f040a38fea 0x2d72052c21d01ee))) (q (q (w 0x1edc3f4879f0146 0x1e02051c0090ffa 0x1ff429287b716b2 0x252051c0a30012) (w 0x9fc13c8b5d09a6 0x9fc13c80a2812b 0x28e04c805d0dba 0x2b42be803d1325)) (q (w 0x8e407b821704d2 0x1fa423888bb0f02 0x149429980090f6e 0xfa413f82790ffa) (w 0x1f7c21d82810dfa 0xf40588780807b 0x1a1418882790fd2 0x1f1c34885850bd6)))) (q (q (q (w 0x14dc347863d0936 0x1fd43fe8525094a 0xe436e80090f6e 0x19ec16f403d80ba) (w 0xae44e18bff15c2 0x192c337803d0faa 0x1a2c3468845115e 0x12941af85370d0a)) (q (w 0x1fd401c87e90146 0x9e436e87fd0a4a 0xf602e809904fe 0x26629289b70a75) (w 0x2545c4835f011d 0x1014201852516da 0x116404c878104f2 0x243db87e90f3e))) (q (q (w 0x17401c803d0dba 0x120201cc7f50ffa 0x20443db403d8876 0xffc3fe405d8012) (w 0x31c0b0805d011f 0x5b40ba87c70dfa 0xe436e80090f6e 0x189434e880880bb)) (q (w 0x1743fd83ff0a36 0x243db87df059e 0x1fec03186fc8133 0x28e00487b70dba) (w 0x2ae08b89330b25 0x2b617e836b186d 0xe41f583f70851 0x31f41c440b18a4a))))) (q (q (q (q (w 0x303c340817f0e12 0x2ac05e80b106e2 0x1edc36e82cf18d2 0x159c1f480ad0012) (w 0xddc05840ad8072 0x1f7c05183e9015a 0x1e0401c87fd0ff6 0xb3c02e80990f8e)) (q (w 0x1ff400487b70fbe 0x1046078af280bb 0x165c53c404198d2 0x16043fe40998e26) (w 0x3c43fd86dd0f02 0x28e02e80090f6e 0x31a424e837709f5 0x8e401c81790172))) (q (q (w 0x4b42be40ad8dba 0x220c41282170bda 0x45c16885950b26 0xfa402080ab086a) (w 0x1edc3f480ad0dfa 0x1e0411c80090ace 0xe411885250dba 0x3c43fd845708ea)) (q (w 0x10600480390f6e 0x5e4055c1d30df9 0x1e0411c803900de 0x31c05540ad8dba) (w 0x2ae01c85670dba 0x2b405580410ff9 0x243db80f10ff6 0x28c3e380390ace)))) (q (q (q (w 0xc5c1b9403980ba 0x209440b86050c82 0x164c2cc859d1106 0x3dc3c040418b2a) (w 0x1edc36e803900bb 0x211436640398012 0x2cc461c40a38b26 0x2ae15684f509f6)) (q (w 0x2b6212861d0c69 0x243db87fd07fe 0x249c02940b186c6 0xaa2059c4710876) (w 0x5ec05987d50316 0x1fd400487b70fd2 0x2c605887f48167 0x8e4238848515fd))) (q (q (w 0x140c059831a8173 0x2e9c1d28bdf09a6 0x205c42283b90c9a 0x1f5412785d50bb6) (w 0x32943ef879f0172 0xb2c11c87f50ffa 0x3182059c0090f6e 0x1aec1cd86fd0102)) (q (w 0x1f41e38141070e 0x18d408e849b00f6 0x10ec2428c09032e 0x1fec01c8471033a) (w 0x243db8ca50fbe 0x2bec4654081817a 0x63c2be818b0312 0x2f7c26986d90a06)))))) (q (q (q (q (q (w 0x1c845d383a51756 0x2e640b88450772 0x191c12680230105 0x2043ea80b90baa) (w 0x1e7c16582d10166 0x32943fd808f0fd2 0x1fd400487b70ffa 0x20e41d440238472)) (q (w 0x1edc3fe808f0046 0x8e05887810012 0x1c845d58bdf0b6d 0x60457f8817108a) (w 0x2061ff823902fa 0x20412a81cb0ba9 0x56c37e40818472 0x126c35d83c70282))) (q (q (w 0x17fc31a86690392 0x20e0e580bd0b66 0x78c60384850ba9 0x8e404140b38faa) (w 0x243db87fb0102 0xffc059879f0fd2 0x8e447387df0fea 0x2c43fe80090f6e)) (q (w 0x49a011c7810046 0x8a040c125130e 0x2f3a011c7fb019a 0x20e1e9889d104e) (w 0x15a404180570df9 0x243db853307fe 0x2c63fe87f5082e 0xe6c0a7828f1029)))) (q (q (q (w 0x2ce09883871276 0x2e64a9884d1469 0x1edc3fe82b10f01 0x14a011c0230012) (w 0x30621d8471032e 0x1f403888ab0239 0x211426984cc80e3 0x18dc31a873d0052)) (q (w 0x1c435d88ef02c6 0x1bf4028805303e6 0xd8c04787e90f3e 0x3043ea80fb01f2) (w 0x1fd43fe8ca50fbe 0x105c07687fb0f6e 0x472064c0090072 0x36c49d80d580f6))) (q (q (w 0xe4064829307e6 0x3343c087fb01da 0x2552064c0230ff6 0x3ae1b1841f09fe) (w 0x47403d807d0165 0xf1c1e986fd01b6 0xa2435d407b8072 0x18f420f8365049e)) (q (w 0x14ec348868f0b0a 0x8e43fe83ff0a4a 0x32403d80090f6e 0x1e0401180ed0072) (w 0x1274638860280fb 0xb142b584c10bee 0x232019c01b0066 0x12c2059c4bd097e))))) (q (q (q (q (w 0x7cc300831d04e6 0xadc40a878d0c06 0xcc0598af916ce 0x1aec03680010faa) (w 0x17c07d80f90f3e 0x544094815500fa 0xe43db802301b6 0x1fec00483f30526)) (q (w 0x2bc13986968167 0xbec43c85a31012 0x2bc25288a6815f 0x1694036822115c6) (w 0x2b8a036c36307fe 0x169c057856f00ce 0x109424c8167079e 0xffc1b180fb01f2))) (q (q (w 0x169405c806d1232 0xffc292805f0106 0x2f7c417406d86c6 0x17ac2c288451196) (w 0x32629d86910d0a 0x3be4658bdf02d1 0x9542ea88450aa1 0x183c5e681810196)) (q (w 0x3c61ff83d10796 0x36c059893b0089 0x8c3fd80ed0526 0x232a059c3c70072) (w 0x2b8c1db85d5039e 0x2e5c5e040ff8676 0x19c0c080cb043e 0x17142968bcd0b8e)))) (q (q (q (w 0xf2c07f80f10c1e 0x1e7c05986fd07a2 0x243db80230fd2 0x3ba059c07d00be) (w 0x18d42f58585108a 0x17c0598bcf0c82 0x3e403e87e907fe 0x1ff400487b70046)) (q (w 0x1ff2059c7810fea 0x42c3f4879f00da 0x1fd403e80230072 0x1e0405980090f6e) (w 0x6bc19a80ae80db 0x39445b81f30116 0xf4c37e80db00a6 0x1e7c1e383c9079e))) (q (q (w 0x14941ff82390fd2 0x1ff401c80cd0ff6 0x149406480090f6e 0x1fa43cf87fd07fe) (w 0x3343fd80fb01f2 0x1b43c080090f6e 0x20da011c07d0046 0xcc35d406d87fe)) (q (w 0x1f541e3879f01b2 0xcc00086ba8067 0xe406d815501b2 0xce1e3802304ea) (w 0x285447e82bb0671 0xcfc2e3857700ce 0x22bc3378bdf03fe 0x18d431c863b108a))))))) (q (q (q (q (q (q (w 0x17c1b183ff0936 0xbba02fc0fb01f2 0x9441658357004a 0x22bc43c80670302) (w 0x1a640d784630b0a 0x202445b80f90d3e 0x1e7c1e483cf039a 0x149411c83ff0fd2)) (q (w 0x1edc3fe827f04f2 0xac43fe40678012 0x1264048855080fb 0x6f2045c3ff06ca) (w 0x9f40a183d10796 0x2be1b183ff04ee 0x67401a8b670661 0x302406a403582aa))) (q (q (w 0xd401c80db1276 0x2bc37e803581b6 0xe43f4879f078e 0x32943ef802304ea) (w 0x1ff400487b70fea 0x2444a87b68167 0x154c5e68b9c8193 0x14403886bb0052)) (q (w 0x2f7c3f4879f0dfa 0x3040ff87d507fe 0x211431b80c901da 0x105c65287df0c6a) (w 0x19bc01183630072 0x1fd4059849b0c76 0xa600487b70ffa 0xe401483f30069)))) (q (q (q (w 0x32943ef802304ea 0x1ff400487b70fea 0xa405887fa8053 0xf1c615807a8053) (w 0x36c2e580a90932 0x1a7431e82810dfa 0x8c13a80391012 0xa406687fb07fe)) (q (w 0x1e0400487b70ffa 0xc7430186ba8053 0xe6c1ec8045056e 0xcc1be82cb1812) (w 0x12b456183a50752 0x1fec1ff88391756 0x2bc37e893b01b6 0xa401c879f0fd2))) (q (q (w 0x1edc0118275078e 0x11aa01ac7fd0012 0x43ea843b1122 0x1fc02580490442) (w 0x11408e80330d76 0xd407680f901f6 0x2bc37e80db1276 0x9d43f4879f078e)) (q (w 0xa401c83ff0046 0x243db8ca50fbe 0x1b2000c7fb0ffa 0x1e7c000849b00be) (w 0x243db80230fd2 0x20da000c0290ffa 0x4033849b00be 0x8c3f4879f0fea))))) (q (q (q (q (w 0x1edc3fe802907fe 0x22c35d40018012 0x1fec292893b008a 0x14a019c0db019a) (w 0x8d45268035810e 0x4dc04586bb008b 0x1bf403e80ed0066 0x1fec292828100ce)) (q (w 0x9d401c8001019a 0x243db87fd0046 0xaba000c7810052 0x1dc48f402381a2) (w 0x48c01181208053 0x8e01c81b31812 0x20740c089ed0a95 0x2c7411085d517ee))) (q (q (w 0xa432282810d76 0x1adc05e80d10dfa 0x1fa43cf80810242 0xe401180090f6e) (w 0x43e3816d0ff6 0xa63fe87f50f02 0x232c58e80c30a95 0x1a4434285eb0b0a)) (q (w 0x1f5423783c70a76 0x1fa43cf82810c8a 0x149401180090f6e 0x202011c0390036) (w 0x8c37e83e90cda 0x1f1c0b687fb0072 0xe43c08c090002 0x8e01487f50ffa)))) (q (q (q (w 0x159c3748c0f0021 0x601180010f8e 0x1312008c16d0ff5 0x8e0f2844f044e) (w 0xa614083d3118d 0xc25780f70ef1 0x1bd465287008067 0x329435840398df6)) (q (w 0x1abc35c86b50d7e 0x1eec04186ee8093 0x3ac3fc405f8f6a 0xa041e984e50fc6) (w 0xc004805f0072 0xd8c014405f8002 0xa629287b50dde 0x1ee2033ca930001))) (q (q (w 0x1fda014c7bb0052 0xc1ff805f1422 0x17e00480290002 0x24443ec806f0209) (w 0x1ffc16783d3001e 0x1b843f187a70ff2 0x24014803900be 0xa2007c0010006)) (q (w 0xa637786cf02c2 0x1b82007c067001d 0x324436d805f994a 0xa401c800f02c2) (w 0x19c00080030012 0x1f240318774801f 0x3c16087ab0de2 0x3e000800900ce)))))) (q (q (q (q (q (w 0x3e007802d0001 0x23ca014c02d0db5 0x584063806f092e 0x19e01686e080c7) (w 0x1b7a036c02d0dad 0xb43694071805a 0x1c6549807080ef 0x42b2851d0001)) (q (w 0x1f64c187c880f7 0x1b3a007c07b001d 0x4143d6407b8612 0x2062ac805680ff) (w 0x572041c0030fc2 0x1f24429829307e6 0x15a043ca95194a 0x3c041808710ae))) (q (q (w 0x572041c0090002 0x1f8414983f30ab2 0x21e000800f0006 0x1dd4045cca50f09) (w 0x20c0048a95191e 0x19a041c0870002 0x20c16080a9994a 0x240008a95010e)) (q (w 0x204647877e8107 0x20c3ee80290fee 0x454a800f0006 0x206000898f0012) (w 0x1ebc040820d00fd 0x1eec00480010006 0x1fe00487ab0012 0x1efc041c5810ef1)))) (q (q (q (w 0x20403f80010006 0x841a788cc810f 0x132c2928b9509d6 0x11642028403059e) (w 0x8633485ff0d0a 0xd7c04a8b810a75 0x14940b586850042 0x1dd422c84050806)) (q (w 0x21c652878b0f82 0x20403f800f0272 0x21e0b287548043 0x8bc0ef8a0306f1) (w 0x256001801f0092 0xde416389930d89 0x77c23e807300f2 0x1241f8822f03c2))) (q (q (w 0x6b40438095003e 0x3dc00182cf1256 0x15ec004823906c6 0x1fc000800f0042) (w 0x12401087848093 0x1242c380568093 0x3e000800f0042 0x2043bf85810ff1)) (q (w 0x3c3e280090f6a 0x23841e48340801f 0x18f447f88ad0236 0x176c2ee86050b36) (w 0xa8c3b9402180de 0x1ec400187af0042 0x2400080810f0e 0xd0445788fe8043))))) (q (q (q (q (w 0x9e419280750d16 0x106c1fd840110f2 0x2e4116806f01be 0x33a024c3630a4a) (w 0x843dd8049022a 0x1ebc3d887870102 0x241b180010006 0xcc15887788043)) (q (w 0x4040857b0006 0x110407a88f08093 0x2e2429b8be7054a 0xd6c20d83250b86) (w 0x7ba039c2a107f2 0x1cc40c8bcf079e 0x18ec3948061146a 0x209440b83a30ce6))) (q (q (w 0x2394302859d0b0a 0x37c30486010bfe 0xb3c1b1806f11fe 0x3c01080810092) (w 0x1efc64787748043 0x2401087ab0006 0x22ca010c00f0002 0x311a024c3cf06ba)) (q (w 0x1bc550820909da 0x1f74645877e80c3 0xc3ee89bd0006 0x8400487b50002) (w 0x17c36a400f801e 0x3c160807b0006 0x401680010012 0x25d4000800f0052)))) (q (q (q (w 0x422a800f8002 0x17e20082148043 0x2454a80630169 0x1eaa031c001001e) (w 0x4004806312ea 0x18742c940638042 0x840008033126a 0xea039c06307fe)) (q (w 0x2c1e387770516 0x4150800f100a 0x18c0108c8f0ef6 0x2c0ba8c528017) (w 0xc0d28073191e 0xffc010800f0002 0x104030400b80c6 0x323c167805f0ef6))) (q (q (w 0x84005852500e6 0x2e03183ff0542 0x1baa01dc1751921 0x42c01d8c8f02ea) (w 0x20c0d2403b82c2 0x18c007800b0076 0x10601080010006 0xd5420e890109ed)) (q (w 0x188c41286051466 0x107429d40618c3e 0x161430286911466 0x1102039c24f0bb6) (w 0x3844788bb10baa 0xea4283810d00e6 0x1842fa88010e52 0x291c26484d70ac6))))))))) (q (q (q (q (q (q (q (q (w 0x323c167848b0ef6 0xec0d285250082 0x4001800b02ca 0xa84010800f09c6) (w 0x1efa005c06307fe 0x3c00080030ab6 0x323c4c187748077 0x8403180010076)) (q (w 0x10f41bf87928077 0x158411c81790dea 0x3c3df87790066 0x2c01d81a500de) (w 0x84000800300c6 0xdfc4ce800c8067 0x323c3ba843d05c6 0x3c2b180630042))) (q (q (w 0x2e00580330002 0x2019c07d0ee9 0x1baa01dc00b0af6 0x323c3c240418352) (w 0x2c01080630076 0x438384ae8017 0x1b2c004800b00f6 0x2b1c03b40098016)) (q (w 0x400785630012 0x84000802d0016 0xa840b085448003 0x1344200854c8013) (w 0x194013878c8017 0x861488052801f 0xfdc54d402d8136 0x18620a82dc8077)))) (q (q (q (w 0x4bc3078bc505e1 0x19654d848680c7 0x1712039c3bf1455 0x324c4f48a691452) (w 0x1de1f783de80eb 0xf743ab84cf0605 0x13bc00640798706 0xa5c57c407d8b96)) (q (w 0x40a4407f8002 0x20e1c780528103 0x26fc24340878002 0xcac59a802306c2) (w 0x11c401e819d08a2 0x256000819b0876 0xa5c14f851504c1 0x19204dc00101ce))) (q (q (w 0x1961c182c5099e 0x121c03bc59f00ed 0x2be00080d701d2 0x2c61f9883f00fd) (w 0x96c2878abf00a5 0x2ce000819b051a 0x1bfc17480e70699 0x147c3fb882b02c2)) (q (w 0x20436f8383168e 0x43fd81050f92 0x2e60748540816b 0xa3413180af0165) (w 0x2be05a80010336 0x142c19081a100a5 0x157425b854310e6 0x2ce000828d0966))))) (q (q (q (q (w 0x5a060c001061d 0x116c2d986a5108a 0x28041d940178536 0x144c0b98c770212) (w 0x2c9a061c0010706 0x241fd83d10ce6 0x98405e8af50f2e 0x5c0bd83810186)) (q (w 0x117c16482cd05a6 0x10fc04481b5043e 0x11fc3cf87e9051a 0x1bc1b180df0996) (w 0x1fd43ef80c10dfa 0x1b740b687c70166 0x405a80af0102 0x1bf41228052802f))) (q (q (w 0xdc0b0821b0d76 0x1bc3ef80170112 0x1e043fa816d0f8e 0x2bc04086dd0166) (w 0x14a00bc001016a 0xa341c08065048e 0xb9201bc0010876 0x4d4032408994c6)) (q (w 0x2245178413111a 0x68c2c7875914c6 0xde0008383006e 0x3a457a803b0f41) (w 0xe0c01b80bd01ae 0x5b43e380b30fea 0x222c03c40378002 0xfcc073836901a6)))) (q (q (q (w 0x5c01b81610dfa 0x20436e816d0f8e 0x1ff400080b5015e 0x2c200bc0b51526) (w 0xe7201bc00101ce 0xa5c440807f04ae 0xee00083f301ce 0x1674320808f0849)) (q (w 0x2f41b18161181a 0x98c3fa87810dfa 0xa340cd80dd0136 0x1e6000816d0f8e) (w 0xc8440280bd0c21 0x142c28683ff02c2 0x2ac1e387fd0dfa 0x12dc01b854310e6))) (q (q (w 0xa34259855d02ee 0xde000816d0f8e 0xfcc073883f0075 0x17438e403b8002) (w 0x1ff402ec36307fe 0x1fd401d86fd02c2 0x5b43e38079006e 0x20436e87fb0f6e)) (q (w 0x2d1c2d04037802e 0xc3e487e10ffe 0x5e00b8037152a 0x5e00b8a93006d) (w 0x205c409863500e5 0x1f943bf87db01ee 0x11cc1508459059e 0x18d201bc3ff02c2)))))) (q (q (q (q (q (w 0x1f741b18425169a 0xe40b080370ef2 0x40f3403787fe 0xee0a486dc8073) (w 0x1ce11b817b04c1 0x1f203cc20b0175 0xea03ec001007e 0x68c498403b8002)) (q (w 0x6bc143407f8002 0x15e2044c26b04ce 0x97a047c2fb018a 0xd4204dc20b01ae) (w 0x405c40ab8002 0x11ec118802e815f 0x2c600080870336 0x20c43fe40b38fea))) (q (q (w 0x1f7c4618635108a 0xd8c05580950dfa 0x14cc3e380b309c6 0x40cd803b002e) (w 0x14ec0a28538816b 0x8fc12d8ab104ea 0x195c13382370a0a 0x1a640dc85eb104a)) (q (w 0x20c4321869f0d2e 0x1ff429284cb12b6 0x2cc27180950fbe 0x1edc05a81eb0dfa) (w 0x66c15080170a66 0x404d40958002 0x79460881e08137 0x26c23d8231064e)))) (q (q (q (w 0x2972059c0010336 0x1640db40b586ce 0x164c2ff81190026 0xb3c53381ad1266) (w 0x8a009c0f70fbe 0x11440b9832b137e 0x14cc21d8471007a 0x40cd809b002e)) (q (w 0x8bc29481de8047 0x57c53386bb035a 0x8c3ef8013059e 0x2cc04d86fd0fea) (w 0xec0cd80950156 0xd40aa40138002 0x4073803f07d2 0x13bc0a581588047))) (q (q (w 0xbd435d8355046a 0x944728487187e 0x43c51d85bb0036 0x7ac3e3806f0542) (w 0x39c2e580d3036a 0x407986fd007e 0x207411b82648037 0x46c0bd859304c2)) (q (w 0x40da806f08b6 0x1aec022807c806b 0x6c01a8165007b 0x7ac3e3803f01ce) (w 0xa6a00dc0010dfa 0x20742b6826900e6 0x40da85930b32 0xd4389803c806b))))) (q (q (q (q (w 0x7ac3e380e70036 0x6e00086fd007e 0x10fc00d80870fbd 0x118200dc03b0026) (w 0x4c00b87fd036a 0x53201ac01b0fea 0x163c191825302ae 0x19415981370eb2)) (q (w 0x39c1c1853301a6 0x1bf401f801b002e 0x401a87df0876 0x1b9453589288037) (w 0x43c3d485bb0c7a 0x1bc150811b09ce 0xd600081b502c2 0x7d41b285d10449))) (q (q (w 0xa6c0eb842700ea 0x21142b686410206 0x164c2cc859d110e 0x6d40b0806f0542) (w 0xf401a8118807b 0xd61e9816100de 0x1fa400b843f0ffa 0xf6009803b0036)) (q (w 0x1a942de85ad0321 0x1e4432082d3004a 0xd8c4708911124a 0xa8421f81b5007a) (w 0xec0b0801300de 0x400d801707a6 0x3f403c8486804b 0x104c2c78a9b0766)))) (q (q (q (w 0xe0c23680b700fe 0x17ea01ec0010876 0x167442288cf0016 0x190431a80bf018a) (w 0x1fd447089110f2e 0x1bc1508525007a 0xf4c01d81610026 0x943ef801b002e)) (q (w 0x1fd2005c7fd0f6e 0x6d42928015123a 0x1f1c00980170ffa 0x25ea00ac7b70016) (w 0x11141cb824901fa 0x543ef83b112d2 0x1edc1c1800b0f8e 0x160400b400b8002))) (q (q (w 0x563fe800b0076 0x13e41e184df0019 0x23411a837715e6 0x159c01f82f702aa) (w 0x10ec1c7846d00fe 0xec0058c8f0fbe 0x1f1c4d883e90026 0x6e00080e7002a)) (q (w 0xadc47486950c11 0xd9c14a872f046e 0x3dc01186bb011a 0x55412983230fea) (w 0x39c4d883e9007e 0x14cc00d80150f8e 0x323c3ef843b002e 0x4009803b0016))))))) (q (q (q (q (q (q (w 0x323c04187de802b 0x401d80130016 0x8e0b0805c8037 0x222012c15f0169) (w 0x96201ec2a10b8a 0x7cc10f84c51742 0x207440b8ba7007a 0x46452e859306be)) (q (w 0xadc0378ae301ee 0x15ca022c43b1176 0x166252835f063e 0x205c48b8ba716f1) (w 0x16aa02ec2a1103a 0x16cc2ff853f134e 0x4fc02c805d0d0a 0x2fc062813d0282))) (q (q (w 0x1660378ae301ee 0x2e9c474835f0079 0x87c40e88170c0a 0x27e452085930b32) (w 0x1bc57180f700b2 0x1e8402a873880b3 0x2cd426283810406 0x1640bd844f04a6)) (q (w 0xadc01286bb008a 0x1fa4299807f1176 0x323c3ef843b073e 0x1f1c03789b101ee) (w 0x6c3fa80170046 0x4c00580150dfa 0x982012c0010076 0x207401284491946)))) (q (q (q (w 0x2c07b80a10b26 0xaa012c0010076 0x68412c802b8436 0x25c651826102f6) (w 0x2840128571001a 0x1f1c4d88a5d06aa 0x207400a86fd0046 0x19bc0e486bb0b26)) (q (w 0x15b4302801b0fea 0x4c03781190b32 0x401d800b01ee 0xb243938352808b) (w 0x164c42285251286 0x290202ac06f0232 0x314013803d043e 0x25c02a835f025e))) (q (q (w 0xadc2b88c0b001a 0x2e9c0e486bb008a 0x205c2b686050cde 0x4642c98599103a) (w 0x3dc3f482a1087e 0x1bc4d88c0f15c6 0x1fd400b80230f8e 0x2c00a86fd0036)) (q (w 0x45a013c03b0026 0x205c3398917013e 0x239445785eb0b3a 0x3dc30486010bfe) (w 0x13aa022c06f15c6 0xafc252853f109a 0x50409f856b0bee 0x222202ac0bf018a))))) (q (q (q (q (w 0x21143378ba71492 0x27e42c98599102e 0x25c1a984c900aa 0xb442b88c0b001a) (w 0x23a451982b70592 0x2b8c05280f70542 0x57c35d8c0f00de 0x2e9c31083ba80ab)) (q (w 0x31409d814100c6 0xac0ec4059817e 0xae000817b0342 0x94c2628203014d) (w 0x3404b802b08a6 0x1664012856d0ae2 0xd541af805913f2 0x57c35d804500aa))) (q (q (w 0x14cc21f89b1004e 0x1f7c21d87e90542 0x8c3e38ae3191e 0x5c00d87f500de) (w 0x3dc00a86fd0026 0xf2006c03b0016 0x28d45d382410576 0x3dc0378ae311d2)) (q (w 0x14c0f98088802b 0x2e9c00a835f0b8a 0x207440b86050cde 0x2f44fc85930b32) (w 0x1fa41508ae3001a 0x5c00d87f500de 0xec00580f70026 0x23c402400b8ffa)))) (q (q (q (w 0x824024805b08e6 0x5841e983ff00be 0x3629282cf00de 0x24a2005c00b0f01) (w 0x2aaa009c3ff1232 0xc00ac4a304da 0xa403384af0706 0x2bc00b823d168e)) (q (w 0x1ec000800b020a 0x34c02781368037 0x8e0008383038a 0x2a012c1050015) (w 0xd437d4027968e 0x10fc01180150fca 0x2c05780030706 0x543e2402b802e))) (q (q (w 0xc05783830056 0x324200ac0170016 0x1f743df882b0046 0xc1c1810b002a) (w 0x2c4ba800b015e 0x2f402687f8802b 0xfd42eb83bd1496 0x105c19683c70046)) (q (w 0x2c05783830a66 0x2a015c015002e 0xac3e5403592ea 0x9c00d8015006a) (w 0x8c3754015804a 0x1dfc2c6882b02c2 0x2c1c180af002a 0x5601280270036)))))) (q (q (q (q (q (w 0x1ed40da8467002d 0x1dcc00580030f5e 0x560138025002a 0x12bc01380a90051) (w 0x323c00dc00b002a 0x1f8a013c025002a 0x5c00d80270b02 0x6e00a800b0006)) (q (w 0x323c00589750581 0x144400d8025002a 0x6e00580030036 0x2c43c2800d0081) (w 0x1de43bd82a1002e 0x8f400a800b0006 0x1dfa006c0010036 0x1de400a800d0116))) (q (q (w 0x1634005801b0006 0x24d2005c00b0036 0xfc1a6400d8146 0x21e200ac00101ce) (w 0x412d401783fa 0x96000825c8037 0x98a013c00104c1 0x4073402b8002)) (q (w 0xf600080d6806b 0x28201fc00101d1 0x414e40458002 0x136000829e8093) (w 0x21b2027c0010585 0x418540558002 0x16e000820080b3 0xdba02ec00106c1)))) (q (q (q (w 0x41c6405f8002 0x19600081d480c7 0x662039c0010319 0x40c940758002) (w 0x1ee00082e080f3 0x8f200cc0010031 0x4071407d8002 0x9607280248003)) (q (w 0x137203fc9750fbd 0x9ac4f082c90992 0x20e40e88451266 0x324c06281bf0e45) (w 0x2405f863d0012 0xf401f84868013 0x10940488bde807b 0x89c03c81de810f))) (q (q (w 0x1d603a802a8113 0x1674004408b890e 0x23603c80528013 0x1d2017c079005d) (w 0x22a01fc487007e 0x23405540759326 0x9601a80248117 0x13201fc05d007d)) (q (w 0x21cc00d404d8706 0x157402980790976 0x193c372401b8042 0x9ec19f408d8256) (w 0x24347408f8506 0xbec047853b0d22 0x1f7c21b85d9011a 0xfdc1fd84011536))))) (q (q (q (q (w 0x14943f4879f1012 0x20436e81610faa 0x1b92004c00b07a6 0x22046c4ab1052) (w 0x1b744948635108a 0x14a44e940098102 0x23e1aa83650d76 0xfec54d85f30fbd)) (q (w 0x2343cf800907ee 0x20436e816107a6 0x211400587d50a4a 0x40431a828304f6) (w 0x17401f808f1186 0xe0c04086dd0a4a 0x22c37e8231008a 0x263fa87fb0f8e))) (q (q (w 0x1aec347863d185d 0x1bf41e9806512a2 0x24271856900ae 0x149404086dd0faa) (w 0x1e0400587c70ff6 0x1b743db87c700aa 0x1eda004c00b0102 0x5a026c009009a)) (q (w 0x243422184d309a2 0x145c2a382b9093a 0x192429184fd0a56 0x109431d866f0c6e) (w 0x8cc3ef401786c6 0x1e7c0438017165e 0xd8c0b087d50fd2 0x5e005803f00ee)))) (q (q (q (w 0x14403080190765 0x5c1fb8a9b0212 0x1b740108383007e 0x1f1c00d87f50102) (w 0x13437e80090f6e 0x2043e386dd00aa 0xfd42eb40098016 0xfdc4b2401780d2)) (q (w 0x1bec1e98161002e 0x1fdc1c1851f002a 0x11543e280810db6 0x1d40038022802b) (w 0x2422a80e500b2 0x17c2928556800f 0x33a00cc00b00f6 0x2c3eb86f307a6))) (q (q (w 0x1bfc0b089128043 0x4244bf801d0592 0x172456f803d056e 0xd8c01084370706) (w 0x272010c01707ee 0x18c31e81090b22 0xef40678bcf1496 0xe0c00c8021078e)) (q (w 0x661b1801707ee 0x3244292849f1091 0x643e687e10dea 0x204001801707ee) (w 0x2c0038009002a 0x74084803c800f 0xc41e383830b92 0x1efc3e48017886e)))))))) (q (q (q (q (w 0xc00a80070f7a 0x24549800b0012 0x2422a87b4800f 0x2b940554015800e) (w 0xf4c33586ef0c92 0x127c1b1803109d6 0x1eb43d580150996 0x240038a950922)) (q (w 0x162c00440078016 0x1f52003c00b000e 0x2f4c17d40098016 0x18945e38185107a) (w 0x196c2ff864710ba 0xffc4eb8989036a 0x1fd200ac2cf086e 0x24d200cc7fb0036))) (q (q (w 0x5d437e8161191a 0x1b7407b83ff0ff6 0x643fa87810102 0x136c01d4019800e) (w 0x64003801b87fe 0xb435040198f02 0x1b045d88635144a 0x12bc04083ff02ea)) (q (w 0xbc263401d8ac6 0x135400a82310626 0x7402f848b0992 0x12bc03682a10006) (w 0x1f4005856300f6 0x16c01b40158052 0x5400184550fee 0xb435a401d8016)))) (q (q (q (w 0x69464780990ab2 0x3dc00183ff003a 0x7600c8007002a 0x182c0958a650ef9) (w 0x188c11b86490c0a 0x26940dd80250c3e 0x10dc42e86fb0fb6 0x1f4c3ee8013137a)) (q (w 0x3dc1ff839f0fca 0x8600585250542 0x323c00681a91921 0xc040802108aa) (w 0x6400e801501ee 0x11543bf400d800e 0x29dc03587f6803b 0x640058003003a))) (q (q (w 0x4c020401d801a 0x3400e877f002a 0x2182006c0070032 0xaa41d2800f057a) (w 0x18e43248817115e 0xd8c21286370c6a 0x5843f483ff01ee 0x1fec3c080c10dfa)) (w 0x3400386dd0012 0x98102 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990895284061184133),(1,2040039),(2,4686036006804967432252),(3,15033426006),(4,1117015861414035553),(5,229),(6,123153826054241),(8,16644841596),(11,7932671977574844129381),(13,9150157086438600663095),(15,1351806),(18,1458333),(19,103366039732372),(21,12617810068),(25,136897519943734),(26,1286293),(28,1974497),(29,2031640),(30,1220742),(31,12617564200),(33,84633957606618893104889876),(34,189),(35,1265573625080938576),(36,15235252388),(39,1026941675413930141),(41,172),(42,1026874047126118425),(45,139104328908957),(46,1540243),(51,16711139352),(56,16711122968),(57,69288544861295685473286325570623569949),(60,11611185192),(63,15436882022),(64,153),(65,8377249254690009007347564974252054),(66,4169459612149284053069),(68,95118896988200),(73,38388006967746293205229647),(85,1343645),(86,38386973864500975047540758),(114,1548445),(181,1860056473481912423),(184,127008492937348),(202,111234309995293603084910637),(211,1026915284114505769),(213,20771337599837721755952508793843449885),(225,127004801294376),(237,16711139452),(241,1117024664621449257),(276,4686022496006420881488),(336,67),(352,15033171992),(390,14765416596),(472,1040455223410835663),(554,16712081448),(577,1080992019110461481),(584,14362132566),(599,16710942744),(656,12987070839973862440989),(660,1116972981668618280),(670,4612235513113841639501),(704,4686035998007800291353),(705,1121528264047493161),(732,14020088508101261893661),(748,4686022490508392587311),(920,8486069775291889557529),(948,20771337592410081520240228793716146205),(1042,3416445),(1048,1720444885033427047),(1091,3383655),(1097,9445304991619027361893),(1210,2040033),(1216,16712007905),(1218,16711123040),(1223,16711950460),(1253,14020097521898996146268),(1278,14020097521898996146236),(1328,1026940575902449812),(1357,1040453574143393927),(1395,1603340847884836900),(1398,14765670533),(1549,13208377720165357772847),(1607,463918594066292761),(1608,8486204919017993150497),(1618,572019281996030039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743048 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x16c64883630159 0xffc07b8ca50fc2 0x1c4001808109c6 0x32943bc400f8016) (w 0x24001800f0027 0x6c004c00d000e 0x12ba007c781000e 0x4a00ac581194a)) (q (w 0x2400780150006 0x1f1a004c00d000e 0x1f1a006c009130a 0x323c22a400f8012) (w 0x1efc00387c50582 0x1dd400780090006 0x5ac006400f8012 0x3c3e380030f7e))) (q (q (w 0xf343b440138012 0x2140bd80ab0de2 0x272c4fe8ae7032a 0x4c34286470cd2) (w 0x14943e0878b0bb2 0x340038093093e 0xc3df84cb086e 0x3c00487bd0f8e)) (q (w 0x1e00487750016 0x1a004c9750fa9 0xf6c530400d8072 0x5c41d8803d15da) (w 0x2c1c1840f1536 0x4e28a804e801f 0x40138207034d 0x6005803502aa)))) (q (q (q (w 0x3941f480130049 0x343fa40138016 0x564ba8006801b 0x3c003400d801a) (w 0x263c0088006801f 0x2c0044011800e 0x260068007002e 0x1c004800f00fd)) (q (w 0x159444940098022 0x124400687ad0022 0x2c00480070f6e 0xd418680008013) (w 0x14f40d580728003 0xa0c41882290d2e 0x127c3f482a104f6 0x176421b80090126))) (q (q (w 0x44292800d0faa 0x34002800b0f02 0x1600580110faa 0xd9c02184c9008d) (w 0x14a405e846b0d76 0x22401580490096 0x14c0e1800d00f2 0x4c37e803f00ba)) (q (w 0x1f5424f8045000e 0x143ef800b001a 0x4400380130dfa 0x243c0803b01ee) (w 0xfa40004005802a 0x50c08c400181ca 0x1a142c989fd1396 0x78c0378083001a))))) (q (q (q (w 0x2400680f709c6 0xec00887d5000a 0x1400086fd0016 0x120c4c04001800e) (w 0xc002800d09c6 0x600580070002 0x15943bc88930065 0x43c087770006)) (q (w 0x2c0068007082e 0x1ca002c7fd0003 0x12003c8250b72 0x76c002400988aa) (w 0x221c60d400d8002 0x148431b8635000e 0x243fc800d07a6 0x1f6421b87f10f0a))) (q (q (w 0x1c040b080030fc6 0x14033801f0156 0x43e5800b0002 0x1ff2003c00512ea) (w 0x1b8402a87310006 0x2c3e587850102 0x1fe401c80070002 0xc2c140018002)) (q (w 0x138c002800b000e 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h28 h36 h44 h52 h58 h59 h64 h79 h80 h92 h95 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743048 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),Z2390,Z3653⟩,⟨Z247,Z1519,(R Z2694 u100 100),Z3866⟩,⟨(R u79 Z543 79),(R u101 Z1891 101),(R u57 Z2925 57),(R Z3960 u127 127)⟩,⟨Z897,(R u57 Z2080 57),Z3333,(R (R Z4062 u60 60) u91 91)⟩⟩,⟨⟨(R u1 Z39 1),Z1201,(R Z2457 u44 44),Z3719⟩,⟨(R Z400 u80 80),(R u96 Z1647 96),Z2765,Z3895⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u101 Z1932 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4003⟩,⟨Z927,Z2183,Z3447,(R Z4098 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1251 57),(R (R Z2562 u52 52) u58 58),Z3764⟩,⟨Z462,(R u106 Z1755 106),Z2799,Z3918⟩,⟨Z684,Z1983,(R Z3205 u122 122),Z4024⟩,⟨Z962,(R u101 Z2316 101),Z3519,Z4135⟩⟩,⟨⟨(R u36 Z154 36),(R Z1339 u122 122),Z2630,Z3817⟩,⟨(R u106 Z501 106),Z1811,(R (R Z2856 u87 87) u127 127),(R Z3939 u127 127)⟩,⟨Z790,Z2025,Z3307,Z4043⟩,⟨(R Z1037 u92 92),(R u106 Z2362 106),Z3572,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),Z2409,Z3660⟩,⟨Z288,(R u96 Z1537 96),(R Z2699 u100 100),Z3875⟩,⟨(R u79 Z556 79),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩,⟨Z902,(R u121 Z2102 121),Z3384,Z4084⟩⟩,⟨⟨Z61,Z1220,Z2464,Z3737⟩,⟨(R Z404 u80 80),(R u37 (R u1 Z1672 1) 37),Z2769,Z3900⟩,⟨Z618,(R u101 Z1936 101),(R u57 Z3112 57),Z4009⟩,⟨Z933,(R (R Z2195 u44 44) u59 59),Z3488,(R Z4102 u127 127)⟩⟩,⟨⟨(R u65 Z117 65),Z1293,Z2583,Z3776⟩,⟨Z473,Z1765,Z2806,Z3923⟩,⟨Z697,(R u101 Z1988 101),(R Z3210 u122 122),Z4028⟩,⟨Z989,Z2332,Z3525,Z4139⟩⟩,⟨⟨Z158,(R (R Z1365 u28 28) u59 59),(R Z2645 u123 123),Z3826⟩,⟨(R u106 Z505 106),(R u36 Z1822 36),Z2875,Z3944⟩,⟨Z830,Z2031,(R Z3311 u127 127),(R Z4047 u60 60)⟩,⟨(R u21 Z1050 21),(R u106 Z2368 106),Z3578,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),(R u79 Z2417 79),Z3666⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 Z1541 96),(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨Z576,Z1905,(R u121 Z2942 121),Z3991⟩,⟨Z908,(R u106 Z2152 106),Z3417,Z4088⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1226 96),(R (R Z2486 u80 80) u108 108),Z3752⟩,⟨Z429,(R u101 (R u65 Z1698 65) 101),Z2778,Z3909⟩,⟨(R u79 Z645 79),(R u101 Z1941 101),(R (R Z3155 u93 93) u127 127),Z4013⟩,⟨Z943,(R (R Z2221 u108 108) u123 123),Z3505,Z4127⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1312 u28 28) u58 58),(R Z2591 u122 122),Z3783⟩,⟨(R u106 Z489 106),(R u36 Z1774 36),Z2814,Z3931⟩,⟨(R Z720 u80 80),(R u101 Z1998 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4032⟩,⟨(R Z1010 u28 28),Z2344,Z3550,Z4143⟩⟩,⟨⟨Z172,(R u21 Z1467 21),Z2677,Z3830⟩,⟨Z516,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3952⟩,⟨(R u21 (R u1 Z849 1) 21),Z2051,Z3321,(R Z4052 u91 91)⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93),(R u106 Z2373 106),Z3602,(R Z4160 u127 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1154 u31 31),Z2437,Z3680⟩,⟨(R u79 Z344 79),Z1546,(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1910 37),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3999⟩,⟨Z923,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3436,Z4094⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),Z2511,Z3760⟩,⟨(R u65 Z449 65),(R u36 Z1724 36),Z2793,Z3914⟩,⟨Z671,(R u37 Z1970 37),(R (R Z3180 u58 58) u64 64),Z4017⟩,⟨Z954,(R u37 Z2296 37),Z3512,Z4131⟩⟩,⟨⟨Z141,Z1322,(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨Z496,Z1791,Z2826,Z3935⟩,⟨(R u95 (R u79 Z764 79) 95),(R u36 Z2017 36),(R u96 Z3303 96),Z4037⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2354 u42 42),Z3566,(R Z4147 u127 127)⟩⟩,⟨⟨Z179,Z1507,Z2684,Z3835⟩,⟨Z528,(R u37 Z1885 37),Z2910,Z3956⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2058 u100 100),Z3327,(R Z4058 u91 91)⟩,⟨(R u21 Z1080 21),Z2383,Z3635,(R Z4164 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1106 85),Z2394,Z3654⟩,⟨Z258,Z1520,(R Z2696 u100 100),Z3868⟩,⟨(R u79 Z545 79),(R u101 Z1892 101),(R u57 Z2926 57),Z3981⟩,⟨Z898,(R u121 (R u106 Z2093 106) 121),Z3337,(R Z4063 u91 91)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1203 u32 32),(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨(R Z401 u80 80),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2766,Z3896⟩,⟨(R (R Z615 u92 92) u108 108),(R u101 Z1933 101),Z3105,Z4004⟩,⟨Z929,(R (R Z2191 u44 44) u59 59),Z3449,Z4099⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R (R Z2563 u52 52) u58 58),Z3769⟩,⟨Z465,(R u106 Z1756 106),Z2802,Z3920⟩,⟨Z687,(R u101 Z1985 101),(R Z3206 u122 122),Z4025⟩,⟨Z972,(R u101 Z2317 101),Z3521,Z4136⟩⟩,⟨⟨Z155,(R (R Z1340 u92 92) u122 122),(R Z2641 u123 123),Z3823⟩,⟨Z502,(R Z1813 u100 100),Z2859,Z3941⟩,⟨Z792,(R u36 Z2028 36),(R u96 Z3308 96),Z4044⟩,⟨(R Z1040 u92 92),Z2365,Z3574,(R Z4153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1111 85),(R u79 Z2412 79),Z3661⟩,⟨Z293,(R u96 Z1538 96),Z2700,Z3876⟩,⟨Z565,(R u101 Z1898 101),(R u121 Z2939 121),(R Z3985 u91 91)⟩,⟨Z903,(R u121 Z2106 121),Z3397,Z4085⟩⟩,⟨⟨(R u65 Z62 65),(R u96 Z1222 96),(R (R Z2483 u80 80) u108 108),Z3742⟩,⟨(R Z405 u80 80),(R u37 (R u1 Z1677 1) 37),Z2770,(R Z3902 u91 91)⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1937 101),(R u57 Z3117 57),Z4010⟩,⟨Z934,(R (R Z2217 u108 108) u123 123),Z3491,Z4124⟩⟩,⟨⟨(R u65 Z118 65),Z1305,Z2586,Z3778⟩,⟨Z476,(R u36 Z1770 36),Z2811,(R Z3924 u91 91)⟩,⟨Z706,(R u101 Z1995 101),Z3225,Z4029⟩,⟨Z990,Z2333,Z3542,(R Z4140 u127 127)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2646 u123 123),Z3827⟩,⟨Z506,(R u36 Z1831 36),(R (R Z2880 u52 52) u64 64),(R Z3945 u91 91)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2045,Z3317,Z4048⟩,⟨(R u21 Z1052 21),Z2369,Z3579,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R u79 Z2421 79),Z3668⟩,⟨(R u79 Z331 79),(R u96 Z1542 96),(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨(R Z587 u44 44),(R u37 Z1906 37),(R u121 Z2943 121),Z3992⟩,⟨Z920,(R u106 Z2161 106),Z3432,Z4089⟩⟩,⟨⟨(R u65 Z67 65),Z1227,(R (R Z2487 u80 80) u108 108),Z3756⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1703 65) 101),Z2790,Z3910⟩,⟨(R u79 Z648 79),Z1957,Z3158,Z4014⟩,⟨Z944,(R Z2222 u123 123),Z3508,Z4128⟩⟩,⟨⟨(R u65 Z129 65),(R Z1313 u58 58),(R Z2592 u122 122),Z3784⟩,⟨Z491,(R u36 Z1775 36),Z2815,Z3932⟩,⟨(R Z721 u80 80),Z2009,(R (R (R Z3236 u31 31) u59 59) u64 64),(R Z4033 u127 127)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2345,Z3551,Z4144⟩⟩,⟨⟨Z173,(R Z1470 u31 31),Z2678,Z3831⟩,⟨Z520,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2887,Z3953⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,Z3322,(R Z4055 u91 91)⟩,⟨Z1076,(R u106 Z2374 106),Z3613,(R Z4161 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z1182,Z2439,Z3684⟩,⟨Z359,(R Z1551 u93 93),(R u101 (R u85 Z2746 85) 101),Z3884⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1911 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4000⟩,⟨Z924,(R (R u106 Z2168 106) u122 122),Z3437,Z4095⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R u121 Z2516 121),Z3761⟩,⟨Z455,(R u36 Z1725 36),Z2794,(R Z3915 u60 60)⟩,⟨Z672,(R u37 Z1971 37),(R (R Z3181 u58 58) u64 64),(R Z4018 u91 91)⟩,⟨Z956,Z2299,Z3514,(R Z4132 u127 127)⟩⟩,⟨⟨Z149,(R (R Z1336 u92 92) u122 122),(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨(R u106 Z498 106),Z1808,Z2829,Z3936⟩,⟨(R u95 (R u79 Z766 79) 95),Z2019,Z3304,Z4040⟩,⟨Z1031,(R u106 Z2356 106),Z3568,Z4149⟩⟩,⟨⟨Z181,Z1510,Z2686,Z3840⟩,⟨Z532,(R u37 (R Z1888 u5 5) 37),Z2911,Z3957⟩,⟨Z883,(R Z2060 u100 100),Z3328,(R Z4059 u91 91)⟩,⟨(R u21 Z1081 21),Z2385,Z3644,(R Z4165 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1107 85),Z2399,Z3656⟩,⟨Z284,(R Z1521 u32 32),(R Z2697 u100 100),Z3873⟩,⟨Z547,(R u101 Z1894 101),(R u57 Z2927 57),Z3982⟩,⟨Z899,(R u121 (R u106 Z2096 106) 121),Z3339,(R (R Z4064 u91 91) u127 127)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1206 u32 32),(R (R Z2460 u44 44) u64 64),Z3722⟩,⟨Z402,Z1659,Z2767,Z3898⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R u101 Z1934 101),(R u57 Z3106 57),Z4007⟩,⟨Z930,(R (R Z2193 u44 44) u59 59),Z3456,Z4100⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1282 u91 91) u93 93),(R (R Z2565 u52 52) u58 58),Z3773⟩,⟨Z470,(R u106 Z1758 106),Z2803,Z3921⟩,⟨Z688,(R u101 Z1986 101),(R Z3207 u122 122),Z4026⟩,⟨(R (R Z983 u87 87) u91 91),Z2325,Z3522,Z4137⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2642 u123 123),Z3824⟩,⟨(R u106 Z503 106),(R Z1814 u100 100),Z2863,Z3942⟩,⟨Z795,(R u36 Z2029 36),(R u96 Z3309 96),Z4045⟩,⟨(R Z1041 u92 92),(R u106 Z2366 106),Z3575,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1112 85),Z2413,Z3663⟩,⟨(R Z296 u69 69),(R u96 Z1539 96),(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨Z566,(R u101 Z1901 101),(R u121 Z2940 121),(R Z3986 u91 91)⟩,⟨Z904,(R u106 Z2148 106),Z3401,Z4086⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1223 96),(R (R Z2484 u80 80) u108 108),Z3745⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1678 1) 37),Z2771,Z3905⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1938 101),(R u57 Z3118 57),(R Z4011 u60 60)⟩,⟨Z936,(R (R Z2219 u108 108) u123 123),Z3495,Z4125⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1310 u28 28) u58 58),(R Z2588 u122 122),Z3780⟩,⟨(R Z484 u42 42),(R u36 Z1771 36),Z2812,Z3927⟩,⟨(R Z718 u80 80),(R u101 Z1996 101),(R (R Z3232 u59 59) u64 64),Z4030⟩,⟨Z995,Z2339,Z3545,Z4141⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1452 21),Z2674,Z3828⟩,⟨Z512,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),Z2046,Z3318,(R Z4049 u127 127)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2370,Z3591,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1141 21),(R u79 Z2426 79),Z3670⟩,⟨Z333,Z1543,(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1907 37),(R u121 Z2944 121),Z3997⟩,⟨Z921,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3433,Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1228 96),Z2488,Z3758⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),Z2791,Z3911⟩,⟨(R u79 Z657 79),Z1958,Z3178,(R Z4015 u127 127)⟩,⟨Z945,(R u37 Z2278 37),Z3509,Z4129⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1314 u28 28) u58 58),(R Z2593 u122 122),Z3786⟩,⟨(R u106 Z492 106),Z1782,Z2823,Z3933⟩,⟨(R Z723 u80 80),Z2011,Z3301,(R Z4034 u91 91)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2349,Z3563,(R Z4145 u60 60)⟩⟩,⟨⟨Z175,Z1500,Z2680,Z3832⟩,⟨Z521,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2907,Z3954⟩,⟨(R u85 (R u65 Z868 65) 85),Z2053,Z3323,(R Z4056 u91 91)⟩,⟨(R u21 Z1077 21),Z2379,Z3620,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1189,Z2450,Z3716⟩,⟨Z376,(R u96 (R u95 Z1636 95) 96),Z2753,Z3885⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 Z1913 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4001⟩,⟨Z925,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3439,Z4096⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2537,Z3762⟩,⟨Z459,(R u36 Z1728 36),Z2796,Z3916⟩,⟨Z682,(R u37 Z1972 37),(R Z3183 u58 58),Z4020⟩,⟨Z957,(R u101 Z2304 101),Z3515,Z4133⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1337 u92 92) u122 122),(R (R Z2618 u52 52) u59 59),Z3792⟩,⟨Z499,Z1809,Z2832,(R Z3937 u60 60)⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z2022 36),(R u96 Z3305 96),Z4041⟩,⟨Z1034,Z2358,Z3569,Z4150⟩⟩,⟨⟨Z184,Z1517,Z2688,Z3854⟩,⟨(R u79 Z539 79),(R u101 Z1889 101),(R u57 Z2923 57),(R Z3958 u60 60)⟩,⟨Z894,Z2064,Z3330,(R Z4060 u91 91)⟩,⟨(R u21 Z1083 21),Z2387,Z3645,(R (R Z4166 u60 60) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1108 85),(R Z2408 u15 15),Z3658⟩,⟨Z287,(R Z1524 u32 32),(R Z2698 u100 100),Z3874⟩,⟨(R u79 Z551 79),(R u101 Z1895 101),(R u57 Z2928 57),Z3983⟩,⟨Z901,(R u121 (R u106 Z2100 106) 121),Z3341,Z4083⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1219 96),(R (R Z2461 u44 44) u64 64),Z3724⟩,⟨(R Z403 u80 80),(R u37 (R u1 Z1666 1) 37),Z2768,Z3899⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u101 Z1935 101),(R u57 Z3111 57),Z4008⟩,⟨Z932,(R (R Z2194 u44 44) u59 59),Z3470,(R Z4101 u127 127)⟩⟩,⟨⟨(R u65 Z116 65),Z1288,(R (R Z2567 u52 52) u58 58),Z3775⟩,⟨Z471,(R Z1761 u100 100),Z2804,Z3922⟩,⟨Z694,(R u101 Z1987 101),(R Z3209 u122 122),Z4027⟩,⟨(R (R Z988 u87 87) u91 91),Z2329,Z3524,(R Z4138 u60 60)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2644 u123 123),Z3825⟩,⟨(R u106 Z504 106),(R u36 Z1819 36),Z2869,Z3943⟩,⟨(R (R Z798 u15 15) u32 32),(R u36 Z2030 36),(R u96 Z3310 96),Z4046⟩,⟨(R u21 Z1046 21),(R u106 Z2367 106),Z3577,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,(R u79 Z2415 79),Z3665⟩,⟨(R Z298 u69 69),(R u96 Z1540 96),(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨Z567,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3990⟩,⟨Z906,(R u106 Z2150 106),Z3412,Z4087⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1225 96),(R Z2485 u80 80),Z3746⟩,⟨(R u1 Z417 1),(R u101 (R u65 Z1692 65) 101),Z2776,Z3908⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1939 101),(R u121 Z3137 121),(R Z4012 u60 60)⟩,⟨Z941,(R (R Z2220 u108 108) u123 123),Z3500,Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1311 u28 28) u58 58),(R Z2589 u122 122),Z3782⟩,⟨Z488,(R u36 Z1773 36),Z2813,Z3930⟩,⟨(R Z719 u80 80),(R u101 Z1997 101),(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z4031 u60 60)⟩,⟨Z1001,Z2343,Z3546,Z4142⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1456 21),Z2675,Z3829⟩,⟨Z515,(R (R u36 Z1840 36) u44 44),(R (R Z2884 u52 52) u64 64),Z3951⟩,⟨(R u21 (R u1 Z847 1) 21),Z2047,Z3319,(R Z4051 u91 91)⟩,⟨(R u85 Z1061 85),(R u106 Z2372 106),Z3598,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1142 21),Z2435,Z3677⟩,⟨(R u79 Z335 79),Z1545,(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3998⟩,⟨Z922,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3434,Z4092⟩⟩,⟨⟨(R u65 Z69 65),Z1235,(R u57 Z2490 57),Z3759⟩,⟨(R u65 Z446 65),Z1712,Z2792,Z3913⟩,⟨(R (R Z669 u69 69) u93 93),(R u37 Z1969 37),(R (R Z3179 u58 58) u64 64),(R Z4016 u127 127)⟩,⟨Z946,(R u37 Z2291 37),Z3510,(R Z4130 u60 60)⟩⟩,⟨⟨Z139,Z1319,Z2594,Z3787⟩,⟨(R u106 Z495 106),Z1785,Z2824,Z3934⟩,⟨(R u95 (R u79 Z762 79) 95),(R u36 Z2016 36),Z3302,Z4036⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2351 u42 42),Z3564,Z4146⟩⟩,⟨⟨Z178,Z1506,Z2682,Z3833⟩,⟨Z522,(R u37 Z1876 37),Z2909,Z3955⟩,⟨(R u85 (R u65 Z873 65) 85),Z2057,Z3325,(R Z4057 u91 91)⟩,⟨(R u21 Z1078 21),Z2382,Z3632,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1195,(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z379,(R u96 (R u95 Z1641 95) 96),Z2764,Z3886⟩,⟨(R (R Z613 u80 80) u108 108),Z1931,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4002⟩,⟨Z926,Z2170,Z3446,(R Z4097 u60 60)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1248 57),Z2541,Z3763⟩,⟨Z460,(R Z1737 u42 42),Z2797,(R Z3917 u127 127)⟩,⟨Z683,(R u37 Z1974 37),(R (R Z3184 u58 58) u64 64),Z4021⟩,⟨Z959,(R u101 Z2310 101),Z3517,Z4134⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1338 u92 92) u122 122),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨(R u106 Z500 106),Z1810,Z2838,Z3938⟩,⟨Z788,(R u36 Z2023 36),(R u96 Z3306 96),Z4042⟩,⟨(R Z1036 u92 92),(R u106 Z2361 106),Z3570,(R Z4151 u60 60)⟩⟩,⟨⟨(R Z190 u100 100),Z1518,Z2691,Z3861⟩,⟨Z542,(R u101 Z1890 101),(R u57 Z2924 57),Z3959⟩,⟨Z896,(R u57 Z2076 57),Z3331,(R Z4061 u91 91)⟩,⟨(R u21 Z1085 21),Z2388,Z3652,(R Z4167 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
