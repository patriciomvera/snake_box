import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2752941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653278580836) (lf 57349) (lf 57349)) (lf 4094009357) (lf 118211393151111) (lf 139104127393965)) (node (lf 112710479126669) (lf 11289668611578937106450) (lf 53331750412305) (lf 69827176415294)) (node (lf 118209782145159) (lf 16845873339) (lf 123709622509769) (lf 3244349)) (node (lf 10773132750418941878276) (lf 140200551866551) (lf 1843297) (lf 92369446043676))) (node (node (lf 9463472261) (lf 4228243495) (lf 936859236700815496) (lf 1007715)) (node (lf 7674566190327676371080) (lf 103915996995733) (lf 123709085556881) (lf 3293443)) (node (lf 103914386186381) (lf 68723839311901) (lf 1126021967331868826) (lf 3342663)) (node (lf 30239724216359) (lf 35738154827808) (lf 59930162520101) (lf 116559507521576))) (node (node (lf 4765048839) (lf 1450033) (lf 7315497029) (lf 2039992)) (node (lf 14161191059) (lf 30239925518358) (lf 14698602707) (lf 3227927)) (node (lf 999903581619568790) (lf 106115557073053) (lf 8389238813) (lf 3318163)) (node (lf 26940786663461) (lf 46734143692805) (lf 7449894983) (lf 117659958689846))) (node (node (lf 9740205138888510980100) (lf 106114751766697) (lf 7449862223) (lf 2072701)) (node (lf 117108525670533) (lf 136901614280873) (lf 52232641372183) (lf 3227943)) (node (lf 15100813457) (lf 69823350956079) (lf 140202833862875) (lf 1179664)) (node (lf 828759099802157192) (lf 954875284611965060) (lf 66527500738601) (lf 139651399532616)))) (node (node (node (lf 1106053) (lf 15906250925) (lf 1646665) (lf 8523735087)) (node (lf 918828892453707908) (lf 12550856883) (lf 12396576851988690042896) (lf 140204511707358)) (node (lf 12550643867) (lf 9224227824150620029082) (lf 136904298930389) (lf 3211583)) (node (lf 95119098552453) (lf 17114325175) (lf 53332622835744) (lf 109961632350236))) (node (node (lf 11074117765) (lf 7449600047) (lf 647245) (lf 811059)) (node (lf 7674638256168252833928) (lf 103915996881045) (lf 14027399313) (lf 3178761)) (node (lf 846764701413228692) (lf 95507501207548606221221916) (lf 8389353557) (lf 3260747)) (node (lf 3691323431) (lf 106115557171361) (lf 486445941139456068) (lf 136350717116456))) (node (node (lf 13355786375) (lf 35737416605737) (lf 15906513101) (lf 2056315)) (node (lf 46731190509587) (lf 855785096552530070) (lf 5704818709) (lf 3162395)) (node (lf 1318945) (lf 139100905971885) (lf 1826911) (lf 3244397)) (node (lf 468400752277372964) (lf 11953868503918762827780) (lf 60480119652422) (lf 138550679928886))) (node (node (lf 110512261111943) (lf 12953460909) (lf 14027448519) (lf 139105067180221)) (node (lf 954848892909928580) (lf 1116994424628740264) (lf 51682885550102) (lf 3195179)) (node (lf 123708011454621) (lf 11732696719620923932718) (lf 15101321431) (lf 1376296)) (node (lf 163831125229612) (lf 47834058006599) (lf 68726792429645) (lf 138552693194836)))) (node (node (node (lf 1089541) (lf 12684992653) (lf 468418346611163204) (lf 16040714415)) (node (lf 13892722831) (lf 33538661834789) (lf 114912858284177) (lf 1148555359906676926)) (node (lf 1286173) (lf 68723839311931) (lf 1117015867454570708) (lf 3350935)) (node (lf 125905424130181) (lf 35738356260913) (lf 123709957996704) (lf 125354795368476))) (node (node (lf 13221798021) (lf 16040468655) (lf 1695949) (lf 2056403)) (node (lf 5570207763) (lf 846776247694688404) (lf 6107603027) (lf 3211535)) (node (lf 12819112087) (lf 106115557187741) (lf 8389402709) (lf 3211601)) (node (lf 10846928735012546469894) (lf 869299194305118368) (lf 130307497435301) (lf 105565196386356))) (node (node (lf 13355901063) (lf 11215841098488869093392) (lf 1062963875027648652) (lf 8523833403)) (node (lf 46732801187861) (lf 106115288719541) (lf 119311307415701) (lf 3293473)) (node (lf 53330676293649) (lf 9298023808194401697964) (lf 69825498701911) (lf 3244399)) (node (lf 101716168335525) (lf 125907840344261) (lf 60479716769830) (lf 117660629778496))) (node (node (lf 110512261177481) (lf 12953460881) (lf 14966972615) (lf 139105000063164)) (node (lf 1252030384766599174) (lf 4094124083) (lf 999917878962176198) (lf 3326251)) (node (lf 29140078370853) (lf 140200686117051) (lf 140202699612375) (lf 1638472)) (node (lf 12483674284) (lf 47833655336967) (lf 16980484325) (lf 136353804124246)))) (node (node (node (lf 4630618117) (lf 1433647) (lf 119310502125765) (lf 130857723101360)) (node (lf 2951623176328392572936) (lf 32988906012692) (lf 123709085556937) (lf 3219847)) (node (lf 2214830101) (lf 35738221977629) (lf 778331) (lf 3260741)) (node (lf 810742502202318980) (lf 35738289143856) (lf 827491) (lf 98967321215016))) (node (node (lf 2617319431) (lf 12819226767) (lf 1679437) (lf 1728691)) (node (lf 3025491222364862709779) (lf 30239992635415) (lf 6107586579) (lf 3277077)) (node (lf 12819030159) (lf 139100906021021) (lf 8389402653) (lf 3277149)) (node (lf 100617059360903) (lf 1613893) (lf 1062975421309026468) (lf 139650057355316))) (node (node (lf 40134925950983) (lf 11879702697) (lf 7449747535) (lf 16980598971)) (node (lf 99516339626131) (lf 136902151184567) (lf 117112082825364) (lf 3227941)) (node (lf 10805813393) (lf 35738356244535) (lf 12913153249393756520526) (lf 3252619)) (node (lf 828759099802173604) (lf 125908377247941) (lf 8121032777) (lf 138551351017536))) (node (node (lf 86321394720901) (lf 3557187603) (lf 16040714383) (lf 69827243532351)) (node (lf 118209782145171) (lf 8254906427) (lf 999917328870719638) (lf 3227955)) (node (lf 55528088969221) (lf 12953575599) (lf 14967038159) (lf 1867876)) (node (lf 7315267629) (lf 12027664488512367419398) (lf 16980484269) (lf 136354475212896))))) (node (node (node (node (node (lf 155653) (lf 139654620758136) (lf 155653) (lf 155653)) (lf 7315365933) (lf 113263121064070) (lf 1135037413527748780)) (node (lf 95118293049477) (lf 12282405043) (lf 53331750395977) (lf 69826371108926)) (node (lf 1270064576834273307) (lf 12819325083) (lf 136904298930391) (lf 3277117)) (node (lf 10773348923201055662084) (lf 17114325179) (lf 6510338129) (lf 98966515908636))) (node (node (lf 10000343173) (lf 3154436111) (lf 972888033719779464) (lf 1007699)) (node (lf 7674638247921714299016) (lf 103916265447589) (lf 14027432081) (lf 3318163)) (node (lf 103914654638229) (lf 33538661785629) (lf 6510305365) (lf 3162443)) (node (lf 25841275035655) (lf 106115691421857) (lf 55531981545509) (lf 117659019165736))) (node (node (lf 9597689991) (lf 35737416622121) (lf 893005) (lf 16711876792)) (node (lf 7748434236364146507923) (lf 34088551759894) (lf 14430134419) (lf 3277079)) (node (lf 999903581619568782) (lf 139101174472877) (lf 12839366270349736509468) (lf 3342687)) (node (lf 22542605918217) (lf 55530236715013) (lf 7449894951) (lf 123157516910646))) (node (node (lf 9740205152082650513412) (lf 97318390276241) (lf 6375989263) (lf 8389615725)) (node (lf 117110136348821) (lf 136902151184553) (lf 51682885648454) (lf 3309863)) (node (lf 15101075617) (lf 69823216705591) (lf 15101321435) (lf 136349106503696)) (node (lf 385069) (lf 1026932878649892996) (lf 57731139051561) (lf 123159530176596)))) (node (node (node (lf 1204357) (lf 12684992677) (lf 44535120453701) (lf 1648386740299874350)) (node (lf 1216014783430647814) (lf 12282388627) (lf 12396644407632502292496) (lf 140204511707326)) (node (lf 14698127515) (lf 1548349) (lf 136903762026697) (lf 3277119)) (node (lf 125905692598437) (lf 17114325167) (lf 123709958062288) (lf 116558702215196))) (node (node (lf 13221601413) (lf 4058562945784431820814) (lf 745549) (lf 679987)) (node (lf 1204243) (lf 846777897163571364) (lf 15101206673) (lf 3211529)) (node (lf 846764701413228684) (lf 95509714830349899919622172) (lf 6107602973) (lf 3293515)) (node (lf 2751782919) (lf 106115557105825) (lf 486445941139456036) (lf 138549740404776))) (node (node (lf 11208351879) (lf 26941055115281) (lf 15906480325) (lf 8523849851)) (node (lf 46732801122323) (lf 828762948696850582) (lf 46734747664404) (lf 3277083)) (node (lf 35736342732817) (lf 139100905971869) (lf 53332690034775) (lf 3309933)) (node (lf 468396903785332744) (lf 11953940561512800755716) (lf 60480119652390) (lf 139650191573046))) (node (node (lf 92918464454789) (lf 11879686289) (lf 14966989007) (lf 16980590828)) (node (lf 1237015) (lf 1116998273120780456) (lf 122610110881991) (lf 3244331)) (node (lf 123708011454609) (lf 11732696719070832541742) (lf 140202833862863) (lf 1474612)) (node (lf 1433773) (lf 5302198343) (lf 68726792429613) (lf 139652204838996)))) (node (node (node (lf 1409359877) (lf 15906349229) (lf 468414498119122952) (lf 139654017433774)) (node (lf 11745222791) (lf 29140480991253) (lf 15101206735) (lf 3162371)) (node (lf 2214830107) (lf 33539064504349) (lf 1117012018962530504) (lf 3178821)) (node (lf 99517413499013) (lf 35738356260897) (lf 1013431976446263456) (lf 136349911810076))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 1794253) (lf 2056371)) (node (lf 1812127763) (lf 846777897163456660) (lf 5704933395) (lf 3244303)) (node (lf 10403111055) (lf 139101174472891) (lf 6510256157) (lf 3260753)) (node (lf 100617059377319) (lf 869299194305052832) (lf 129757741859012) (lf 109963242962996))) (node (node (lf 13356032135) (lf 11215908654132681342992) (lf 1695823) (lf 13946306041455445753914)) (node (lf 46732801122309) (lf 101717107974313) (lf 118761551708356) (lf 3326241)) (node (lf 1297071879269613584) (lf 9298023808194401632412) (lf 69825498701903) (lf 3260783)) (node (lf 92919941079177) (lf 125908377215173) (lf 8121032805) (lf 123158187999296))) (node (node (lf 900799099506311300) (lf 1466419) (lf 16040714439) (lf 16980476092)) (node (lf 1252047976952643590) (lf 8254890043) (lf 999917878962176150) (lf 3244337)) (node (lf 55528357437477) (lf 106115691372719) (lf 14967070935) (lf 1736788)) (node (lf 1417261) (lf 4899528711) (lf 15906676941) (lf 138552827412566)))) (node (node (node (lf 2483200005) (lf 3288719399) (lf 119311039013061) (lf 130857723101360)) (node (lf 2951695233922430500872) (lf 29140413874196) (lf 14027432137) (lf 3227907)) (node (lf 4093911069) (lf 68723839311925) (lf 1007707) (lf 3293509)) (node (lf 1026915284316102788) (lf 35738289143840) (lf 1868003) (lf 100066832859176))) (node (node (lf 4764803079) (lf 16040583343) (lf 5436448837) (lf 137454121795762)) (node (lf 10134659219) (lf 34638307581975) (lf 14430150867) (lf 3293461)) (node (lf 14966841495) (lf 106115557138605) (lf 8389304397) (lf 3342685)) (node (lf 95668787273862) (lf 46734412161093) (lf 129757741613220) (lf 105565330604086))) (node (node (lf 40134925950981) (lf 106114751783057) (lf 6375989319) (lf 17114816731)) (node (lf 117108525670547) (lf 136901614297257) (lf 118761551593620) (lf 3260709)) (node (lf 12953329821) (lf 69823350956091) (lf 12913288357932669026382) (lf 3187075)) (node (lf 792726454291169416) (lf 117111747289221) (lf 8121032745) (lf 139650862661696))) (node (node (lf 95117487743109) (lf 3959873587) (lf 8781650092566125265038) (lf 69826438225983)) (node (lf 12282159239) (lf 4501284810151336230938) (lf 123709622509781) (lf 3309875)) (node (lf 29140078338053) (lf 140200686117039) (lf 17114587351) (lf 2031736)) (node (lf 4094009381) (lf 118211393167559) (lf 15906480301) (lf 138553498501216))))) (node (node (node (node (lf 155655) (lf 11879686309) (lf 117661167575174) (lf 1957999)) (node (lf 112711552966797) (lf 12550840499) (lf 53331750363153) (lf 572024230268092478)) (node (lf 1270064576834265106) (lf 12550824091) (lf 136903762043081) (lf 3309885)) (node (lf 10773348927599370608644) (lf 12819292335) (lf 6510338081) (lf 100066027552796))) (node (node (lf 11074084997) (lf 7449468967) (lf 972891882211819656) (lf 1007667)) (node (lf 7674638256168252850316) (lf 103916265447573) (lf 15101206729) (lf 3326211)) (node (lf 6936696433977169445004) (lf 68723570810925) (lf 8389402715) (lf 3195211)) (node (lf 3154452519) (lf 106115691389105) (lf 57731139018789) (lf 123156577386536))) (node (node (lf 10134560903) (lf 26941189333009) (lf 630797) (lf 16711876792)) (node (lf 1220629) (lf 105015777091751) (lf 1744981) (lf 3293463)) (node (lf 999903581619536014) (lf 139101174472861) (lf 12839492374438240419868) (lf 3178861)) (node (lf 26940786663433) (lf 55531042086981) (lf 6644359207) (lf 125356540198966))) (node (node (lf 92918464454791) (lf 11879686313) (lf 7449731087) (lf 8389500989)) (node (lf 117110136283269) (lf 864792845495992488) (lf 51682885648406) (lf 3326247)) (node (lf 106113677893777) (lf 69823216672815) (lf 123710025162959) (lf 139647641436176)) (node (lf 483373) (lf 1026937276964839556) (lf 66527500509225) (lf 125358553464916)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 57729259987013) (lf 17114718415)) (node (lf 9731956871) (lf 837769598330101906) (lf 123709085573321) (lf 140204511576254)) (node (lf 14698373275) (lf 35738222026805) (lf 136904298930377) (lf 3309887)) (node (lf 99517145063557) (lf 9371810785588751548590) (lf 1013431976446263456) (lf 117658213859356))) (node (node (lf 11074183301) (lf 11879702695) (lf 745551) (lf 67076786634802)) (node (lf 1543675923) (lf 846777897163571348) (lf 1728595) (lf 3326217)) (node (lf 846764701413179532) (lf 95509714816837451367415836) (lf 8389353501) (lf 3342667)) (node (lf 3691372583) (lf 7121298999747529801888) (lf 468429893160960036) (lf 139649252048936))) (node (node (lf 13355835527) (lf 35737416605713) (lf 13758931085) (lf 8389615675)) (node (lf 29139004465157) (lf 855785096552431766) (lf 119311307530389) (lf 3326235)) (node (lf 53328528777233) (lf 139100905906333) (lf 69825498701915) (lf 3342701)) (node (lf 468400752277372936) (lf 11953940565911115702276) (lf 57181181886502) (lf 109964048269376))) (node (node (lf 110510650499205) (lf 12953460905) (lf 16040730831) (lf 139105000063164)) (node (lf 47832446984211) (lf 1116998273120764072) (lf 122610110881943) (lf 3260715)) (node (lf 1008911880453062800) (lf 106115691405495) (lf 15101321423) (lf 1490998)) (node (lf 1532077) (lf 43435608825863) (lf 1639370194458083372) (lf 123159664394326)))) (node (node (node (lf 2483101701) (lf 15906218125) (lf 468418346611163144) (lf 15973843152)) (node (lf 13892706439) (lf 33538661720085) (lf 123709085573265) (lf 3187075)) (node (lf 1946378261) (lf 68723570860085) (lf 1117015867454570696) (lf 3195205)) (node (lf 125906229502117) (lf 35738221944865) (lf 123709555343520) (lf 138548935098396))) (node (node (lf 1105927) (lf 11745419407) (lf 1794255) (lf 1859795)) (node (lf 3422740499) (lf 1499191) (lf 6107619411) (lf 3178773)) (node (lf 12819062935) (lf 103916399665309) (lf 8389402701) (lf 3342673)) (node (lf 96218610196615) (lf 869299194036617376) (lf 129757741858980) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 5436465223) (lf 17114833147)) (node (lf 10182836931262867980292) (lf 136901614297269) (lf 118761551708308) (lf 3178789)) (node (lf 1297089471455658000) (lf 9298010295745849426076) (lf 69825364451415) (lf 3285391)) (node (lf 101716705222821) (lf 117111478853765) (lf 7047258185) (lf 125357211287616))) (node (node (lf 900812293645844612) (lf 3691421747) (lf 13893165199) (lf 2089087)) (node (lf 12282159251) (lf 4228341811) (lf 972895731106496662) (lf 3309873)) (node (lf 29139809902597) (lf 12953575607) (lf 17114587355) (lf 1753174)) (node (lf 3288703013) (lf 5839118407) (lf 15906676909) (lf 139652339056726)))) (node (node (node (lf 4630683653) (lf 4228259887) (lf 119310502109321) (lf 15973613744)) (node (lf 2951695242168969052172) (lf 32988905898004) (lf 114912724066449) (lf 3252619)) (node (lf 4093878293) (lf 35738221912093) (lf 16846151899) (lf 3342661)) (node (lf 1026919682631049348) (lf 292768064666468384) (lf 1876069) (lf 105564391079976))) (node (node (lf 2617434119) (lf 16040452239) (lf 663629) (lf 2039929)) (node (lf 10403094675) (lf 34088551858214) (lf 14698586323) (lf 3326229)) (node (lf 855771900466610318) (lf 106115557138589) (lf 5704884253) (lf 3211615)) (node (lf 100067236438150) (lf 55530505183301) (lf 7449944135) (lf 109963377180726))) (node (node (lf 40134926016521) (lf 12953460911) (lf 7449731143) (lf 17114816699)) (node (lf 117110136283283) (lf 106115288703145) (lf 1761367) (lf 3309861)) (node (lf 15100813469) (lf 35738356211759) (lf 12913288357382577635406) (lf 3219847)) (node (lf 828755251310133384) (lf 125907840311429) (lf 7047028777) (lf 125357748158536))) (node (node (lf 112709673787525) (lf 3691405331) (lf 1712209) (lf 69827176546398)) (node (lf 14429642887) (lf 12819341499) (lf 119311441764553) (lf 3326259)) (node (lf 55528894341157) (lf 17114341567) (lf 17114587343) (lf 2064508)) (node (lf 3020201997) (lf 113812943986823) (lf 139104127590605) (lf 136354743648356))))) (node (node (node (node (lf 141838207991812) (lf 12685025453) (lf 117661570228358) (lf 8523735119)) (node (lf 918828891648401540) (lf 12148170899) (lf 12396644407632502292552) (lf 140203773386943)) (node (lf 10537361555) (lf 16845856923) (lf 123709622493385) (lf 3326269)) (node (lf 99517413531813) (lf 140200551833775) (lf 6510223393) (lf 105563585773596))) (node (node (lf 13221568645) (lf 4228243471) (lf 972891882211803272) (lf 811091)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 123709085524113) (lf 3350935)) (node (lf 720662262378037388) (lf 68723570810909) (lf 6510305309) (lf 3244363)) (node (lf 30239321546759) (lf 106115557171377) (lf 59930162274341) (lf 125355600674856))) (node (node (lf 11208302727) (lf 35737416622097) (lf 14027432133) (lf 16711876792)) (node (lf 29139004465171) (lf 855785096552530086) (lf 5704933397) (lf 3326231)) (node (lf 999903581216882830) (lf 103915996946589) (lf 12839492371139302883356) (lf 3195245)) (node (lf 26940786647049) (lf 55531042021381) (lf 7449665575) (lf 136351656640566))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 4058707078566841466894) (lf 68727664902204)) (node (lf 810733704834072708) (lf 1116998273120780468) (lf 47834259308566) (lf 3162411)) (node (lf 123705863938193) (lf 11732417495893935570990) (lf 140202833862871) (lf 1277980)) (node (lf 483375) (lf 1630279) (lf 1941613) (lf 136353669906516)))) (node (node (node (lf 9798992004) (lf 15906218149) (lf 40136939708425) (lf 17114718383)) (node (lf 11745239183) (lf 1482805) (lf 14027448521) (lf 140203706269886)) (node (lf 981886983818403986) (lf 35738222026781) (lf 1008925627905638600) (lf 3326271)) (node (lf 125906229469349) (lf 1581121) (lf 123709958062240) (lf 123155772080156))) (node (node (lf 13221666949) (lf 12819243183) (lf 181425459019852) (lf 2056419)) (node (lf 3422724115) (lf 828761849185206420) (lf 5839167571) (lf 3244301)) (node (lf 10805797015) (lf 106115557187765) (lf 6510256205) (lf 3178833)) (node (lf 3691307015) (lf 869299194305118384) (lf 486445941139210276) (lf 100067638165556))) (node (node (lf 11208417415) (lf 35737416572945) (lf 15906480269) (lf 8523833435)) (node (lf 46731190509573) (lf 855784546461073558) (lf 117112149942421) (lf 3244321)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 53332690001999) (lf 3211631)) (node (lf 468400752277356552) (lf 117111747322053) (lf 60480119423014) (lf 116561118134336))) (node (node (lf 110512261111941) (lf 11879653521) (lf 14027448463) (lf 16980590780)) (node (lf 47832446984199) (lf 4228358203) (lf 119311441649815) (lf 3309867)) (node (lf 1351717) (lf 12953575611) (lf 17114603743) (lf 1572928)) (node (lf 1532079) (lf 5839069255) (lf 1639378441399271468) (lf 125358687682646)))) (node (node (node (lf 4630585349) (lf 8707709976289488437388) (lf 468418346611146760) (lf 15973843120)) (node (lf 927837190414786694) (lf 32988906012708) (lf 14027448465) (lf 3195139)) (node (lf 4093878299) (lf 35738221977645) (lf 1117015867454554312) (lf 3227973)) (node (lf 125906229436549) (lf 292768064666468384) (lf 1859683) (lf 139648446742556))) (node (node (lf 1543577607) (lf 16040452263) (lf 14631420108) (lf 1859763)) (node (lf 5570224147) (lf 34638307680295) (lf 5839151123) (lf 3227925)) (node (lf 14966841499) (lf 139100906021045) (lf 6510190621) (lf 3178845)) (node (lf 100616656707719) (lf 869298094524989600) (lf 125909249589412) (lf 138550545711156))) (node (node (lf 1122313) (lf 97318524493969) (lf 6376005711) (lf 16980599003)) (node (lf 10182981046450943836164) (lf 106115288719529) (lf 972894631594852500) (lf 3195173)) (node (lf 1297089473536073756) (lf 1564735) (lf 69825364418639) (lf 3342703)) (node (lf 101716168319113) (lf 125907571875973) (lf 7047258153) (lf 136352327729216))) (node (node (lf 9887797121271134789636) (lf 3959857203) (lf 16040845519) (lf 69827243663455)) (node (lf 14429642899) (lf 4228341787) (lf 999917878962077846) (lf 3326257)) (node (lf 55528894308389) (lf 140200686117047) (lf 140202699579599) (lf 1835104)) (node (lf 4094042157) (lf 5839052807) (lf 16980484301) (lf 125359358771296)))) (node (node (node (lf 4630814725) (lf 7449485359) (lf 972891882211819716) (lf 15839396016)) (node (lf 6493974569610265067656) (lf 101716973740181) (lf 15101206733) (lf 3260675)) (node (lf 2213753419977885646860) (lf 68723839311917) (lf 14967070875) (lf 3211591)) (node (lf 1368103) (lf 35738289045536) (lf 59930162520133) (lf 109962437656616))) (node (node (lf 4764917767) (lf 8781505959783715618958) (lf 630853) (lf 2040024)) (node (lf 12013707411) (lf 34088551858198) (lf 14295916691) (lf 3211543)) (node (lf 999887088542466190) (lf 139101174472885) (lf 8389304349) (lf 3277151)) (node (lf 1384489) (lf 55531042054213) (lf 7047012391) (lf 116560447045686))) (node (node (lf 9740061023700435124228) (lf 11879702673) (lf 5302181903) (lf 16846119099)) (node (lf 99516339626117) (lf 136902151184565) (lf 52232641470487) (lf 3326245)) (node (lf 12953329809) (lf 69823350956087) (lf 123710025195735) (lf 3342715)) (node (lf 828759099802173576) (lf 125908377182341) (lf 66527500738633) (lf 136352864600136))) (node (node (lf 95118293082253) (lf 3959840787) (lf 53331750412361) (lf 69827176546366)) (node (lf 14429905047) (lf 12685107355) (lf 136903762043093) (lf 3178813)) (node (lf 55528894275589) (lf 12819325111) (lf 9371954918371161194702) (lf 2080894)) (node (lf 7315234853) (lf 118210990497927) (lf 139104127590573) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138a402c3ef09c5 0xaca403c3f50a9e 0x202606f8193068e 0x1a02405c2830591) (w 0x12bc272480d8c96 0x82c1068124901f 0xdc41bd81f09023 0x204e311868086e3)) (q (w 0xaf240ac3ef09d1 0x60c0f483650342 0x1a5434e86d50dd6 0x205e00386930d36) (w 0x13542f8802f07c5 0x12f432b866b09a6 0x206e31282be9033 0x15b440ec563086d))) (q (q (w 0x208631584e4903f 0x19ac411c63109a9 0x209e13a82be904b 0x13da414c6550cd5) (w 0x135a415c56507f6 0x43a416c0e507aa 0x6f2417c28b0512 0x1ed2162c233058a)) (q (w 0x1f92418c7b70be2 0x1f62419c7e90be2 0x7c241ac7fb02c6 0x17221b7c36f06f2) (w 0x142c3b943798b32 0x1dda41bc77b0ee2 0x20e63bd87710a1a 0x1f5a41dc6550cdd)))) (q (q (q (w 0x138a41ec7f902c6 0x17c4414483f895e 0x1f643ed87d51083 0x1eac42087a69087) (w 0x1d7439247ab8f5a 0x22c21786b1108b 0xcfc41d46b18002 0x19541a4866e908f)) (q (w 0x212e1c581f09093 0xb22426c6270b59 0xb5c3b7484f8712 0x1dea428c76d0ed2) (w 0x214e3b4876f05c6 0x215627186230cf9 0x215e3b482dd0edd 0x19b242cc3cf09a5))) (q (q (w 0xffc27b485b8caa 0x217e1af868090bb 0x7c2430c6bf01e1 0x9840f84863830e) (w 0x89c11182bc90cb 0x89e1e784da8447 0x1652433c26d076d 0x9d414d4869894a)) (q (w 0x21b62f8867290d7 0x1caa351c6a30d89 0x7a421786ef0e82 0x21be30781f08d8b) (w 0xb2a438c3330686 0xa1c1564873836e 0x21de06e800e90eb 0x117e22f846510a9))))) (q (q (q (q (w 0x3a232c26d075d 0x61c159485587fe 0x21ee19f866e90f3 0x1bc60f486a70de1) (w 0x16b243ec4bb09a9 0xd2c337487f8c52 0x220e32c81f09103 0x1b1a360c7590d81)) (q (w 0x8140f846c78d4e 0x221e2fb8672910b 0xab2444c3ff09e9 0x6cc166488b8696) (w 0x223e1c081f0911b 0x1902448c5310ef9 0x179c339489385c2 0x225e25784ca912b))) (q (q (w 0x185244cc64f0d01 0x18e4165489b8be2 0x227e32b8520913b 0x7a2450c62b0995) (w 0x11cc30946ef8dde 0x229622586149147 0x229e2fc82650c3d 0x222a454c81309c9)) (q (w 0x9b40ef488b8506 0x22b618c82989157 0x21da457c1770539 0x9d414c48b181ca) (w 0x1dac16a876c9167 0x22de1af839e916b 0x16da45cc35f0579 0x126c21348bb87a6)))) (q (q (q (w 0x142c31f48bd879e 0x23061ab82bc917f 0x3a461c55109c5 0x5bc0e448c58176) (w 0x23261dc8410918f 0x154445c862510bd 0x233618c83a09197 0x1a22467c1510b11)) (q (w 0x8b430e48d18caa 0x235602e876091a7 0x1bac46bc7590d35 0xd240f848d9800e) (w 0x235c39348db866e 0x199a46bc42f000e 0x7c0e548dd8bce 0x1a5c34c886091bf))) (q (q (w 0x18cc3484699800e 0x238613a829690c3 0x16aa471c7590e4d 0xa0c15748e58c42) (w 0x23a6085852091cf 0xaf2475c5fd0b65 0xd340f848ed84ea 0x5dc2d643398672)) (q (w 0x4fc181838c91df 0x1a9c352438d828a 0x1a9e10581f08d4b 0x202c15782ad06fe) (w 0x36400748f18506 0x36443a48f381be 0xd5c324868090eb 0x23de0bb81c891eb)))))) (q (q (q (q (q (w 0x222a47cc28903e1 0xd7c47648fb81be 0x23fe298877291fb 0x10da480c6250579) (w 0x9041d049038bee 0x5dc2f185ac920b 0x24261b683b0920f 0x16ca485c15b0ecd)) (q (w 0x82430a490d8be6 0x13fc31f490f8c3a 0x185448786029223 0x245632e81f09227) (w 0xedc1da834106dd 0x1a6c003491782b6 0x8b41d9469b8d3a 0xdd4164469d8466))) (q (q (w 0x187422486029233 0x4240a0491b8c2e 0x247e07582c2923b 0xaaa490c8f90591) (w 0x23640f449238506 0x24960ca892291b3 0xa62493c2d511cd 0x1bac0f449298c4a)) (q (w 0x24ae31482bc8dd7 0x10ba496c6210b51 0xcbc0f847278e4e 0xd1c19a81f0865f) (w 0x196c2ba88e8925f 0x24ce2f885b49263 0x85a49ac20b0559 0xb54491493780fe)))) (q (q (q (w 0x24ee16a880a9273 0x132a49ec5ff0b69 0x1894340493f8772 0x1a5434980069283) (w 0x1a5607584e88d27 0x250e32d85750d21 0x139a4a2c6550d15 0x14cc3c24947895e)) (q (w 0x252e13a82c09293 0x19124a6c0c509a9 0xf7c2db494f8a16 0x254e31584e692a3) (w 0x29246ec31b11b9 0x1d6c364495580fe 0x255e31588c28d93 0x16224acc26b0149))) (q (q (w 0x1214467495b890a 0x25761ef84da919f 0x1eb24afc2410c31 0x18ea4b0c7a30aa2) (w 0x30a4b1c4bf0516 0x4a24b2c0db020e 0x34414c49678216 0x12ec2794969864e)) (q (w 0xc1c182863a92d7 0xc1e12783a0860b 0x211621788450e79 0xbfc1a8455d8aba) (w 0x25b611a809686a3 0xcba4b7c0eb09cd 0x82c1a9432f8676 0x25ce16a864092e3))))) (q (q (q (q (w 0x16324bac16f0539 0xee426d49778ad2 0x25ee25d84d692f3 0x16aa4bec4c30c75) (w 0x260614d897f8c52 0x260e30e84490c2d 0x1a162e486210d09 0x261627386270b91)) (q (w 0xaaa4c3c5030c85 0x8243368633040a 0x262e12e83b49313 0x190a4c6c08f014d) (w 0xdcc0f8498f8a12 0x1fc096499186da 0x13042af84f09327 0x3e426184f4932b))) (q (q (w 0xefc42684ca932f 0x266607c800e909b 0xcc6198834103e1 0x7c24cdc56f0d19) (w 0x9a41db499d84d2 0x1c563ae8714933f 0x7b4142819b0555 0x14402982ca9343)) (q (w 0x181c30486c49347 0x269e31385cc934b 0xcc24d4c50d0c8d 0x26ae1da83b706e6) (w 0x9740f883311211 0xcba484c9ab04d2 0xcec4cf49ab84ba 0x26b624c8594933f)))) (q (q (q (w 0xdba4d7c5e70cd9 0x26c61d883b704d2 0x26ce0cf80eb0595 0xabc15682fd12e1) (w 0x26d611683b492e3 0xec41db826706dd 0x8fe047823e936f 0xedc1b683731339)) (q (w 0x269c273499d8762 0x26ee1f385cc9373 0x25aa4dec1090611 0xee42d6496b89f6) (w 0x8c01282b2937f 0x270e08481289383 0x139a4e2c5f10cd9 0x8bc44249c787de))) (q (q (w 0x27261b8898a910b 0xaba4e5c6370555 0x129430e49cd8c6e 0x1a963528006939f) (w 0xb1a4e8c05d082d 0xcba4dac373136a 0x274e1db83b506e6 0x5124eac3ef0b9d)) (q (w 0x23405349d7811e 0x223e1c3888e93b3 0xaba4edc1ef06a5 0x8dc16349dd832e) (w 0x202c11982ca93bf 0x19640f882338506 0x278e2cc85ca93c3 0x13ca49ac935055d))))))) (q (q (q (q (q (q (w 0xd5c16649e58ace 0x8d40a249e7833e 0x17324f4c385059a 0x27b61f789eb8b32) (w 0x202a478c23311e1 0x12c04f49ef86ee 0xdbc1da49f1808e 0xfbc4a349f382c6)) (q (w 0x3400480e893eb 0x27e602782c693ef 0xccc0f883731315 0xf442d9498b8686) (w 0xccc0f849fb8be6 0x7bc1aa49fd8686 0x18cc345435583d6 0x2806325867e93ff))) (q (q (w 0x1a3c346860f1229 0x10bc47187169407 0x212c50148e38796 0x274c4d5899c940b) (w 0x19ac31785b893a7 0x7c41c1868c940f 0x8340cd4a09922a 0x12c4b64a0b8052)) (q (w 0x20ae280882a92db 0x27b24f7c2d113dd 0xd244c449ed8baa 0x28360af89b69313) (w 0x1a22fc55708bd 0x1a5c00346a18d42 0x1e34f80068d2f 0x7a234fc6e703d1)))) (q (q (q (w 0x1bb40f446e78dd2 0x1ba637c828083d3 0xa02376c6fb0501 0x1c8c21742818dfa) (w 0x1bee392842e8df3 0x10ba37ec729085d 0x1cb421747238e56 0x194e3af8652885f)) (q (w 0x1be234fc75b0d3d 0x1d7436b46f98eb6 0x1c963ae87468daf 0x1b9a34bc75d0d2d) (w 0x1d7437d46e78eba 0x1ade3ac86b68df7 0x1b8236cc7590db1 0x1d6438b46e18eb2))) (q (q (w 0x1ba63ac86e88e2f 0x1d4a36dc7550db5 0x1d5438c47298eaa 0x1cae3aa87328e33) (w 0x7a2003c755000d 0x1d5437e41e98eaa 0x1aee3a086ba8dfb 0x1c6a368c7410da1)) (q (w 0x1d04350471b8e82 0x1c8e3a087228d43 0x1b7a387c7110e1d 0x1c4436646df8e22) (w 0x1b9638886e48d9b 0x1af2356c7110d59 0x1c4438346bd8e22 0x1b4e38886d28e0f))))) (q (q (q (q (w 0xa0237bc7110ded 0x10cc40c42818e22 0x1cb60bb89808e23 0xa5a399c1770b5d) (w 0x10da3a0c17710fe 0xf5400747478ad6 0x1d4e26a84db097e 0x1d562f285e10fb9)) (q (w 0x1d6613c827711b1 0xabc49a80250335 0x17cc24f86148eb7 0x1d1e2b087468ebb) (w 0x197449a83530559 0x223c164475f8c66 0x21fe22086c49033 0x26062d585ad03f2))) (q (q (w 0xa0c507c18d055d 0x22740db800e9423 0x284e249858a913b 0xdcc1da4a158ad6) (w 0x285e1dc84d886e7 0x286608089f10595 0xa1450dc02d0555 0x282c09649a19342)) (q (w 0x12cc25888d6943b 0x28864508298943f 0x19cc33782091105 0x6940d588d88413) (w 0x288e32a868c9107 0xab4016820f0335 0x19cc33786330556 0x289e0cf81c8944b)))) (q (q (q (w 0x268614289a10559 0x96e133825b03e1 0x13d2133c54d1131 0x6a44f148998c62) (w 0x28ae14289bc9453 0x195c2b984c111d1 0x130c07b80c2945b 0x28be06c8107050e)) (q (w 0xafa518c0070d85 0x3fc48c4a3384fa 0x18b248cc28305a2 0x3142654a358b3e) (w 0x28e62bd8a22946f 0x1f2e1ba837d0f95 0xafa51dc571086d 0x19643374a3d8c56))) (q (q (w 0x1c0e0f48702947f 0xdf4511432d865a 0x8140cd4a418af6 0x22622680889487) (w 0x1732522c03107c5 0x38c26a4a478352 0x292e07284d49493 0x15e4526c573086d)) (q (w 0x29460b985aa949f 0x2a2529c1a70581 0x276252ac07900da 0xdf41d949d980ce) (w 0x23403f809e94af 0x296e16882c894b3 0xf8a42ec0fd10b9 0x4b426c844d0056)))))) (q (q (q (q (q (w 0x13f426a4a5d81c6 0x2222530c0e314bf 0x9ec316488981fa 0x3dc07e800e94c7) (w 0x2666080899894cb 0x299e10e821f0cfd 0x29a610e821f0d05 0xbaa535c6050c35)) (q (w 0x29b615982b10506 0x17ba537c15b14ad 0x7e4538c6f90e8a 0x86c4808a6694e7) (w 0x742d74901843a 0x1cbe37c872e94eb 0xd8c15e4a778912 0x29ee0fc85ee94f3))) (q (q (w 0x1c7253cc27b14f1 0x29f600e83c90d4a 0x29fe14182d10559 0x2a0625d84fd09e5) (w 0x288a11fc385047d 0x1ba43754a838712 0x18a42e64a8585ea 0x87410d82c2950f)) (q (w 0x2a2e10e82bc9513 0x18b2546c5990c59 0x16843164a8f8572 0x2a4e01f85cc9523) (w 0x2a5610f821b13c5 0x172254bc5990b55 0x2a6e22d8a9988c2 0x1e5619f833d0f29)))) (q (q (q (w 0x2a4a54ec33f14fd 0x15ec3464a93807a 0x1eec54fc6550712 0x16a2550c7d90fb6) (w 0x5e453a4aa38b32 0xb4419f892294eb 0x10b42158488954b 0x10fc22185ae8857)) (q (w 0x2a9e07f82ce8913 0xdba52fc4bb14bd 0x18cc3374aa98bf2 0x29ca556c2b11557) (w 0x1bc43a64aaf8886 0x19443404ab194f6 0x110c2d44ab386b6 0x2ade2cc8a92956b))) (q (q (w 0x19aa55cc4bb09b1 0x116433e4abb8bce 0xe6a55ec5530b12 0x12ec5304abf86b6) (w 0x2a463318a9094c3 0x296a560c92d0ccd 0xc40074a5b8506 0x19cc2fc819a9587)) (q (w 0x2b165528a9d005a 0x72a563c4c70c59 0x38c26c4ac98036 0x28745364acb8976) (w 0x29b61ab8680943b 0x1a02566c16f0b5d 0x194433f4acf8aa6 0x2b4e30688d095a3))))) (q (q (q (q (w 0x2b5604884970149 0x56c50182690765 0x1d2c2f64ad786fa 0x27640074ad98e46) (w 0x19644de49d994aa 0xecc554861e95b7 0x2afe1888abe95bb 0x2b7e12182490ddd)) (q (w 0x20ea570c361073d 0xdd41d74ae38696 0x1c2c1b54ae585a2 0x2ba61ae839e95cf) (w 0x2bae18883590735 0x13d2576c62f0d21 0x1a32577c3ff0202 0x2bc632a8849111e))) (q (q (w 0x19c2579cab30d89 0x293c27b4af58cb2 0xdc45014af794ca 0x2bee2cc85ac95f3) (w 0x2bf619e80e314fd 0x9c4254815f15b9 0x28a422e85cc95bb 0x2bfe0d485990bae)) (q (w 0x2822580c0dd09a9 0x212451188d10476 0x2c161af880c9607 0x7c446d85f90cd9) (w 0x135c1dc8412960f 0x2c2e1c58a029613 0x1c8a4ddc9bb09f1 0x1a04586c5530a9a)))) (q (q (q (w 0x2c461218ae8961f 0x2c4e2a9854d0e4d 0x162258ac6251171 0x13fc26a4b1788fe) (w 0xd2c4434b198976 0x2c7607f884e9637 0x2c7e134825d03e1 0x10da590c5310f91)) (q (w 0x97c0524b2387f6 0x2c9e190839a964b 0x13c2594c4bb1059 0x2c8a595c3fb0af2) (w 0x2a0427a851f079e 0x37407b80c309ae 0x3a061c4bb050e 0x30e28280c31652))) (q (q (w 0x147e2128027083d 0x135a596c3e5083d 0x286c15644d781ba 0x247e48f84f69437) (w 0x13da4d7c30b135d 0x19f2597c3ff0202 0xa0c58e4b318c96 0x12ec44480c2963b)) (q (w 0x183448940c38a0a 0x2cce040812c9113 0x29259ac5f71051 0x1a2a59bc25f011e) (w 0xab259cc60f0716 0x27a59dc0e3125e 0x116c2c44b3d811a 0xb4c3e24b3f8822)))))))) (q (q (q (q (q (q (q (w 0x11fc59f4b418f4e 0x2d0e18f83a0967f 0x2a625a2ca95073d 0x17a42d44b4787d6) (w 0x112c1f14b49877a 0x2d362cc8b469697 0x16225a7c3eb0821 0x1c6c3a54b519536)) (q (w 0x2d560de81da96a7 0x2d5e1ae81ad0579 0x17225acc1af0581 0x2d445adc45908aa) (w 0x2d763a7860a96a3 0x8605380210149 0xb1a5afc24d0741 0x15c42784b618366))) (q (q (w 0x6060ff818096c7 0x100a5b2c31b0ccd 0x1d142f64b6788e6 0xf4c0cd4b698d3e) (w 0x2db6246859296d7 0x8e404b4b6f8ada 0x10d42b18141027e 0x8e62388406812f)) (q (w 0x138a5b8c5490d01 0x17c43354b738a92 0x262e4c5899c96eb 0xb324cec5f30c3d) (w 0x17e43394b778372 0x13cc238840296f3 0x267c1b883b096f7 0x2dfe2ec879e96fb)))) (q (q (q (w 0xf2a5b5c3d516d5 0x2a25c0c6930e26 0x269c4024b8380fe 0x3ac166819f170b) (w 0x20345c3c81506ae 0x16d25c4c3ef0bb2 0x20125c5c5f5032a 0x8b404f4b8d895e)) (q (w 0x8ec4ef4b8f811e 0x2e4607d800e93bf 0x12ec27a4b9381ea 0x2e5e0cf89ec972b) (w 0x24ea5b5cb6b09b5 0x6ea4fcc28313f2 0x67c1664b99809e 0x2e760ff8a709737))) (q (q (w 0x134a233c45f08cd 0xefc2d64b9f8976 0x2e8e12e83ae9743 0x141c5d2c3d309a5) (w 0x2dae2838b6a974f 0xaba5d4c4fb10f9 0x129430f4b6b96d6 0x24961a389249757)) (q (w 0x2e525d6c0df13b9 0x12942c94baf8202 0x13525d9c5011763 0xb025dac4d3005e) (w 0xa1c5614bb78352 0x2ee626c82b3055a 0x5125ddc60f0d1d 0x162a11ec68f047a))))) (q (q (q (q (w 0x136a5dec4a50a02 0x16421eac0e107aa 0x9d43164bbf8956 0x18342b5868e9783) (w 0x22b606888ac9787 0x83c0cc4bc584ea 0x2f261a28672978f 0x13625e5c3450cdd)) (q (w 0x15bc3474bcd8b62 0x18342be868e979f 0x2f4e1368a6e97a3 0x2ce2596c51f1659) (w 0xd7c1cc4bd58caa 0x19541c5899a97af 0x13cc23884f49337 0x2f6627f84f288e3))) (q (q (w 0xe7a5edc35f0735 0x5a42c84bdd849e 0x164e0b0859297bf 0x13ca4f2c0fd13c9) (w 0x13da5f0c4f100a2 0x2f825f1c0fd0802 0x18fa5f2c4bb09fe 0x127c2ca4be78a06)) (q (w 0x2fae0ae858e97d3 0x2fb62f885f707c5 0x2c12465c1a91195 0x13f442c4bef8aa2) (w 0x100427c4bf18976 0x2fd6193829897e7 0x2f825fbc48f084d 0x15a442e4bf98c62)))) (q (q (q (w 0x2fd613a8bf497f7 0x21b25fec26d0c3d 0x159c2c54bff867e 0x300e25f84d49803) (w 0x2bd2602c14b0741 0x8bc30d4af58be2 0x227e2af889e980f 0x30262b0865b0a41)) (q (w 0x19aa605cbe1001d 0x303e2698c0d8c62 0x25a2608c4470892 0xd7c15f4c1384ea) (w 0x164e2b78592982b 0xa5a60bc4c117c1 0x2040544c198636 0xb7c3204c1b8946))) (q (q (w 0x19541a589c4983b 0x3086247861c983f 0xe6a611c6110c2d 0x100c2784c25829e) (w 0x2e7e1e98b9e984f 0x16ca614c4c109e5 0x2f1e31a85b7178e 0x182a615c5f50b75)) (q (w 0x2aec2d44c2d844a 0x30be2a4858c9577 0x2b4a618c6051289 0x8340cc4ad38ad6) (w 0x30d61c482ce9867 0x239a61bc2d30559 0x30d261cc2d3031e 0x17240cf860510c2)))))) (q (q (q (q (q (w 0xc6c1cd48618b9a 0x147c22583e49877 0x124c4444c3d883e 0xe0c51548898862) (w 0x28ae0f88915125e 0x236261fc26b04be 0x2d5c1608359015a 0x9544324c41857a)) (q (w 0x11cc024840690cb 0x10ba621c41f084e 0x1b12622c4430a32 0x18fa623c36306ca) (w 0xc40cc4c498a12 0x16d42d9820b1897 0x17c4436866b0c5e 0x173411281b0989b))) (q (q (w 0x34c3524c4f8b92 0x130444f4c518196 0x123424c8436913f 0x3156447894498a7) (w 0x19ac10982fd03e1 0xa7c1464c578cde 0x1d6414c429f817e 0x2d8e2608b628eb3)) (q (w 0x9d413c801f0d31 0x31662648299053a 0x316e31783450cd9 0x110c54881ff16d1) (w 0x294c0c14c5d8cce 0x1bac35086d901de 0x1042734a538dde 0x203a62fc0ef0582)))) (q (q (q (w 0x3945074c618aa2 0x318e0808872941f 0xb32594c4fd1651 0x179c2d54c65870a) (w 0x31a631c82ae98cf 0x1a3a635c1951279 0xf82636c6050a92 0x18c427c4c6f8896)) (q (w 0x19f2639c69118e3 0x199a63ac64b0aa2 0x27241974c778bda 0x13624e4cb7d133e) (w 0xc2c5374b7d87a6 0x30863068c2098f3 0xb1a63dc1650765 0x143431f4c7d8512))) (q (q (w 0x3206185889498ff 0x25e2641c63109b1 0x95c4c64979818a 0x321e2358594990b) (w 0x1652644c43d0a8d 0x230a645c4a50a0e 0x323655e84550c46 0x16224dec2891379)) (q (w 0x11b43094c8f88fa 0xf82648c6170c3e 0x127c30f4c938062 0xd144434c958bee) (w 0x27e616a89f8992f 0x2fea5ecc4bb17b1 0x13f45cf4bfb8a02 0x32661698a10973f))))) (q (q (q (q (w 0x278a4f5c5d313d5 0x174c55b4c9b8ba6 0x1d4e2838752993b 0x2a5a3afc6550ebd) (w 0xb444e94c9f8ba6 0x28a62eb8a2893a7 0x2c025b5c93516d5 0x5dc4354b01897e)) (q (w 0x328e0c38aa49943 0x3296291852f085d 0x2f32477c59911dd 0x19bc3398aad0c62) (w 0x10da5e6c0e30696 0x75420d861d0c22 0xc4225819b07c6 0x135426c82ad03e2))) (q (q (w 0x18cc32c8657041e 0x220455686730c62 0x2dfa0eac0e30696 0x23543b84b7f8bb6) (w 0x329e2e988ee91ab 0xbbc0568a9311b1 0x72414d8297043a 0x6a413a88ed0582)) (q (w 0x7240fb82969953 0x32a60d482751952 0xa6a655ca950391 0x72c13a8ca90026) (w 0x16640d485d71953 0x1d443054cad82ee 0x32be0bf829a8ea3 0x4b2658c2db0c81)))) (q (q (q (w 0x2202505ca0b02ba 0x112c3394cb38cae 0x32de0d489ec996b 0x144a65cc2d50c85) (w 0x32ee2c78591094a 0x32f617782f10579 0x87c10e892b0b95 0x32fe1f785c89257)) (q (w 0x195431d4cc18b32 0x17e41a486729987 0x1294283858a998b 0x141c0b48594998f) (w 0x1cf42ad4cc9894a 0x106426a4ccb8df6 0x13e220cc8b109b2 0x9f41604ccd8982))) (q (q (w 0x1ad406a4ccf81da 0x7d40c24cd18d26 0x33562a8881499a7 0x3342643cc870b1d) (w 0x164266bc0ed01de 0x13ec2694cd9893e 0x12342b5859099b7 0x30de1418c3699bb)) (q (w 0xafc15e803d01e5 0x193c2aa867c99bf 0x206e40d867e99c3 0x338e2aa85570d89) (w 0x10da672c5df0821 0x136224ac4a1092a 0x10f42c444a18c6a 0x33a623f86c499cf))))))) (q (q (q (q (q (q (w 0x33ae3bd84ff0ee9 0x1ce2676c0eb09c9 0x32266448cef8dfa 0x33c653b824d0d89) (w 0x33ce31e8ceb0ee5 0x186267ac6130c31 0x1aa267bc20f040a 0x1a8436e4cf98d26)) (q (w 0x1b840d84cfb8306 0x155c34141b18dd6 0x33fe2cc8ba099fb 0xe6c1d0835915bd) (w 0x6b41b288ec9a03 0x130c07c84f29a07 0x34162f8861e8987 0x1db2683c1770535))) (q (q (w 0x1dbc16c88531942 0x21c44a24d098ef6 0x77c01281d890e3 0x3436319866a9a17) (w 0x84e10a82130259 0x85637c87370a85 0xa5c14c801b19f5 0x33ee23484028a87)) (q (w 0x1b14500822511d9 0xc5429d8529188e 0xfa42714d0f864a 0x7bc1a74d118aae) (w 0x7a45734d1383d6 0x34560be829695cf 0x334268bc2d31245 0x152c3934d19815a)))) (q (q (q (w 0x6cc47c4d1b8a9e 0x1a4268ec2cd1032 0xeec46b4d1f911e 0x283e1698a0e9a43) (w 0x241a691c0e509b1 0xaf2483c29b0c52 0x6a415e4d258b86 0x34a60d481cc9a4f)) (q (w 0xb22695c2751a4d 0x5125ccc2c71732 0x312c2d94d2d82c6 0x12dc3164c4b8b6a) (w 0x34c607684e49a5f 0x2f601780bd001d 0xaf2699c69909cd 0x12ec66d4d359282))) (q (q (w 0x34de25d8bb499b7 0xb0a4dfc9bf09b1 0x34ee4f58d3989c2 0x34f60fd82030b55) (w 0x34fe18683170de1 0x220a6a0c8131009 0xa5a441c27704f2 0x22e26a1c31b02ea)) (q (w 0x1b126a2c1a9150e 0x23ba6a3c311063e 0x5d40e74d49877e 0x2e161f78b849a97) (w 0x26e267cccf900c1 0x2e124dcc3f701de 0x1b643754d4d8352 0x6a454382bc9a9f))))) (q (q (q (q (w 0x35462a48d34950f 0x34d26a9c0cb0d31 0x6a41af8d451a72 0x355632586669a73) (w 0xa5a6abc5251349 0x189c65f4d5982ee 0x18ac4024d5b900a 0x5e41e185ac9abb)) (q (w 0x13602684029abf 0x6626b0c3bf0995 0xc2c14c4d63805a 0x2e262a88b889acb) (w 0x359e2d681810b51 0x19f26b4c277052d 0x35b62a98d6b8c0e 0x138a6b7cc9d0d41))) (q (q (w 0x35c61f784b50aaa 0x73a6b9c5c70395 0x122a6bac1730492 0x3d44b2472f8e5e) (w 0x16b24b2c4bf0516 0x27aa6bbc179078e 0x2ad26bcc1ab07ee 0xd6c5684d7b877a)) (q (w 0x25de28089769afb 0x35fe32683150ccd 0x1b126c0c2d31015 0xee444b4d8383ee) (w 0x361e16b83b49b0b 0x1bba17bc2f70205 0x361a6c4c36106b6 0x19ec2714d8786ea)))) (q (q (q (w 0x5434d4d8b8c4e 0x333c0e481cd01de 0x363e22e842e9b1b 0x1d024aec0e112b9) (w 0x18842e54d91877e 0x365602e84149b27 0x1a6a574c24715d1 0x6bc4dc4d9781de)) (q (w 0x88411485ca9b33 0x23b40e082969b37 0x337a6cec2750732 0xefc4834a319462) (w 0x1664654490782ee 0x5445ee4ca982ee 0x368602484f89b3f 0x36226d1c0d30d35))) (q (q (w 0x34626d2c3a1063a 0x12bc40784e3007e 0x4c0bc81ce9b4f 0x36ae2b78a829b53) (w 0x139a6d6c0ef0d49 0xdc4a34daf87ee 0x36c60d583f7039a 0x51402582350375)) (q (w 0x2ad61e28ab49b67 0x26926dac60b0b95 0x36de4f181c902e6 0x138c6dcc45d1661) (w 0x1ce42a24dbb8aae 0x2342034dbd8dfa 0x36fe21080a708ea 0x2efa216c42d0a89)))))) (q (q (q (q (q (w 0xd2c50e4dc18ade 0x370e294842e943b 0x199a50ec15d1439 0x333c46b4dc58bd6) (w 0x27bc3c34dc78352 0x1f6a4f7c7970f0a 0x37263e987bb1b56 0x314a6e5c2f50dd9)) (q (w 0x15bc0a085910216 0xb40744c5382c6 0x37226e6ca9d154a 0x1040e54dcf8aae) (w 0x374e19f8a249ba3 0x15126eac1691975 0x7943764dd78e6e 0x192433e4185830a))) (q (q (w 0x129c6824dd98ce2 0x37763268c769bb7 0x1be43628ddf8e8a 0x19343334de18a52) (w 0x1be46f08dd69bc7 0x37761888ddc9baf 0x379632885c70cfd 0x1e5a6f3c35f0cfd)) (q (w 0x21b45ba834b0caa 0x72c66981cc9bd3 0xda611483689bd7 0x103e00b840f1701) (w 0x281a6f6c56f1975 0x36941cf4def8be2 0x2acc6f8cadf1b4b 0x5dc18c829c9be7)))) (q (q (q (w 0x1c0e381832a9beb 0xa746fbc2030bdd 0x2cc422e86c49bf3 0x37f635086ec9bf7) (w 0x2b5e56b83411405 0x15542ab853b085d 0x144c24684369bff 0x163c2fe86571c03)) (q (w 0x2f241a2866f0b22 0x2a643624e0382d2 0x2a660e581cf0436 0x381618b817d0539) (w 0x1a04341851b1b1d 0x381e3508d891b1f 0xecc104869d059d 0x20341148dfa8d3b))) (q (q (w 0x2d45464dfb9662 0x1dbc42f8699151b 0x12bc28d84e3007e 0x2202704c3c7101e) (w 0x1be422e867d0c92 0x10fc3b385450e6e 0x3622705c77d09c6 0x46c03083991aea)) (q (w 0x1ab456f8df30296 0xfd4559842f0e46 0x138c01f843f1c16 0x132c1df83c7101e) (w 0xc7c6e24df3895e 0x37cc3258dfb1b8b 0x138c3b5876f1566 0x37ce25784cb087e))))) (q (q (q (q (w 0x11742178a8d0d49 0x2a3601f8b310c96 0x12bc2658e091be5 0x1d9c571877c9be7) (w 0x1dac704c77f15c7 0x383629585291c17 0x3b4707cdab0ed9 0x1a941fa842e9c23)) (q (w 0x12bc271803f1c22 0x1d9c0ae8dec9c23 0x1dfc708877d0a7e 0x1374262863d0eee) (w 0x38341e3843f101e 0x37b625784cb1be6 0x5cc304827b0ddd 0x166464f8a290c5a))) (q (q (w 0x179c3b680ed0d42 0x1dfc339864905a2 0x211c19f887b1ba6 0x167401f876b0efa) (w 0xf1c25784e3101e 0x1dfc1be8c529be7 0x38363b887770ece 0x37cc29f8529151a)) (q (w 0x138c40780eb1bda 0x132c1df83c7087e 0x17043164a8d895e 0x37ce28d8ce11bdb) (w 0x37cc709c3f511c5 0xfc21f8b81016a 0x12bc27183ef09c6 0x376c3b04e15901e)))) (q (q (q (w 0x1dc40e78241049e 0x38541e08017003e 0x376e3bc87770efa 0x199c0ff85c70391) (w 0x2cc43258249063e 0x2acc6ed85291bf6 0x376e25784e3087e 0x1dfc3bc88410ef9)) (q (w 0xfbc7094e159bb6 0x17cc2b084369c27 0x59c30f8cdd177e 0x9041278761094e) (w 0x5c00f8771039e 0x14a43b38e130782 0x376c3bf8e150a7e 0x12bc265843f09c6))) (q (q (w 0x238a253c7790eee 0x7c6b94cdd87de 0x2cc422e8cdd002e 0x10fc5ff877d0a52) (w 0x1de43b584af09c6 0x314c289858e99bb 0x1d9c2b7837d02c6 0x1dfc423877d0a7e)) (q (w 0x1ddc253876f19ba 0x1374262863d0ed6 0x12bc265880f01d6 0x1ee442087b4894f) (w 0x17140e545138f6e 0x314e35180f08f6f 0x14a436283111bad 0x35ce1888de299bb))))))))) (q (q (q (q (q (q (q (q (w 0x1c963928ddd0dcd 0x86c12483f519b9 0x5c00f81cf0396 0x237c5c04dd7887e) (w 0x237e20783ef0352 0x376e1e083e911ad 0x381a253ca8d094d 0x22043b34a8d8d4a)) (q (w 0x14c43be8ddd8a66 0x2b7c2e38db69bc7 0x192433e845d0e46 0x1dbc2918ab31bc6) (w 0x381e41d877e9b6f 0x1df43b3834b1b6e 0x14c425784e30ed6 0x6943624db78a66))) (q (q (w 0x10fc6db4e1587ea 0x1b1c00180f09b6f 0x117470bcca511c6 0x378c324867d10be) (w 0x1dbc291803f087e 0x378c60f877e9bc7 0x1dac3bc877d0ece 0x138c5c685330a62)) (q (w 0x237a60fc80f095e 0x385a6f1c03f01da 0x307a70bc523087e 0x16745624c1f9b6e) (w 0x179c52886ee958b 0x37641b183650c42 0x329422e8cfd0cfa 0x1db407686a50d42)))) (q (q (q (w 0x1dac3be8795158a 0x138c2998531007e 0x1dfa528c80f095e 0x211e3b5877d108e) (w 0x307c29883c714a2 0x2b1640388e294a3 0x72c0cf89910599 0x24940b78ac5002e)) (q (w 0x1d9c3b682d1154a 0x3ac3b587790efa 0x29445c684e31bc6 0x10fc257880f183e) (w 0x129c29985310a46 0x1dba253c4af0996 0x23d41d84a51908e 0x29b416448f58cde))) (q (q (w 0x26441644a6d8c92 0x2ab42f38acc958b 0x14f446b4acd8ce6 0x2b2260fc0cf0a56) (w 0x33c34c4ac98026 0x4c00d81ce99fb 0x314e6298ade9b6f 0x1a6401f80ad1b6e)) (q (w 0x2b43b78ab31a72 0x12bc271803f094e 0x19847054dd9901e 0x223c109861a9bc7) (w 0x59c5df82cf0d0e 0x1d9c3b082830956 0x67c3bb877f0eda 0x36dc0e58241049e))))) (q (q (q (q (w 0x3146d380130036 0x2b467e880f01d6 0x203c25784e3007e 0x1d840b38dc08427) (w 0x93c3bb877f0ece 0x1dfa343cda71b6e 0x14f429587771c22 0x14fc3be880f019e)) (q (w 0x129c6ec876f0d0e 0x2ffc56687788d0f 0x171c5984cfd867e 0x6c67e81cb0efa) (w 0x13240628da70026 0x138c1478687094e 0x31467e4dc1895e 0x370429f877d0992))) (q (q (w 0x1a1e14784a70d0e 0x138c67ec03f0d31 0x37664078dc1895e 0x1baa54eca9d0ed9) (w 0xc5c14e4e0b848a 0xe444a04e1182e2 0x7c14d829d039e 0x21b43bc4e19802e)) (q (w 0xa640bb8e1b8616 0x386454682790536 0xfc265843f1c22 0x1dac40784af09c6) (w 0x354e0698d529c3b 0x12bc271803f1c3a 0x2a3270ec76b101e 0x132c708843f1c32)))) (q (q (q (w 0x2b7c18b8bd6951b 0x387e34d86a10dd6 0x387c0698e190995 0x387407688fd0342) (w 0x1a1c3b5876f1566 0x203c25784e3007e 0x5c40fb829c9c33 0x387e0fc81ce9c3b)) (q (w 0x1a0c327845d1b79 0xfbc1e54e218d02 0x22b47108d890e36 0x21ac0bb88de9c43) (w 0x203c271803f01da 0x237e25784cb087e 0x349e1b1827b1a4d 0x1cb2343c6870ed5))) (q (q (w 0x1d9a6fcc1771bf2 0x21b46ed83450a56 0x1d346fc87790796 0x138c01f86a50e3a) (w 0x132c21f8661101e 0x2aac34e4e23895e 0xc2c1ba81630d3b 0x389607582790532)) (q (w 0x5d41e38e1b0539 0x203c3b68e251c46 0x386e46f84af0996 0x1de40bb84c90b5d) (w 0x2f242f3834510da 0xec2711c0d10ece 0x388c70d4e2586de 0x388e04e8cf89c37)))))) (q (q (q (q (q (w 0x205e13a8171102d 0x38663438e1b1c31 0xf1c14d82791bb1 0x386e25784cb02ee) (w 0x1dda40bc177102d 0x38843ec4e199c32 0x12bc265843f09c6 0x14a418a8dfa9c43)) (q (w 0x9e414c8e211c4f 0x5d40bb81711bb2 0x12bc265843f09c6 0x14a41928dfa9c43) (w 0x9e413b8a8d0fb2 0xfc710829b053a 0x132c21f880f09c6 0x389c3be4dfb895e))) (q (q (w 0x10fc27182790532 0xcaa710c4af0996 0x171c70a8b310a56 0x86c70e869f0dfe) (w 0xa740e581cf04ee 0x138c0ba80170536 0x389e25784cb087e 0x9e414d81711c41)) (q (w 0x37ec1c78e271bb2 0x12bc271803f1aa6 0xd943754dfb901e 0x152710c80d064a) (w 0x38843be4e29811a 0x1a6c6938817052e 0x9d407688df01a6 0xfc70c86871bf6)))) (q (q (q (w 0x1a1e257880f09c6 0x1c8a6fdca9d0ed5 0x250433e8dcb08ba 0x201c37d4e198c4a) (w 0x38540e54e2b8d7e 0x14bc71580f09c5b 0x12bc271803f0a46 0x3462715c80f015a)) (q (w 0x12bc271803f0a66 0x6a40e54e2f901e 0x38bc718c0130036 0x38ae34384a71c56) (w 0x38be403880511c5 0x38ce32882ef0d01 0x148c26581751c5d 0x386e2578e1b0a5e))) (q (q (w 0x9e45468e271bb1 0x138c01f8e1b0536 0xfc6a9880f095e 0x2a3640784af09c6) (w 0xaec19581f70391 0x38846958dd986be 0x1c046938817052e 0x3b446f80d30d36)) (q (w 0x38ac2998a8d04ea 0x203c25784e3007e 0x36ac40046878d0e 0x10da380c7c50fee) (w 0x2a3624988df893e 0xfc693c1750d31 0x5c62981ce9c37 0x386c14d827719fa))))) (q (q (q (q (w 0xfbc5c04c53807e 0x33f621f817502ee 0x1cb469e86650bdd 0x1a943a683ef1702) (w 0x138c01f84cb087e 0x18a414e880f095e 0x14a41954e1b8536 0x1a7c71686ff0a56)) (q (w 0x72c0e78e1d0436 0xa7413b8e1b002e 0x10fc6298cfd0536 0x12bc271803f0996) (w 0xfa41e54c53901e 0x1cdc39c86f90e32 0x384a38cc43f0a8a 0x121c04e4cfd887e))) (q (q (w 0x1df204ec1cd00c2 0xc2c67e85291c0e 0x9e414d829902ee 0x138c2658c530006) (w 0x314e34384a7095e 0x1c9a6fbcdf70e81 0x382a709c53b0a52 0x33e40e5424b8496)) (q (w 0x1a6c375824b0436 0x33e618a8d688497 0x94a214c4290859 0x94e24380998132) (w 0x23ba216ce230399 0x354c62944878992 0x203c25784e3007e 0x382e05686989ad3)))) (q (q (q (w 0x203c25784e3007e 0x1a1c109876a9c37 0x3832109cd6918a6 0x386c067876f07de) (w 0x138c0758c530d0e 0x84e109880f095e 0x1baa629c1c3082d 0x2e026b4c1c90342)) (q (w 0x3102706c4cb087e 0xbcc3294e1b8352 0x5d44354e218a36 0xfbc7064e2381a6) (w 0x389e71184af1942 0x38ae352873b0851 0x10b204ec0770139 0x27604e8445087a))) (q (q (w 0x1abc35287350446 0x10b634b86ab0d36 0x1cd4216808b0139 0x1a6c35986af0d4a) (w 0x2760d486970d56 0x26203bc07704a5 0x22c03b8445087a 0x1cd404e892b038e)) (q (w 0x1bcc35986af0d4a 0x1a6c36781570352 0x38ac13a81711c36 0x32f4125407781a2) (w 0x1dc0e4829703ee 0x384a03bc2750352 0x1dc1fa808b8d36 0x3b47118e2707de))))))) (q (q (q (q (q (q (w 0xbe4316407781de 0x3404528409d857a 0x369c350811d0232 0x138c3438077094e) (w 0x203c07680ef095e 0x129c6d3853f0426 0x203c25784e300ee 0x1dc2538e310426)) (q (w 0x12bc109880f09c6 0x2e042078d4a80ef 0x71e0018e2e82af 0x387414d82771c59) (w 0x2e04207815702ea 0x138c01f84c9038e 0x148c5c6880f095e 0x201c65241578a5e))) (q (q (w 0x55c2658c51038f 0x203c25784e3007e 0x84e2be843682af 0x144a0abc15700ed) (w 0x14cc29886871c12 0x210a0abc15700ee 0x1e0a129c51310f6 0x1d346fc42f993de)) (q (w 0x103e1e382790d4a 0x132c14d852f0a62 0x37dc399442d82ee 0x31443a6852f0992) (w 0x138c407803f085a 0x24043442d895e 0x55c2168076810f 0x35da216c0770a62)))) (q (q (q (w 0x14cc6d385138b32 0x10b4253815700ee 0x55e13b8ade80ef 0x10b64208a830f89) (w 0x21b41858975140d 0xfc46ed44a78be2 0xec6e843bb8776 0x1524541876c8d0f)) (q (w 0x1ace01b81ca8d5f 0x1dc39ac6af0ef9 0x139c01e86b28f07 0x1e0c3bf46878d0e) (w 0x22b40ab83988d67 0x362439c85450632 0x384421f87230dfa 0x57465d41578996))) (q (q (w 0x131431e87770ece 0x34439cc54909ba 0x15542ab81570f07 0x12bc35980770aa2) (w 0x210e244842e82af 0x10b24bac4a70ef1 0x10b63bf877d0a92 0x132c1dc89750ef9)) (q (w 0x27be2f88bc892eb 0x35de3fb87d30f1e 0x1dbc3b38e030ef1 0x34426e84c51aee) (w 0x10b42a889750efa 0x103a4bac549095e 0x5dc265829b0912 0x15542ab8842881f))))) (q (q (q (q (w 0x1a1c2078c510d66 0x18f40ab897502ee 0x30ca0abc077095e 0xddc51140298052) (w 0x1ace02c8414881f 0x210e0b883230539 0xf1c62282790d49 0x5dc265872d0536)) (q (w 0x30ce22d8d3292eb 0xa6c4ba83c704f2 0x25d60bb84af0996 0x1cdc27380ed0d25) (w 0x1c6621f85450e32 0x173a39bc0ed0171 0xfbc21781a108c2 0x1cdc70686a514a6))) (q (q (w 0x317c7118313022e 0x10fc13a82990a32 0x21ac0b884af0996 0x35de07684e694a7) (w 0x346c471869b07de 0x10fc52987190a9e 0x317c71184cb0a32 0x156a38cc4af04ea)) (q (w 0x173a3a1c7431c56 0x294e0d48d2b0cf6 0x32c62880d10e85 0x2edc2708a528e87) (w 0x1dc38c85190e86 0x12bc13a8c5f1c46 0x153c652474382ae 0x1c6462887431b4f)))) (q (q (q (w 0x12bc13a8c5f00ee 0x14642a2471982ae 0x1cec06881770912 0x21ac6288da718a2) (w 0x9d462f871902ee 0x55e03b84af02ae 0x9e45c08ddb1a65 0x26942e74545895e)) (q (w 0x1b1439e81a50ab6 0x70c20a47198df6 0x70e38e83cb0b9e 0x1d0e37881a50b9d) (w 0x1c6422b84610386 0xa640b8831519fa 0x14ec29885450536 0x151625784cb0a32))) (q (q (w 0x10540e682450915 0xfc402c87310346 0x91647186fb0d8a 0xf2c38d874b18ed) (w 0x115c2738037082a 0x9dc148824508b6 0xa4634381710c4a 0x139c230803d0b9d)) (q (w 0xc5467e82451703 0x1a1c0b882910532 0x146429d85310a8a 0x2a62122c4af0996) (w 0x18a413b83251c5a 0x5d400b829b053a 0x132c28c853b048a 0x30cc7094245895e)))))) (q (q (q (q (q (w 0x34c25786870d36 0x11042f642918196 0x2a661bb868c8a8b 0x1b0c22d80f109cd) (w 0x12bc6288007085e 0x104a003c0cb01a6 0x3782619c3f100b2 0x156a699c53b0486)) (q (w 0x1cf469983991b12 0x146429887230df6 0x116c5c04d338a76 0x156c3258c769703) (w 0x1c8c37d874b0e7a 0x2e0429d85190a62 0xa440b88295000e 0x1dc12285190a76))) (q (q (w 0x25d2003c4af02ae 0x1c0bb86870522 0x1e0ab8077095e 0x115c23086a50385) (w 0x33f4273871901da 0x14c429d8171062a 0x132c43585190532 0x12bc13a8c5f1c46)) (q (w 0x9160d485ce8387 0xa5622d829188c2 0x70c065869b1c26 0x388c257827518be) (w 0x70e003815700ee 0x68447b821d11d9 0xc5419286a10dde 0x5dc43582970196)))) (q (q (q (w 0x9d47118c5f0386 0x1e2578157000e 0xf2c35280b5138d 0x156c6f284e682af) (w 0x32ec3bb41c381e2 0x1cf435f81c292eb 0x2620e1c1cb0df6 0x160c2c286b10736)) (q (w 0x7940f382f10386 0x643768dcb039e 0x55c001801f002e 0x1be421786f50e26) (w 0x132c21f85190e46 0x663148a9b095e 0x1aca04cc6dd0309 0x1c8c1e5845b08ae))) (q (q (w 0x434380990e36 0x146421f8019000a 0x1c03b84af0996 0x266420877e8033) (w 0x1a9a0abc77d0e02 0x19ac5038d130cb2 0x6163da88310ce6 0x21b42f882a3140d)) (q (w 0x79e1f7896e8387 0x70c6628b7513c2 0x6143bc876d0772 0x616088838f0772) (w 0x70e127814b1b49 0x10fc6de818511c5 0x171c6c48ad0830b 0x72c273824915be))))) (q (q (q (q (w 0x7c00b80f1039e 0x1c0c246a78006 0x1c8c37d86bf0d4e 0x10fc03b8557095e) (w 0x1dc28c81570efa 0x1b720abc4af0996 0x10546f583cb0e36 0x115c2738037007a)) (q (w 0x139a0c2c00108b6 0xfc402c8deb007a 0x61439188e30dba 0x37343b741858002) (w 0x1f145ff87ba8d4f 0x1a94055876b0d4e 0x10bc6de8111098a 0x132c28c843f030a))) (q (q (w 0x192443d46a7895e 0x1edc3b7876b0c5a 0x7c00b80f109ce 0x1bec35f86a70006) (w 0x132c28c843f030a 0x6140ab877d095e 0x642658519087e 0x662578077000e)) (q (w 0x155c3be88471b9d 0x10fc0c281570032 0x1dc25784cb0a32 0x15442164019800e) (w 0x6603b801902af 0x2dd4216c62f0b65 0x1de4358c5f10d4f 0x3260648c1e8d67)))) (q (q (q (w 0xc2c1d0824f0ec1 0x32ec436814902c2 0x1374262863d0ef2 0x1dba36ec5490eee) (w 0x31436e876b153a 0x6400380770efa 0x1ee454187ae8033 0x1dc0ab80188dbb)) (q (w 0x55e14a8cca8033 0x72a14ac0ed1465 0x333c352801f002e 0x10bc37ac1a90ddb) (w 0x55c2ab84af030a 0x12bc265843f0a32 0x139c01d8dea8e03 0x1b5c34b80ef034e))) (q (q (w 0x1ede0b78dee834f 0x181431488c10d1d 0x20c60d482450b9a 0x36d2423cb391411) (w 0xb04161862906ba 0x156c39f87290352 0x1ca628c845b09c2 0x1cf40d380cf1bc5)) (q (w 0x139c05685190ab6 0xa4438084af0e52 0x1dc00380190e52 0x47408c839a834f) (w 0x34e40d3877c823b 0x195412941a78032 0x1c33081a70efe 0x3246684253837e)))))))) (q (q (q (q (q (q (q (w 0x6a466789b91592 0x1dc38082530aae 0x6fc3308019000e 0x27613d809c84a7) (w 0xa466678ac901a9 0x156e564853319a1 0x132c29786ed085d 0x6a466789b90ab6)) (q (w 0x64129854f0a96 0x1c03b84af0cc2 0xdc6f54253837e 0x1db22adc4e7007a) (w 0x116c2ad470185a2 0x1ad435c86f90db6 0x156e002800101aa 0x334a394c64d14c5))) (q (q (w 0x1ae43438db10db6 0x1c25780d519a2 0x58c3bb46db837e 0x1d9c19e8a7e8e7b) (w 0x14fc3b5876f0eda 0x1cfe06281bf000e 0x1ddc3b3816912e9 0x152431e84dd098a)) (q (w 0x14c43b781bf00ee 0x94c3be896f8a7e 0x26e607d82cc84a7 0x12bc6ff81850de9) (w 0x6fc03b8555000e 0x116c66546f58a76 0x12bc68c8a3389ce 0x1dc28c8531000e)))) (q (q (q (w 0x1afa531c53b037e 0x139c392c0f10e4a 0x90c1248cdd08b6 0x156c53180031b6e) (w 0x1dc25785190a76 0x14c412981bf000e 0x335c5194a638a7e 0x298c2988007095e)) (q (w 0x6fc03b85190a7e 0x298e5318e310a76 0x93c18f8c5d0391 0x1841b0835b1b12) (w 0x17142e08deb1402 0x2bc27389c70c5a 0x1c8c2ad86db1a32 0x14fc325853b0aae))) (q (q (w 0x1b7c25780070aaa 0x1dc5318dff0d5a 0x3372030c1bf04a6 0x1846db82430492) (w 0x14ec03b85570a62 0x14fc0df825314c6 0x7140aa839e80c3 0xf2c1b5841500ba)) (q (w 0x7a438e86d10e16 0x173c0d286f10dde 0x332c22d845708c2 0xe822adc31f0622) (w 0x105402e81c502aa 0x1d2c369871b0796 0x188433385ed0e9a 0x552356c5c90b9e))))) (q (q (q (q (w 0x1c5436883cb1b2a 0xe841b587090e1a 0x7940f182490732 0x116c22b84610d5a) (w 0x1464265855b1996 0x14ec29f853100ee 0x6fc12984af00c2 0x90c124872486d7)) (q (w 0x5c6eb81cf09ce 0x14fc2988003003e 0x146429d84cb030a 0x1dc003825300c2) (w 0x1c622adc4af037e 0x552356c311063e 0x7fc1d081cf00ba 0x1ab469986670492))) (q (q (w 0x37fc47186d307de 0x156c1b585570c96 0x14c403b85190996 0x12bc030853b0a7e) (w 0x1bba1b5c1bf04a6 0x1bd40ab455b86ba 0x14ec29885190996 0x1dc030836b095e)) (q (w 0x14cc0d34061837e 0x55e12981bf00c2 0xa4426581850dd9 0x14bc65286bd0352) (w 0x69c2a7854b02ae 0x12bc12980610032 0x660df800700ee 0x1860e6803709cd)))) (q (q (q (w 0x32aa0abcd3d0651 0x146466541859c2a 0x8941108a00834f 0x192c53381c904a7) (w 0xca628980d48523 0x18b413f81850ddd 0x16642d586630bd6 0xdae3318a34830b)) (q (w 0x1f2c39e833d0761 0xbe43b5876f0e02 0x69c22d84e701d6 0x14fc257853b00ee) (w 0xbe60df80070a62 0x139c33385a70309 0x18b413f80b502ae 0x55e391864b0b32))) (q (q (w 0x18b433382f10501 0x1a9434385a30b4e 0x192c6ff870702ae 0x132c1e382f90aae) (w 0x146429f853b0e7e 0x6fc0038077095e 0x68c03041578032 0x1be434f8adf08b6)) (q (w 0x35466886b50d76 0x116c230837880c3 0x6fc29d8077034e 0x16a206ac0190a62) (w 0x68e2cc81851522 0x6120d3c6b70651 0x351c33341858e46 0x61427380b506d6)))))) (q (q (q (q (q (w 0x26920c2c64b0522 0x3624316867f04fe 0x12bc0c281730b46 0x14ec2ab87230c96) (w 0x6fc03b85190032 0x2bc0d184e6830b 0x12bc0c284cb015a 0x6429d85570e46)) (q (w 0x55c03b80d50a32 0xc443744185837e 0x168c2d3862d0cce 0x132c1e3869b0d0e) (w 0x192c3938185034e 0x12bc28c80d50aae 0x6429d800700ee 0x35629f81bf02ae))) (q (q (w 0x55e06a81a9199d 0x1ca40c2c24b1ad1 0x68e34d859f0bd6 0x68a0c2c69b0309) (w 0x6120d1c5a70d0e 0x18843338311063e 0x8aa0c2c6870b56 0x118c23081a106ba)) (q (w 0x1a8470986eb15be 0x34e451941a78d36 0x168c39481a701de 0xefc0d1818502e6) (w 0x35429d84af078e 0x1464298896f0032 0x6160ab81bf00ee 0x1820d1c01915f6)))) (q (q (q (w 0x68c00d8a9104f6 0x25bc29d80070bd6 0x14fc0df80770a32 0x12bc0c284cb02ae) (w 0x18206ac01901aa 0x2b0453a8311063e 0x55c0c284cb01aa 0x1dc25785190a7e)) (q (w 0x6429d81bf000e 0x146e3406192de 0x146bc869a800b 0x162a7854b1a36) (w 0x6a404e83691a75 0x1df204ec5991452 0x1dbc3b587011ba6 0x642ce81bf000e))) (q (q (w 0x1c3c04e40d580c2 0x12bc2a78551194a 0x6406a81bf00ee 0x35606484ca813b) (w 0x1dda0abc0610ef9 0x11247004185813a 0x16442c786730cae 0x55c19f818510f6)) (q (w 0x152431e84dd098a 0x6fc04e80770e7a 0x1dbc0df80070ed6 0x1dfc578876c813b) (w 0x1c3be86dd0a92 0x1dc2a880610a92 0xf1c0024185837e 0x61400c81bf00ee))))) (q (q (q (q (w 0x29ec53a41a38a5e 0x68c26580051b52 0x61429787230e96 0x1dc257854f0a96) (w 0x160df80610032 0x1ddc0c2ce0f0efd 0x28720d1c157000a 0x36f43b383c5146e)) (q (w 0x2efa0d3c7770b3a 0x9fe3b0824b82c2 0x69c29e87230386 0x152431e84af0eee) (w 0x141c780610032 0x6fc03b85570a32 0x1dac0ab809d0346 0x1dfa002c1bf000e))) (q (q (w 0x15240ab876b1606 0x34e40df800700ee 0x1da4002c09d000a 0x661368d86800f) (w 0x3144030c27518bd 0x9b44cf89f280ef 0xedc1a08370813b 0x1e3a0abc26d076a)) (q (w 0xdc20d1c15b02c6 0x69e1d883b704c2 0x10520e1c18b1855 0x21941d64281806e) (w 0xed2178c36f0523 0xd0c199837110ca 0xdb443241a7834e 0xdca17cc3b70762)))) (q (q (q (w 0xbe419989fd10ca 0xca61c58bba85f3 0x7c4144812f0611 0x12bc03b43699a3a) (w 0xdae5498c4e80ef 0x60a019c0790065 0x189414b436d8b4e 0x118e169800686e7)) (q (w 0xa5c2a181f50731 0xc3418b86ee8a27 0xde461689ea8b3f 0xfc61f884e68d5b) (w 0x1daa11ec38b0479 0x1a3a35dc76701a2 0x3bc1f846bd8c0a 0x223c19c8b7887e3))) (q (q (w 0x2b8a1c3c3870f1e 0x25d2368c5330a62 0x14fc3be46d382ba 0x152458146db8e72) (w 0x2d82368c6d10db6 0x3ac42746db911e 0x1ba60ae86ba8dbb 0x27a368c6d10ed5)) (q (w 0xce441d46f5811e 0x55e16b81568e17 0x7c2387c5310eed 0x76c38ac25904ca) (w 0xa5417b87368e33 0xa6c265801f0d36 0x12bc030827500ee 0x153c65287350d9a))))))) (q (q (q (q (q (q (w 0x1464299852f1a36 0xbde38787770da2 0x4a403f810903e1 0x25d2366c339025a) (w 0x60a392c5810a92 0x57439247358daa 0x18f426e84c50ece 0x6143be472585ee)) (q (w 0x1dbc0b48156830b 0x37220abc7670eda 0x32ec2c0883502c6 0x14fc0c282f68e73) (w 0x1b4c3b341858e4a 0x7f40fa809a85ef 0x1cfe2e2862c8da7 0x1b5431685a30305))) (q (q (w 0x1cdc35286930ca6 0x7c18981170646 0x14fc43582990996 0x18413a872501a2) (w 0x1425786d1030a 0x63c68b41178a32 0xe141bf81f0830b 0x1b462cc8c4e8ca7)) (q (w 0xa4208bc1170efd 0x63c6f742918212 0x1cde075880e8e4b 0x14c42998ae30ed5) (w 0x95413083688f1f 0x34721b4c377075e 0x19541b483430e6e 0x69c3b6877d06ee)))) (q (q (q (w 0x1dbc29888510efa 0x69e08b8007000a 0xee4205841f0ee1 0x11546528c51112e) (w 0x1374288858908fa 0xf9c2c084c50c7a 0x108a1b4c4af09c6 0xfbc3b883b900e2)) (q (w 0x1d846a98423912e 0x1444003836902a2 0x1604262863d09ba 0x12bc271803f07ce) (w 0x45c3c781a7101e 0x1cde32a8bca834f 0x14cc3b385310efa 0x14cc704478f8ede))) (q (q (w 0x71a471c76b0a62 0x1d8421184af00ee 0xf9c471836902a2 0x1e3c40780ef09c6) (w 0x13140038511034e 0x45c31e84af09ba 0x17e441441a78b02 0x168c710862c838f)) (q (w 0x15d410943698d4a 0xa6465783688427 0x1521b4c4cb0536 0x2c0a02ac1b50126) (w 0xfc6a940938426 0x95c19c442389c6 0x127404080a9025a 0x29541f28dbe8b47))))) (q (q (q (q (w 0x55e0ab877687cb 0x1d9a1ceca950739 0x14fc17b478f91e6 0x15bc31e84dd098a) (w 0x1df217bc1a70eee 0x15bc3b582f71606 0x2c0a17bc1a70eee 0xeec06a48e38ade)) (q (w 0x35629584af07d2 0x1dda295c01f1c19 0x169c70648f3834e 0x9e400f83bb0cce) (w 0xa6414e84cb0c4a 0x19c24b7c529095e 0xda429546018c02 0x34521b4c4cb0536))) (q (q (w 0xc34377452b862e 0x14fc0ab4a1d8a86 0x1ce20abc007034e 0x13140ab84dd0ade) (w 0xeca0abc8f30c7a 0x1ce6198810910ca 0x1aec29f80d506d1 0x50411e87390ece)) (q (w 0x1cf41be84e30ade 0x1dbc40780eb01da 0x12bc0ab827500c2 0xbdc14781a7022e) (w 0x25ba06ac00711e6 0x55e01f831b1aa6 0x1db41b4cdab0ef9 0x12bc271815711e6)))) (q (q (q (w 0xbdc06a8117101e 0x13742628974822f 0x5742b781a70c7a 0x23cc13a88ad0ece) (w 0x35617b80d5022e 0x316208bc09b02a9 0x3543bf41558632 0x1e540ad88f481ab)) (q (w 0x1dbc3be876710ae 0x154429885330ed6 0x2720abc0d5000a 0x55c00387770e7a) (w 0x42417841578ede 0x55c3b541a78252 0x1dac002885682af 0x6dc4dc415782ae))) (q (q (w 0xb0433c873e85e3 0xbd46f642f7857e 0x223217ac64b0cfa 0xd2433cc8db0ca6) (w 0x1cfe0b182f88e73 0x27ca3cac5e70b5d 0x23ce1a1833310ca 0x139c40d85c70585)) (q (w 0x206e06a835f095e 0xf0426580130825 0x26e61e08d2091eb 0xd7c34185c71a69) (w 0x28ce06a84af09c6 0x30dc49a8b930cf1 0x15443bb46799932 0x28440074a3581aa)))))) (q (q (q (q (q (w 0x3ec07a80071423 0x298e3b684630eda 0x16b42d4801b0301 0x13240c0c7790b32) (w 0x3546ff86df000a 0x284253ac0071872 0xfdc35280ab10e6 0x30e41418779078e)) (q (w 0x37fc0038a750996 0x298c06a84af09ce 0x3a439c76d08c6 0x19e43be4a1181ea) (w 0x7d41d046798506 0x1db4231867894c7 0x1b42439c00710e6 0x1b94368c779193a))) (q (q (w 0x138406a80051bfe 0x1c3b688731872 0x1c3b684630cf2 0x199c0fc8bd68dcb) (w 0x3372439c64b063e 0x6042ce8a758c12 0x1544002801d019e 0x37fc35286df1402)) (q (w 0x206c077835f052a 0x1b9443985570a76 0x29d2067c0d502ae 0x33c265853f078e) (w 0x28046ff86a510e6 0x155c2a884af0a76 0x3bc06a835f052a 0x33e37281571036)))) (q (q (q (w 0xf140c0c7250ef1 0xee400e86a5085e 0x1a402a838c90e7 0x10dc007809507fa) (w 0x104408581070ee2 0x10e421e80110252 0x36f466b815d0696 0x19d443980c90ece)) (q (w 0x15442a48007071e 0xad451a85570aaa 0x1384075835f052a 0x33c3be80d501de) (w 0x15637281571036 0x10bc35283c70301 0x15426583b9087e 0x206c07780cf0efa))) (q (q (w 0x12bc372835f052a 0x155c2aa800702ae 0x3ec165405581aa 0x1e3c1418463036e) (w 0x1c6204ac53f0eda 0x286c19b88db0366 0x2ac074818d0046 0x10bc3b682830d4a)) (q (w 0xcde39c8184819f 0xf1c07487790176 0x33a074c4c50022 0x139c2ab855507ee) (w 0x1db407484af098a 0x138419b86d08dcb 0x1df423186e501d6 0x1c8c37180050eda))))) (q (q (q (q (w 0x44406a85570aaa 0x10fc2a880951b7a 0x31426585570aaa 0x2a3a04ac0d5095e) (w 0x165c2e485cd0cee 0xf1c3bc818f0b6e 0xa5427080ef0d4a 0x10bc04a835f1036)) (q (w 0x31426583b9087e 0x1c0ab84af00aa 0x15606a85570aaa 0x384a04ac7250f91) (w 0x138c01f80f10d82 0x132c056880f095e 0x2cc422e880f095e 0xcde06a84af09c6))) (q (q (w 0x12bc26580c50cf1 0x1b8e2cc8ab48da3 0x1c3b684630da1 0x386219bc055066e) (w 0x14a42e0862d016a 0x138c3258b310a76 0x1b4606a880f095e 0x1543688679000d)) (q (w 0xd2c0c246e58eda 0xf1c3be877901d2 0x370400386e50eda 0xcdc02a880f0da2) (w 0x2d04231809481d3 0x146e083c701d2 0x1b441dc880f000e 0x33a04ac33700aa)))) (q (q (q (w 0x166431688810c9e 0x6043b6828314da 0x1df4231867907ea 0x25400180b50eda) (w 0xfc0758007098a 0xee440784af09c6 0x35421f80550da2 0x55c02a8a33066e)) (q (w 0x3ac6d740558ed6 0x33e0ff8296812b 0x1e0a074cd891401 0x132c06a80550aa2) (w 0x1cfc3b74157895e 0x124c2c841818efa 0x194c48e81f0866f 0xcc4148814088c7))) (q (q (w 0x122c20a429186ea 0x139c08f80370296 0x26e41dd810503fa 0xa7413c82770306) (w 0x142578319115a 0x1cc4264855100aa 0x1b7c37e86cb0df6 0x155c2aa843f085e)) (q (w 0x4161df83c101aa 0x338c08fca670731 0x245a0fece051b12 0x2544b743bb84da) (w 0x3ac27380550636 0xeec3b34095895e 0x132404a853f0ede 0x7fc00f836c812b)))))))))) (q (q (q (q (w 0xdb618d8667053a 0x27a43b382910edd 0xdb429f8549012a 0x192c6ff86df0992) (w 0x1406a805502ae 0x58c0ae8786812b 0x13241b6853f012a 0x3543258dff0dbe)) (q (w 0x1ddc002805502ae 0x242204ac0d50aa2 0xdb4428429182ba 0x37fc36f8055000a) (w 0x2540ab80d50c96 0xf2a04ac1570992 0x189413b801f03fa 0x41418c88ad053a))) (q (q (w 0x1c4c39184c900aa 0x15542ab843f0df2 0x21440c0410581aa 0x10fc6de81050eee) (w 0x155c2aa8551000a 0x1db404a815701aa 0x10fc0828dbc812b 0x3542ab85550aa2)) (q (w 0x25604a8006820b 0x132c06580d30115 0xbd41b683668117 0x384c37d86d90e12) (w 0x192c29d84c90a52 0x2cc422e808b0452 0x203c25784e3007e 0x15406a8005101a)))) (w 0x157812a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,756671264831758421),(12,106115154387104),(16,7674638256168252850309),(20,98967322140813),(25,59243416400319521383055493),(38,113263121064079),(42,544992735355641908),(48,391858251249393671),(59,15089828512194930057237),(67,918828891648401543),(68,887303695062114436),(69,37782068178787747295043590),(73,140204712755381),(74,4464580492431599509558),(75,68010157747887788702957702),(76,16980418686),(78,8301904129064598577312),(94,108312298430598),(97,1121514519011074229),(100,382848851226304518),(103,490925348289396781),(106,567520080482197589),(116,14905541237436853002284),(130,307045703586168307838165229633),(139,5841571674519511303467430418939912),(142,35738288889877),(143,4686022469615054454831),(170,25692219610256156664193030),(171,4612231011162743545910),(194,1031427681043259561),(209,106113677393948),(211,477901681466855204862767112340),(216,17531416839961858464342022),(225,125907236135081),(227,17114833069),(234,1139536064345972893),(243,83018967040073),(244,220455974060076),(260,139100838830254),(265,17114587340),(266,3542180232303420735516),(273,30239925592079),(275,972894631259349140),(281,828762948898250902),(284,122609909424262),(286,1148539962515521686),(287,8781474434586324025489),(290,495453138313469993),(293,15101313169),(297,69827377356839),(301,106115355779217),(307,69825498669118),(319,15101313040),(320,3837283095438648598535),(328,1013416031379972253),(330,47832917008403),(335,837771247731761301),(354,105015776960646),(376,855785096552456327),(379,38386900023472686910291990),(380,9334921797192467685536),(386,124258908332187),(387,292766963879641105),(404,17114579119),(406,37478951172067865758367772),(407,106115557138606),(408,106115557081245),(411,123709957988512),(412,139100905914525),(424,9298023808193998979227),(426,1135011022027219100),(436,140202833535100),(437,88859885105833825941127191),(439,12953575596),(440,140200686117036),(441,67623992074276),(444,60480119676998),(451,77078356061845239093788700),(454,628940642424331266672850813070),(462,31435797845051312538247200),(490,972894630990553221),(498,310373079781169005871327851073035450851464),(504,391858252457369607),(519,1148557008100139191),(524,7859258841836291530886),(529,232759024658543927256024277013),(532,1567320846488952860),(533,1513259508011958288),(534,138004548853956),(535,224306412503116),(559,69824827482127),(561,67102135280663800793243798),(562,869299194305118377),(563,38387453479846891496267846),(568,972895731106570390),(579,3837377677626752442389),(580,57181383270436),(586,123709689569425),(592,124808865546388),(595,1139536612959887380),(609,999917878961954963),(619,7969952822025031950483),(649,2028401911310838193864330094723078),(655,972891882211819653),(661,454899300049502253),(673,247606143699950350403966746630),(674,1639370194458026028),(685,14905261980171605827628),(686,4649007398023202455628),(713,1148541614534819985),(719,1819489987679658030),(721,5131957245894737778965655049085064),(768,1139548158437064877),(809,12819292332),(828,6789226077374068719740),(834,4685968447862150316094),(835,3837314625581896466439),(841,213856219611140),(842,83019436843078),(843,216055242866692),(844,243207025469734916),(845,218254266122244),(846,76471679389625042762727574),(847,213858904293420),(848,222652312633348),(849,3318039),(850,224851335888900),(851,139104060481732),(854,110621361619237880587731014),(855,140204711862326),(856,16980418756),(857,16980148324),(859,3252501),(861,98966516178965),(862,140202632265839),(864,3252503),(866,3320765255823988736044),(867,3350807),(868,3186971),(870,9334836215603663110289),(873,2951681734118866010120),(875,3219749),(876,3252517),(877,77075810226508335091646633),(878,1148519072331612183),(880,3252519),(881,57181383336013),(883,216057927548972),(884,1013408883010084885),(885,217707194990636),(886,1012666387416795292665098059782),(887,222105241501740),(888,224854020571180),(890,6494042131851214160008),(891,3350833),(892,213861052039244),(893,216060075294796),(896,106115288703030),(897,37479061866046405432672284),(899,3350845),(901,140204712509597),(903,15033409621),(904,1139531116745236680),(906,12483698857),(907,3252549),(909,3318085),(913,222657145061452),(915,217709342736460),(916,563003834994483255),(917,3285329),(918,3984965149811403989012),(919,3542180230654153293840),(921,3984965149812410720297),(922,14315123785353289572356),(923,140204712665245),(926,12953329760),(927,9335065917328413089961),(928,3837377668281373466665),(929,123616723807704897261240361),(931,140202833862860),(936,1783494729120989230),(937,1013427027636813958),(938,1026930674324283433),(940,18135842856281024290144260),(941,68915560935102388437680265),(942,130857253478605),(943,77078282130749907755303060),(967,99515802632220),(970,1067410293070004260),(981,756674014953111592),(987,139103590449189),(997,106115690905654),(1026,51682885648457),(1027,53332153090127),(1028,828761848849604741),(1029,855785096552554646),(1030,69827377741886),(1031,51682885672982),(1032,6383316631413488566420),(1033,69825297276990),(1034,51682885574678),(1035,2576009637333004807194080471728132),(1036,9408668240540568223894),(1038,123710025089228),(1039,15101321420),(1040,51682885394454),(1041,138003206545556),(1042,1139540462594072724),(1043,34088551882774),(1044,17114833132),(1045,1013428127551529110),(1046,7969952822025367494789),(1047,981885336094474395),(1048,9408839333888450289705),(1049,1067469668241670228),(1050,1134995625105686592),(1051,119305065365576),(1052,119305065463880),(1053,17114833084),(1054,1116981226327769152),(1055,51682885673030),(1056,17114833125),(1057,238715522013962260),(1058,192970331111500),(1059,140204511576236),(1060,140204712566957),(1061,140200551858348),(1062,3837377677628094578708),(1063,1148519072331612310),(1064,101709120978984),(1065,101712879157288),(1066,968384434159108228),(1067,101716972797992),(1068,972894631594926281),(1069,140204713017532),(1070,999917878962102407),(1071,572024229194113079),(1072,631416522429119541329540169798),(1073,837769048171552933),(1074,106115355779241),(1075,869298094524932256),(1076,123709555286176),(1077,30240126828564),(1078,16980418748),(1079,140203773083820),(1080,1148557006153957565),(1082,846777897163399315),(1083,959366236432547972),(1084,6936804533563641110676),(1085,139104999710901),(1086,118761685950612),(1087,32946549349750620708782124),(1089,1955584579586215960580),(1090,105015844151461),(1091,16980222140),(1092,1148556458747240655),(1093,9334881264245931221140),(1094,7010591510958125162646),(1095,140200551833772),(1096,16912228437),(1097,16711590057),(1098,16980082797),(1099,47834460618772),(1100,1130522268155822230),(1101,139104194699472),(1102,63777626210742464689619076),(1103,1139534415481462938),(1104,46733808001044),(1105,139654017376430),(1106,130855844028613),(1107,139102180974761),(1108,572008835561537558),(1109,869295894495019144),(1110,382841706011574301),(1111,454896551270359060),(1112,117110136283270),(1113,32989040254996),(1114,136901613240372),(1115,571992890495336480),(1116,571992890495352870),(1117,1031448573777617060),(1118,972894631259349128),(1119,16711852233),(1120,105007051849766),(1121,572010484829143110),(1122,83023128215684),(1123,743151116342337574),(1124,887266306565939270),(1125,4685909891719199383593),(1126,292763116058705949),(1127,436900845800923153),(1128,140204713033950),(1129,130855843782823),(1130,109960826789897),(1131,3320765255821304053764),(1132,2140029502323630850052),(1133,139100905971886),(1134,1067421839351357493),(1135,123709689569486),(1136,32989040255012),(1137,140204712927413),(1138,554002134774620196),(1139,828762948898160788),(1140,1126021967331868829),(1141,1139536614974398660),(1142,34088551882790),(1143,468429891147571241),(1144,828762948898046100),(1145,9335065917328748642473),(1146,3837305618384789487621),(1147,3837377660034230853670),(1148,100617327853740),(1149,9334881264245931221125),(1150,571992890495377446),(1151,14228103265),(1152,69822679752751),(1153,139104127500494),(1154,97311141625888),(1155,3726625148993387438100),(1157,12953329692),(1158,125909249663172),(1159,15973613741),(1160,16711868629),(1161,1135037963283595468),(1162,140204578291884),(1163,106115221553309),(1164,118210453495989),(1165,1135037963283333292),(1166,8191210155471317213334),(1167,67103352950434537419497510),(1168,7010591510958058078358),(1169,846777897297813668),(1170,8449437548707872874653),(1171,1121496924677243028),(1172,67623992074260),(1173,468404601105014822),(1174,554002134774620228),(1175,103915996954781),(1176,140202431103133),(1177,139103590695076),(1178,828761849185280148),(1179,71333560125763489279221905),(1180,1121499673590669476),(1181,1121500773102297238),(1182,1139536614974136484),(1183,108307600261140),(1184,69825297104947),(1185,140203706245310),(1186,140204713033918),(1187,47834460635158),(1188,819740900598652982),(1189,30240126844950),(1190,118761551708181),(1191,136903493492920),(1192,1031448573777313925),(1193,47833453846550),(1194,62870636653085369849487502),(1195,572010484829044787),(1196,7674624745369370738828),(1197,436900845800652817),(1198,1031443076219117701),(1199,130857723101233),(1200,9371909852130196578344),(1201,1126024165952250003),(1202,117110270566547),(1203,986391683225854100),(1204,562996686222671901),(1205,1013431976379195542),(1206,113260906021007),(1208,623979815286658158755778363540),(1209,16711606453),(1210,9150584977339186413664),(1211,1013428127618637984),(1212,118761550553109),(1213,972895731307806868),(1214,1126024166086426771),(1215,486445941139071012),(1216,2109620692289712716710386317246500),(1217,15973589168),(1218,495453139454443542),(1219,136904298913976),(1220,1139511872942645421),(1221,1139516820946346144),(1222,7674638264415596716168),(1223,136904298897592),(1224,106115691372716),(1225,6936754982421794029713),(1226,1013430327178879174),(1227,972895730301067411),(1228,118209782145156),(1229,140204712927407),(1230,125908041703600),(1231,869295895300382880),(1232,8412562077158187901096),(1233,896317493198864519),(1234,4685972943763988234284),(1235,57180175253542),(1236,136904298799288),(1237,106115557138609),(1238,1013428677173125280),(1239,139104999022653),(1240,106115490054304),(1241,828762948695810071),(1242,7121271975400583848096),(1243,869298094524858513),(1244,27203967239142594794635270),(1245,67103316034402006403399718),(1246,9224227824150620070045),(1247,64383048193579887799058468),(1248,846777897163235461),(1249,846779545021554836),(1250,139105000005820),(1251,47834259333142),(1252,1148524020201070752),(1253,1022420481855627428),(1254,1022418282630906004),(1255,130856984846512),(1256,3837283095438514528273),(1257,106115154485408),(1258,495453139454468134),(1259,8191210148874247389329),(1260,62871559003799854209187985),(1261,9298023808193663434908),(1262,8449437547608159715461),(1263,1076461478293684399),(1264,76473819184913246393303190),(1265,60480119676966),(1266,9408852906269715611783),(1267,828762946816958503),(1269,66527232049190),(1270,55531176271910),(1271,139103590424733),(1272,6494006103054195196039),(1273,1013416031379914924),(1274,47834460659734),(1275,116558702747783),(1276,1121500773102297223),(1277,125909249663177),(1278,139101174472878),(1279,140203706007731),(1280,69827377872958),(1281,140202632265900),(1282,140202632233132),(1283,1139540463466348708),(1284,140202632134828),(1285,68917073599636132253114516),(1286,106115490054289),(1287,7859137233649826865285),(1288,100615448477828),(1289,123709958062287),(1290,140202833805519),(1291,117112082432069),(1292,4361173682034490242070852326752391),(1293,846777897163571333),(1294,67128042189046841967775577988491526150),(1295,3136320334185749331972),(1296,382843355748802580),(1297,140204712902846),(1298,9335079425378516115624),(1299,752158315597078564),(1300,60479917973545),(1301,1148517422460141725),(1302,139102919516317),(1303,118209647976595),(1304,25994192765705135744663556),(1305,36573843389496063555018807),(1306,8264686337757771653205),(1307,81919321194564),(1308,140204712845502),(1309,1148540514956067020),(1310,45633893752854),(1311,16980082875),(1312,140204712845505),(1313,1026918033095172228),(1314,1026932878649893029),(1315,468428242014363689),(1316,972894631594729629),(1317,972894631594729605),(1318,122609976590540),(1319,14967038156),(1320,69277554573364),(1321,38387232123412259082248233),(1322,62871559003799854209179781),(1323,1148524020469465248),(1324,53199119357155448965890183),(1325,869299193969549462),(1326,564565040962561218607280554141),(1327,118211795820692),(1328,968391031363379357),(1329,292766964148117536),(1330,14429642884),(1331,69827176046639),(1332,69825296998447),(1333,129756332163183),(1334,75866884406893704238850142),(1335,1148524020469465245),(1336,4575283472122610548780),(1337,4575283472122610548785),(1339,3320778767723590647824),(1340,69822948237350),(1342,25390246441303524251942918),(1344,999917329072070806),(1345,140204712902839),(1346,19042574141505591390339090),(1347,468412848314703913),(1348,30239858483222),(1349,247725470584791078),(1350,15101280465),(1352,4612176966317611827237),(1353,57181181501447),(1355,59380608049188),(1356,1148555358832697527),(1359,140204712845495),(1360,7932964712101116903478),(1361,59380608049220),(1362,1139516820879220900),(1363,968378385771675814),(1364,139104127295679),(1365,16980082867),(1366,1139514071965794452),(1367,558506283218092081),(1368,37480722140567033904218156),(1369,69825297129531),(1371,57181382828039),(1372,118211795779732),(1373,9335178458385259184196),(1374,572024229395554336),(1375,572025876515348512),(1377,108312969494662),(1378,7121271975400583823510),(1379,549493036313624597),(1381,968391031027835037),(1382,76471494881629913486237764),(1383,572024229395554366),(1384,69826370846779),(1385,140204712927439),(1386,932341890627543180),(1387,1148539963723727005),(1388,4021840617514677665836),(1389,9334908288592877338781),(1390,1139521219596877969),(1391,1819489987478298665),(1392,571992890025566240),(1394,869298094457921712),(1395,4648863265240792809516),(1396,292764215503224849),(1397,562985691509088288),(1398,1148548762098712766),(1399,7969961829224622252167),(1400,1148557008100057269),(1401,314465183056012789434441646124),(1402,139103590383803),(1403,972895730703843460),(1404,140202632290476),(1405,57181383196708),(1406,959372835784401053),(1407,55530639253545),(1408,118761551470739),(1409,140204712902837),(1410,572025878461554743),(1411,1139548157161939118),(1412,534854480019477858642341445640),(1413,140202632143020),(1414,1824027674583752780),(1415,14942434723934132338750),(1416,292764215503298592),(1417,1783495277937418316),(1418,572024777003687974),(1419,436900846203641888),(1420,136903627808916),(1421,139101979713693),(1422,1148536114828992693),(1423,12953534641),(1424,1135007168165748790),(1425,981902929958609095),(1426,7674633752568625479820),(1427,562985691710226461),(1428,968391031363379333),(1429,972895731106570441),(1430,68916741666351189388239046),(1431,8191327264457543311495),(1432,69827377872990),(1433,7564011834922329342097),(1434,17114833101),(1435,936844940499099788),(1436,17114808495),(1437,7859141737249454276765),(1438,6493974569610130817159),(1439,3837359659931050475552),(1441,562985690770808864),(1442,3837377666632240193568),(1443,468428243692281929),(1444,4612154448320548937801),(1445,1067478469435760772),(1446,468429892959723593),(1447,468418347013840964),(1448,468428243826499616),(1449,2990405),(1450,55012618830098828113281158),(1451,35737819299887),(1452,30239925387271),(1453,57181181976655),(1454,1765480330611507246),(1455,292766964148076561),(1457,1148538315999994054),(1458,563017030878896181),(1459,131405062922374),(1460,4021840609816753848364),(1461,557137400394735482188583993492),(1462,8302034751047723458720),(1463,1013428677307343008),(1464,122604070322238),(1465,122601385640006),(1466,16980590821),(1467,7010591510958125006983),(1468,16980082861),(1469,65289927305007556807803014),(1470,1031441426750709908),(1471,109962438058089),(1473,62870636653085369849487496),(1474,468426044132106278),(1475,455617246650613463977835413567),(1476,455617247499303321650231697481),(1477,125909249466541),(1478,51682885673033),(1479,6457112614906776092808),(1480,100615448576132),(1481,12282159236),(1482,972895731307823254),(1483,91815999627337),(1484,7010591510958326530216),(1485,855785096552300583),(1486,4575283472122610548773),(1487,125908511531209),(1488,3837377684775725768740),(1489,869299194305118383),(1490,1031443076219551945),(1491,1031448024021876937),(1492,123709488275604),(1493,129757473218736),(1494,8449437547608159789189),(1495,7969961830873688367239),(1496,1013431976446206112),(1497,1013431976379097248),(1498,118761551708293),(1499,30239925542934),(1500,64383048373767858728108166),(1501,140202632265903),(1502,123709958054089),(1503,123709957603473),(1504,549493036112338997),(1505,140202833731774),(1506,382841706145816605),(1507,8449559153044570308740),(1508,139104060186781),(1509,139104999710877),(1510,1139536614101786781),(1511,140203706294462),(1512,17114456254),(1513,1148524020469407901),(1514,17114833071),(1515,571992890830938160),(1516,1121518367436087446),(1517,571992890830938144),(1518,292768063391268881),(1519,1013431975909269661),(1520,999917878962176135),(1521,999917878962151559),(1522,1121518367436087431),(1523,16711950551),(1524,123709555318944),(1525,123709958062237),(1526,1139541011276013700),(1527,4686035998007800373303),(1528,118211795853513),(1529,8191322758109539254407),(1530,562980193548083220),(1531,972891332455989384),(1532,1130525566757953671),(1533,123709488177287),(1534,129756332302505),(1536,1148541614534877392),(1537,118761551200403),(1538,292766964349378577),(1539,1071986467646464175),(1540,1148541614736162970),(1541,8191327264458146988164),(1542,16980476115),(1543,1139540462594072772),(1544,1139529467276435661),(1545,562996686356914205),(1546,571992890495352854),(1547,999919528296767623),(1548,562985691106394148),(1549,7563957791726800871560),(1550,16711688373),(1552,140201625723056),(1553,129756265054383),(1554,436884902144081949),(1555,67103352950441144154128518),(1556,999919528296767638),(1559,1013428677374115935),(1560,140204712640623),(1561,3837314620635906121735),(1562,1148518522240155798),(1563,846777347407683732),(1564,1031424932129874068),(1565,562985691710398496),(1566,71637267500358471861739718),(1567,1148517422661345425),(1568,160948829681991723534728085508),(1569,8818516562414382162116),(1570,224307687710798),(1571,38386715538020300621275180),(1572,16711950549),(1573,8707894651362471149736),(1574,139103590318248),(1576,1842018980395655174),(1577,31435023117832311015792677),(1578,1148557009173799084),(1579,139104999694510),(1580,3136257273893818130438),(1581,1139540463332106397),(1584,572010484829167638),(1585,7932928714643804070023),(1586,828762948495523990),(1587,1067410293070250020),(1588,950360688592978068),(1589,1139536614974202029),(1590,140200484135007),(1591,1067469673342738564),(1592,1130525566690705558),(1593,77077802650529023699435670),(1594,572025879535558743),(1596,1148524019664003133),(1597,7121298999746992775313),(1598,855786745887121574),(1599,16711950537),(1600,16979435581),(1601,138003005079700),(1602,7674633757517434462344),(1603,123709555335328),(1604,37480021200333676290342940),(1605,123709353959584),(1606,4685909891720273322016),(1607,114905475432480),(1608,139653815861422),(1609,954875284611965093),(1610,139103322087600),(1611,139101979811997),(1612,824258248953725061),(1613,66527836282918),(1614,66527231664135),(1615,66527702065188),(1616,454893802491289620),(1617,9334921796642577686697),(1618,224306882322510),(1619,544991084812869673),(1620,3837377661134078025766),(1622,55529028624425),(1623,454892702778163205),(1624,16711606441),(1625,139102919237789),(1626,139101979844796),(1627,454911396019626025),(1628,136903694672053),(1630,33539064520742),(1631,495453140192780361),(1632,495453140394106953),(1633,1148557008368713906),(1634,16980025517),(1635,123709958037705),(1636,1013427027637182621),(1637,4649011904371877331020),(1638,999919528229519510),(1639,47832447107091),(1642,572010484829069334),(1644,123709957972128),(1645,123709488275652),(1647,10256777048639016419346),(1648,69826371084375),(1649,38386900045993434027507756),(1650,4464566973385440542788),(1651,53332622811168),(1652,240187571441019956135555612716),(1653,119311306784854),(1654,83019436843090),(1655,191870819483724),(1656,1825617434191872281639170223775790),(1657,136903760986196),(1658,9372008953319546814638),(1659,130855843766437),(1660,68723436593188),(1661,114912388505734),(1663,468429892288585764),(1664,14905261978522136944672),(1665,69822679785519),(1666,139103590547632),(1667,454892702778335252),(1668,6825835794757451161620),(1669,828759099802173573),(1670,16980476083),(1671,38388006841631757058891829),(1672,572004986935435337),(1673,864795044384989340),(1677,1783478785128718412),(1679,9408965508355497320620),(1681,959382182505652357),(1682,499953988624900146),(1683,16322454104337234301960198),(1684,468404601037856776),(1685,34088551882793),(1686,8302034738402198470798),(1687,549493036447842323),(1688,423386199232012307),(1691,118761685950597),(1692,4685941416916590977065),(1694,468429893160902701),(1695,1842007985816510510),(1696,572008835561627710),(1697,4611978781543580901381),(1698,4685941407570742140969),(1700,3837377677628094717993),(1701,3837161484502867968005),(1702,3837346153530214768681),(1703,161082346160172),(1704,1004372540053184550),(1705,3136189716049103593478),(1706,69827377856572),(1707,38388006958735793737646124),(1708,454896551270432809),(1709,495453139924344905),(1710,51682885574707),(1711,3837377684774920200197),(1712,454910297112125460),(1713,810742502202318997),(1714,103907406004244),(1715,722988418740655753939327975428),(1717,69827176415311),(1718,69827176439887),(1719,14942407690786529492996),(1720,69825095983177),(1721,68726725025851),(1722,3837377666631099293704),(1723,391858252256043027),(1724,544991086087839751),(1725,468429893161033801),(1726,69826370871355),(1727,68726724976693),(1728,855784546662424726),(1729,27203708975711765798461486),(1730,108307734503444),(1732,1819524072808636460),(1733,4685972948712528855103),(1734,982955826473883111824445194263),(1735,15053115172981817532478),(1736,31435797935129352399659049),(1737,67627347935270),(1739,14647106637931078631428),(1740,57180443566087),(1741,57181181829167),(1742,2398355985748178935849),(1743,436884902143926289),(1744,8191322758105713942663),(1745,14647097629632178044934),(1749,140204712927415),(1750,15089828495700107870212),(1751,47834258915335),(1753,8191210145026426536086),(1755,468400752277233669),(1756,572025878461669447),(1757,572025877991931983),(1758,4575224925327454732316),(1761,1837537373148790860),(1762,563017030409134125),(1769,9335079428127295185064),(1770,74961702850856957379092637),(1772,3523690625415377754365941893889187209097216023),(1774,1139548156825706581),(1775,117270416639039205540323372),(1779,572024230267854903),(1780,1139536611953852444),(1782,549500182938050610),(1783,139103590449316),(1784,122106193546838133239447581),(1785,4685882870122576142386),(1786,3726535066004918345748),(1789,1139516818529370164),(1790,17531416866987303042596868),(1794,454899300049461268),(1795,16980082814),(1797,243207025671061508),(1798,247613700556333164107648778244),(1800,292763115857453076),(1801,217711691604046),(1803,2028481146425340089351534157160454),(1807,4021858607171692167176),(1810,869298094524956832),(1812,7305658333200229924999),(1817,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752941,get4 s2752941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc40784230995 0x5520c0c09500aa 0x221c40f4155807e 0x31640ae830b12ea) (w 0x1374262877d0ece 0x55401f85810c7a 0x203c25784e300aa 0x20d400c4155812a)) (q (w 0x1dbc16b873f0b02 0x660c0815702aa 0x7620aac6b30ef9 0x1a0a0fecd0b033a) (w 0x316217acd89134a 0x10fc39182f5062e 0x1ddc291803f07ea 0x203c25784e31566))) (q (q (w 0x22344fe846485eb 0x1fec3e982d706ea 0xb5c48b436d81d6 0xeee3c487cd04da) (w 0x17c461e8149191d 0x1df43b38bc91316 0xdb429983bb0ede 0x203c25784e307ce)) (q (w 0x3545c6815705ea 0x131431e84dd0a22 0x15404a81810032 0x60417a876f05ae) (w 0x35404a801900aa 0x123c30940198eda 0x1e00c8006812b 0x10bc00cc43d0821)))) (q (q (q (w 0x23d407686a51372 0x12bc03083ef09ce 0x155c2aa8055000e 0x138417b415781aa) (w 0x88c08b839e8303 0x287208bc35f1202 0x45c3718513062e 0x111436786a900c6)) (q (w 0x1a6c34986a1087a 0x132c04580d31b7a 0x45e13a88ad06be 0x45c0828d0f18b1) (w 0x139c07685570aaa 0x9d403081570302 0x12bc02a800501aa 0x7c46b4105800e))) (q (q (w 0x45e265829b087e 0x1a6c37583651b1d 0x38cc00f81fb0d4a 0x10fc62c829b02af) (w 0x375435d42f58992 0x1dbc08b82f7898a 0x604273810501da 0x13742a485550aae)) (q (w 0x9d414780d50c7a 0x15400384af00c2 0x117404541058b02 0x10e440f41179662) (w 0x45c2148dbd05ee 0x34403b873b1be6 0xa3c31e84dd0996 0x1604257806104ea))))) (q (q (q (q (w 0x1dbc07682f5107e 0x41441f8a33101e 0x354257806104ea 0x28d4082c00700aa) (w 0xa6421f8156822f 0x55e13a84cb0536 0x26e10081f70135 0x54c04d86d3052d)) (q (w 0xd941b185890dd6 0x32946c7845508be 0x1b3c41f82750a5e 0x1a4c35480630eee) (w 0x34406980770d36 0x203c0768b8d02ae 0x41408b883f1466 0x3542578061000a))) (q (q (w 0x1baa002c00700aa 0x2c7c1d9400786c6 0xb740b1809c80ab 0x1de002877a80c7) (w 0x236c4b8409b9962 0x20c092409d855a 0x3560c5893c8107 0x41619e8879034d)) (q (w 0x45e12c81b503bd 0x10da0a9c56d066d 0x19452c41578aea 0x69e2ff81f08303) (w 0x2012100c22f0289 0x12bc6b042f58a92 0xdb6449807685ef 0x16dc2da802f18dd)))) (q (q (q (w 0xacc1428862805f 0xf1c26543bb855a 0x60613181808797 0x1dda131c70f0ef9) (w 0xdb43b544238a66 0x10a61be868c86db 0xf8221ec23b0671 0x16cc2da84470322)) (q (w 0x2822222c66b0c5e 0x155c271445f9616 0xf442dd44e187ea 0xe0c38a45118be6) (w 0xebc554866c8d53 0xd04307891a8d67 0xa4c2d643418662 0x3052365c62d0996))) (q (q (w 0x155c58246cf84ea 0x12bc077808b0da3 0xd8408f408b877e 0x1b4e1dc8a36823f) (w 0x1b3c07780ed0a25 0x1b7e13a831b06be 0x3a372c01f1441 0xe42e646fd9346)) (q (w 0x8b40de47198826 0x14ec29486c48e4b 0x22e04586de8e73 0xb3a36fc3831239) (w 0x22c367473b870a 0xdb40df876d0ede 0x1dc441c88688117 0x1604002808b0f07)))))) (q (q (q (q (q (w 0x1e1e4dc84ca8117 0x22a40dc50d10d1 0x49a045c77f0136 0x211c06281290422) (w 0xefc32d810b0996 0x33644448779086e 0x9c5aa409b8ade 0x70c0c583e10012)) (q (w 0x8f436f8a090e2a 0x1314204809b03ce 0x32c429f876719b2 0x26e2b78077095e) (w 0x26c3b888391761 0x22c2b78581000a 0x14fc0ae87668117 0xf9c210408b8116))) (q (q (w 0x22c3be409b80ae 0x79e2b78bea8117 0x1c3a108c10b024d 0x1d9a045c77d0116) (w 0x245c3b3423d8a7e 0x32c43b6827512d2 0x22c1b6826d05c6 0x2362045c77d00ee)) (q (w 0x7c2654835835e 0x1b5241fc29b1c1a 0x60c29181030d92 0x3b405c8317061a) (w 0x20fc14c829b0006 0x2e6257853304ea 0x60a081c091014d 0x1b2614c829b062e)))) (q (q (q (w 0x314425784e11949 0x13861b68c6101de 0x7c2423cd4f0305 0xd642ad48638bf2) (w 0x2dd431789328ab7 0x21ce2ff885a90d3 0x21e65ba864910bd 0x1a9e2fe83d10d4d)) (q (w 0x1c0a39fc2d70e7d 0x121420a470383f6 0x1a164d286849103 0x235e65886cf0ed9) (w 0x25c093834d010d 0x10dc32b810b0cde 0x1d9c0ae8153177e 0x314421784390eee))) (q (q (w 0x31446b80eb01de 0x15542ab854901a2 0x15440458cb10eda 0x19ba043c07706da) (w 0x21c5c648d78cae 0x21c40d8770810f 0x1dc3bb876702ba 0x1de2043c36d01a2)) (q (w 0x13843b6481b90f2 0x21e04380771962 0x1b3c07780ed0f0d 0xdb425785570aaa) (w 0x1dc658876d010e 0x20e431f44e1971a 0x138403b80050f0f 0x23d6658876c90f3))))) (q (q (q (q (w 0x143c31f490980ee 0x1a942a88d8e923b 0xf2c44b83c51186 0xd7c13a84af107e) (w 0x242463080ed01de 0x21c1b6887909c2 0x1b2c3248aba810f 0xf2e25783bf0b32)) (q (w 0x1aea270c3390cdd 0xa3c3bb899b0e16 0x62c49f85ba8d97 0x266c2b78a090bfe) (w 0xf2c36587770ef2 0x14257877f0f0e 0x1b2e043877e8797 0x138632a8b3909c1))) (q (q (w 0x15d42be86a7086d 0x1a9e385838b1446 0x1b2c385c4e10ecd 0x1dc04583cb0a66) (w 0x1d9a03bc36d010e 0x214c32040878a66 0x58c47988668117 0xf2e00483e086db)) (q (w 0x36ba365c175102d 0x294c271481781de 0x826117820890cf 0x21e633985e70e65) (w 0xd8c3658dd9052d 0x154427282751a56 0x1a4c37f80d10cc2 0x32c257881701a6)))) (q (q (q (w 0x20fa365c63d0f0e 0x1b2c6678ca104ea 0x1b2e0d484af102e 0x214c36583ef10cd) (w 0x1b2e31e84af0c82 0x190237fc30b0e81 0x24263b688f385b2 0x242249ec48513a1)) (q (w 0x1aea365c76f0d96 0x242614787378e6e 0x24fe2cc81770b55 0xa643bc830b1389) (w 0x1db413a86551a12 0x25be320863d05b2 0x1b2e365877f1212 0x195434584771445))) (q (q (w 0x1b2e365876e9213 0x1b2c4b8cc1d0ed5 0x27f456e46cb8ede 0xa74640872c92eb) (w 0x236c4398a089337 0x187a439ca230716 0x316c2d98b1f0836 0x175c3bc85f115ea)) (q (w 0x143c60e86bb068a 0x160426e84c50c7e 0x106e32082e30ed2 0x205c27280ed107d) (w 0x1db413a841b0bae 0xb6417184af0ed2 0x131431f850f0812 0x1b2c320858109ba))))))) (q (q (q (q (q (q (w 0x106e60e876b0aa2 0x29443bf873712dd 0x1dbc60e841b0cc2 0x1cde0388c848837) (w 0x214c2f18c4d0ef1 0x307431f863d1072 0x1b2c20d864105c6 0x16da20dc77b0ede)) (q (w 0xdba1ebc3d7032e 0x123c30f45b78686 0x195c58f83d1086e 0x17843fb46cb8b66) (w 0x21940ef483f8f4a 0x2bd431786ca92df 0x1daa365c5f1138a 0x1b2c3bc49a3867e))) (q (q (w 0x106c00285d30ee2 0x274606888b29373 0x21942f88bab0845 0x1dc43b487790ece) (w 0x176c4dc83450666 0x108e20d80050ba6 0x12432c5dd1a91 0x108c20d89b98bb2)) (q (w 0x108e65189908837 0x1524f4c4a51a09 0x169444b4a1d86de 0x6cc0fe45a590d6) (w 0xefc56641fd85ae 0x28d657a8b1e9467 0x28de0ca8991075e 0x23aa20dc41b0edd)))) (q (q (q (w 0x17dc30f43d187a2 0x2946172864091d7 0x7c251fca3f03e1 0x97c4c64a538706) (w 0x29661168616931b 0x2f5453ac9bd03e1 0x24fa53dc6550712 0x8dc469493f8bae)) (q (w 0x234e0f88653059e 0x234a53fc5d7152d 0x318421b80eb091e 0x17dc31986570cb2) (w 0x143c339866f0bf2 0x18fc26e84c50b02 0x143e703863f1072 0x2942469c35f1a55))) (q (q (w 0x143e20d838f0a1e 0xad4528c8b50c81 0x2a563078c54951f 0x296254bc339069a) (w 0x121c4574a59846e 0x143c3bc830b0bae 0x84c54144878ed6 0x7243298b9a8a1f)) (q (w 0x121e243877a915f 0x121a54dc2050c3d 0x2692243c769189a 0x2a76340867d06b6) (w 0x3642425c3831095 0x1e543394aa98bc6 0x1de40bb83bf0bc6 0x1de41858aa88f2b))))) (q (q (q (q (w 0x16a2243c4870f2a 0x121c3b54795912a 0x16d465a8c92890f 0x17c44e2862f0b66) (w 0x2aa62cb85cc912b 0x121a55ac6530289 0x162a243c769189a 0x12042c4456d8ada)) (q (w 0x2aee350859e8903 0x29d20d3c659034d 0x29d633885ff0ca6 0x2b06335862f1895) (w 0xce433781a70ce5 0x2b2617e834e834f 0xa5a105c20b0b71 0xac0444add82e2))) (q (q (w 0x2b8e2b88ccc8113 0x34da507c283141d 0x175c4774b0b89f6 0x2c0e2bd8b0291df) (w 0x34a2558c1f91561 0xb5c17c4b418bb6 0x19e6169867885f3 0x1e1a082c2dd0209)) (q (w 0x6b44954b558c7a 0x29b63198a6c9257 0x2b4256bc37d15ad 0x1c42d14ad186c6) (w 0x2d861a588748b47 0x112c1f1841d022d 0x66c14281f109aa 0x16c45dc8009041e)))) (q (q (q (w 0x18cc338863909b2 0xd2c07182b3055a 0x7565e681d4822f 0x60220ec5d51981) (w 0x56c082418182b2 0xd061a28340820b 0x37722d8c33914e9 0x1dfc3c38a758caa)) (q (w 0xe0c5834b81890e 0x1ddc2b788728707 0x1dfc17b8a750ef2 0x121a439c4871702) (w 0x20742c5497392e6 0x185411881f09703 0xbcc3404b8d8c3e 0x5e40b986a10dde))) (q (q (w 0x9042f383990b56 0x1814304861d0c2a 0x318407780ed1452 0x166420d835f0aa2) (w 0x10dc24787770bae 0x31fc58d8cb30ef2 0x1d9c299878685e7 0x25cc3b682f30c2b)) (q (w 0x2e32179c48710e6 0x10dc317848f18d6 0x2c6c659866d15ea 0xbcc30a85f10696) (w 0x93c0e642f3890e 0x1da417987708c2b 0x19b617b877885e7 0x2aa23c3c28f14a1)))))) (q (q (q (q (q (w 0x16d40d483ef0bba 0x19042f888950546 0x1e1c20484c50cda 0xbce24382f30ed2) (w 0x1dfc3bb85330e15 0x1c2e2c08b548cdb 0x1964431466d8cda 0xce43c3c66f0ce6)) (q (w 0x21ce1f085ba90c7 0x2e2554c8f505e5 0x3bc0df80770b4a 0x2aa45aa841b18c2) (w 0x224c3b582f30cda 0x96430f40b985e6 0x359444a4445888a 0x13143b5877904ea))) (q (q (w 0x2e447a82f70812 0x2e6179889305e6 0x2fac64389ad1039 0x2e43bd42f382ba) (w 0xbde31982ce8173 0x183461086a90d1d 0x19b619488628b4b 0x19c2354c62f0ce1)) (q (w 0x118a216c3b9085a 0xc224ebc65313ae 0x42c0a04309821a 0x2bd60a787669553) (w 0x22d43b488cb0efd 0x2d563bb828f0836 0x1d9c5c6c14f17b5 0x2d543204b9b8efe)))) (q (q (q (w 0x121a5aac77b090e 0x29d63bb8b5514ea 0x282e1a58a0b1559 0x1de24b9c9730ed9) (w 0x31463f87711466 0x12ac0b0898c9467 0xfa4209805711aa 0x3bc51988db0192)) (q (w 0x1d9c3bc83bf0bc6 0x3145058c7f0ee2 0x3242ab880e87d3 0x12bc3b383e907e2) (w 0x3145058c7f0ee2 0x2e44b9877f0ed2 0x1642064c48714ea 0x18bc5ba43e982ba))) (q (q (w 0x225432082a30b6a 0x131438584090be2 0x238c064848714ea 0xe32064ca75090e) (w 0xc741cb42018402 0x326064877a871b 0x1dfc05c84e10d75 0xfc62548736872f)) (q (w 0xf92243c1510735 0x12a40ac80710b46 0x2f5c12084870ec2 0x131426e8b570b3e) (w 0x3241af86bb018a 0x1dac06986a104ea 0x106c63080ad01de 0x32465880b90eda))))) (q (q (q (q (w 0xe5e3b88777072e 0x13741cb84091239 0x154440d4397898a 0xf41fb85d087cb) (w 0xf9447a44878d32 0x2e435d86a70efe 0x2474064859d0836 0x1ddc26284dd072e)) (q (w 0x1aec28682f2872f 0xbcc2ea877085e7 0xe5c064841b00ee 0x17c422240778172) (w 0xbcc03b8779034e 0x1aec06484c5072e 0x1dec06488930172 0x2e646d83ba80ef))) (q (q (w 0x1e9a064c7550f3d 0x225a179c5db0ba6 0x176c3b44397885a 0xf9603b80050777) (w 0x1d5406485df0f4d 0x10b61c989288193 0x162433e86831aa6 0x230c01f845508ba)) (q (w 0x1116257855109ca 0xb22270c5630b1d 0x43429045a38c6e 0x1a9e2e988008ba3) (w 0x1c2e0e38a9714f5 0x1de403b85d30009 0x385a400c0990e6f 0xfc6a984cb081a)))) (q (q (q (w 0x1544461844509ca 0x106c2ce8005095e 0x1edc14e440d80ee 0xe5c265830b0772) (w 0x138a1cbc5f1095e 0x10343bb44458b7a 0x16fc47e45bd856a 0x1425788c3081a)) (q (w 0x144a206c0770836 0x9d403081ad1576 0x10343e1835f11fa 0xe5c06580d30b7a) (w 0x16741f281bf095e 0x1dac20d88010e6e 0x69c12c89e880c3 0x3442ec87670ee2))) (q (q (w 0xf9403b8005072e 0x1863b580610e6e 0x222a03bc5d30ef1 0x1dda1cbc7670f1e) (w 0x236c51f440d810e 0x174c2ec87dc8837 0x1cdc0c788688a27 0x266a030c3e500c2)) (q (w 0x5fc3ac43e582ee 0x300a0bfce05053a 0x103c3bf45bd81b6 0x136a207c5490aa2) (w 0xf7c4a885bf805a 0x1ede1218ae08e6f 0x42c09984950141 0x200604881448267)))))))) (q (q (q (q (q (q (q (w 0x8261d88209076d 0x764685820f0339 0x8be11781f0833b 0x18c432b8859086d) (w 0x203e1718640876f 0x4ce03c815d0265 0x206e1b0839302fd 0x222e187831d0ddd)) (q (w 0x224e18983230ddd 0x16b244bc44707c5 0x303442c48f5802e 0x52c3b048598bee) (w 0xc643b3491d977e 0x25ce13b82989253 0x266e18b8a630539 0x10da505c333163d))) (q (q (w 0x13842ca8c871822 0x28fe4d684369467 0x3bc160804109d1 0x298e185866e8083) (w 0x10da53ac24f039d 0x5a41044a7b87b2 0x195c25e88e88413 0x8261a28208955b)) (q (w 0x13625aaca97110d 0x2ce462b4bb1879e 0x2f3625a84e49773 0x35a48ec1491239) (w 0xa5a35ac6930d6a 0x34c25ffc6b50036 0x5643664c0d896e 0x382c25b84e48d9b)))) (q (q (q (w 0x6844764c118d6a 0x30943b34c1f86ca 0x30b61c282f69857 0x3562050c08d0141) (w 0x179c0bb897f92fe 0x30f65ba866b0fee 0xf943a080c5142d 0x1d044bc829c989b)) (q (w 0x17e450e497982ee 0x287633786730cb2 0x313e06380cd0d41 0x224a62cc3e309a5) (w 0x3346574c4f989e 0xa7413c8a7c98b7 0x2ede13a8bb698bb 0x317e30789fd1075))) (q (q (w 0xdf462f82130d1d 0x84c3464c5f966a 0x327a630c655166a 0x189c2714c6b82ee) (w 0x1d9424b861a98df 0x182c37687568ecb 0x1d5e2ee8d4c8ddb 0x26fe2568627137d)) (q (w 0x31de13682dd075d 0x18cc16e81870555 0xb7463b86b306de 0x1dfa359c33f04da) (w 0x28d40cd4c7798be 0x2cd404949899312 0x2b9450d89889903 0x1acc1688aa50506))))) (q (q (q (q (w 0xdc44384989867e 0x2c5a543718686 0xa7e14f828d09b2 0x21c62fc82070c35) (w 0x2f440ab446b88d6 0x2cd432a8c571446 0x17f421b4bd597aa 0x2ee632a8bb8990b)) (q (w 0xb1a647cb4b09a5 0xd1450e4b97972e 0x26bc6ac4ca182b6 0x29ea49fc275127e) (w 0x26be5ba86b10cae 0x194a651cbd50efd 0x30743b74cab998a 0x31343188c3c983b))) (q (q (w 0x1cce1dc8732987b 0x19cc31885e709b2 0x30f465dc30b0cde 0x19aa61ec3e5018a) (w 0x3564318862918ce 0x31465d8177189a 0xea45194c4d87ca 0x136406284a69467)) (q (w 0xcdc23b861a98cf 0x358c26c44778926 0x58c23b45b98b72 0x32ec1d581529977) (w 0x330659a850e9977 0x183462a846b11a1 0x31562be832888d7 0x10dc666c16302a5)))) (q (q (q (w 0x334e43d865719a3 0x2b3266bc73d02a5 0x21ec318833f142e 0x19cc2fb8cd2942f) (w 0x238c3bf4acd867e 0x1db454a841a91c7 0x260254accc50efe 0x29141574cd38382)) (q (w 0x136c31c85f716d6 0x1e1a522c4d5104a 0x26cc4f6478793fa 0x20124d9c3ef09d2) (w 0xdf45e84b6b896a 0x1c5461181f099bb 0x17c4317865901aa 0x165c146863a81ab))) (q (q (w 0xee41f185a90016 0xc2c14c80c509b2 0x12f4335866f0bce 0x2e0f784330cae) (w 0x17dc38ac49f0c35 0x9b44e7800b086e 0x2fc3a9829e8017 0x18ec146819d001a)) (q (w 0x67632b84bd0cd6 0x10da146c41d0ee1 0x8dc2cd819d192a 0x7bc13682750016) (w 0x1dac3bc82b50f0e 0x2092005c73f0eda 0x28120cec7111206 0x12f42b08c0905fe)))))) (q (q (q (q (q (w 0x2cd441d81c7086e 0x2b4c3bf42378efe 0x1d4e5da8c58853f 0x19bc17f85f9069d) (w 0x195c25e85210cd6 0x35606a89ae85ff 0x20962a486051ab5 0x1af2481cc6d1309)) (q (w 0x162a35ec98506ae 0x2ec0734a05891a 0x141c24c858a9813 0x31661688dd29847) (w 0x19bc2fb86310ea5 0x134a519ca330ce6 0x19cc3378b4b0c62 0x29fa5a5c2a501ca))) (q (q (w 0x23540e74cfd8bce 0x15b6249856c9a0b 0x3214607419d833a 0x34f45384c0f94f6) (w 0x23bc6ac8c9f077a 0x32162cc85df02ee 0x219a684ccc50835 0x6a41f785e5134e)) (q (w 0x269e0d48ca890cf 0x1a84654c3630ddd 0x8945a387509a1f 0x1a6c20e89ed100a) (w 0x18ac057801d14fa 0x2be1858d59053a 0x294a3a8cbb91289 0x1d424a2cbd118aa)))) (q (q (q (w 0x24fc3cf841d0c0a 0xd5c63647518caa 0x6a46958245170a 0x1d443ee87a707de) (w 0x2bc42d475196fe 0x329c64f84410bce 0x19d403081771af2 0x30c420e40af8b32)) (q (w 0x1e7c3cd87a78712 0x1f12057cb7f015e 0x2cd43a880af0a1e 0x2b7c34386a0815f) (w 0x18ac13b8279003a 0x5dc6ac8741053a 0x84c578450f8bc2 0x1f343ce8cb70f76))) (q (q (w 0x317c59a87d50f62 0x152c5b54751815e 0x35ec305874f0df6 0x6b43c0814f16a2) (w 0x1e644f6841d03aa 0xe0a3e6c5990f3e 0x18141c1c68f0652 0x32dc51487b30426)) (q (w 0x195433a85d30f9a 0x24c3da47cd966a 0x1eba049cb350f9a 0xe0a3d3c7b30f4e) (w 0xc22109c6550426 0x10dc3de82890702 0x183420e8b0711b6 0x195410986050c1e))))) (q (q (q (q (w 0x1ddc0498b350f4e 0x10da184c751015e 0x145444787111212 0xc243e287b51092) (w 0x2bc3bb87510126 0x24e31e84dd166a 0x205440282bb1025 0x181c64240af970a)) (q (w 0x201420e862b096a 0x19843bf85510ee2 0x20fc61e43098ed2 0x1de404983090f4a) (w 0x18ac29581b08613 0xc6428788cc8363 0x31dc3ed4381829e 0x1d4665b87708707))) (q (q (w 0x19cc31880e5191d 0x1e9619f887b142e 0x1e723d3c7510ed1 0x1e763cc879b1312) (w 0x1dac28a87a50edd 0x1e742f0863d09ba 0x34023cec3090f4e 0x37c23d2cb111116)) (q (w 0x230a3d3c5270e46 0x16bc2d5840b0c4e 0x222c1d08ab103ea 0x331420d82190d8a) (w 0x14dc2c4847f0e46 0x1e04559814f0a4e 0x137433087ad12c2 0x1e9c3b3440b8bbe)))) (q (q (q (w 0x754673858908fe 0x15445598af50aa2 0x1dac0ea840b0efe 0x102e04983090f3a) (w 0x339c2c48c8d0f4d 0x15445598789029e 0x1e7c3d987e103aa 0x1e7418480930816)) (q (w 0xc2602e8a748127 0x24e3bc80930eed 0x1846738a7d10f1 0xc2c2f3897e8817) (w 0x19540bb866f1052 0x29f437f441b8bc2 0x139434380ad0816 0x339c1f280c5137e))) (q (q (w 0x102e0bb85e100c2 0x1ec220dc41b0efd 0x1da420d838318be 0x177c64083828bbf) (w 0x19ac0628c828707 0x29fc1dc85e707ca 0x177e0bb85e1194e 0x1a04623817314fd)) (q (w 0x192429385e7157a 0xcfc43d87670ce6 0x1544673876b03aa 0x1dac19f8a1c8dff) (w 0x177c3b786ff0292 0x1c0451246ff8ed2 0x1da42ef876b067e 0x1de41c1876f0dfe))))))) (q (q (q (q (q (q (w 0x269c3b443838eee 0x33043cd45df8ba6 0x177c20d86ff8f5a 0x1eb464087988837) (w 0x10dc30289428bbf 0x2cd45dc8bd11452 0x1bb42d447818f72 0x35e40d48a2915fe)) (q (w 0x30ac2f0835d0b32 0x20a441d85e70616 0x177c3bf878103aa 0x11ac0ab8a828bbf) (w 0x181410946ed8f5e 0xe8453f81c113c6 0xc2c41485e70bc2 0x2cd432a866f0dda))) (q (q (w 0x19bc37681d515ea 0xde2109cb350caa 0xc1a376c45908aa 0x1bb43918a771116) (w 0x17842c48ce70a4e 0x326a376c219029e 0x29cc53f81c18382 0x1d3c445860b0742)) (q (w 0x14dc10c86fb0e46 0x1024376854f0a96 0x7543cb8d09029e 0x177c37f82130f72) (w 0xe0c04986610836 0xaf42e388c28427 0xd7c40986831282 0xe54287441b8aa2)))) (q (q (q (w 0x143e6db8c10872b 0x143c683881b1281 0xe5447b81cf0072 0x17840bb83810816) (w 0x106c2a880610ed2 0x23d46ba40398812 0x2d45428dfd02e6 0xd8401f85990c5a)) (q (w 0x193c13388c309ca 0x32343d38c89096a 0x184330858919ce 0x1da42f085511566) (w 0x1daa1c0c41b0072 0xe040a7876703aa 0xe0c04982130072 0x260201cc7770ef2))) (q (q (w 0xe6c1ad867b0382 0x2b02049c5990742 0x21b42f8833f0686 0x84e01c876f0383) (w 0x16241d0847d12bd 0xe0e24b87608703 0xd3c0d3825f0ec1 0x5441c188710c36)) (q (w 0x154433e86050702 0xa3c6338a7b0efe 0x18c42f88841071e 0x2dd432b86590c92) (w 0x13620d3c86d0616 0x1d92154ca070552 0x18441d08241049e 0x37a40a782a914f6))))) (q (q (q (q (w 0x19843d587b91a12 0x18c442085f10b3a 0x21b41858b750cae 0xe560d3876a8707) (w 0x19f43028af50701 0xe0c1ca81d50aa2 0x21b4324830b034e 0xe410985f116ea)) (q (w 0x97c0f840398eee 0x1d9c0a68760834f 0xe06302841c8427 0x1d021c1ccef0a8d) (w 0xe560bb8d5918ba 0x102205cc0d1b59 0x3034352840b1042 0x102e64685888083))) (q (q (w 0xe82287c5810071 0x3c22a3c31d0492 0xdac27440f184f2 0xdae40283ef0c4e) (w 0x46e08d81191165 0x22ca2efc01b0d69 0x2b24630460b97fe 0xa5c00d86b50222)) (q (w 0x71c337830b1166 0x195413a828f00c2 0x1b846b687268cb3 0x20141b58623096a) (w 0xe6c10e8cf086d7 0x1b862938319119a 0x1cac2cf8b5f0855 0x1afc36186a30dce)))) (q (q (q (w 0xc6406688b28857 0x185c23689ae8d87 0x1bb62f8826d17fa 0x2d7237fc0ed1b2d) (w 0x10744f686fb044a 0x104400b83cc8e57 0x1c5c68d4765882a 0x12dc6bb47818eca)) (q (w 0x5c02f86ab0d2e 0xfbc6cc8411082a 0x1aae62f876e80bf 0xd640fa8d9911b1) (w 0xe6c14b80c706ba 0x233436183191166 0x40a361c275029e 0x152433641038922))) (q (q (w 0x36641c786588cdb 0x9d430546598d56 0x19b460686588c17 0x196635586c30ece) (w 0x196632c8c810ed5 0x1043768c5b0ef1 0x102c2878527085e 0x19643bf855119ce)) (q (w 0x37b4271404184ea 0xe0c25a851b19c2 0x18433082750082 0x1dfc2a88ce70816) (w 0x1acc3b540418cb2 0x1063b7850f0082 0x328410983f112e9 0x143c05787710292)))))) (q (q (q (q (q (w 0x10432c877f0aa2 0x38c08240418ede 0x196420d877e815f 0x229c0fe40418082) (w 0x11f4376826d0f0e 0x1dbc207828f0b12 0x416020876d0a1e 0x6dc16680451155)) (q (w 0x108c50780dd001e 0x21443b7876b1bf6 0x1043b6850f037e 0x4140a4898a83fb) (w 0x6fc428876f03fa 0x416020876d0a1e 0x2b2421b85751445 0x20ec0e38a9708d6))) (q (q (w 0xf4c21041c7966a 0x1040e3876c83fb 0x414147840f871e 0x10ac078862c8837) (w 0x138c1b085c1007e 0x146c1338ce109ca 0x16243708c89096a 0xdac559840b19ce)) (q (w 0x1984673841b0efe 0x10428781bf00c2 0x33b444e40f1820a 0x166c4b18cc3095a) (w 0x1043b686550a1e 0xd2436d88da8817 0x102a20dc28305a6 0x283c169841b030a)))) (q (q (q (w 0x1043b682830a1e 0xdae29b836a8817 0x22340db88770171 0x2e650782d3059a) (w 0xb4c05c82f11421 0xe344d240b9941e 0x18242c48ce719e2 0x99c4098683100e)) (q (w 0x2acc1b580b906ae 0x45c3b38105037e 0x1043b6850f05a6 0x3c43b5840b0efe) (w 0x1dfc02086ae81e3 0x3042078c0f10aa2 0xdae14c82970036 0xdaa1c6c40f0209))) (q (q (w 0x22a41fb836b8726 0x1b32205c82109d2 0x12a4210842509a2 0xfbc3b8807107e2) (w 0x2a4c1b543f187ce 0x102c31586271026 0xdac1f884e286d7 0x1843b5838d0efe)) (q (w 0x1d840a480410a1e 0x3c40a7876702a2 0xb4c08b436b820a 0x15440e3877e871b) (w 0x53c3b3838d06d6 0x1db4082838f01e2 0x32fa020c0410a1e 0xf4c0aa40f18c0a))))) (q (q (q (q (w 0x174c33080770ee2 0x16ca020c0410bb2 0x1dc2082c449088e 0x74416741558bb2) (w 0x1daa0e3c6370b46 0xdae3b48779189a 0x1de21c6cacd0edd 0x1da41f8c76d196e)) (q (w 0x58c3b7440b8ee2 0x103e20580391916 0x18ea20dc2f306d5 0x18743348c43099e) (w 0x241425285071756 0x2894522830b0542 0x141c645814905d6 0x103c1c7841b0072))) (q (q (w 0x166c31e84dd0816 0x1dc443387688543 0x18c45d380990ed6 0xe415085f10cd6) (w 0x32ec53d85b88817 0x102c3dd8343081f 0x18c432b862f0ce6 0xe415085f10cd6)) (q (w 0x102c19f876e8817 0x102e15085f10ce6 0x11dc20dc8df0b21 0x2f5c42f82410a92) (w 0xc2c1af839b0292 0x19ac32b86490ce6 0xa8404c876d0be2 0x1a6201cc40b0072)))) (q (q (q (w 0xa864028815096e 0x12dc5498d27052d 0x201440a862b0c4e 0xf341278d4a8817) (w 0x1c9c39887170916 0x104c20a843b0df6 0x1dda211c5570aaa 0x195c20744258082)) (q (w 0x2dd41a1862f0c62 0xdac3b785f110da 0x10941c6842516fe 0xdae5bf836a871b) (w 0x29ec19b816111a9 0x319c1f785490846 0x1843b587710816 0x21b4185859d0082))) (q (q (w 0x102e5ba86570c62 0x1da2105c20b0b71 0xad41b580990816 0xe345bf84250072) (w 0x155448e809286d7 0xc3c66940938a92 0x19ec049891d073e 0x357c15085490aaa)) (q (w 0xa344f682190c0e 0x1d9c68485991af2 0xad43b88779152a 0xe41b581d5071a) (w 0x24e3b48b7f084a 0xbdc308822d0c35 0x33145c98d090ca6 0xaa41ef8a7b0926))))))))) (q (q (q (q (q (q (q (q (w 0x21b45ba86310cae 0xe41b580930be2 0x141c42c4039884a 0x24c2b68b808127) (w 0xe4049c507094a 0x18a46cd4039884a 0xa3625e893083ab 0xa862138049083d)) (q (w 0x2a154c0fb059d 0x1dbc031804119ae 0x1060b18c8a8017 0x109401c80770015) (w 0x107433d88148017 0x19dc26f862c80c7 0xdae2cc841d1a82 0xdaa1c6ca3d138d))) (q (q (w 0xae64f6838d0572 0x1bac35086ff16b1 0x8da205c3590ab6 0x24c3b84237853e) (w 0xd7c367836b053f 0xdae3bc8275046e 0x238c1af82b9053d 0x10943bc836b0ed6)) (q (w 0x6c43b5429f8016 0x19ec05c8c9d100a 0x6fc1ab835b00c6 0x18e30489ed0eda) (w 0x106a0d8caad05fd 0x24a41cd415382a6 0x6c40a9814902ba 0x2e20a9c38f051e)))) (q (q (q (w 0x18c20e40b99956 0x35042a4815280c7 0x1dac049877100c6 0x8dc3bc876d0172) (w 0xa7c212800b0072 0x18e06a8b748017 0x24e4c282bb0b9d 0x2e00580630071)) (q (w 0x1ad201cc1ef1a11 0xd7c6a04063815a 0x356005877a8173 0x1da42ee8c4d0ef1) (w 0x26ca0a9c76b0ee2 0x232c45a876d0506 0x1ddc3bc8ca30aa2 0xa3c3b480d5183a))) (q (q (w 0x6720d8c77102a6 0x354284898f1696 0x162206ac1b102a6 0x1a020a6c485029a) (w 0x2e20a9c65106c6 0x3944ee40b98aa2 0x6c62ed85c8833b 0x7be25d84fb09e1)) (q (w 0x186a11bc151060d 0xea44fe83ab13be 0xa7e2fb86731a1a 0xb2215cc0ff12d5) (w 0x12ec28b42ff81fe 0xdae00a81c8860f 0x1c9c709852d0d69 0x158c2c643ab8d36))))) (q (q (q (q (w 0x2d6c22b8c6e881f 0x108e0d689e28837 0x267c4d889ab13e5 0xf061e084ca884b) (w 0x109e3f384a50e21 0x1fc444f812f1851 0x163c2c5842700c2 0xefc2ea8aa2884f)) (q (w 0x109e31f84268857 0x184224c00b0ee5 0x4bc614877488d7 0x4be2c7842708d6) (w 0x11ac097889f0ee9 0x11243ba412f884e 0x109c27d8772884f 0x34b41764427825e))) (q (q (w 0xb3c16481b3046a 0x14c167448b870a 0x13961a18b78899f 0x3fc0a2804d09f1) (w 0x1404260843506ea 0x143e0b1855f025e 0x109a2b6c98f0ee5 0x143c3ba44278ac6)) (q (w 0x141c5ba80d48a1f 0x58c4c582d90fce 0x6fc287865700c2 0x1ea22c6c16309c2) (w 0xbe43d045c985f2 0x172416c86430a12 0x143c03081630b1a 0x143e2878061084e)))) (q (q (q (w 0x3522c6c0610ee9 0xb644c545c99916 0x172432cc4490fce 0xec22e4cb7505f2) (w 0xb4419f81951322 0x11dc53d466d954a 0x19a44da85b9074e 0xbe4287834313fa)) (q (w 0x18c433686330c5e 0xe9e2e4877310da 0x3542838c87076d 0xbe42e483a70cb2) (w 0xcfc51b43a782c6 0x374c1dbc2d1154a 0x7ac0dd447785a2 0x3407c8ac50596))) (q (q (w 0x16e61d387750516 0x13ec58580e709a9 0x1dcc10487750976 0x82623b83a70b72) (w 0x2bbc5918997001d 0x13ec5858a3317e2 0x11de3ba850f0976 0x1dca2dcc565066d)) (q (w 0x8261d3820908ee 0x28121d4c3a90ce5 0xb644c344778aca 0x15942618c0a8b93) (w 0x12ec27d8b0b181e 0x8243b9850f0eea 0x27f2104c73f074e 0xe8e16b83a3111a)))))) (q (q (q (q (q (w 0x19fa1d3c3bf1545 0x11cc30d46599b26 0x19a62c682088c37 0x2cbc261851f001d) (w 0x1594280848d07f6 0x19a42e4877a87f7 0x1de41f2876a891b 0x82435d851f8ed2)) (q (w 0x1cfc62c848d0192 0x1234064851e8413 0x10da246c73f18b2 0x314096844f0b72) (w 0xd145e48169091a 0x826334850f0412 0x19a44c880ff0d39 0xd145e485ff02d2))) (q (q (w 0x20bc24589fc889f 0xdd407f81410d3a 0x143c227856902c6 0x8241db86690b92) (w 0x14042b28b6c8413 0x26b424c829e876f 0xa7e33482090a02 0x82414f83fb086d)) (q (w 0x4ba104c50f0cd2 0x58c5d9412f8abe 0x13bc202429f8ad2 0x113e1248b42880b) (w 0x122e18f831119c5 0x134a246c5671445 0xc9456e449994f6 0x19245b884f289df)))) (q (q (q (w 0x27344a8450f8c62 0x7ec0e4451f832e 0x1726292842e8b73 0xe7a334c0e31751) (w 0xd5c6a0466d9512 0x1a7618d8d588cef 0x1aae2b783291731 0x16ea357c375172d)) (q (w 0xa640b7862511ba 0x1f8a359c31b053a 0x72235ac0610016 0x1b0e0b98a7f03f2) (w 0x238236dcb471009 0x146427146e18636 0x10fc00c46ed896a 0x1bee22182148033))) (q (q (w 0x23422acc8450ab1 0xaec40a47118ace 0x1cfe5ad8b4e8e63 0x27123c3c01d1105) (w 0x181c2ac47898caa 0x32c0698a308f2f 0x116c362479984ea 0x11d423c8c728f37)) (q (w 0x32c6d14479828a 0x1e7e1f9869a8f3b 0x1e860d783f30b9d 0x25aa3d3c40303dd) (w 0x157c3d347a98ace 0x189c3ca47a7886a 0xb3a3cacd610616 0x275a3d5c0ff06ea))))) (q (q (q (q (w 0x1fc09247ad81fe 0x1ec62af8be08f5f 0xd4a273c62309cd 0xd4e17e81eb06f6) (w 0x1ece45680d11141 0xe762cc8d9b0739 0x1ed62cc8d9b1689 0x32423dcc0670141)) (q (w 0x83e0f58205041e 0x27a2dfc0310b7d 0x2b12054c0a908de 0x7e41d0446f91f2) (w 0xb5c45547cd8406 0x135e25f84d68fab 0xd4609383510259 0xf323edc9a1163d))) (q (q (w 0xc84602443b8876 0x132c1dc84a68fbb 0x1f8e2af8c288fc3 0x18fa40dc57314f5) (w 0xc845ed483b8a0a 0x21163028bce907f 0x2a042b98b2309e9 0x13d607f84bb17e2)) (q (w 0x23aa424c4a3166d 0x2407348598946 0x5960b289b690b7 0xeca42fc15f0769) (w 0x15ec56b48678662 0x21de3028b3090e3 0xcc243cc3e7123d 0x245c0ad89b104ba)))) (q (q (q (w 0x229e24d899c911b 0x22a612e89fd1469 0x18ea46cc1090249 0x2ec05f84f30a3a) (w 0x2d8c60b8402817f 0x237607f84f88a3b 0x2d6246fc1911175 0x24b434048e39526)) (q (w 0x23d61388c7a91d7 0x15de306857711a1 0x11fc33e845d0821 0x5643d6445d8aa6) (w 0x1a41fe81fc8f5b 0x2f944628bd883fb 0x16be0fd85ae918b 0xd9a47ccd9b0cfd))) (q (q (w 0x8a471986c5063e 0x1c3432586811662 0x3442d49058e46 0x134c05e852090b7) (w 0x3624534839e817b 0x247e0fb839e9213 0x292494c4a30149 0xf7c55c40a5811a)) (q (w 0x24c63e686c4925b 0x1a3462b823b11a1 0x231458c48d18caa 0x231625d84ff176a) (w 0x367a437c86f1a3d 0x33ac26a493f86be 0xac22683e09283 0x106e22a841a8057))))))) (q (q (q (q (q (q (w 0x81e17e8207045d 0x10ea117c49d0f71 0x7fc2d3854516a6 0x5c1e442fd803e) (w 0xf6c03e8450802f 0x29ec486843680fb 0x6541a482b08793 0x11562c687728877)) (q (w 0x1fc22a2ca7b0b65 0x11422c6c7e700c2 0x7e41cc40298052 0x280423086808b4f) (w 0x169c2f687450df2 0x14ec294831b0c96 0x1f722d3c31b1aaa 0x10cc2bf47dd849e))) (q (q (w 0x59c5df457f8862 0x16242928ce882cf 0x644d247f199ce 0xe640fc8666921b) (w 0x34943944943863e 0x155448684df04f6 0xe361f7880d071a 0x19ec40284b51219)) (q (w 0xe361f7838d06c6 0x11642f683c30821 0xa0434d44df8e46 0x12dc36284df08b2) (w 0x2cc427484e3096a 0x1bc43758ce30e9a 0x8a459842818dde 0x14420244df901a)))) (q (q (q (w 0x138e16f8986880b 0x147a15cc5690571 0x140423b451f81ca 0x1ca626087b088ef) (w 0x275a23cc57d08f1 0x175c361474d82b2 0x19b61ae866c8d87 0x1df21e0c0d30781)) (q (w 0x361435947b180c2 0x17cc0148510921b 0x16040d185908053 0xfa20d1c5490a7e) (w 0x8f43be43e98ac6 0x14fc1f487668b23 0xfa6030877d094a 0x377a4a8c0691421))) (q (q (w 0x182437c89a50916 0x16ea074c72301d2 0x122e0c78c390da6 0xc2c369c5e71aa9) (w 0x2cc2245c1850916 0x223c5014445888a 0x25864478c7c92bf 0x1db43b586e10edd)) (q (w 0x14440c7816f04da 0x1dfc610843692eb 0x1692453c3e9114e 0x25d43bf84370ad6) (w 0x1da43d883e9114e 0x68c43b89ce8b4b 0x3a243bc4a504da 0x1dbc582835f1286))))) (q (q (q (q (w 0x36ec3b6876910ee 0x169432585290a76 0x176c3d8859d095e 0x144421b45a5800a) (w 0x243c5d5860d040a 0x15bc4af84a50bea 0x8162d283e90efe 0x30644a38629090d)) (q (w 0x34c06581ff07ee 0x24345b2867b18a2 0x1dbc3b580e90b4e 0x36ec15a8445085e) (w 0x122c2ce85290a76 0x192c25780050b4a 0x141dd87b1040a 0x3a40d1844481d3))) (q (q (w 0x12942578005040a 0x3a600280770f62 0x1a320d1c8a51225 0x15840ed81e1058a) (w 0x2421b80270cb6 0x187c249849f07c2 0x9942fa81c30316 0x1dc2102cb7f0a26)) (q (w 0xfa607482c59372 0xc946aa81ff11c1 0x121e0f589da87ef 0x16aa245c8ef0fed) (w 0x2a2c0e445a583ea 0x8be040822e8b4f 0x2f720f3c50903cd 0x15a42c7467b8296)))) (q (q (q (w 0x22962558b2490ef 0x163e643881d0b1d 0x10da40ec5651425 0x116c6dc48a7866e) (w 0x116422b8b3088b7 0x88411485ce88af 0x102e5ab840a88b3 0x243632d85750d19)) (q (w 0x243e4708c4f10d5 0xfbc2a88b871a81 0x25d614182ca928f 0x287a4bfc5d31545) (w 0x1cba4c0cd610886 0x35524c4c5290a76 0x137a4cec5eb1a7a 0x254c15f44df8aa2))) (q (q (w 0x267e1ed84da92a7 0x185a0d3c26b034d 0x2c5c57949a18bea 0x20341ab8b96934f) (w 0x26b62a78b169357 0x18bc2cb80f10d15 0x26ce3e68d5481e3 0x35524acc07f12b1)) (q (w 0x2dcc34846fb8df6 0x85a4dac631095a 0x338c54e49b78056 0x3fc2bd8a809373) (w 0x271620d842e937f 0xe7c10d821f0b9d 0x2c3459845cf88b2 0x273e1ae869e939b)))))) (q (q (q (q (q (w 0x311c361c1a90d85 0x1cc63988b8493af 0x6a42ed88791a89 0x11c0de487986be) (w 0x13623a804c93b7 0x9b419f88a90fb5 0x6860d085a688eb 0x1daa19bc56b066d)) (q (w 0x124c30e432f865e 0x97402a84370476 0x342401c85f70cae 0xe619f867310f6) (w 0xd7c0d48b150cfd 0x9ec1b182fa80ab 0x1d7c3b544938ca2 0x169e5da800e8ad7))) (q (q (w 0x22423afc3b911dd 0x8ec04a47db80c2 0x2561d286170c3e 0x141411dc4551121) (w 0xe963b884c50c7e 0x18f41d288370c7d 0x277e45f8772874b 0x25a43b349e38ee2)) (q (w 0x18f43c1877692d3 0x8ec41c43a5874a 0x253c32387730a0a 0x25a211dc7710c7a) (w 0x1db413a870f02d2 0x277c1d2823b05b2 0x22fc22a43a58ee2 0x1dc426e83a50efa)))) (q (q (q (w 0xe9441d8774874b 0xb7c11d43a58ee2 0x23a211dc3a50ed6 0x14d462343a58ac6) (w 0x8aa2b1c3f7101a 0x88c30481ad1256 0x2404115478386ca 0xd941118609035a)) (q (w 0x199439984da835b 0xb0411088348447 0x1b12115c275104e 0x107a399c1ad1ada) (w 0x13f427a43fd87fa 0x20d62bc88dc89eb 0x257a474c2791a5d 0xc9c3b3494f8ace))) (q (q (w 0x1dcc074877492d3 0x106020829f01d3 0x1e363c683e90f15 0xb324e9c9d30ed5) (w 0x2c8a4efc047008a 0x140407c89970fc6 0x2816283822693e7 0x1daa020c0410ee1)) (q (w 0x2bf43b54a079232 0x119616b84649423 0xa72384c70906cd 0x284e1928d5503fe) (w 0x97458f83311385 0x24643ba49c382b6 0x1d9c57e8773000a 0x6141dd49198ed6))))) (q (q (q (q (w 0x1d9c19e891900ee 0x1ddc3be85390ed6 0x11d457249198082 0x1dac1688919067e) (w 0xcfe35a87ec85a3 0x1de2235c46b0ee9 0x179c35ac76918d6 0x1dc423286cb0ce6)) (q (w 0x722232c37505a2 0x3441ca8ab10356 0x356414e844104ee 0x1de43b381770e82) (w 0x198435a82f30ed2 0x27f410c83450616 0x11aa35ac2d108ca 0x312c52c8637154e))) (q (q (w 0xb4414786b50be2 0x11944fe834306ea 0x25bc685895088d7 0xb5c17c83a30366) (w 0x27f4199825d08d6 0x355a12ec77108ca 0x1b9c38442f98a6a 0x119602881448747)) (q (w 0x4ba235c5751551 0xf7421b46b58a06 0x1cb4062822287bb 0xb6616c876e8447) (w 0x2faa384c31f0de1 0x14e4485472d8ad2 0xefc18d87409217 0x2546497812c9233)))) (q (q (q (w 0x1df24b7c31b12f1 0x19c0074a1788aa 0xc6c4594a1f80da 0x28a62a58bcc944b) (w 0x28ce25d84ff09a5 0x1d9a4cfc99f086d 0x31243bb4a358a72 0x3bc00d86a0946f)) (q (w 0xa5c14c852b0ab6 0x9d447682c1199e 0x28f601e87988a57 0xaf2522ca2d086d) (w 0x28f613a82bf147a 0x294e31f85030eed 0x1872534c3a5086d 0x12f426a4a73892e))) (q (q (w 0x23964728b6494eb 0x29de03080d50fc9 0x115253ecceb0c7d 0xe2c0a145058a0a) (w 0x24bc3d7438b811e 0x364083838b1456 0x49403f8a2a8f5f 0x16fc6344a838716)) (q (w 0x15622dfca4b01ca 0x292e6f3855988c2 0x199a542c16310ed 0x1daa067c325019e) (w 0x46414c42e185c2 0x20fe1908275107e 0x8c40f586031755 0x129459689131146)))))))) (q (q (q (q (q (q (q (w 0x228e1ac89ce8c07 0x2f632b80bd09a9 0x1742489c1a70041 0x1daa4e7c4c10ae6) (w 0xcf43b54a899606 0x2a2e16f89c8867b 0x214a16fc2df0ed5 0x13da54ac63d071e)) (q (w 0x286c3b54307860e 0x13545d885149437 0x2aa658f8a6e954b 0x2f02400c57d1001) (w 0x21740074aad896a 0x29162fb8a4490bb 0x282e1da8a0b0761 0x241242bc8570ed5))) (q (q (w 0x33ea482c80d188e 0x1fc4aa809f0092 0x26cc6c44955809a 0xf6c10884369367) (w 0x8460ac80791572 0x1daa334c6690ed5 0x127c2c54ab181c6 0x183c603868a8b17)) (q (w 0x117e2bd845e957b 0x147249dc93b0ed5 0x1daa28ec4350ae2 0x18ac0674287850e) (w 0x2b266b986c49583 0x50e0a18207013d 0x2432071c0e312a1 0x7d41b949518712)))) (q (q (q (w 0xc5c3e683a116ca 0xd1e1a3876a86e7 0x1daa0c9c1930ed5 0xaac3b54187830e) (w 0xabe157876a8557 0x1daa3e6c8090ed5 0xab43b548099016 0xb5616a876a855b)) (q (w 0x1daa19dc33b0ed5 0xacc3b542b18562 0x39e14780e68567 0x1daa06fc0df0ed5) (w 0x3743b540d981b2 0xa96152876a81bb 0x1daa072c0e50ed5 0xb743b542a7854e))) (q (q (w 0x6360c6876a85bb 0x1daa169c2d30ed5 0xa3c1a742838506 0xa16142876a869f) (w 0x1daa19ac3350ed5 0x6543b5418f831e 0x65e0cb876a832b 0xba2176c28f05d9)) (q (w 0xa3c17242e9851e 0xb9e14782e685cb 0x1daa0ccc28f0331 0xd2c3b542a38546) (w 0xd261a4876a8697 0x1daa405c9230ed5 0x23c43b549239272 0x23ee47d876a91e3))))) (q (q (q (q (w 0x1daa497c92f0ed5 0x27043b54927924e 0x24d649a876a9273 0x1daa46dc8db0ed5) (w 0x27743b542338466 0x272e4e5876a9383 0x1daa1aac28f06a9 0x28bc3b549dd9492)) (q (w 0x1d6e3ad876a945f 0x1daa524ca5b0ed5 0x29743b54a5b9596 0x2b2e58d876a94bb) (w 0x1daa566cb010ed5 0x2cec3b5482d905a 0x22c6458876a95bb 0x1daa4fcc9f90ed5))) (q (q (w 0x2c743b549c99392 0x2986530876a95cb 0x1daa061c0c30ed5 0x21ec3b54925924a) (w 0x2bc65d6876a90f7 0x1daa57ec28f178d 0x30e43b54aff9652 0x239e473876a9603)) (q (w 0x1daa581cc3f0ed5 0x10643b54b07998a 0x2c4661b876a8833 0x1daa58accb30ed5) (w 0x348c3b54a0f941e 0x2c761478d129637 0x1daa592cd810ed5 0x1c043b549e193c2)))) (q (q (q (w 0x1aee14786ba8e03 0x1daa33cc6790ed5 0x28ac3b5478f8f1e 0x27604e876a9457) (w 0x1daa43ac8750ed5 0x45c3b54185830a 0x2ca65b0876a822f 0x1daa1ebc3d70ed5)) (q (w 0xa3c1054397872e 0x147e28f876a8417 0x1daa212c4250ed5 0xa3c6044b2d9972) (w 0xd461478350965f 0x1daa271c4e30ed5 0xa3c01444d789ae 0x2cee5c5876a8053))) (q (q (w 0x1ba221dc43b0ed5 0xa3c42d46e9851e 0x6760ce876a851f 0x1daa42dc9750ed5) (w 0x2bc3b549759932 0x11d623a876a815f 0x1daa01cc0390ed5 0x2a0c3b547af8f5e)) (q (w 0x16fe2df876a9507 0x1daa545ca8b0ed5 0x228465740e381c6 0x156440643c7878e) (w 0x10922acc64b0cfe 0x1b9414e442582c6 0x5c414e46e581a6 0x187c22385ba853b)))))) (q (q (q (q (q (w 0x264c51544478be6 0xcd4158476b925e 0x12ec24c48a1850a 0xc44384449989f6) (w 0x2a0c1c5892e8e13 0x264e2b081668717 0x1c8c61285471b11 0x15a46114a83829e)) (q (w 0x20ac3f184369687 0x1f8e5a185010176 0x2fec25d85010b4d 0x12ec28084d50fc6) (w 0x1f8e12788b68b4f 0x2804406852d0f2d 0x57466c47978a82 0x20344a18ce29057))) (q (q (w 0x7e42d248b78c96 0x2d0e6238a008b4b 0x1a2632d85710d11 0x35b429a852515b1) (w 0x35525a2c64b0cce 0x5c419281c903f2 0x2d3e4d1886c9697 0x19cc5858bed19b5)) (q (w 0x8243b64b538b4e 0x1e363c6879296b3 0x17b25adc1711c3d 0x2d765b285ed8886) (w 0x16ea5b0cb0d0fe1 0x16dc4d84b63831e 0x228c39a49b19416 0x89411488ec8e6b)))) (q (q (q (w 0x8a632982cc844b 0xb0c01f827d01e5 0x6a42ed8a871172 0xfe1af86eb0d82) (w 0x33e46bf81770bd9 0x1cdc07345ed83ca 0x134c26d8635097e 0x2fdc21b473787a6)) (q (w 0x2bf400789fb00d2 0x25742de8635097a 0x1cde39b83d309a6 0x2bf4007848f03f9) (w 0x7f61e984bf086e 0xff621b848f07f9 0xf4c39b84d7001d 0xff424d82a089af))) (q (q (w 0xf5c31a882c87fb 0xf4c1fe84d6905b 0x2e921fec737105a 0x2df21fec3fd097a) (w 0x10dc10984bd1562 0x284c4828b4489af 0xa343bf864b1ada 0x149425e8b7d018a)) (q (w 0x1df421b82130a6a 0x123c2ce858509ae 0x1dfa26bc4a90936 0x1d9c2c48551051a) (w 0x1dd43be84370a72 0x11f424d848f09ae 0x1dd2247c3fd09fa 0x13f424784d78016))))) (q (q (q (q (w 0x3145be448f87fa 0x20b61e986b30e6f 0x10da26bc4d70ef9 0x123c3bb48a3897a) (w 0xb3a247c3fd0a0e 0x1162108047008a 0x16ea028c051099d 0x1dda267c5f5032a)) (q (w 0x16e2482c3fd0a0e 0x54c0d489a503ee 0x355463a83bb0aa2 0x1df43b485350a4a) (w 0x1dd42f885e7120a 0x1cca0fbc3fd09fa 0x192c13a83f71afe 0x1dd2399c5250a6a))) (q (q (w 0x2ba4aec3fd09fa 0x14e43b787670e66 0x25745f781f70bce 0x2be2f8877d120a) (w 0x2d8c0fbc73710d5 0x16ec0b785b30c6a 0x7da399c3d3015e 0x16ec0b785b30c6a)) (q (w 0x173239bc3d3015e 0x26e0d481cb0136 0x1282505c7a30bb6 0x1df429c87671562) (w 0x1ccc39b8a0b0016 0x16cc2dd859702de 0xff427e83d3015e 0x26a057c905091e)))) (q (q (q (w 0x123c1e987690776 0x149465e8d828137 0x68433381c90a6a 0xeec3be81a9100e) (w 0x165c2d985e70ed2 0x26c31486210c4e 0x26e005890507a6 0x15c0e682410c39)) (q (w 0x172c1f386050842 0x1da41dd81a9148e 0x26c0b788bb0b2e 0x26e4ae848f07a6) (w 0x172e0b786e1031d 0x1cce306857d15d9 0xf4c04d81c31095 0x243421b47338e66))) (q (q (w 0x212c28887330e6f 0x70e1e9809b0386 0x14e43b78bd30ecd 0xa5c185877d0b96) (w 0x70c0c7827502de 0x2574005809b120a 0x7f2057c0af0efe 0x63c0fb81c3897a)) (q (w 0x22ec4fd88df02de 0x26e3b6809b015e 0xa343b78cdd086d 0x1df429c87670d66) (w 0x2104062890507a6 0x1484086886e815f 0x2e42086c65b0aea 0x144401481c70176))))))) (q (q (q (q (q (q (w 0x123c1e980af13f6 0x2bb2014c09b0712 0x108421b82390c1a 0xb401185111176) (w 0xf4c08680290012 0xff4266848f09fa 0x16ea014c09b0712 0x123c1e985f51536)) (q (w 0x14402240298052 0x2be4ab829a808b 0x8a2086c77507ce 0x43421081d703a6) (w 0x13f4062848f0176 0xa43bf816f07fa 0x16cc2fa8199120a 0x26c45d802d07a6))) (q (q (w 0x2ee45d802d001e 0x1fcc41687d50fa1 0x1a421083e7015e 0x17d40cc80bb036e) (w 0x5bc016877f0be2 0x123c1e988bb0b66 0x1334062809b120a 0x2be1fe84fd0052)) (q (w 0x3ac67b81c70331 0x1a04410860506ae 0x18944ae85510cfa 0x31404d848f0536) (w 0x1dfc016816f015e 0x112016c9050052 0x36c340800f06ae 0x192c31b85390ece)))) (q (q (q (w 0x1df4057809b091e 0x15441e9802d1bde 0x24141fe84fd0eea 0x28d2014c0290efe) (w 0x24143be802901c2 0xa61e9802d1bde 0xb600786530089 0xc9421782f90e85)) (q (w 0x35542ed85250a6a 0x230c3f987a31afe 0x8e42398d1f0efe 0x24012842107ce) (w 0x179c2f885f508a6 0x12b445181c30322 0x22ec2d989fb0c62 0xf4c01484a116fa))) (q (q (w 0x241424783fd09fa 0x12fc01640298136 0x123c2508b7d07ae 0xa414183d3099e) (w 0x114458402d8136 0xf4c267848f0ca6 0x26c014802d0506 0x131420488368053)) (q (w 0x2dfa016c3fd0052 0xe6a022c2f30052 0xec352409b9366 0x2be0c982b08077) (w 0x2b5205dc1950561 0x2d7a06dcb0300f2 0xc344b9410d8e12 0x1e406f812c8387))))) (q (q (q (q (w 0x74e0fa88e0838f 0x140c4ca87290805 0x7de48f839a83af 0x344456862b0fc1) (w 0x2da42308d7c81a3 0x86c6c941fd95b2 0x10d40eb421b94ce 0x8a63048a0083af)) (q (w 0x209a11ccd890dde 0x3092179c8ed007a 0x240444543d39b12 0x2af419c43d7873e) (w 0xff624d85f7110e 0x1c44246843d0ce5 0xf1e06983c68843 0xe9a21ec2030b5d))) (q (q (w 0x1d221d3c52f14e2 0x16a41f685ef0f3a 0x117423f86210822 0x29c21d3c52f074e) (w 0x2884265831b0962 0x18b428d8a7087db 0xfb414984c71522 0xd2c33943ed83fe)) (q (w 0x198c1498ac6891f 0x8ec3bd42938b42 0x10243ba84550016 0x4bc1db8a3e8937) (w 0x160424d873d0a02 0x1aec3ca89d0876f 0x1dea24dc3bf0ece 0xedc3b844a197ce)))) (q (q (q (w 0x1ff225ec5d90963 0x4bc60784bf8baa 0x1dea263c4fb1222 0x333425e843703ae) (w 0x75e1368c95076e 0x1da2265cbe70ff9 0x12c426585e303ae 0xf741f041d7897a)) (q (w 0x22a43588657192a 0x131c0eb85f10cd6 0xedc66684b1097a 0xf764d7858c83af) (w 0x7061ee880f0381 0x70425f82e306d9 0x333425884bd03ae 0x178c53b87ee85c7))) (q (q (w 0x75c0e082e30ed2 0x33341db84b1097a 0x195c53d820a8383 0x21b45ba862f0c62) (w 0x1dd422a80d50be2 0x15b206acccd076e 0x6fc1c7877b10a6 0x3563ba806101aa)) (q (w 0x33442fb83a90b29 0x140c4c386b5151a 0x1dca06ac0d50ef6 0xc2c45981d78d76) (w 0x82e2fb8c970ce6 0x126a171c427086d 0x195c5ba87791796 0x33341db8771086e)))))) (q (q (q (q (q (w 0x333410582e30382 0x13ec54241c181aa 0x70400587750417 0x58c01c40d581aa) (w 0xefc3bc403981aa 0x58e005845481ab 0x102c15d84b7138d 0x1bcc0a582508383)) (q (w 0xdb61f7824485c7 0x25f2108c0e10421 0x166c0c3800f13c2 0x236c0c2880b1436) (w 0xea6119828318c6 0x141c502840f086d 0x90c1c888b6876f 0x1c2438e43918622))) (q (q (w 0x73c0e48017034a 0x1da457d843f0722 0x2ac41588b1102de 0xa0c18583210ece) (w 0x2dbc1db43dd898a 0x1d9c28384a51562 0x2a7417c852d0eee 0x5241ad8ce31662)) (q (w 0x1dbc08f83a10732 0x5644ec43b78c96 0x58461743e192ca 0x14b43bb8a9d0a0e) (w 0x12a41f087670a72 0x2afc4dc43e18c96 0x102e325814b0a5a 0x2b74007838505e1)))) (q (q (q (w 0x283c205876712ca 0x1d84127876905a6 0x17a41db824107c2 0x26741ee8d55023e) (w 0xa43bc80770b32 0x192c141876f0812 0x154410a40298efa 0x10746e28607153a)) (q (w 0xbf420942f18c96 0x93c46a81cf082a 0xbc43bc8b010ed2 0xfbc00c8d550dda) (w 0x1d843b885d90ede 0x1da41c88d0485fb 0xc2c1588b1102de 0xfbc00c828305fa))) (q (q (w 0xbf63b885d90ede 0x10dc22986ed0e45 0xc7c4b38b330472 0xfbc00c830b0622) (w 0x1dbc2ec81591562 0x125c0d380a68473 0x4a421b81090122 0xc7e0ac89671666)) (q (w 0x12ac3028c750eed 0x24bc4c6825f047e 0x72402b819f063e 0xd6c14081ff039e) (w 0x47c0ac8ab10732 0x7f454e41cf8c96 0x1da40e7824903ff 0x1bb417887791602))))) (w 0xbf411c8d55023e 0x131432581111562 0x1dbc2ec83ef0032 0x1cf8ee2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,14610393298168948572204),(5,139102516093015),(11,11953868503918762827785),(12,57179772624966),(16,7674638256168252850309),(20,5111694643332563328419793765851188),(21,116561655931021),(22,15369674953),(23,8449626715836416032917),(25,59243416400319521383055493),(28,139103321989175),(29,1842011281465352196),(31,2576165627147572665550954043899945),(32,123708011126856),(34,117109263638633),(38,13423403151),(40,896320791733747847),(42,572017630178107433),(47,31435281403777290059710480),(48,16979255381),(49,3099179117818564100100),(59,15301812329),(62,8707822583874506072197),(65,56825896815999337094086789),(67,10469777493),(68,108313439338637),(69,136897251246120),(73,4058752118410801831991),(74,9372008949470383825081),(75,68010157747887788702957702),(76,16980418686),(77,14905541237433833062432),(78,475426708082676179631124676660),(80,7674566190327542120583),(82,7674638256168252833927),(84,7637744768020833730696),(87,6936777507566152359988),(92,4685909891719736336439),(93,8449455560357066211380),(94,76472749431401102286930054),(95,68312389455026564260602003),(97,1121514519011074100),(100,1026930677478531177),(103,563017027187785773),(104,9335083872345307652125),(106,125350030417989),(108,86321663205428),(109,77076658673141387415822388),(110,117107988783156),(111,86321663090740),(113,7859096689706898915380),(114,117107988668468),(115,702643465285042229),(116,1013427578131259513),(120,9408861899167869100105),(129,7637857366808617689224),(130,125909249695949),(134,123617277034373528068292625),(139,1139527816062410804),(141,30240126803997),(142,35738288889877),(143,572024227247915055),(151,1139534415481471191),(153,68007870329103000978653317),(161,549702505091337370937511215240),(166,436900845800628241),(169,69825297080375),(170,13422764137),(171,140202699505868),(177,139102583201879),(178,869298094524833937),(179,123709957578897),(191,30527775292244086690578438),(192,779215654804922503),(194,1031427681043161140),(195,95119098552372),(198,92919806599220),(199,125905424130100),(201,95118829854772),(202,125905692565556),(203,125905155432500),(204,774711505958502453),(206,8449568153646620778548),(208,3837170492802037260324),(209,1135037963283595461),(211,12483698833),(214,69822679760943),(216,544996034628599849),(224,1764750394410800098620027875680260),(225,35738087759892),(227,6936696433976565342260),(231,35394752345118404684831712301300768820),(233,270246217769164845),(234,57178832920623),(235,116558701961237),(243,1148554809278374045),(244,220455974060076),(247,1013431976379195590),(251,35738289020960),(254,2576135920818977133846715372519468),(255,2576168109980266115307515488354348),(256,628940642424331268322118254734),(258,77077322990138862961893481),(259,12819341489),(260,139103321989303),(261,123709488275649),(263,17047068837),(264,7933059331675972051077),(265,85771571437601),(266,3542180232303420735516),(269,572017632795303983),(273,4381527874628413211676686955225129),(274,61026586763311),(275,972894631259349140),(276,69827377479727),(277,17531453764975202066907140),(279,7564070381717485133959),(281,828762948495392820),(283,436884902009708561),(285,16711688264),(286,10470006869),(287,8781474434586324025489),(290,495453138313469993),(293,15101313169),(297,69827377356839),(301,106115355779217),(302,1139516820878729288),(305,16913268821),(307,69825498669118),(319,15101313040),(321,12282388532),(322,12550823988),(323,12013690932),(326,140202431127709),(327,85771907293237),(328,1013416031379972253),(329,37782953708075525557493781),(330,47832917008403),(334,270245117720600596),(335,123709488177345),(336,972891882211803271),(337,103916265316404),(338,103916265185332),(339,101715899752500),(340,855784546461073543),(341,846777896962129972),(342,846777896961998900),(343,828760198978109492),(344,846774597487591476),(345,846777896022474804),(348,123709488275639),(354,109959283662933),(360,869295341517209652),(361,101717107875892),(362,136901614297140),(364,136901614297152),(366,106115288604724),(367,136902151184436),(368,136901614182452),(369,980468157966578024442530897949),(370,864792845495894069),(371,1116998273120780341),(372,1116994424628641845),(374,1116998273120665653),(377,34088551882759),(378,122601385640009),(379,1130507972356915350),(380,4686036005705052799020),(383,968378385838825650),(386,124258908332187),(387,614085967522769794242574860438),(388,3837251565841264443409),(404,17114579119),(406,37478951172067865758367772),(407,106115557081140),(408,106115557081245),(410,103916399468596),(411,140202833731744),(412,139100905914525),(413,106115557072948),(414,106115556941876),(415,1139533865389334624),(416,9408866404422468894877),(419,103915459944500),(420,139100905906228),(421,139100905775156),(423,7084401006900166230069),(424,623979814585573784367605579829),(425,9408974489714014150812),(426,1135011021691519029),(436,140202833535100),(437,3837138962656239099909),(438,4058752118411003093033),(439,12953575596),(440,140204712665277),(441,562985691106353184),(444,60480119676998),(448,131398418227273),(449,4575197900431155626012),(451,77078356061845239093788700),(453,631416521322197805518631870516),(454,314474553005995153544509317164),(458,2109620688057955812204622354128902),(459,9334881264242776244252),(462,3837377666632105975840),(465,2361467000100808409132),(466,1126023616599310493),(467,1416266117442700063726842699161162745922289685),(468,76472491019339938500100148),(469,37781809897317778159878148),(477,11275280489),(480,382851053202612229),(483,55531041890309),(484,1031448574113259726),(485,954875284611965063),(488,1139536614974398665),(489,122106193690957170881167389),(490,972894630990553221),(491,1000293937535716012892723871773),(498,9334520931187173957652),(500,123703179010133),(502,18112780208601387838662921077018501157),(504,1026920776437669929),(507,572025875844210733),(509,1013428127551529143),(510,9408979025750308495517),(514,119310435016855),(518,15033663573),(524,7859258841836291145780),(525,57180443779151),(526,60479918235721),(528,9408979018055069393053),(529,495453140393844783),(530,123708011642932),(532,140204511576257),(533,59380406591561),(534,4538191810746502094868),(535,224306412503116),(541,9335083923479846879284),(542,468429891147636781),(546,4686036002406316826706),(547,125907840139428),(548,139096341798996),(551,562985690569449504),(554,16980295892),(555,69827377635407),(556,57179302780975),(557,69827377619015),(558,38387896246746154290192452),(559,17114521772),(561,67102135280663800793243798),(562,8191250689517230866567),(563,38387453479846891496267846),(565,9408825870374608806038),(567,7121271975400315388054),(568,972895731106570390),(570,1139516820946296884),(571,123709488226505),(572,9408807865323961450646),(576,436900846203306001),(579,1135012671898640540),(580,57181383270436),(581,8412724156709208498217),(582,1148557008301646014),(583,139104059891764),(585,571990141984759834),(586,123709689569425),(588,8449622215536330580174),(592,15101255800),(595,1139536612959887380),(609,999917878961954963),(615,125907236134964),(619,117662039375993),(623,572025878663061551),(624,123709756735648),(625,1121520016703365172),(626,16980123821),(627,67625804152854),(631,562979093835259945),(634,118211795820727),(642,1139547609486753993),(647,9261238420729274294334),(648,125907840344228),(649,125357748330601),(654,1148538315999994056),(655,1031441425005322292),(661,30528586971505176942649382),(673,247606143699950350403966746630),(674,8707894651365021622478),(675,292758717542432797),(684,38388006891177951707627582),(685,1819489987813892140),(686,4649007398023202455628),(689,314474552489441285133971152949),(693,77078282130749906077515828),(699,140204712845519),(703,1144037465621446861),(709,123709958062285),(711,123709555310752),(712,16912711765),(713,1148541614534819985),(719,1819489987679658030),(721,1022421581367271574),(722,468429893160804397),(723,123709488275657),(728,9335178527110239469725),(731,139101174489277),(732,3837197513300155637798),(734,118761551274131),(735,972894629849505844),(740,1837537373954097228),(743,468412848515964960),(744,1126021967331868859),(751,3099219652963989602310),(758,1639378987799453737),(768,1139548158437064877),(769,628949710696337627575960043721),(773,25389656068923176257732614),(778,3837215523849904463880),(781,1062963875161890992),(809,12819292332),(812,572017632795410470),(820,1013428127953821748),(822,292764215503224854),(827,860257354125074505),(828,824251650474475572),(829,292768063391244305),(834,2576123539605011020127592004403244),(835,3837314625581896466439),(836,140203706245335),(841,213856219611140),(842,83019436843078),(843,216055242866692),(844,243207025469734916),(845,218254266122244),(846,4612140917727437406249),(847,213858904293420),(848,222652312633348),(849,3318039),(851,1144039658134380649),(852,139104060465340),(853,77077322891050875738276008),(854,110621361619237880587731014),(855,58337460022481577916948553),(859,3252501),(861,85767611654165),(862,77077211823223531628912662),(864,3252503),(865,55529028558889),(866,3320765255823988736044),(867,3350807),(868,722987208486467894123423760388),(869,1139536613296578748),(870,1139506373773656209),(871,571992890495377430),(872,4686035992509705363511),(873,130300651741244),(875,3219749),(876,3252517),(877,3837364167929328427081),(878,1148519072331612183),(879,9408839379524223475862),(880,562985691240636452),(881,57181383336013),(882,46733271146501),(883,216057927548972),(884,1013398432549085205),(885,217707194990636),(886,6107619398),(887,222105241501740),(888,224854020571180),(890,6494042131851214160008),(891,3350833),(892,213861052039244),(893,314474552452529779289507725340),(894,7342632904285098229892),(895,1787976884513071108),(896,106115287662644),(897,37479061866046405432614940),(899,3350845),(900,1842040971433844782),(901,140204712583325),(903,15033409621),(904,1148557009174143191),(906,1071986468787429552),(907,3252549),(908,3837364160231941636103),(909,3318085),(913,222657145061452),(914,100067437764742),(915,217709342736460),(917,38084889965535508786937929),(918,123709555400861),(919,3542180230654153293840),(920,3837346153530214834231),(922,247607655226182268162763169796),(923,140201558638782),(924,4612068867280560570412),(925,824256600089084054),(926,12953329760),(927,468428242618490948),(928,3837377668281373466665),(931,140202833862860),(934,8191178622027387027601),(936,900775456650223657),(937,8412688192243150454984),(938,1026930674324283433),(939,423386198628032553),(940,18135842856281024290144260),(941,68915560921586090655162420),(942,130857253478605),(943,108308673765417),(946,802216581217963559589350285382),(949,77075441188032522786840628),(960,17281992426353354334483322461829537862),(961,572014330972094511),(963,20855925972931939479642133),(964,140204712960188),(966,9150598488138068492316),(967,81922609283100),(971,4686035997457977425949),(972,25995041347460474903633926),(973,28715308972093318854197292),(974,1787975784867209222),(975,1787969189005377540),(976,495453138514796551),(978,14905261975772418277405),(979,8302021239699488178310),(980,1148541614467752086),(981,968380035039117478),(982,8191322743263783526545),(983,77077212075463598836686900),(984,8322211925),(985,382843356084346909),(986,468429890946195488),(987,571992889958408224),(988,7674750846158937096327),(997,106115690905654),(998,828757449729155124),(1005,6510272597),(1006,562985690300915729),(1009,4685765758937326682129),(1016,309514329740787404001386004512),(1024,9408771827179080302737),(1026,51682885648457),(1028,855785096552300596),(1029,846777897297674292),(1030,69827377741886),(1032,6383316631413488566420),(1033,69825297276990),(1034,51682885574678),(1035,47834259185671),(1036,9408668240540568223894),(1037,8449613206687674122437),(1038,123709555400911),(1039,15101321420),(1041,138003206545556),(1042,1076482913468080201),(1043,34088551882774),(1044,17114833132),(1045,123709957972125),(1047,981885336094474395),(1048,9408839333888450289705),(1049,1067469668241670228),(1050,968389382498730167),(1051,119305065365576),(1052,119305065463880),(1053,16711868617),(1054,1116981226327769152),(1055,4686035980413466746909),(1056,17114833125),(1057,238715522013962260),(1058,140202833592431),(1059,30225285519868054475153412),(1060,923334141616988300),(1061,17114325164),(1062,3837377677628094578708),(1063,1148519072331612310),(1064,101709120978984),(1066,968384434159108228),(1067,101709120962600),(1068,139101979672721),(1069,828762947891413044),(1070,8191327264457543008388),(1071,869299194036617361),(1072,631416522429119541329540169798),(1073,16979968157),(1074,454910296507981865),(1075,7121298993149788815517),(1076,16980418724),(1077,30240126828564),(1078,16980418748),(1080,140202162528413),(1081,71335072920924164893999236),(1082,846777895552704564),(1083,123709555400864),(1084,549710667369640007403244544041),(1085,139104999710772),(1086,118761685950612),(1087,32946549349750620708782124),(1088,3837359656632313847816),(1089,1955584579586215960580),(1090,105015844151461),(1091,16980222140),(1092,1148556458747240655),(1093,1819489987679600669),(1094,12953518237),(1095,140200551833772),(1096,16912228437),(1097,1819487788119474205),(1098,1139536614034833596),(1099,1026935627428962436),(1100,1130522268155822230),(1101,139104194699472),(1102,63777626210742464689619076),(1103,1139534415481462938),(1104,842263300809064500),(1105,117112150016204),(1106,8301823051074750234764),(1107,1013431976580448416),(1108,139103590424753),(1109,869295894495019144),(1110,382841706011574301),(1111,455617249159622868925638058020),(1112,117107988676660),(1113,32989040254996),(1114,136901613240372),(1116,571992890495352870),(1118,972894631259349128),(1119,16711852233),(1120,105007051849766),(1121,572010484829143110),(1122,136904097587413),(1123,743151116342337574),(1124,887266306565939270),(1125,4685909891719199383593),(1126,292763116058705949),(1127,436900845800923153),(1128,17114833118),(1129,571992890495377449),(1130,109960826789897),(1131,16980336828),(1132,6936818032816577216652),(1133,139100905914420),(1134,999917328870719671),(1136,32989040255012),(1137,468428241007689735),(1138,37782916828106973918961700),(1139,828762947757178932),(1140,549493036447866899),(1141,38387379737914290452594750),(1142,34088551882790),(1143,55529901039657),(1144,828762946817654836),(1145,16711688375),(1146,869299194304897169),(1147,3837377660034230853670),(1148,4686022494356884963375),(1149,9334881264244320411700),(1150,571992890495377446),(1151,14228103265),(1152,69822679752751),(1153,77076031231607213405028374),(1155,3726625148993387438100),(1156,122106193677446371126640672),(1157,106113677631585),(1158,17114554558),(1159,2029380564179484909574),(1160,16711868629),(1161,7674683292164526555269),(1162,140204578291884),(1163,106115221553309),(1164,309516445619280198077516259369),(1165,1135037963283333292),(1166,1013431966311391261),(1168,7010591510958058078358),(1169,1121499673590530100),(1170,8449437548707335872564),(1171,1121496923536261172),(1172,7563957791725995540620),(1173,57178296033327),(1174,1031442526463230085),(1175,103915527053364),(1176,269898132273188613892830773280),(1177,139103590695076),(1178,828760199582089268),(1179,71333560125763489279221905),(1180,846777894210412596),(1181,1121500773102043188),(1182,3837359656632179826705),(1183,4685909879623900274705),(1184,959382179283927126),(1185,563017027993190445),(1186,17114456236),(1187,55617339782618253523345481),(1188,819740900598652982),(1189,30240126844950),(1190,118761551708181),(1191,1148541614467506348),(1192,17114554551),(1193,391851654649405462),(1194,60453633577601448048566417),(1195,572010484829044787),(1196,7674624745370176069774),(1197,436900845800652817),(1199,140202632208556),(1200,9408681751889541693606),(1201,1126024165952250003),(1202,117110270566547),(1203,986391683225854100),(1204,85770296074293),(1205,1013431976379195542),(1206,113260906021007),(1207,534854476883333206078308917289),(1208,16711688244),(1209,32989308690452),(1210,824251650474549300),(1211,1013428127618637984),(1212,65289853040595266313822249),(1213,972895731307806868),(1215,66527702065220),(1216,269901457077455982749745725444),(1217,15973589168),(1218,495453139454443542),(1219,136904298913976),(1220,4612118410726296109072),(1221,1139516820946346144),(1222,936844940499099784),(1223,136904298897592),(1224,106115691372716),(1225,1148541614735728785),(1227,972895730301067411),(1228,118209782145156),(1229,292763115857379348),(1230,4686036001857030864941),(1231,8043753310768690528389),(1232,130857253077165),(1233,139101174472756),(1234,4685972943763988234284),(1235,21103462059577024715205778516656619552),(1236,136904298799288),(1237,3732416506928170816038112884088905),(1238,436896997912944672),(1240,139101174431904),(1242,9408911450314413629510),(1243,584371778990724007074964283556),(1245,67103316034402006403399718),(1246,9224227824150620070045),(1247,1148536116775297207),(1248,8449437545956878884916),(1249,106114751635604),(1250,15053011587992103034956),(1251,47834259333142),(1252,1148524020200898612),(1253,1022420481855488052),(1254,14942434725584272367692),(1255,137453652074683),(1257,106115154313268),(1258,495453139454468134),(1259,314467298676197115035363237929),(1261,100067236438153),(1262,972894631594532916),(1263,855785096552194183),(1265,16710795336),(1266,9408852906269715611783),(1267,828762946816958503),(1268,1139536614907257008),(1269,66527232049190),(1270,55531176271910),(1271,139103590424733),(1272,6494006103054195196039),(1273,8302003219252859297939),(1274,47834460659734),(1275,116558702747783),(1276,1121500773101920308),(1278,139101174472878),(1279,140203706007731),(1280,69827377872958),(1281,140202632265900),(1282,1013427027905683604),(1283,118210453495860),(1284,140202632134828),(1286,106115490054289),(1287,959367337286344756),(1288,959372835784204340),(1289,572025875709927444),(1290,140202833805519),(1291,14363033724),(1292,4361173682034490242070852326752391),(1293,846777896961876020),(1294,139101174464672),(1295,110510717673609),(1296,382843355748802580),(1297,140204712902846),(1298,562985691240636436),(1299,752158315597078564),(1300,53332421566486),(1301,1148513574035103796),(1302,139102919516317),(1303,118208037281844),(1304,25994192765705135744663556),(1305,136903627808964),(1306,10470006881),(1307,16711852128),(1308,140204712845502),(1309,1148540514956067020),(1310,3173222820734921252885),(1312,140204712845505),(1313,1026918033095172228),(1314,1139541012282720413),(1315,468428242014363689),(1316,869299193969295412),(1317,2576168106051072734124731871535159),(1318,122609976590540),(1319,14967038156),(1320,16710549556),(1321,16711868512),(1322,62871559003799854209179781),(1323,1148524020469465248),(1324,15839125671),(1325,968391031027638324),(1326,564565040962561218605871243316),(1327,118211795820692),(1328,968391031363182644),(1329,16980590653),(1330,14429642884),(1331,69827176046639),(1332,9224385462233481183389),(1333,129756332163183),(1334,9261094287949012394078),(1335,1148524020469465245),(1336,4575283472122610548780),(1337,130855776682129),(1338,120411020501140),(1340,69822948237350),(1341,1031444175731146949),(1342,136903492829270),(1343,59380406231076),(1344,999917329072070806),(1345,2576106207235092483328596299292701),(1347,468412848314703913),(1348,140204712845364),(1349,1148554807130456116),(1350,15101280465),(1351,16711606324),(1353,57181181501447),(1354,136902151184424),(1355,1148557005885464733),(1356,1148555358832697527),(1358,38387896201706309524398124),(1359,140204712845495),(1360,7932964712101116903478),(1361,59380608049220),(1362,74961665921339463051092116),(1363,968378385771675814),(1364,1148524020469547165),(1365,16980082867),(1366,4501446956782230888501),(1367,558506283218092081),(1368,117108525670452),(1369,69825297129531),(1370,8191178622027588354190),(1371,57181382828039),(1372,118211795779732),(1373,19647295310230786880356356),(1375,572025876515348512),(1376,563017029201076269),(1377,108312969494662),(1378,7121271975400583823510),(1380,309517654139239919536956620844),(1381,139101979516980),(1382,118761551192116),(1383,572024229395554366),(1384,69826370822199),(1385,140204712927439),(1387,140202632290461),(1388,4021840617514677665836),(1389,9334908288592877338781),(1390,7859141735599918260276),(1391,1819489987478298665),(1392,571992890025566240),(1393,1148538315932745878),(1394,1148536114828992564),(1395,4648863265240792809516),(1396,292764215503224849),(1397,562985691509088288),(1399,7969961829224622252167),(1400,8449437545957482864692),(1401,314465183056012789434441646124),(1402,85768417058849),(1403,972895730703843460),(1404,140202632290476),(1405,57181383196708),(1407,968391031362986036),(1409,1148515222295814196),(1410,572025878461554743),(1411,16979959860),(1412,534854480019477858642341445640),(1413,123709488275589),(1414,1824027674583752780),(1415,14942434723934132338750),(1416,846777346602205236),(1417,1783495277937418316),(1418,139102919041076),(1419,436900846203641888),(1420,136903627808916),(1421,959382182505259060),(1422,864795044049289269),(1423,12953534641),(1424,1135007168165748790),(1425,981902929958609095),(1426,855784545856962612),(1427,562985691710226461),(1428,1139511871331786804),(1429,972895731106570441),(1430,136903694671924),(1431,702644564997996597),(1432,69827377872990),(1433,7564011834922329342097),(1434,17114833101),(1435,936844940499099788),(1436,17114808495),(1437,125909249400884),(1438,6493974569610130817159),(1439,3837359659931050475552),(1440,544965794703155208),(1441,314474552969038610054706028588),(1443,468428243692281929),(1444,4612154448320548937801),(1445,38388006927186405009727526),(1446,468429892959723593),(1447,139103590424628),(1448,468428243826499616),(1449,1139534415213011132),(1450,1148557006959206557),(1451,35737819299887),(1452,139103321989174),(1453,4021858611570007154696),(1454,110016861820443816769265708),(1455,292766964148076561),(1456,67294743462145358904603691075447914528),(1458,563017030878896181),(1459,131405062922374),(1460,4021840609816753848364),(1461,51683154124873),(1463,1013428677307343008),(1466,16980590821),(1467,7010591510958125006983),(1468,16980082861),(1469,65289927305007556807803014),(1473,62870636653085369849487496),(1474,468426044132106278),(1476,455617247499303321650231697481),(1478,4685909879624235933725),(1479,6457112614906776092808),(1480,100615448576132),(1481,12282159236),(1482,972895731307823254),(1483,57430765657770606035918921),(1484,7010591510958326530216),(1485,9371648604316998533175),(1486,4575283472122610548773),(1487,125908511531209),(1488,3837377684775725768740),(1489,869299194305118383),(1492,123709488275604),(1495,7969961830873688367239),(1498,118761551708293),(1499,30240126869526),(1501,140202632265903),(1502,123709958054089),(1505,140202833731774),(1506,382841706145816605),(1508,139104060186781),(1511,140203706294462),(1512,17114456254),(1514,2089213),(1515,571992890830938160),(1517,571992890830938144),(1519,1013431975909269661),(1520,999917878962176135),(1521,999917878962151559),(1523,16711950551),(1524,123709555318944),(1527,4686035998007800373303),(1528,118211795853513),(1529,8191322758109539254407),(1530,562980193548083220),(1532,1130525566757953671),(1536,1148541614534877392),(1537,118761551200403),(1545,562996686356914205),(1546,571992890495352854),(1548,562985691106394148),(1549,7563957791726800871560),(1551,571987392802971689),(1552,140201625723056),(1554,436884902144081949),(1555,67103352950441144154128518),(1557,702614872546328636),(1558,1130504123529347222),(1561,3837314620635906121735),(1562,1148518522240155798),(1565,562985691710398496),(1568,160948829681991723534728085508),(1570,224307687710798),(1571,38386715538020300621275180),(1572,16711950549),(1575,2250741493063529701382),(1576,1842018980395655174),(1577,31435023117832311015792677),(1581,454892702778236933),(1586,828762948495523990),(1592,1130525566690705558),(1594,572025879535558743),(1596,1148524019664003133),(1599,16711950537),(1605,123709353959584),(1609,954875284611965093),(1610,139103322087600),(1611,139101979811997),(1613,66527836282918),(1614,66527231664135),(1615,66527702065188),(1616,16980123805),(1618,224306882322510),(1620,14905541203348301398060),(1622,55529028624425),(1624,16711606441),(1626,139101979844796),(1627,454911396019626025),(1630,33539064520742),(1632,17114833079),(1635,123709958037705),(1636,1013427027637182621),(1637,4649011904371877331020),(1639,47832447107091),(1642,572010484829069334),(1644,123709957972128),(1646,17114456257),(1647,10256777048639016419346),(1649,38386900045993434027507756),(1650,4464566973385440542788),(1651,53332622811168),(1653,119311306784854),(1657,136903760986196),(1658,9372008953319546814638),(1660,68723436593188),(1661,114912388505734),(1662,130298906222628),(1663,468429892288585764),(1665,69822679785519),(1671,314455812589494558115252715524),(1672,572004986935435337),(1685,34088551882793),(1692,4685941416916590977065),(1695,1842007985816510510),(1696,572008835561627710),(1697,4611978781543580901381),(1698,4685941407570742140969),(1704,1004372540053184550),(1706,69827377856572),(1708,454896551270432809),(1709,495453139924344905),(1710,51682885574707),(1712,454910297112125460),(1715,722988418740655753939327975428),(1717,69827176415311),(1718,69827176439887),(1719,14942407690786529492996),(1720,69825095983177),(1721,68726725025851),(1724,544991086087839751),(1727,68726724976693),(1732,1819524072808636460),(1733,4685972948712528855103),(1734,982955826473883111824445194263),(1737,67627347935270),(1740,57180443566087),(1741,57181181829167),(1742,2398355985748178935849),(1743,436884902143926289),(1744,8191322758105713942663),(1749,140204712927415),(1753,8191210145026426536086),(1755,468400752277233669),(1757,572025877991931983),(1761,1837537373148790860),(1762,563017030409134125),(1779,572024230267854903),(1786,3726535066004918345748),(1800,292763115857453076),(1801,217711691604046),(1810,869298094524956832),(1812,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc20a81c504a1 0x7f4622872f13d6 0x17640fc8a9d0aae 0x1c5c3b241c587de) (w 0x119a11cc7270e5e 0xa0622b86070aae 0x8e41cc8dc51b11 0x1c8c04d814b038a)) (q (w 0x47c37685390502 0x73c3b383211aaa 0x1dc42ec83ef0032 0x192c3b784c50052) (w 0xfa438740298efa 0x1dfc3be80290ee6 0x1dc2014c4dd02c6 0x1dc2ec8163805a))) (q (q (w 0x73e5618ab8838b 0x83e458820f0561 0x1d9c178c88b07a5 0x73c05589650d42) (w 0x864124805900b6 0x67c0dd81c90396 0x5bc1078653154e 0x1ddc27a87710ed2)) (q (w 0x1dbc3bf81c516a6 0xac458880290eea 0x10ba02dc2831162 0x149c29b8b0d162e) (w 0xd6c12486ef0de2 0x1dbc57a839b0742 0x19e43b481cf8ece 0x1ddc43e84fd0ee2)))) (q (q (q (w 0xd2c46d82191752 0x1984458805b0616 0x16e3bf80290eea 0xd2c46d8219039d) (w 0x6e439d41cf8616 0x17dc30c420f8202 0x235430984370946 0x72c2bc85730482)) (q (w 0x1440cf84f90392 0x1da408084bb154e 0x35b217ec20f02de 0x16b42208a710c92) (w 0x166c2cc8a7f0c76 0x99c0f9843b0ef2 0x5bc17e83570ca6 0x13f43b881cf0562))) (q (q (w 0x71425d86610506 0x1da45d487770efe 0x16c08088f105a6 0x12ec26a80290eea) (w 0x1a120e7c0290eea 0xc7418785270a6e 0x2d4c3bb8af50736 0x1442a482a506ae)) (q (w 0x2ebc5f083e70dfa 0x71425d82830ede 0x2ac43b38009001a 0x2694324867e85fb) (w 0x7dc2fc830f0ce2 0x149c1ab86530736 0x151c2a489a6861f 0x1443b484f90f6e))))) (q (q (q (q (w 0x83c46d830f164a 0x1ddc57a85270a6e 0xbf427e84fb0ee2 0x4040e78ab10ece) (w 0xa0c3b7877f00b6 0x16e01487750976 0x15620e7c02312f5 0x14ec294877707d2)) (q (w 0x1ce217ec3570a62 0x14ec56c430f9ae6 0x181c304830f0a32 0xc3e4a186810cfe) (w 0xbe43ba86690eed 0xc6c18887670052 0xc7633a876f0642 0x1e5c1288df50051))) (q (q (w 0x1bdc10a814b023a 0x110c6228ad90b0a 0xc741cd8d550732 0x18244a186070a32) (w 0x1dbc1ab880d1402 0x1dcc325867506ea 0x6143b4421585fa 0x8541c4877e830b)) (q (w 0x1044009803a842b 0xfdc654403b882e 0x25243df425186ca 0x1fac03087f485fb) (w 0x14ec40b83aa863b 0x1b4406580d3095e 0x217a069c31b1166 0x8243e0425b84b6)))) (q (q (q (w 0x299c570431f8072 0x1c8c217809b0e12 0x192c0a885350a4a 0x7860f087688137) (w 0x1da21c8c33d0565 0x63c3b4426d84da 0xede14382ae831f 0x26345818b831455)) (q (w 0xf862a08cca87bb 0x1da2205c5db0009 0x22ac3b441dd83ba 0x109e0bb88e4881f) (w 0x12ec5f880bd1645 0x92437840bd87fe 0x34fc1cd83a106b6 0x6c03143ff8f6e))) (q (q (w 0x209c220c2f300c7 0x1e40128b8e88cf 0x249c49a800f1456 0x24ec163878f01ea) (w 0xe2414182d513f2 0x8b43ad809e8937 0x1e4515808f0366 0x1e3c00787cd15e2)) (q (w 0x213c16380fb01ea 0x6ea04fc3890506 0x1eb40a281eb011a 0x24a2258c3890af6) (w 0x1dcc071808f045a 0x2042588775000a 0xb3c2358801086e 0x1dec1dd83890506)))))) (q (q (q (q (q (w 0x1b415180328963 0x10dc28a812d07b6 0xa3406d8079133e 0x1e3c00780050ee6) (w 0x3fc07d80f50eea 0x27c16983bb0962 0x1d8457a849b0ef6 0x5242c0814f02a2)) (q (w 0x271c2568b1a8067 0x9c1f487710ee6 0x126c099877b00da 0x1dd4075856f0716) (w 0x3c06f811101fe 0xf52036c0f501f6 0xee458d409f8a0e 0x271c1f784ad0826))) (q (q (w 0x176c04f877111aa 0x283c0f387690ef6 0x3d407d800f01d6 0x1aaa0f3c0ff0eea) (w 0xfa43bd82d512ea 0x37c03681e70ee6 0x3fc3ba83890506 0x1b607a80fb001e)) (q (w 0x79e1f48a8f0ef5 0x2e62151c2d5131d 0xe2e1418a1b090e 0xeee27084950b25) (w 0x189c25a8b4707c1 0x141c3b889c7102a 0x1dec02283bb0eee 0x79c3b98a0f0546)))) (q (q (q (w 0x1b43b3814b0ec2 0x3ec07a8775001e 0x19d40a480eb01fe 0xcc3bb8dab0efa) (w 0x2c946d982ce808b 0xa0c2b78389008a 0xce01987770292 0xa2022caf50eed)) (q (w 0x1b63ba8033071e 0x492014c0290ee9 0x49603c89390266 0x72a099c0470141) (w 0x22141068a1911aa 0x202c3b480c902de 0x13dc44e800f0a02 0x1f3449286fd11ba))) (q (q (w 0x67c329837f125e 0x28bc42d88090466 0xa0c03680ff0ad2 0x5443bb406d8292) (w 0x3c1358a188193 0x194c3e6807f0506 0x52407f8a2f1012 0xa403680c90ec2)) (q (w 0x248a036c033071e 0x1fc0c089f11486 0x37c3c7892f124a 0x23c416582330ca6) (w 0x524141877b1276 0x3243b0806d0222 0x945c782c68303 0xabc03c8653125e))))) (q (q (q (q (w 0x1e3c0078935055a 0x3ec07a81110506 0x52406487610302 0x23c03c88a4804b) (w 0x37c09241819726 0x940c0892f1726 0x93c51341258292 0x1de43b482c70bae)) (q (w 0x27044ba865302de 0x1e3c0078935124e 0x1dec3b080fb01ea 0x49403681110506) (w 0x1de42eb81c8824b 0x1da4492816f049e 0x24bc0db86531246 0xb2c119878f033e))) (q (q (w 0x1dec3b0893b11e2 0x49403681110506 0x207c04080a080db 0x2564329874d13be) (w 0x3a050c4ab011a 0x194c49787cd10ea 0x1b40508809070a 0x960a48025024a)) (q (w 0xa415c89f71269 0x114019838f0506 0x27da036c0250ca6 0x1b43bd88f1131e) (w 0x202401280fb008a 0x21343b8406d81f6 0x1df41d481ba8143 0x216c1198809042a)))) (q (q (q (w 0xcc1c7802901fe 0x32c40dd412580da 0x60614182cb0466 0x4e403d80230285) (w 0x194c04e813b026a 0x263c22a838b090e 0x3d40078a1b1962 0x52c3b089870302)) (q (w 0x5241c782830ece 0x4943bd806d008a 0x10fc4bf4023804a 0x15a412540258bd2) (w 0xb543bd802900db 0x1141c780330046 0x1ee3b3814b0ec2 0x3c49780af08c5))) (q (q (w 0x51402582350f1e 0xb3c51781110ad2 0x4b204ec0ff0506 0x12c1a3807f0f1e) (w 0xb3c08881450f5a 0x3a057c0ff0506 0x23fc0718211041e 0x15cc2bc84370102)) (q (w 0x3243bb8761015e 0x5241418215013a 0xb543bd8029145e 0x1ec1c780330046) (w 0x14444c8600815f 0x42409b851703e2 0x3c095820f045e 0x15e421b81c70102))))))) (q (q (q (q (q (q (w 0xd2c51780ff0506 0x9ac10b40e3945a 0xd2c36682a70bf2 0x38c3d6807f03d6) (w 0xa40a480c90ec2 0x2bc3be805b00f6 0xb543bd838f0066 0x17e4247405b8046)) (q (w 0x1df402d809d0ca6 0xe3c3bd8029015e 0x8c16a80330292 0x1fc3dc402380f6) (w 0xce4c0842a8053 0x273a02dc50b0a09 0x15e45f1407b8cbe 0x276064876080ff))) (q (q (w 0x2e8a057c0e1133d 0x169c3d340c986f6 0x3d6304842281c7 0x86a05fc0c1017d) (w 0x174c35640c1843e 0x4ae2988988824b 0x1daa08fc64b023d 0xfd4140412d82b2)) (q (w 0x4e62ec838c826f 0x1da209dc22312f1 0x9943b4414384c2 0x6060c487688297) (w 0x1da20c3c1870ed1 0xb6c3b4418984aa 0x83616b876883cf 0x1da210dc2dd0ed1)))) (q (q (q (w 0x9643b4421f84de 0x8be12b87688447 0x1da2038c0710ed1 0x1943b4406b80d6) (w 0x1a6034876880cb 0x1da20c6c18d0ed1 0x6cc3b4424b85a6 0x6d60da87688367)) (q (w 0x1da20c5c18b0ed1 0x1bc3b441918322 0x7460e8876880df 0x1da20dbc1b70ed1) (w 0x7643b4425585c2 0x77e0ef876883b3 0x6ea0edc1db0ed1 0x6fc0cd41bb837e))) (q (q (w 0x6660df81988337 0x1d212bc1bf05d5 0x6fc1764075837e 0x9860df82e884b3) (w 0x35520dfc1bf05c9 0x23e2132c32516b6 0x27fc163426f8c12 0xa9e36985ba8503)) (q (w 0xb341d681b30661 0xb4e10680ff06ea 0xb5e136820d0769 0xa5c1ca862b0d0d) (w 0x52c0c581da85b7 0x4d41a3808285bb 0x20e06f81311096 0x7c209ac21b075d))))) (q (q (q (q (w 0x60a170c14b0446 0x1a7c07986d50006 0x167c18683170d46 0xafc0d782990536) (w 0x6be13a82bd147a 0xaf62f983d90b75 0xe42172c26d0c3d 0x11243be42e99562)) (q (w 0x6dc08082cc85d7 0xdee2f0896e85db 0x1a421bfc3d909b5 0x291c30286291182) (w 0x2e52122c1a9048a 0xb7c321438b96f6 0xe461ef897a871b 0x21e21cac04d0289))) (q (q (w 0x79c32243a99aa2 0xe2e25d838a8777 0x7720e7c027039d 0x7c21ecc1e10e4a) (w 0x223c14482cd0366 0x34c3d843db9032 0x5c412488ae81a7 0x63c47343e183e6)) (q (w 0x108e47480d687eb 0x21aa21fc5e111ed 0x25ca00ec01f003a 0xadc0e0401f862a) (w 0xade0328b3c8383 0x1126163820703b1 0xeea114c3610451 0x366c3cd43618a16)))) (q (q (q (w 0x269433f83791662 0x16aa1ddc64b0b32 0x186a243c5eb02fa 0xdf409a446988d2) (w 0x11bc02781ba892b 0x9b458f826912c2 0x3261bb83af0192 0x9a63fd8a89067d)) (q (w 0x356464d87871be9 0x210418c87f70916 0x1f0c4af838703e6 0x288c30283571a56) (w 0xe1e19f85710d12 0xe1c245cb35086d 0x1f4c134833f0aee 0x183c34442698ff6))) (q (q (w 0x15dc59a88db086e 0x32610680c8870f 0x10ac57d873f1739 0xad4550449b8b32) (w 0x20c42a487568963 0x12fe53d8ab8897b 0xa0225ec3ef0979 0xaaa140c60f0366)) (q (w 0x131e4d1821b1556 0xee421b8a8d08a1 0x24cc64a8c9288a3 0xc0431782e10b66) (w 0xc062f8886d16ea 0x1f3c01c82090f7d 0x66601881988413 0x132e2fa814b0c3d)))))) (q (q (q (q (q (w 0x309a266c18f0b75 0x2ef2270c56713ca 0x17cc26645038ace 0x11cc27044cd94f6) (w 0x12ec27d81ef0d1e 0x5a466c41ef8ace 0xde416e877889c3 0x33ec30283e70092)) (q (w 0x159c5ef868915c6 0x1a3432d843686f3 0x219a282c5671786 0x6d4039450b82d2) (w 0xdb61b6877080e7 0x1df428dc23d0ee5 0x15b627d88768a43 0x17fc2bac18b0b69))) (q (q (w 0x164e0c3880a8b1b 0x622cac18d055d 0x216a1c1c38307ce 0x40612581b70202) (w 0xd2612583490b25 0xefc1e3873f0065 0x9d45ab81af0b32 0x132401d4033947a)) (q (w 0xd5c51e403b8196 0x2fe45b384f0835f 0x164e346868f0c62 0x16a60c186d90e91) (w 0x11ae23c846b086d 0x1dd42bb851d0915 0x2244002863d0a2e 0x122e1258ae488f3)))) (q (q (q (w 0x117a2d5c0230ed9 0x55423c45ad899e 0x1fc45a686c488f3 0x14d429283590e6a) (w 0x9d45ab8c3b06e6 0x176451286e10036 0xe6c2d2855a8b5f 0x10bc39187090742)) (q (w 0x16d656c8ac88b4b 0x8aa23cc4790ee5 0xd642ad87351ade 0x1b8418d83730736) (w 0xd6623c87768457 0x1d9c5698a450841 0xda43b68bc50efa 0x227a1b4ca1706b2))) (q (q (w 0x183c21b81f10606 0x1c442bb888716f2 0xa4c5104303891a 0x11445b2877915f6) (w 0x17ec04286490996 0x14143468433093e 0xc6c10a87671786 0xa4e4a7853f0ace)) (q (w 0xda2210c5a916b9 0x1412149c3590526 0x8ac0a48cd9035e 0xa4c3b688b30196) (w 0x159c18d83e90dca 0x1dc42ec836906b2 0x6be1ac83e90eea 0x1df2115cbc30e6d))))) (q (q (q (q (w 0xda60d782939512 0x85a219c091086d 0x196c21b85fb010a 0x2f0c501868d030e) (w 0x26dc2d640858ace 0x85e0c3814b0bea 0x11460d7848b0ed9 0xbec15f80b319bd)) (q (w 0x384c39c86c104f6 0x10ac495873f0cc6 0x1de41cc83bf0b32 0xd1c042821706ae) (w 0x8f40a581f307d2 0x1994215408588be 0x85c22f40b38ef2 0xd64042830b0166))) (q (q (w 0x2161b48451035e 0x2ce32d84c10749 0x2cc0d7c337086d 0x2ce2b3815d1056) (w 0x117a042c0850ee1 0x1dd41ac8085040a 0x2342042c35907d2 0x2143b942178ace)) (q (w 0xd5c4228092810b 0x216042876e8127 0x32217dca410ef9 0xd663be876d06e2) (w 0xda61be857b0b25 0xddc06482810661 0xe3c428876d0ece 0x18f428b83688193)))) (q (q (q (w 0x2d643be4281810a 0xd6429f80c886d3 0xc0e1b8830286b3 0x6ba1acc3590109) (w 0x23b4075819f06f2 0x13842858357104e 0x1df4609876702d2 0x159c57c81eb04da)) (q (w 0x17d443941af8606 0x8140d783588607 0x214140856715f2 0x81619d8494835f) (w 0x2be40d7808504da 0x1dcc04282810ace 0x2141628774810b 0xff421b40858ee6))) (q (q (w 0x6be32a8577145a 0x19cc2b885f912bd 0x2d5454b8577086e 0x1d9c298876d0efa) (w 0x19d425842818a66 0xa061408776858b 0x1d9c29881af0ef9 0x1ddc042876f178a)) (q (w 0x12944bb42818502 0x214281828086b3 0x143ba42818ee6 0x1ddc3ed877486e3) (w 0x1dd21d2c28106f3 0x1dcc14083a507d2 0xa640ea8ae68503 0x14c414941d5803e)))))))) (q (q (q (q (q (q (q (w 0x1dd41d2c2810eee 0x140c04243fd800a 0x1e321fec3fd08a3 0xff43ba44798a7e) (w 0x11441d243fd800a 0x21042e987ee874b 0xff4131845180c2 0x28ac23c448b874a)) (q (w 0x1df428887470652 0x1294228818f0996 0x122c1f485d30fde 0x21431e83fd074a) (w 0x211a140c7730502 0x22cc435801f064a 0x1ddc4388086874b 0x102402083790502))) (q (q (w 0x2163b98281010a 0x183c5dd898302ad 0x268c610832f06a6 0xa141554157867a) (w 0x1a4037800e8503 0xf9c638868c8557 0x2edc418835701d6 0xf9c122432f9a56)) (q (w 0x3ac27984f70c62 0x8d40dd4245976e 0xa5c2648c5286a7 0xff607f876c86f3) (w 0x24da05dc3470175 0x6561a581950bfe 0xd1e13e84b30c59 0x68613a81a1121d)))) (q (q (q (w 0x7321a9c04b06a5 0xaec6c6436b86d6 0x1dd451c877c8577 0x1dd416287ba88a3) (w 0x2cd451d42c58f62 0xbec3ec44798aee 0x2b4160448b9472 0x14ec5b442c184fa)) (q (w 0x10ac3b8448d8cce 0x12c62ed8084892b 0x122c33a87cb0589 0x122e13a84ee858b) (w 0x12ce3e188411641 0x1df2228c00508a1 0x12ce38784b3153e 0x1e1443281af0f79))) (q (q (w 0x11420d7c7c50f92 0x21429981af0712 0x12cc04282690526 0xb120d7c70f071e) (w 0x143ba81af0e1e 0xe1c3c441af8962 0x2142bd832e84d3 0x1c3c0d783710526)) (q (w 0x1df410b80858962 0x6be04283e90eea 0x2141f480b30ee9 0x21411e81ae810b) (w 0x5dc16d40858ee6 0x1c8c2a784808167 0x156c37582bb1452 0x367c29a831106ba))))) (q (q (q (q (w 0x544227824f046e 0x22cc1858670835f 0x135426980c50896 0xa4e23386e0847b) (w 0x289215dc0fd17e5 0x1c6c3b242938526 0xb6e495888a858b 0x1ac0938107001d)) (q (w 0x87c60d808100ca 0x3dc010800e820f 0x11ac24b809101fa 0x87c1ab8107086e) (w 0x11404e8293051a 0x16bc0628149029e 0x1db43b8877d144a 0x41e04288d1098a))) (q (q (w 0x1ed45a885250b49 0x10dc26687790b32 0x1d3a093c085051a 0x16640928d670dae) (w 0x24b452d87790772 0x440428ab10cea 0x13e41f38401001e 0x114c51780850976)) (q (w 0x149449886668023 0x18cc32482b10616 0x3c0c680830d22 0x3ac07e866d15d6) (w 0x49c229860d0022 0x14e43b38ab1145e 0x214468877d0a6a 0x3c04082b68023)))) (q (q (q (w 0x3a041c211086e 0x24406d847b0802 0x87c041860d092e 0x11404e87af051a) (w 0x1db40aa80110292 0x1dbc3bb8085020e 0x20e0ac80828023 0x2a603580790151)) (q (w 0x41e02684650805 0x117a092c453086d 0x215403783d90302 0x2f8427880f705ce) (w 0x18f400884fd1502 0x43a037c0850976 0x10142018147001a 0x28d417d400d809a))) (q (q (w 0x1be037877710e2 0x13c207bc8d10ef9 0x12ec27e8be10832 0x1bc0428011021f) (w 0x9b41028af88023 0x1da008c06f0022 0x1be0aa8085005a 0x322070c0e11259)) (q (w 0x32615a876f0a72 0x49e0f28ad91afd 0x1ffc4af85f50ae9 0x234443085970b32) (w 0x3fc46e83e70712 0x21820c0c0850976 0x35fc00d84210b42 0x2b9c67c801f0c9a)))))) (q (q (q (q (q (w 0xe841cd821d06e6 0xe2415a86750636 0x5141f380c90292 0x21425d88dd009a) (w 0x1ddc0c080ff0712 0x4404289bf0022 0x22c4478406f80de 0x3c07285948193)) (q (w 0x92c08080c901f2 0x214008806f0506 0x15b409881ee8023 0x21400885a70f52) (w 0x1794197876c8023 0x1db2037c7710022 0x13f42ed8011048a 0x1be042801100de))) (q (q (w 0x3fc46e81590729 0x14e411b87670ec2 0x12ec10a876f0636 0x214037801101ee) (w 0x4c64aa88dc8193 0x7b446e88710019 0x164c54c865b15f2 0x3241bb868f0c1a)) (q (w 0x3603780850976 0x3263b7837b0ef1 0x196c0e788bd1645 0x3c3be80c91532) (w 0xb45f084f10986 0x12ec037800d09fa 0x1ddc04288d10022 0x15741dc8b3e801b)))) (q (q (q (w 0x13742c4852514b6 0x32629a80850cea 0x6060ac80db0421 0x60400780fd1b41) (w 0x12143b0815907ba 0x73e51784bb08fa 0x13e421b80491835 0x60400780fd0576)) (q (w 0x3240a4809d1606 0x1d9c517828d039e 0x21425d876f0a72 0x442f280f7001a) (w 0x444388a348023 0x34087877101ee 0x1352006c777010a 0x12ec4f2806f1162))) (q (q (w 0xae4042800d09f6 0x362bd800d010a 0xe6c1cf80c11a7d 0xd1a008c99b1b12) (w 0x343bf406f8b86 0x10bc01d80108193 0x337a008c52f0a46 0x194465e8ad100de)) (q (w 0x22cc0fd832b188e 0x42037c27510d6 0x14bc58685530b06 0xec298806e8023) (w 0x160c2978523085e 0x9b40ad82d30eda 0x1b0438280110ede 0x13742a98b13161a))))) (q (q (q (q (w 0x46064852f0222 0x1be391890915e5 0xa5c31483f30e31 0xe8462884c903ea) (w 0x10bc03783171336 0x14bc291858908fe 0x21ac38188b280df 0xd5c1df88ea81ef)) (q (w 0x21b447a85e70ef2 0x1d843be83451792 0x11fc095806f0ede 0x3240088589090a) (w 0x1a6c05686c88023 0x29e21980a6821f 0x29a008c0110ee5 0x1dc2053c1591836))) (q (q (w 0x463b980870022 0x29c095c497086d 0xca053c21f1836 0x305447e835f007a) (w 0xf9c4cb403384ea 0x1940358415001e 0xcc3b680a700ae 0x27426e81490b0e)) (q (w 0x1604298877d145a 0x3242c0863d0a2e 0x7ec19540338022 0x1c1c01d88b310d6) (w 0xd941128682807b 0x62407f846e8303 0xdd41d681cf8286 0x1dbc0a488510eda)))) (q (q (q (w 0x42c64b843683db 0x329406284530252 0x54c0c0803d01ee 0x14c43be834503da) (w 0x4440a485870b0a 0x4406480330ede 0x27f2019c7730ee2 0x10b4341403d8366)) (q (w 0x262c3b740f78cfa 0x2bd4428876d0b22 0x4a600880330292 0xcc094811b0ecd) (w 0x460aa87730022 0x10da019c03b1c21 0x4f42bc81211092 0xd341c2808f0f5a))) (q (q (w 0x28b40ac80ff0672 0x25642bc8ab48077 0x56407f84970122 0x6ec02988dc8237) (w 0xb241658549070a 0x14e318863314da 0x154c2c283ff1949 0x26940198ca48243)) (q (w 0xce29785230c0e 0xe4c31283791b25 0xcc341867d01ee 0x4840378ab30b0e) (w 0xfac31081b08067 0x72a037cd6d0c0e 0x1d0202cc0590356 0xefc48383a7087a))))))) (q (q (q (q (q (q (w 0x1dba07bc5230a62 0x4863be877913de 0x32407b85310066 0xce04387710022) (w 0xd7c6ce82f31575 0xf3422e40f7983e 0x1d2c0ba8ad90e36 0xc542f68cf91ab2)) (q (w 0x192c0f282771afe 0x20a2094c5250a6a 0x1b120a9c577148a 0xc2c18b8887024a) (w 0x29e0ac80a6824b 0xc2c18688d70249 0x4965ed88630432 0x216421b861114e5))) (q (q (w 0x16045168125013a 0x54c3b6877f10c6 0x190443181e70446 0x496291852f0ef6) (w 0x10da0a9c6330ce1 0x185c3178611020a 0x1aa41e841058c3e 0x11e446841758bfa)) (q (w 0x87c08d80828303 0x256c3b1408392ca 0x33cc31f41b18fbe 0x1dec09281ed89ba) (w 0xbdc0d98cf4824b 0x166c4b1839b06ae 0x184c58e866e83df 0x8162a286190c5e)))) (q (q (q (w 0x86603281b71c51 0xc641c7820503dd 0x1f410c800f0f26 0x6c42fb84a3043e) (w 0x15cc2bc84eb09da 0x1f1c0a78549149e 0xc640c08803171a 0x6cc167407d8f26)) (q (w 0x7cc417830503e2 0xe6c1ab8d89028e 0x3fc0a783190b36 0x1c8c21a87930f8e) (w 0x5b455a414788a6 0x18620d8c21f0296 0x33ec23981470be2 0x1f1c46e804d0806))) (q (q (w 0xd5c0b68106828f 0xf8c226839b0146 0xc642c0838f112e 0x41e0268793029e) (w 0x195c03d834f0ce1 0x41c2f884bf05ba 0xaec0db80491572 0x6c40a38009051e)) (q (w 0x237407f8581009a 0xc641c78b8d0f8e 0x1e4c0c088030976 0xa3c1c5404980fa) (w 0x1245da84d514ca 0x2f457b40498976 0x13f45f88bb5149e 0x149c3f384bb0092))))) (q (q (q (q (w 0x4943c985330a6e 0x6045c687ea8093 0xbf4043878b0632 0x124092864103ce) (w 0x10dc2cd80be80f7 0xe2c2388bf1173e 0x12ec597828f01ce 0x124488807a80fb)) (q (w 0x1ee0f386408093 0x2f629881ed0ef5 0x1df205fc6531241 0x206a024c049017a) (w 0x23bc3bc80bd8af2 0x1dcc4628a330772 0x39e02485310ef6 0x41e0628b190ee5))) (q (q (w 0x18bc49981990b65 0x1d7c519412596ea 0x1dec08383e50fd2 0x41e02485d701ce) (w 0x1ffc46280bd1465 0x6fc32041478fd2 0x296407f8c2c8333 0x24443f2883316ea)) (q (w 0x1dec0a388630332 0x41c1c7804901ce 0x2c645da807c820f 0x41c3b984bb09fe) (w 0x17c409241078ef6 0x218c0f58779024b 0x241c3b841478efa 0x6c426488ee8363)))) (q (q (q (w 0x41c04381471076 0x12602480e70ef6 0x13042b981310f59 0x6cc05f40e782b2) (w 0x2fe2d182cd0b1a 0x15b2024c04914a5 0x41e5d48b530246 0x15a40ae882b114d)) (q (w 0x1dea098c6570247 0x19400740498092 0xcdc4158436828f 0x207421b41b182ba) (w 0x15a4097c58b025e 0x127c28e8436837f 0x79e6008a15094a 0x4165ba85f10209))) (q (q (w 0x1dbc6798ca10819 0x12631f804909ba 0x18fc024826319e5 0x8bc37a404989ba) (w 0x7be448877283db 0x412102c3250539 0x1243bd41058cae 0x8660ad82d28093)) (q (w 0x8762af85650931 0x122111c20d0521 0x73c10c40498942 0xf41d741cf841a) (w 0x3fc1ba803d859a 0x83401e4225841a 0x20e5168082807b 0x259457783d5001d)))))) (q (q (q (q (q (w 0xb3a117c4fd0976 0x13446e863906a6 0x13ec10e812e809b 0x98e0838300848b) (w 0x51213bc4fb037d 0x334518428f809a 0x2f6a149c275018e 0x389214ec14f0632)) (q (w 0x50e48b815b0286 0xade07f8653017d 0x732147c0ff051d 0x3a060c1a50182) (w 0x165c52342cb80fe 0x7644ed81e085a7 0xbf6105877685f7 0x1d32180c6090745))) (q (q (w 0x39e2b980e704d6 0x75e0eb8df50ecd 0x9ae0ad83310759 0x8aa0d8c28d0361) (w 0x3a115c3891056 0xcc204fc09f12ca 0x50e48b81430312 0x27f2182c5dd1709)) (q (w 0xc461d883b50312 0x7c2195c9c314ad 0x18c47041ed83da 0x6f41e585ba865f) (w 0x6f616e818b0bea 0xc0a16eca250f61 0x15bc1154303888e 0xa5c627829a8457)))) (q (q (q (w 0xc442db8a0c8537 0x124421b4311952a 0xc460af83108663 0x251219bca951119) (w 0xce653d860d1342 0x163a082c10516e9 0x4921a3c50917d2 0x4962f88673069a)) (q (w 0x1d821a6c5571ad5 0x1d9c2a88311029a 0x1d9c29c877d066e 0x1dec3bf876f066e) (w 0x1db20a6c0490eea 0x1dec3bf807b0172 0x2e60248775029a 0x1db203dc07b0ed9))) (q (q (w 0x15443b788f30eae 0x1243ba877b0efe 0xa240d3414d8172 0x3ac30282cf0c2e) (w 0xc142748d5b033e 0x1d9c18c8c2506ae 0xfbc2ee81250be2 0x1db42a888cf0ec2)) (q (w 0x49602487751196 0x18ac25b8c5b0d31 0x154446184e9156e 0x1dd446583ef0bba) (w 0x67c11f41a78092 0x42c21b89ed0c22 0x3ac3a6813d0afe 0xe1412f808f102a))))) (q (q (q (q (w 0x1d9c0ac886303d6 0x16040928779034e 0x233c3b088cb0eda 0x23e02487750aa2) (w 0x4960248cd50ee9 0xc1209ecd430d31 0x230c25b813d0356 0x1dd41f788cb0aa2)) (q (w 0x1df44ab81250092 0x53405c83ef011e 0x1e02047c0490eea 0x23c3bf40b98b06) (w 0x11f446485ba811f 0xfbc265818b0bea 0x1ec35e8952824b 0x23c024877507de))) (q (q (w 0x14e4305413d8ef6 0xc6c09e80ed01de 0x1dd403d8bd50efa 0x1dec047808b0092) (w 0xce41468a34827b 0x1de40c585f50b76 0x28240a5813d0baa 0x2f543be85490652)) (q (w 0x20543ba413d811e 0x3bc305414d8092 0x14e418d814d01da 0x1ec5ea877d027a) (w 0x1dec02487750116 0x1de2077c773011e 0x10a431783c913da 0x6a402487750a92)))) (q (q (q (w 0x1d5c66e837d121a 0x4f63b780490eea 0x57c46a88810ec1 0x57e1f785dd0812) (w 0x69e3b682d90c81 0x23c3b9877b027a 0x300c007413d81de 0x1dec15a81988357)) (q (w 0x3c41e44199871e 0x1dd41c4895117a2 0x6643b685dd0092 0x664660876c81e3) (w 0x152c2a7872a847f 0x19d4024877504bf 0x30d409981ba8513 0x534075869d04e6))) (q (q (w 0x128c0ac8081166e 0x233c29c87610ece 0x2f4421b84390512 0x6643b6838912a2) (w 0x8fc3be80f10ef2 0x1dcc077813d011e 0x23e11d876e8103 0x3be3b8802d0ef1)) (q (w 0x1db2078c63f0ef5 0x3c2099c77106c2 0x1dea040c081106e 0x2f3a040c081146e) (w 0x2043b9413d8702 0x1243ba87db0103 0x22e045877a829b 0x6f418180270b75))))))))) (q (q (q (q (q (q (q (q (w 0x28240a5818b0bea 0x1d9c2b7882b0652 0xad4069853f0efe 0x5343bb8409098a) (w 0x1dd404087b10116 0x52e3bd807b0092 0x20444b6804303b5 0x42c4c9813f012e)) (q (w 0x1b7c21b8a0905c2 0x15bc4448cd90652 0x1dfc06286e90d76 0x22c03080d305ba) (w 0x1dd40a589f501d6 0x204024814d0eee 0x384a021c77b00f6 0x2edc37f87b11a22))) (q (q (w 0x1dd404084af0782 0x2b5a030c0430092 0x1d9c030877f0ade 0x1dd43d8853f0ede) (w 0x204024814d0eee 0x10a030c77b034e 0x2d72045c0610332 0x1d2c021864b1c22)) (q (w 0x1841a685290e46 0x1dd43d8853b0c96 0x1e7204bc0810092 0x384c04b84c91866) (w 0x192c1a680430bba 0x1243ba80810f62 0x1314115851a812f 0x2043d8814d0eee)))) (q (q (q (w 0x1243ba808b0eda 0x177448c80970efe 0x1243ba80810f62 0x20e2021c0610086) (w 0x2043d8863f0a62 0x1dec02180490eea 0x107c15084068087 0x18600c8b0c8093)) (q (w 0xccc1a1836f04b5 0xc1c46e4081941a 0xcc3b9408b81fe 0x15e415d40338086) (w 0xfbc4818814812f 0x52e18f87d081a7 0x1fca0a6c2090fd1 0x1164500414b8296))) (q (q (w 0x6450989a50d8a 0xfbc2ec81371ae2 0x1df20ccc043003e 0x48a01cc3690072) (w 0x17ac6aa4123945a 0xd0453741a7864a 0x11b40828612837b 0x4162f886170c3e)) (q (w 0xeea01ec9910079 0x5a42b642098972 0x8fe2b4828e8457 0x149c5868b170e45) (w 0x32843b3425b8a6e 0x22cc0fd886a8513 0xb660a7825a8543 0x96a16ec273154d))))) (q (q (q (q (w 0xb641e942138426 0xd7c51e43038632 0xc5c0e98bd6860b 0x96c0a48a1c83a7) (w 0x1dfc65087671126 0x22cc1858043001a 0xe40d687770efa 0x10c006877f0ede)) (q (w 0x4143bc425b84ea 0x3346878292860f 0x1dfc6508767018e 0x238c0218775001a) (w 0x6b412d83070b32 0x17643be826d04ea 0x1dd4006877f0ede 0x8943b641ad8086))) (q (q (w 0x9b43ba877d035a 0x120c4e641ad8ede 0x104c20b894b0b8e 0x7400a822581e6) (w 0x10c2ec80030002 0x18b410486a0802b 0xe942cc88e31692 0x1b9c37786bf002a)) (q (w 0x340c13a886b003e 0x5602185d90c96 0xc00e80130449 0x2cc2009c0430bb2) (w 0x18b42e185c500c2 0x9d432582c10162 0x4a00ec0430bb2 0x1ae400e80d70002)))) (q (q (q (w 0x14e468181e90dde 0x33e422082be8003 0x2009c27506c6 0x5400986e70d7e) (w 0x10240198539098a 0x1dd4006877f1a06 0x1ce2009c0430bb2 0x1dcc1ab8a010c0e)) (q (w 0xc2c11581690766 0x7c5fa88b30ece 0x10c006877f1a06 0x643038dc2802b) (w 0x1dcc3ce83f30f42 0x340c37586f10416 0x10c2ec800d0efe 0x4543cc8062803b))) (q (q (w 0x33e424982bf05e6 0x5400e8363062a 0x343bf80130eee 0x6b43b7826d0eea) (w 0x1d9a009c04304ea 0x1dbc13685390432 0x184c38a40158eda 0x38c2f3881d086e)) (q (w 0x1dcc1aa8d5509f6 0x1d9c2c883af064e 0x1dfc00a87770446 0x19841368043001a) (w 0x1db41ba885105da 0x1dd40d680130ede 0x18b43248a628027 0x2dc3ac810f0b32)))))) (q (q (q (q (q (w 0x1b6466f8003015a 0x2d5c37386eb0d7e 0xd7c17986cf04ea 0x10c3ba800d0efe) (w 0xcbc0e140038026 0x1b3c14e8003061a 0x343bf835f05e6 0x131402180130eea)) (q (w 0x1d4c287823c8007 0x12ec1af824509f6 0x540018776802b 0x1dfc36780eb0812) (w 0x4c0218775001a 0x1cfc18289808007 0x166421583c7077e 0x1ddc3b382630ef2))) (q (q (w 0xc3b98011115a 0x102413a835f05e6 0x4c3ba800d0efe 0x22a001c0430bb2) (w 0x15242a685530706 0x1d9c0418761119e 0x102431e87770606 0x10c2ec800d0efe)) (q (w 0x1f200ac4c50efa 0x2ea40838b0b09f6 0x563be8015003b 0x1863d980d101a9) (w 0x2e8439f86e307d9 0x1de42cc842b077e 0x1ddc030876704c6 0x1db400a87730022)))) (q (q (q (w 0x1dd4204877d0006 0xe02185d90026 0x2384179830500c5 0xd7c367883f144a) (w 0x161455f40158636 0x35b42928af30d8a 0xae43bb40638c96 0x2e845a383ec80fb)) (q (w 0x2a740fe8599077e 0x18c03e87730a52 0x2d9422180150eda 0x4c00182290c96) (w 0x1dd4006877f0bb2 0x21a43bc40038086 0x1de2009c16f02fa 0x23841018105193e))) (q (q (w 0xc0218775001a 0x1db407f803c816f 0x1dd43be8013016e 0x1dbc136800303e6) (w 0x3e41458ac48027 0x2de2cc8486807b 0x6440f08027054d 0xf400780b70ef2)) (q (w 0x1db4428837505da 0x9b4009832507ee 0x343bf85d90ede 0xc0f980430eea) (w 0x1c9c3cf85cc8027 0x18a45538d6d033e 0x7d414b82730c4a 0x14dc29380c7019a))))) (q (q (q (q (w 0xc5c0a7899b119a 0x7cc32980430bb2 0x1d8404e8b5e804f 0x1ddc01387670106) (w 0x74c3b68317003a 0x343bf80130006 0x33fa013c7750086 0x1d9c131877902fa)) (q (w 0x1dcc008877700c2 0xc3ba8409004e 0x4602185d90026 0x15e42b98a7b0055) (w 0x7441a884630b76 0x2a9c16487670366 0xe8407f81490232 0x7e4062877904e6))) (q (q (w 0x69c06782150bce 0x1df43258d551426 0xc5c0e9876d0022 0xc0f98013071e) (w 0x10243ba800d0efe 0x4e45a140038086 0x35c41f78019026e 0xb5a008c0430bb2)) (q (w 0x21441ba89470e7a 0x1417580110eda 0x1dbc02185d90006 0x1d9c63c860a8023) (w 0x150c09e87768027 0x3b400983270a72 0x9d46cc837d01a6 0x1764001800505d6)))) (q (q (q (w 0x2752009c26d0086 0x18cc0cf868b0c0a 0x34c07582c9059a 0x4c3b6885106ea) (w 0x176400180110efe 0xb92008c76f0086 0x179c389876508fa 0x646b88d550df2)) (q (w 0x1dbc1f78137034e 0x141758011064a 0x4e00180430bb2 0x188431186db0755) (w 0x3b4067817b0032 0x9d46cc82a111c2 0xc9402185d907de 0x1db442883da804f))) (q (q (w 0xdf406980eb004e 0x440f980130efe 0x176400282eb0ede 0xb8a008c0030086) (w 0x30ec1cc860b0d36 0x6c62081c1052a 0x36645ab8a250dc2 0x10c2ec800504ea)) (q (w 0x47437d40138636 0x66439180631b12 0x4dc00c8d710452 0x10c2ec800507de) (w 0x6405c402b8636 0x176400283ef102a 0x2e46ae403d8086 0x141f782990107))))))) (q (q (q (q (q (q (w 0x150a068c0430bb2 0x176400283ef0106 0xf406880ad0086 0x26d401b8b088107) (w 0x29d421b860d0106 0xfbc06880c506fe 0x1de401e80430bb2 0x4c3b682150ee6)) (q (w 0x160428a802b0efe 0x14d426e84090c7a 0x1417580110636 0xde02185d90006) (w 0x327460c85df0531 0x201440a862b096e 0x14e429a803704be 0xbac008802b0636))) (q (q (w 0xc02185d9000a 0x10dc302875c806f 0x257c2a485611ab6 0xbdc345403d824a) (w 0x10744f68605033e 0x34c075803d0ef2 0x1dfc01b87771786 0x4c3b682150056)) (q (w 0x1764001800505d6 0x230a009c0110086 0x1052015c64b1582 0xa3405380570b0e) (w 0x28d404e802b0efe 0xdcc3b983ef0b02 0x176400282eb0026 0xde02180110006)))) (q (q (q (w 0x35c40cc81190df5 0x10c2ec8005026e 0x139c06740578636 0x9e1f78275004e) (w 0x20143bc86231b89 0x257c5e18549007a 0x1dfc013876d042a 0xdcc01b877700ae)) (q (w 0xbac008801303e6 0x10c2ec8003000a 0x299c129843e8007 0x25aa008c64b0086) (w 0x9844464013843a 0xc2c8863d056a 0x1bba013c0430cc2 0x9841b180810426))) (q (q (w 0x18f415a8d2b183e 0x10c001800d0efe 0x20d201bc7670eea 0x12fa01ec4bb08d2) (w 0x129a02bcb750cae 0x15c32b80c514f6 0xdc3b6803d16ea 0xcc2f888a91792)) (q (w 0xc2f287750812 0x9e414d40378086 0x193c3b3869304de 0x17bc5388bc90e8a) (w 0x29fc1de83c30bce 0x5dc477859900b2 0x1ddc03780370ef2 0x1794006877f0072))))) (q (q (q (q (w 0x1df43ba80430006 0x3c1c28b76806f 0xf64b280e10b62 0x1d842f3803b0ce1) (w 0x1de40bb830914fe 0x1d9c07f8053007a 0x1db420480330606 0x343bf85e511a6)) (q (w 0x19aa01ec0030086 0x1de43b385f10262 0x743b9886500c2 0x964001803d0eee) (w 0x18f43be80370ede 0x763ba80430006 0x90413888d51681 0x4459830b075a))) (q (q (w 0xd8c12886a302b6 0xad4695826106ae 0x14e43b384090c7a 0x343bf8003003a) (w 0x4a2000c0430eea 0x203201bc0430bca 0xa3c2a48b310602 0xdd4006877f02b6)) (q (w 0x401b876f0eda 0xc20485390ece 0x1dd4006877f003a 0x131417e876f0086) (w 0x8fa000c76f0eea 0x5a4013876d06ea 0x1dcc01985210eee 0x1794204876f0002)))) (q (q (q (w 0x19843ba80430006 0x14a40ff4001803a 0x18c03e877310ca 0x545b2876d0886) (w 0x192c00180010452 0x1dd4006877f003a 0x15244dd40018086 0xd9c3d58681033e)) (q (w 0x1c343b6876f01fe 0x9cc31286290d42 0x68414d80cd018e 0x1640f181e51086) (w 0x343bf800102e2 0xc2f280330976 0x763ba84090086 0x1d9c5e48cfd0241))) (q (q (w 0x1dbc01c8777003a 0x1df4001800102e2 0xd5c0cf82dc803b 0x1db41cc81c9052e) (w 0x1dfc4698249062e 0x10c2f28775001a 0x74001800102e2 0x67c10a8aa6803b)) (q (w 0x13bc5a5876d04e6 0x1dfc000801d0916 0xc2f28775001a 0xdc37740018086) (w 0x10c2f2800509be 0x17406086c4803b 0x179400c8239024e 0x33e41dd40278086)))))) (q (q (q (q (q (w 0x1c8c00e802702ee 0x146b881370032 0x761f780430bca 0x143b286ed1389) (w 0x1bc438e83ef0086 0x1d2c20d82c4804f 0x6437685ed15b2 0x10c2f280051afe)) (q (w 0xbd4347403387de 0x27542e686050c4e 0x2094345403787de 0x6a43b682f71532) (w 0x34c0758037033e 0xc2f2800106fa 0x17411c403d8086 0x7405b82650056))) (q (q (w 0x146b881370032 0x761f780430bca 0xae12184590731 0x17940198019004d) (w 0x220a013c3ef0086 0x23bc4f68d590786 0x1a644e34027804e 0x16431582791b6e)) (q (w 0x81424584ef0492 0xc6c015802702e2 0x743bf803d0ede 0x400282eb07de) (w 0x602180030bca 0x29a001c14b0fd9 0x2c34240401d80e2 0x10da013c59f0d8a)))) (q (q (q (w 0x13f41ea85bd0596 0x2a9a015ca2d17e2 0x56c4d840338ca6 0x14e24e8330807b) (w 0x24b405e82bb001d 0x20d202bc4bb14f6 0x144431a84371646 0x21418e40599266)) (q (w 0xfa4005814c80bb 0xfe2001c33f0006 0x6cc0ef40618c0e 0xdd44b2826b0556) (w 0x364c33e4071841a 0x1c203ec609034a 0x2143f5407184da 0x20e29a85c88103))) (q (q (w 0x2b62a7841b0b11 0x2dbc41188a314d1 0x10da060c507140a 0x33e0248561079e) (w 0x6c2060c15d0181 0x15bc66340d18ade 0x203467c83a281a7 0x1e442a481770022)) (q (w 0x35607f822f1502 0xe8c37785e9161d 0x5dc008813b19f2 0x13f432580d50f8a) (w 0x21fa06ac0430bb6 0x35b44778a7f04ce 0x440d38cf90746 0x2ca008c64b02ee))))) (q (q (q (q (w 0x10c2f084270886 0x122405940d78636 0x2ce02185e102ee 0x386554865d1379) (w 0x43b885a70a35 0x3b60ae835881c7 0x38e000877101c6 0x2dc29a826f00c5)) (q (w 0x3bc01680770b32 0x43b885310ee6 0x10c006877f0c96 0x182a05bc0e30eee) (w 0x22cc471862d0162 0x3bc01680770b32 0x1db413a85310ee6 0x1dc451a8111039e))) (q (q (w 0x343bf864b0002 0x1dbc07187770086 0x35b404140b1816e 0x1db403b80f50de2) (w 0x343bf864b039e 0xc5419280430eea 0xc6c3b783270ece 0x43b8802d01de)) (q (w 0x1ddc05888ff0eee 0x6fa058c77501c6 0x2de00087710a02 0x1df207cc887086d) (w 0x2f6c3b640b7816e 0x1dc4006877f09ea 0x1dca082c0430002 0x11408281078a66)))) (q (q (q (w 0x3292082c7770ece 0x1de403b859916a2 0xb7414b410f8de2 0x16405f818303a2) (w 0x1a7c36a810f0b3a 0xe6c1fe835706b6 0xe843b6824d048e 0x1d8404e86e517b6)) (q (w 0xac5168773003a 0x10c006877f020a 0x1ddc3be80010ee2 0x2fe3ba80b1016e) (w 0x1a6c149817d000d 0x31c47188e10f06 0x1dc2cc88b3019a 0x343bf80ef005a))) (q (q (w 0x43b880430eea 0x1ddc3b3810704ea 0x1dbc12e876d016e 0x1dd4058877d017e) (w 0x252003c0430002 0x50c1d9836f0bf2 0x34003834502b6 0x43b880430eea)) (q (w 0x1df405f876f04da 0x1844f540078162 0xaac0ed819f1936 0x5bc38f869b0156) (w 0x1e0c14d86e70dd6 0x1dc2cc88e318b6 0x10c3ba800d0efe 0x1de413680010ee2)))))))) (q (q (q (q (q (q (w 0x1b2c191831304ea 0x9743b6830b0ee2 0x1c3b383190ede 0x10c00080b10efa) (w 0x2d443788ca480c3 0x1de403b85990f6a 0x2a9a04ac0430ee6 0x194c15b81d102a6)) (q (w 0x2542f880590316 0x1dc40158a2d0eda 0x91c01340958002 0x2541af839f0a5e) (w 0xc5c186809d0a46 0x1d843b980070616 0x343bf8a2d003a 0x1dc43be80610056))) (q (q (w 0x2c405b87770002 0x1dba003c0430eea 0x1df403080071942 0x41c3b340078162) (w 0xae0ba8436804f 0x2afa030c73d1915 0x14b41dd801f0232 0xd4062817e803f)) (q (w 0x7c3b3809f0182 0xc6c08f8b650bd2 0x137407480410ede 0x166424380010ee2) (w 0x10c1f482eb0c96 0xc6c41f860a803f 0x9d447180610ede 0x192c474801f0eda)))) (q (q (q (w 0x3bc2cc83e905d6 0x13743bb80e9038a 0x7e02180010ee2 0x1dfc6638889019d) (w 0x141c005802d003e 0x10c3bb80e9094a 0x43b8800709ba 0x18c038876e803f)) (q (w 0x14e426f85350ece 0x7141758599133a 0x43b884c501de 0xd600f80070086) (w 0x1ec400284af0889 0x1db4556856280c3 0xd432581370b32 0x1843b982eb01de))) (q (q (w 0x1c00f80010aa2 0x6c21140358086 0x1c9c67c864d0d6e 0xe7429a81d515ce) (w 0x274056839b0a4a 0x16043b8828d003a 0x40778599090e 0x14e418d8a35038a)) (q (w 0x21426282eb0ede 0x1c00f80350efe 0x242c1da401b8086 0x85400d826d041a) (w 0x1314175801f056a 0x10c01a877f010a 0xaac0ee401b800e 0x14ac0b780ab033e))))) (q (q (q (q (w 0xb9c18d86e10c16 0x3bc3b8863d0ede 0x131417585390002 0x7c00d876d1b32) (w 0x1dfc04281c5000e 0x6f200dc043006a 0x14e43b3801b04da 0x214262802d05d6)) (q (w 0x1dc400f80350efe 0x1e02180070002 0x75a00dc7b105d5 0x14042d380070e5a) (w 0x184a00fc0010ee2 0x27a444d83fb0462 0x38c3be801f0ef2 0x1dc402084a50ede))) (q (q (w 0x1ddc021800d0002 0x234c14f876e803f 0x1dfc00380010ee2 0x7c3b68043001a) (w 0x25a44bc401f8eee 0x17841bd876f1992 0x1dd400d800701de 0x10c00f80e90a0e)) (q (w 0x7e3bb80010ee2 0x1dc427e837b01a9 0x69c00f85390002 0x343bf80070ef2) (w 0x7c47f82b50086 0x259c5958436806b 0x7bc27e84bb044e 0x314185876f02b6)))) (q (q (q (w 0x1db443588e1002a 0x198429c8767006a 0x5dc00f80010ee2 0x343bf80070ef2) (w 0x1dc200ac0430eea 0x21aa01ac00109ea 0x12ec01a876d129a 0x5dc000877109fa)) (q (w 0x1f434f4035800e 0x1d143a58b0d1566 0x23bc64f83c50bde 0x1dbc12c80ff07c2) (w 0x5dc000863d04ba 0x1dcc006877f0bc2 0x1c00f877d006a 0xf43b740418086))) (q (q (w 0x98443580cb01ee 0xf1c3b380410eda 0x1df401a87730a66 0x18f43bc8177002a) (w 0x343bf801f000e 0x23fa00ac0430eea 0x43b88015005a 0x46c0154035803e)) (q (w 0x72201dca2d0076 0x1d841278d9f13ce 0x1640b785db0076 0x14cc07f8767145a) (w 0x18f412e876f04b2 0x1dc400a802d0ee6 0x1dd4003801f0002 0xf601a877d0086)))))) (q (q (w 0x3674020c30b10d9 0x343bf800706be 0xd1401340598086 0x1db402c876f0d96) (w 0xb401a877d007a 0x43b88775002a 0x35c0084015803e 0x1c00f85e1000a)) (q (w 0x10c00a801b0002 0x44070877e8023 0x1dbc18582b5042a 0x2cc193876701ae) (w 0x400385e1000a 0x4602180150036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,598069),(1,9335016339795132284992),(2,66527433515093),(3,434216),(5,139102516093015),(6,17114521721),(8,12281749557),(9,1031448024156119190),(10,704565),(11,11953868503918762827785),(12,57179772624966),(13,8322490455),(14,981895230222639144),(16,7674638256168252850309),(17,100609676443681),(18,68727597736013),(19,14228357217),(20,62871558990289055327068295),(21,9335083945472294461628),(22,15369674953),(23,8449626715836416032917),(25,968374537145385126),(27,9408695218701515431974),(28,15101075580),(29,76473007667795487360262289),(31,2576165627147572665550954043899945),(32,16980418621),(33,983093),(34,123155771826209),(36,7969957324525818945732),(38,549710364585066542401754095657),(40,896320791733747847),(41,119860794826897),(42,572017630178107433),(43,69219046921744688711106706),(45,139104932798665),(46,1139528367697019001),(47,31435281403777290059710480),(50,79723788034088),(52,110510113611816),(53,79723788017704),(54,15101255825),(55,4686017983608754085929),(57,60452748093337568881442856),(58,900795251014271017),(59,15301812329),(61,16710549544),(63,118761685901447),(64,116556689252436),(65,224308761469006),(66,17114497145),(67,10469777493),(68,108313439338637),(69,74961665957369358910537911),(71,16710697024),(73,77077322503687973886222391),(75,118211594543239),(76,16980418686),(77,4686035998007196393489),(78,123154966519841),(80,7379166059376108929044),(82,7674638256168252833927),(83,981871040161447976),(84,62568405139633267327148072),(87,8043753310768690602117),(92,2109618216107587199033608430493766),(93,8449410521610939695156),(94,1031446924644491461),(96,1013427027636887700),(97,1121514519011074100),(100,14429438073),(104,140202833780893),(105,140202833780937),(108,86321663205428),(109,77076658673141387415822388),(110,117107988783156),(111,86321663090740),(114,117107988668468),(115,66196621624673183747719313),(118,123709488177309),(119,14295007304),(120,1769592),(122,572014334059143215),(124,139102852333756),(128,968374534258720808),(129,7637857366808617689224),(134,123617277034373528068292625),(139,1139527816062410804),(141,968387731620339857),(142,35738288889877),(143,572025876515356719),(145,139103322169501),(146,8449387965674953449512),(149,119860794851473),(150,9408623190248629870644),(151,1139534415682797783),(153,1121513410035892264),(154,7121298999746991915048),(155,69827377684559),(156,314474553374961560216091942956),(158,9408852891968413032521),(163,657605269384101928),(170,13422764137),(171,9408744807232529891380),(175,7121168345324046589993),(177,15369674824),(178,869298094524833937),(179,123709957578897),(192,17114833111),(194,1031427681042202664),(195,95118829191208),(196,106114751782952),(198,90718635196456),(199,125905154768936),(201,95118829854772),(202,76473007492139706985095220),(203,125905155432500),(205,1026915284114505769),(206,8449568153646620778548),(209,1135037963283595461),(213,972894627433595012),(215,309516445471715248288376889361),(217,100617059360808),(218,96218475716648),(219,100616522227752),(221,95668719894569),(227,6936696433976565342260),(236,828759099600830504),(237,792724804889280552),(238,828753601908244520),(240,828759099466383400),(243,140202833805527),(246,56221397012697277078241320),(247,16913170529),(251,35738289020960),(256,628940642424331268322118254734),(259,12819341489),(261,123709488275649),(263,968374537145409671),(264,7933059331675972051077),(266,105015642398841),(267,140204712927447),(269,106115287646248),(271,11879456808),(276,69827377504303),(279,968391031363395741),(281,828762948495392820),(283,436884902009708561),(284,17281992423875962987930555386316767248),(285,16711688264),(287,68010010354098977545388073),(290,1139536614907371733),(293,101717106917416),(298,136901613223976),(299,1116998273120780329),(303,38084889997065104829022281),(307,69825498669118),(308,1148557008570081332),(310,12953460776),(315,139103322169557),(319,15101313040),(320,846779546632224820),(321,12282388532),(322,12550823988),(323,12013690932),(324,16980123676),(326,140202431127709),(327,67103315989388005664358441),(328,1013416031379972253),(335,123709488177345),(337,1121520016569065524),(338,103916265185332),(340,855784546461073543),(341,110510717607976),(342,846777896961998900),(343,828760198978109492),(344,846774597487591476),(345,846777896022474804),(348,123709488275639),(350,125908377247908),(360,869295341517209652),(361,1022374294715818025),(362,136901614297140),(364,14942434710188626288669),(365,122105344996612392807178269),(367,136902151184436),(368,12483698728),(372,7859182271294428389428),(373,68177841807444),(376,122106193690957169941643293),(380,4686036005705052799020),(381,6789221571025997955112),(383,968378385838825650),(391,38388007008277039510200382),(404,17114579119),(405,9408708775684785545364),(406,37478951172067865758367772),(410,103916399468596),(413,106115557072948),(414,106115556941876),(419,136904298897568),(420,1139511322648936488),(421,139100905775156),(437,468400752277372933),(438,7379193082623274967081),(439,12953575596),(447,1031443076219510932),(454,136903694753844),(456,8449581681490282053765),(459,9334881264242776244252),(468,4381532826993512702689191240474662),(475,828752501322965044),(477,314474552747727227363162275884),(484,1031448574113259726),(491,1000293937535716012892723871773),(494,77076695566629534834950196),(500,123703179010133),(504,1026920776437669929),(506,8449437548705657290792),(517,66526292647977),(519,869295894293446696),(530,123708011642932),(535,224306412503116),(541,9335083923479846879284),(548,57128534202866953104949288),(551,562985690569449504),(554,16980295892),(555,69827377635407),(557,69827377619015),(559,17114521772),(570,1139516820946296884),(571,123709488226505),(582,309521885748574968614087933996),(583,139104059891764),(585,571990141984759834),(586,109958411362389),(589,307040565540731962123662991428),(592,15101255800),(606,9408307899786773061673),(607,8449590688689537269908),(611,1139516819603095592),(615,125907236134964),(619,117662039375993),(625,1121520016703365172),(626,16980123821),(634,118211795820727),(649,125357748330601),(653,14228357245),(655,1031441425005322292),(675,292758717542432797),(684,38388006891177951707627582),(693,77078282130749906077515828),(694,123709488275616),(725,35737752207393),(730,309515236287600690278607208492),(732,3837197513300155637798),(735,972894629849505844),(743,468412848515964960),(744,1126021967331868859),(769,628949710696337627575960043721),(778,3837215523849904463880),(809,12819292332),(812,572017632795410470),(820,1013428127953821748),(827,860257354125074505),(829,292768063391244305),(842,83019436843078),(843,216055242866692),(848,222652312633348),(851,1144039658134380649),(855,58337460022481577916948553),(865,55529028558889),(866,3320765255823988736044),(867,3350807),(878,1148519072331612183),(887,222105241501740),(888,224854020571180),(896,106115287662644),(901,140204712583325),(903,15033409621),(913,222657145061452),(917,38084889965535508786937929),(920,3837346153530214834231),(924,4612068867280560570412),(926,12953329760),(934,8191178622027387027601),(936,900775456650223657),(938,1026930674324283433),(967,81922609283100),(971,4686035997457977425949),(978,14905261975772418277405),(983,77077212075463598836686900),(984,8322211925),(986,468429890946195488),(987,571992889958408224),(998,828757449729155124),(1005,6510272597),(1006,562985690300915729),(1009,4685765758937326682129),(1024,9408771827179080302737),(1028,855785096552300596),(1029,846777897297674292),(1030,69827377741886),(1033,69825297276990),(1034,51682885574678),(1051,119305065365576),(1052,119305065463880),(1053,16711868617),(1054,1116981226327769152),(1061,17114325164),(1067,101709120962600),(1069,828762947891413044),(1070,8191327264457543008388),(1076,16980418724),(1082,846777895552704564),(1083,123709555400864),(1085,139104999710772),(1091,16980222140),(1093,1819489987679600669),(1096,16912228437),(1098,1139536614034833596),(1099,1026935627428962436),(1104,842263300809064500),(1105,117112150016204),(1108,139103590424753),(1112,117107988676660),(1114,136901613240372),(1116,571992890495352870),(1119,16711852233),(1123,743151116342337574),(1125,4685909891719199383593),(1127,436900845800923153),(1130,109960826789897),(1132,6936818032816577216652),(1133,139100905914420),(1134,999917328870719671),(1144,828762946817654836),(1146,869299194304897169),(1149,9334881264244320411700),(1151,14228103265),(1152,69822679752751),(1161,7674683292164526555269),(1162,140204578291884),(1165,1135037963283333292),(1166,1013431966311391261),(1170,8449437548707335872564),(1175,103915527053364),(1177,139103590695076),(1178,828760199582089268),(1180,846777894210412596),(1181,1121500773102043188),(1182,3837359656632179826705),(1183,4685909879623900274705),(1184,959382179283927126),(1185,563017027993190445),(1186,17114456236),(1201,1126024165952250003),(1202,117110270566547),(1203,986391683225854100),(1208,16711688244),(1218,495453139454443542),(1228,118209782145156),(1230,4686036001857030864941),(1233,139101174472756),(1236,136904298799288),(1237,3732416506928170816038112884088905),(1238,436896997912944672),(1251,47834259333142),(1252,1148524020200898612),(1253,1022420481855488052),(1257,106115154313268),(1259,314467298676197115035363237929),(1262,972894631594532916),(1263,855785096552194183),(1265,16710795336),(1273,8302003219252859297939),(1274,47834460659734),(1275,116558702747783),(1280,69827377872958),(1282,1013427027905683604),(1283,118210453495860),(1284,140202632134828),(1288,959372835784204340),(1290,140202833805519),(1291,14363033724),(1293,846777896961876020),(1295,110510717673609),(1299,752158315597078564),(1301,1148513574035103796),(1302,139102919516317),(1303,118208037281844),(1305,136903627808964),(1306,10470006881),(1316,869299193969295412),(1317,2576168106051072734124731871535159),(1318,122609976590540),(1320,16710549556),(1322,62871559003799854209179781),(1325,968391031027638324),(1326,564565040962561218605871243316),(1327,118211795820692),(1328,968391031363182644),(1333,129756332163183),(1336,4575283472122610548780),(1338,120411020501140),(1340,69822948237350),(1342,136903492829270),(1345,2576106207235092483328596299292701),(1347,468412848314703913),(1349,1148554807130456116),(1351,16711606324),(1353,57181181501447),(1361,59380608049220),(1362,74961665921339463051092116),(1363,968378385771675814),(1367,558506283218092081),(1368,117108525670452),(1369,69825297129531),(1372,118211795779732),(1375,572025876515348512),(1381,139101979516980),(1382,118761551192116),(1383,572024229395554366),(1389,9334908288592877338781),(1390,7859141735599918260276),(1391,1819489987478298665),(1395,4648863265240792809516),(1396,292764215503224849),(1397,562985691509088288),(1401,314465183056012789434441646124),(1402,85768417058849),(1405,57181383196708),(1407,968391031362986036),(1409,1148515222295814196),(1410,572025878461554743),(1411,16979959860),(1418,139102919041076),(1427,562985691710226461),(1428,1139511871331786804),(1430,136903694671924),(1432,69827377872990),(1433,7564011834922329342097),(1436,17114808495),(1437,125909249400884),(1439,3837359659931050475552),(1444,4612154448320548937801),(1447,139103590424628),(1448,468428243826499616),(1456,67294743462145358904603691075447914528),(1461,51683154124873),(1476,455617247499303321650231697481),(1478,4685909879624235933725),(1480,100615448576132),(1481,12282159236),(1483,57430765657770606035918921),(1485,9371648604316998533175),(1498,118761551708293),(1501,140202632265903),(1502,123709958054089),(1514,2089213),(1523,16711950551),(1527,4686035998007800373303),(1528,118211795853513),(1549,7563957791726800871560),(1554,436884902144081949),(1557,702614872546328636),(1572,16711950549),(1586,828762948495523990),(1594,572025879535558743),(1599,16711950537),(1615,66527702065188),(1622,55529028624425),(1626,139101979844796),(1627,454911396019626025),(1630,33539064520742),(1632,17114833079),(1639,47832447107091),(1649,38386900045993434027507756),(1650,4464566973385440542788),(1651,53332622811168),(1653,119311306784854),(1657,136903760986196),(1661,114912388505734),(1692,4685941416916590977065),(1696,572008835561627710),(1698,4685941407570742140969),(1706,69827377856572),(1712,454910297112125460),(1720,69825095983177),(1724,544991086087839751),(1732,1819524072808636460),(1733,4685972948712528855103),(1743,436884902143926289),(1757,572025877991931983),(1762,563017030409134125),(1779,572024230267854903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752941 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0088cad0ed9 0x3bc20587728023 0x1c00080150022 0x115c67240018086) (w 0x2ccc21b400788b6 0x6a41d4401192ce 0x222c541401586be 0x9241b58696803f)) (q (w 0x2d4079803f0d7e 0x22e416183f304f6 0x1540d48d450c12 0x19c201ac35f0bca) (w 0x12fa01ec0010696 0xfe07f811b01ce 0xe7a021c3b7001d 0x11416c8b8d05b6))) (q (q (w 0x131c3b7404586be 0x18bc01e8767008a 0x17c4499877702aa 0x343bf818f048a) (w 0x2c3ba802d0ee2 0xfd201ec77d0002 0x1db412581011162 0x1df40058775007a)) (q (w 0x63c224403d8002 0x40c2824b0506 0x224051816c808b 0x1d40dd8a2f045a) (w 0x1340288cfb001e 0xf7c05e88dd051e 0xcc32980ff0976 0x10ec55c80010506)))) (q (q (q (w 0x1dba019c0010506 0x2c01a804d969e 0x146000800d0efe 0x22a44d18701075d) (w 0x166000876d06ea 0x1d9c16c854705e1 0x1edc0198ab100c3 0x102402c876f0046)) (q (w 0x1db42c0800d0efe 0x58c3be800100a2 0x9143bb4033807a 0xfa019c77d0066) (w 0x135a01ec0011562 0x426340338066 0x1460728390807f 0xcc02cca7d0ef5))) (q (q (w 0x63c434406389ba 0xcc3bd40718002 0x1f626884ce8067 0x4044c2550c81) (w 0xb7c465876e812b 0x31243208777116a 0xcc3ba8001012a 0xce3be809900c6)) (q (w 0x125c6aa830b0021 0x185c30e81590bce 0x228404d82e10ec2 0x1d9c30286071562) (w 0xcc00085391402 0x461af8001031e 0x1ddc33487970ecd 0x4400087750066))))) (q (q (q (q (w 0xca008c76f06be 0x5ac03940638a72 0x147c0ec82fb03c2 0xb40c7826d0ada) (w 0x18c3bb80010436 0x4410d82e90ece 0x40c782b50eea 0x28044a181388023)) (q (w 0xcc325859d01de 0x443bd876f06be 0x18e00084248023 0xba43b385390eee) (w 0xcc0c780110436 0xd407740118002 0x179469c40738b3a 0x1dbc039859d01de))) (q (q (w 0x296a039c0110ef6 0x2ac44b38a2f00ae 0x419e815b0002 0xcc3ba8777146a) (w 0x173202bc7750416 0xfbc0d48a871b16 0xb407785e506da 0x1cc3bd80570b3a)) (q (w 0x22c402140118022 0x147c0ec81e1008e 0xb6000818f04da 0x10e46785350171) (w 0x1ebc24b8021028d 0x1d8405381590122 0xb840aa83ef0086 0x1ddc01984c50b3a)))) (q (q (q (w 0xa34204800d0eea 0x15f40c78ab11142 0xa341bf84370002 0xcc29c87671562) (w 0x1ddc0b184090a2a 0x1dec008877f001a 0x215c01640218002 0x8600080210ede)) (q (w 0x228c48a85d103e1 0x25142b78bbb086e 0xaf40aa81251096 0x1dd40b18409031e) (w 0x843bf8001001a 0x1dd2010c77b0022 0x840b185e5097a 0x443bd877f001a))) (q (q (w 0x410d82e88023 0xb631b8b3a8043 0x112021c00100a1 0x92c1fa88b1036e) (w 0x1d82022c0010eda 0x14e404d8767007a 0x1dfc3bb876f00de 0x3420480330e02)) (q (w 0x1db43ba8163008a 0x2664404403d8002 0xa0c01e819d042a 0x43ba80330eda) (w 0x1db44cc8012807b 0x1dd401e84fb0086 0x443b640138022 0x173c29285b4807b)))))) (q (q (q (q (q (w 0x16ac2298535089e 0xdfc53a876f086e 0xcc2ce8a111562 0x58c02283ef0bca) (w 0x102428a8a350002 0xf426e877702c6 0x10e01980130022 0x35c400c8abf0d89)) (q (w 0x661f785cf026e 0x1dfc167819f006d 0xa0c011844f0032 0xde00082150bca) (w 0x1dbc023c73d13a5 0xde0008581006e 0xee4209816711a9 0x17942048ab109b2))) (q (q (w 0x8e2028c00107de 0x17943b787dd0a82 0x12d402880470ece 0x26142a48461095a) (w 0xdc0758815138e 0x16040b185e507de 0x13142ce803d0086 0x4c00880450066)) (q (w 0x81c4ef40118002 0x6dc12581d903ba 0x6e415440138002 0x1dea01bc0010506) (w 0x2ac405d40118022 0x18fc008403d8002 0x442628cf30087 0x425d89dc808b)))) (q (q (q (w 0x4016803c808f 0x2ce431783c8805b 0xa340168a2b128a 0x224008402d8002) (w 0x1f8c3b0403d8002 0x1ddc1a3814902c2 0xcc01e804517de 0xb451a403d8022)) (q (w 0x14243bb803d0efe 0x1db400880430066 0xb44b8876e805b 0x194a016c0010022) (w 0x2e4c49d88f100fa 0xb54141819d165a 0x46000802d0022 0x19c4185834b1855))) (q (q (w 0x42f889330c5e 0x1dfc1af81ef005b 0x443bd876d010a 0x1dea019c001031e) (w 0x1b1c390403d810a 0x9f454983f901e6 0x22e416186070b82 0x6a402a80351a8a)) (q (w 0xb643d2404386be 0x149c3db801e808b 0x7e0a782d90a6e 0x19c08185790401) (w 0x3c01580fd011a 0x2ca451681590696 0x224401681970002 0x1dfc3b6835f071e))))) (q (q (q (q (w 0x1dec00880850ee6 0x145c00a402b8002 0x24fc3b080870056 0x1dd412b80850efe) (w 0x443bd876d0ee6 0xae1c780330b02 0x4026801103dd 0x14c400d402b8056)) (q (w 0x1dec01580110ee6 0x21d449c800e8057 0xf72016c001067a 0xba019c00102b2) (w 0x272c0f0802d00d2 0xcf4136821b0566 0xb6000818f0022 0xbe3be805b0c7d))) (q (q (w 0x1dba026c0110ee5 0x25c4185834b1736 0x4008889504d2 0x1ec43ba802f0efa) (w 0xac528802b009a 0x1fc526402b8002 0xac298804c805f 0x419a82808057)) (q (w 0x1563d8877480a3 0xaba02bc0010325 0x43e6405b8002 0x1ce00082ac80cf) (w 0xcea03ec00105bd 0x4158407f8002 0x2660008ab08113 0xa9204fc00101b9)))) (q (q (q (w 0x407240a38002 0x2b600082868157 0xa12058c0010505 0x44d140b38002) (w 0x2de000834a816b 0x202a05cc00110ad 0x449d40bb8002 0x2fe00088f0817b)) (q (w 0x23ea063c0011169 0x449740cb8002 0x33e0008a8e819b 0x236a06ac0011269) (w 0x411940d78002 0x3860008a2e81bb 0x2922071c0010ad5 0x452d40e58002))) (q (q (w 0x3a60008a5c81cf 0x2b32075c0011595 0x419640ef8002 0x3de0008adc81e7) (w 0x286a081c0011391 0x453041058002 0x30e00080c2820f 0x21ea087c0011249)) (q (w 0x457f41158002 0x46e0008b028233 0x2c52090c001160d 0x438041258002) (w 0x4a60008808824f 0x21d2098c0010f1d 0x41cb41378002 0x50e00086688277))))))) (q (q (q (q (q (q (w 0x2cea0a3c00109c5 0x4458414b8002 0x53e000885a829b 0x11d20a9c00105a1) (w 0x408b41558002 0x36600080d8822f 0xb520b0c001140d 0x454541638002)) (q (w 0x5ae00085be82cf 0x37a0b6c0010679 0x406d40df8002 0x5c600081c681b7) (w 0x952096c0010259 0x40c741758002 0x5ee000821a82ef 0x6320bec001091d))) (q (q (w 0x4011417f8002 0x60e00082a28047 0x61a0c5c0010495 0x41c641878002) (w 0x6160008184831b 0x4d20c7c00107e9 0x40ab41358002 0x646000834882af)) (q (w 0x16aa080c0010201 0x40ca41938002 0x1c6038877c8003 0x5428080350ee1) (w 0xe45f3876f0ef6 0xac008877708aa 0x1c402687b10efa 0x115410b877e802b)))) (q (q (q (w 0x1df401580110eee 0x16741874015802a 0x44042877f0c96 0x1dec042877f06be) (w 0x44015877717ce 0x146a0cac04d002a 0x440ca876f005a 0x2543bd402d802a)) (q (w 0x1ddc016877507d2 0x1ce2016c04d0056 0x8a422d894304f6 0x6a46a2835f1172) (w 0x21da0cac5db0c96 0x15620cbc7770e7a 0x7320ccc53b0a52 0x23d41d988d50482))) (q (q (w 0xd5c28d816902da 0x1dbc0cb85010332 0x2142ed877f032a 0x4426e8be70ef6) (w 0x1ddc0d4804d002a 0x3c200ac02d0056 0xfbc6a240f187d2 0xb4c0a541698bba)) (q (w 0xfbc2b783291412 0x1f4031414b8bba 0x52c3bf81690ede 0xfa43bd80f11072) (w 0xb43bb80150eea 0x1a0200ac04d0056 0x3a015c64f0a32 0x5ec031402d81be))))) (q (q (q (q (w 0x5600a876c81bf 0x1dba078c16d00e5 0x1f9a0a3c77b028e 0x2143bf40818102) (w 0x85417f414b8ef6 0x4c29f8130832b 0x63c0c28177009a 0x4e03880150316)) (q (w 0xee3b0803b010d 0x4c00a804d1b3e 0x134127803a80e3 0x3ca01dc013002a) (w 0xe840e481fb0a66 0xd6c553819f0076 0x2c43bb807106ae 0x1df4011804d0f6e))) (q (q (w 0xee00a80130bb6 0x1d8400085490e99 0x7dc6cf824115e6 0x5401187b7073e) (w 0x16e41d040018026 0x36245538adf033e 0x1d9c000835706b6 0x1bc297801f0e46)) (q (w 0x3fc3bb87710a46 0x8c05885db0076 0x1df40268013002a 0x83c56d81f08003) (w 0x7e05880e1001e 0x52a000c0010ef5 0x6000803b8022 0x1be2b4824f04fd)))) (q (q (q (w 0x8c03780410741 0x43be80150026 0x106387804c8003 0x1d9c076815d047d) (w 0x854227848d0642 0x8c2ce8abf0f6e 0x192c0098015009a 0x1dec000803b0082)) (q (w 0x27dc08786528003 0x3740dd80150022 0x3fc05e80bf029e 0x5400081630026) (w 0x102c3bd40018eea 0x4008c04d0026 0x1dba000c015019e 0x54008877502c2))) (q (q (w 0x194c00f40018002 0x33c0004011816e 0x13f442e4001802a 0x42c05340138232) (w 0x3f40468065027e 0x2a4108401582b2 0x87c0ac8015001e 0x2b3c2a4809b0ec2)) (q (w 0x14e43b380e1160a 0x95c3be864b06be 0x5340178012803f 0x297c27e8bf1013e) (w 0xb641eb8c248027 0xbe1af876715ea 0x2cfc1cf8aaf1545 0x39c07483b90292)))))) (q (q (q (q (q (w 0x1dc4133802f016e 0x19843bc80130a26 0x41af84bb003e 0x4c0178770803f) (w 0x1440f64013822e 0x5fc033806b00f2 0x1d840ac8015001e 0xd42a485530136)) (q (w 0x3840838771101a 0x4c3be85390ece 0x1dcc3b6835f003e 0x4e3b787750ef6) (w 0x5629a8b610ddd 0x7e00080b701d1 0x2fa009c0130eed 0xbe0c58101029a))) (q (q (w 0x56401ac93d0ec1 0x12ec073801f0772 0x13d43b880610ee2 0x8c3bc85e10f6e) (w 0x8bc3b8401f8002 0x371455f8767002a 0x7c3be864b0a72 0x8c3bc802f0f6e)) (q (w 0x563b9800101fe 0x7e055817f00b5 0x1dd400980150ef5 0x126a009c76f0eee) (w 0xefc1af82670a5e 0x327c1e28a70802b 0x67c0ed816f15f6 0x3cc3288cbd159e)))) (q (q (q (w 0xe6c0fb82411202 0xaac00e809d073e 0x1d9c070835f04ce 0xbe00087790a66) (w 0x28b401780150ee1 0x14cc3b388910cc2 0x1db400080130ef2 0x403b876d0086)) (q (w 0x188c5258812802b 0x14f4015811d1ac2 0x543bb402b86be 0x1df200ac76f0ef6) (w 0x62c058813b032a 0x644329402f8202 0x14e407f877d0592 0xbe0c580b1005e))) (q (q (w 0x3cc1678173144d 0x93c6cf823706ae 0xa4007403b8162 0x5640b880110053) (w 0x1784070803b0ec2 0x7bc23e8779016e 0x131455985890a62 0x44401187b701fe)) (q (w 0xd6c01d40118002 0xee01187b71b3e 0x5c43a680530051 0x28b401d876102b2) (w 0x2dc3bc85e101c2 0x44407f85310efa 0x43bc40298002 0x442a480288077))))) (q (q (q (q (w 0xefc24d4011810e 0x339c29887790ee2 0xa600080230a46 0xefc1f385830821) (w 0x15243bc87710116 0x400887550052 0x1ddc00a8013005e 0x463ba877b0ede)) (q (w 0x5b40ad836f0759 0x1cc05981f10312 0x264010816d030e 0x5ec207401382f6) (w 0x2d41368134802b 0xa40c3836e8053 0x52014c77d007e 0xa200ac069036a))) (q (q (w 0x1dcc00987670a72 0xa60c382fa8027 0x2cc0c3801503e1 0x5fc007809900e6) (w 0x5ec0b681370042 0x4e0098010802b 0x1dda010c09901e1 0x41c07440138026)) (q (w 0x12ec3b3816d02b6 0x25c07c402f8002 0x2d425d81150cae 0x1364018819a807f) (w 0x18cc044800109ca 0x53425d80b5022a 0x11340524031807e 0x400483e3112e)))) (q (q (q (w 0xc429c877c8013 0x4c3b98011005e 0x14cc14440138eee 0x4400985310efa) (w 0x4e06c802c8023 0x1ce2008c0110eed 0x443ba402d8d86 0xbe51a877c8023)) (q (w 0x42018c0950021 0x11a01fc7710186 0xf8a020c01109fe 0x28cc5da80a3196a) (w 0x13fc25d863d1282 0xbc32184090002 0xfc00884ff0082 0x1dc441d8010805f))) (q (q (w 0x1e446c8912807f 0x10040ac8013001e 0x3842bc809108f6 0x3ac0928437092e) (w 0x1d8432c8605016e 0x175c1af81a91b3e 0x10600080310ef2 0x1043b38af50089)) (q (w 0x58c3b6876f03de 0xfc01780310022 0x10602081ee8087 0x32c05d81210335) (w 0x1043b681ef016e 0x401780430062 0x27dc0dd40418ede 0x3fc0a780bf01ba)))))))) (q (q (q (q (q (q (q (w 0x2bd43b380450eda 0xfc02180410ede 0xd201fc02f0062 0x1de40b285d7077e) (w 0x5b411d807d0ee6 0xbc01f80270002 0x1dd43bb80110062 0xbe2013cbef0023)) (q (w 0x6c3bd402f933a 0xba01ac0110063 0x16644068b3106b6 0x43bc85510ba6) (w 0x4401a877b0ede 0x62c0d98c64805f 0x1060ba8646807f 0x1041af8d41106d))) (q (q (w 0x4431e85510ede 0x4426e802f00aa 0x1dba020c02f00f6 0x26aa013c041004e) (w 0x1de43b681330162 0x4400081750aa2 0x23fc0138041005e 0x3540cd40278082)) (q (w 0x2c433b8b968083 0x1de446580c70eda 0x442a888bf0ee2 0x1dbc000802f004e) (w 0x23fc26e8a16804f 0x28d2013c011004e 0x1cc44064015802a 0x1dec00a87710a26)))) (q (q (q (w 0x135200ac0010aa2 0x54008402f8c72 0x54a00ac027006a 0x10e3bd876d1712) (w 0xbc010404582f6 0x112010c17b0132 0xd40088027002a 0x10dc2568aa4802b)) (q (w 0x14944eb84531b76 0x5b404c853512ce 0x203429c876702b6 0x9c2a884dd0ef2) (w 0x400a80350022 0x540938042802b 0x560088027006a 0x5600a88ff0069))) (q (q (w 0x2d40aa8677075d 0xa2017c07d0aa2 0x32dc136891b03d6 0xbc3be8c750c0a) (w 0x43bc807d056a 0x1db405886ae8053 0x8ec03e87790052 0x4401380150002)) (q (w 0x5615c80118eee 0x302013c5db1a71 0x2e4401f40298132 0x2c400f80f712ca) (w 0xd613b8774805f 0x1e5c3b381430ee9 0x1df41af80110b02 0x1dd201ac011006a))))) (q (q (q (q (w 0x5601a876d002a 0x179c21b84770929 0x2dc0be8125110e 0x2ef40158770806b) (w 0x1dcc01a87670ad2 0x5401d80110b02 0x19ec13f402b8efa 0xae0158774806b)) (q (w 0x3c06289f30141 0x2ec082807302de 0xfe0588773110e 0xfc06b80ff01b9) (w 0x62c08080770022 0xfe000803b0eda 0x185201ac0350021 0x67c036876111aa))) (q (q (w 0x140401a8357154e 0x15a40918767025e 0xfc2f0876d0162 0x443be87750056) (w 0x662015c0150076 0x1dcc008858106be 0x22201ac0150056 0x334009800f00ae)) (q (w 0x42411a804b03e2 0x3840a08aa7028a 0x85407f856902ba 0x146c01a876d0162) (w 0x4400a802b0eea 0x4c25087748027 0x37c00840138022 0xd941b1802c802b)))) (q (q (q (w 0x1dc41df8199000e 0x1cf42b6829f0ee6 0xec3ba8581002a 0x44009876f0072) (w 0x13ec0a684d4800f 0x13c29f87730976 0x854163876701ca 0x1db409380b10522)) (q (w 0x443b78039000e 0x1dd40a380130eea 0x1dc2003c0110026 0x62c3b680290272) (w 0x6c00883e90ee6 0x5608984928027 0xc842a0839b0776 0x15544a180130ece))) (q (q (w 0xd7c01d8a01101a 0x192c05c818b0eda 0x403b80070036 0x1db409c8de68027) (w 0x192c014802f0ee2 0x6c00883e90ee6 0xe6c00a8ce28057 0x47c2a0835f160a)) (q (w 0x2afc1dd40158642 0x14b400a876d0046 0x371401587670a82 0xec009801b0c96) (w 0x37c3b74013800e 0x1da009c0110026 0x4e3bd80130002 0x13742c080030ef9)))))) (q (q (q (q (q (w 0x5600d80068007 0x95a00dc027000d 0x643b84027871e 0x192c6e280110052) (w 0x66003803b0046 0x9042558a6b1661 0xe843b08ce30bce 0xc843ee85411aaa)) (q (w 0x1edc55f80190ece 0x371400880270046 0x4c2f080150c96 0x1db2013c03b000e) (w 0x1a54094401b8036 0x14b4671842f08b6 0x1bc400c87670a82 0x8c10a87b7157e))) (q (q (w 0x192c6e280270036 0xec00985e1002a 0x441f48773000e 0xc0084015800e) (w 0x2bea001c015000e 0x1a840bc81cb002e 0x29e437886ef0e3a 0x940d4899d199e)) (q (w 0x166465b8d7901ea 0xec2f0801107d2 0xc009876d000e 0x1dbc09380628007) (w 0x540088003056a 0x10402d40038ef6 0x25400140138002 0x5e45f8002802b)))) (q (q (q (w 0x5c3b88cb70ed9 0x5e00a80070076 0x379c02486050345 0x1ec4301864b0862) (w 0x1294063877308aa 0x137433a89a90a1a 0x40088003000e 0x1dc40b480068023)) (q (w 0x5c3b680150022 0x1d44204808e8023 0x1c01d80110eda 0xa003c0150006) (w 0x1dd2001c007019e 0x1dec003c0030192 0x1dfa00ac0310023 0xc3bf4017942a))) (q (q (w 0x20c08686c48033 0x2d4429a801b8a4a 0x174c2cc8aeb0f6a 0x743b0809d004b) (w 0x7600c8581051a 0x281453a8017086d 0x5400e87770a0e 0x174c00280810132)) (q (w 0x5e00180110076 0x1dc200ec1510049 0x97c5b54017802e 0x7402f847f0e56) (w 0xc2e985991692 0x1ddc068877e803b 0x20400a8017003a 0xec2e98011000a))))) (q (q (q (q (w 0x34c3bf40178006 0x2474593401d8006 0x1dfc3b3856f0126 0x1ddc00e877107de) (w 0x20400a8017146a 0xec2e98011000a 0x563bd876d0006 0x1c26e800b00b9)) (q (w 0x258a00bc0030efa 0x3dc0a6800f01c6 0x1dfc16381b3036e 0x2c40c5801f042a) (w 0x1a9c002401d8006 0x1c00e8081010a 0x542cd838f002e 0x163bd80030002))) (q (q (w 0x6a00ac00d0ee9 0x14d44d68aeb15d2 0x5e2c08761013a 0x3a002c0950009) (w 0x3bc0b584db0012 0x3e002876e8013 0x1dc40ab837d0269 0x6e00c800f04da)) (q (w 0x1df428a80211469 0x343ba800b001e 0x7620485810032 0xdf422f807f0269) (w 0x743bd401f84da 0x6e00180810036 0x6c00780df0eed 0x6e41e8102801f)))) (q (q (q (w 0x214002801f0fad 0x760078019098a 0x131404285310ff1 0x7402a800f0032) (w 0x160400d401d801e 0x143eb817b003a 0x6400784c5010a 0x2f543be4005812a)) (q (w 0x41c3ef400f8032 0x2b4009401b801a 0x5640198a55143e 0x6bc3b0811b0952) (w 0x95c3b887750bc2 0x26401d877b0ede 0x28d400287730036 0x4e3bb8019001e))) (q (q (w 0x5b404c815b0655 0x3c0098a350037 0x1db43bb80190ee6 0x884463400f93c6) (w 0xbbc1858ae70112 0x141278d9f046e 0x287c01940138006 0x259400987610952)) (q (w 0x113c29c87670132 0x54c2f0876f0326 0x1dec3b887790062 0xad43b987770022) (w 0x1400c800f0162 0x20dc32240118002 0x3c008863d02c6 0x640698770801f))))))) (q (q (q (q (w 0x6aa007c773001e 0xe24057812d006e 0x4aa008c09914ea 0x56408d80331836) (w 0x5c3be401d851a 0x2200bc00b0eee 0x56408d82570a2a 0xe3c2048099002e)) (q (w 0x1d9c002800d0c7a 0x54005877d0a72 0x1db400780190eee 0x1db465b80588013) (w 0x2400080050ef2 0x3ec03a4009801e 0x7400880db1002 0x113c009876102b2))) (q (q (w 0x2643be8515042a 0x8c05882b50e16 0x1ddc2048755001a 0x4600080050c7a) (w 0x440038a3505d5 0x33c3bd40118eee 0x6400780090022 0x28d400d876e8013)) (q (w 0x1ddc3ba800b0efa 0x57c679400b801a 0x1ddc3b78167031a 0x64007800b0ef6) (w 0x263b980050012 0x1c3ba8ceb03cd 0x3c00c877307e2 0x2e00080050012)))) (q (q (q (w 0x1dec10a813d000d 0x33040c1877d0ef2 0x3c00580190ee6 0x12000c0010012) (w 0x13140004005996e 0x1c01e8018800f 0x2e3ed80008013 0x60400381ef0eed)) (q (w 0x1e0048be70032 0x1c3ba800b0eed 0x1e00387748017 0x2e0058c7f0011) (w 0x1c01d80050ee2 0x27d405886dc800b 0x1dc4063876d0efe 0x1c002800b0012))) (w 0x30002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h51 h58 h59 h64 h76 h79 h116 h120 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4147,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1084 21),Z1809,Z2799⟩,⟨Z288,(R Z1256 u17 17),Z2020,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z558,(R u85 Z1482 85),Z2254,Z3601⟩,⟨(R Z904 u17 17),Z1592,Z2435,Z3943⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1140 21),(R Z1867 u116 116),(R u57 Z2923 57)⟩,⟨Z401,Z1320,Z2052,Z3325⟩,⟨Z705,Z1516,(R Z2325 u110 110),Z3651⟩,⟨Z941,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2548,Z4023⟩⟩,⟨⟨(R u1 Z104 1),Z1182,(R u37 Z1911 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2102 121),Z3425⟩,⟨(R u79 Z773 79),Z1540,(R u46 Z2349 46),Z3756⟩,⟨Z990,Z1727,(R u51 Z2606 51),Z4055⟩⟩,⟨⟨(R Z163 u12 12),Z1219,(R u37 Z1972 37),Z3158⟩,⟨Z503,Z1435,Z2188,Z3501⟩,⟨(R u79 Z812 79),Z1562,Z2411,(R (R Z3895 u12 12) u76 76)⟩,⟨(R Z1041 u116 116),(R Z1760 u97 97),Z2662,Z4113⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1106 85),Z1818,(R u51 Z2824 51)⟩,⟨(R Z298 u69 69),(R u121 Z1274 121),(R Z2034 u56 56),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u79 Z647 79),Z1496,Z2261,Z3608⟩,⟨Z921,(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3949⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),(R u37 Z1873 37),(R u57 Z2927 57)⟩,⟨Z405,Z1331,(R u120 Z2056 120),Z3351⟩,⟨(R Z720 u110 110),Z1521,(R u46 Z2335 46),Z3666⟩,⟨(R u51 Z945 51),Z1644,(R (R Z2562 u58 58) u178 178),Z4031⟩⟩,⟨⟨(R u65 Z118 65),Z1193,(R u101 Z1934 101),Z3105⟩,⟨Z466,(R Z1390 u123 123),(R u46 Z2135 46),Z3441⟩,⟨Z777,Z1544,Z2382,Z3813⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1734 u33 33),(R (R (R u51 Z2615 51) u59 59) u179 179),Z4063⟩⟩,⟨⟨Z177,(R u120 Z1223 120),(R u101 Z1985 101),Z3193⟩,⟨(R Z507 u76 76),(R Z1444 u76 76),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3519⟩,⟨Z819,(R Z1577 u15 15),(R u79 Z2415 79),(R (R Z3922 u12 12) u76 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1770,Z2770,Z4122⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1110 85),(R (R Z1839 u44 44) u164 164),(R u120 Z2842 120)⟩,⟨(R u79 Z335 79),Z1293,Z2044,(R Z3263 u123 123)⟩,⟨Z671,Z1504,(R Z2272 u76 76),Z3613⟩,⟨Z925,Z1608,(R (R Z2485 u110 110) u128 128),Z3953⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨(R u1 Z415 1),(R Z1339 u122 122),(R u57 Z2070 57),Z3384⟩,⟨(R u79 Z756 79),Z1529,(R u46 Z2341 46),Z3690⟩,⟨(R Z957 u17 17),(R Z1655 u128 128),Z2586,Z4035⟩⟩,⟨⟨(R u65 Z129 65),(R Z1205 u56 56),(R Z1957 u110 110),(R u57 Z3118 57)⟩,⟨Z478,Z1421,Z2158,Z3473⟩,⟨Z797,Z1548,Z2388,Z3821⟩,⟨Z1017,Z1750,(R (R (R u51 Z2620 51) u59 59) u179 179),Z4069⟩⟩,⟨⟨Z186,(R u120 Z1228 120),(R u101 Z1995 101),(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1452 21),(R Z2217 u123 123),Z3525⟩,⟨Z894,Z1583,Z2420,(R (R Z3928 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1774,(R u120 Z2790 120),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1129,Z1846,(R u120 (R Z2908 u116 116) 120)⟩,⟨(R Z375 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2048,Z3320⟩,⟨(R u46 Z684 46),Z1512,(R u46 (R u37 Z2278 37) 46),Z3637⟩,⟨(R Z930 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 (R u51 Z2490 51) 57),Z4017⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1169 85),Z1905,(R u121 Z2944 121)⟩,⟨(R Z429 u137 137),Z1355,(R u57 Z2083 57),Z3417⟩,⟨(R u79 Z767 79),Z1536,(R u46 Z2345 46),Z3746⟩,⟨Z979,Z1712,(R Z2592 u122 122),Z4049⟩⟩,⟨⟨Z151,(R u120 Z1215 120),(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨Z491,Z1427,(R (R Z2168 u110 110) u122 122),Z3491⟩,⟨(R u79 Z805 79),Z1554,(R Z2404 u15 15),Z3854⟩,⟨(R Z1037 u116 116),Z1755,(R u51 Z2655 51),Z4077⟩⟩,⟨⟨Z284,(R u57 Z1245 57),(R u101 Z2000 101),Z3227⟩,⟨Z554,(R u21 Z1462 21),(R Z2222 u123 123),Z3557⟩,⟨Z899,(R u79 Z1587 79),(R u79 Z2426 79),(R (R Z3932 u12 12) u76 76)⟩,⟨(R u21 Z1080 21),(R Z1787 u33 33),(R u120 Z2794 120),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4166,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R (R Z1814 u97 97) u115 115),(R Z2804 u117 117)⟩,⟨Z290,(R u121 Z1265 121),Z2022,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1487 85),Z2255,Z3602⟩,⟨(R Z906 u17 17),(R u79 Z1595 79),(R u46 Z2437 46),Z3944⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1141 21),(R Z1868 u116 116),(R u57 Z2924 57)⟩,⟨Z402,Z1325,(R u120 Z2053 120),Z3326⟩,⟨Z709,Z1517,(R u46 Z2330 46),Z3661⟩,⟨Z942,Z1635,Z2551,Z4024⟩⟩,⟨⟨(R u65 Z115 65),Z1187,(R u46 (R u37 Z1913 37) 46),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨Z455,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2106 121),Z3427⟩,⟨(R u79 Z774 79),Z1541,(R u46 Z2351 46),Z3757⟩,⟨Z992,Z1728,(R u51 Z2607 51),Z4056⟩⟩,⟨⟨(R Z165 u12 12),Z1220,(R u37 Z1973 37),(R u46 Z3166 46)⟩,⟨Z504,Z1438,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u79 Z813 79),Z1566,(R u79 Z2412 79),Z3915⟩,⟨(R u21 Z1044 21),(R Z1761 u97 97),Z2663,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1107 85),Z1819,(R (R Z2830 u53 53) u56 56)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1277 121),(R Z2035 u56 56),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u79 Z648 79),Z1500,Z2263,Z3610⟩,⟨Z922,(R u79 Z1599 79),(R (R Z2482 u110 110) u128 128),Z3950⟩⟩,⟨⟨(R u65 Z68 65),(R Z1154 u151 151),(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨Z406,(R Z1336 u122 122),(R u120 Z2057 120),Z3352⟩,⟨(R Z721 u110 110),Z1524,(R u46 Z2336 46),Z3668⟩,⟨(R u51 Z946 51),Z1646,(R (R Z2563 u58 58) u178 178),Z4032⟩⟩,⟨⟨(R u65 Z126 65),Z1194,(R u101 Z1937 101),(R u57 Z3106 57)⟩,⟨Z469,(R Z1391 u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3446⟩,⟨Z791,Z1545,Z2383,Z3816⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1735 u33 33),(R (R (R u51 Z2616 51) u59 59) u179 179),Z4064⟩⟩,⟨⟨Z179,(R u120 Z1224 120),(R u101 Z1986 101),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z512,(R Z1445 u76 76),Z2201,Z3521⟩,⟨Z823,(R Z1579 u15 15),Z2416,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u85 Z1060 85),(R u51 Z1771 51),Z2771,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1111 85),(R (R Z1842 u44 44) u164 164),(R (R Z2858 u115 115) u117 117)⟩,⟨(R u79 Z343 79),Z1296,(R u120 Z2045 120),Z3317⟩,⟨(R u46 Z675 46),Z1506,(R Z2273 u76 76),Z3632⟩,⟨Z926,Z1609,(R Z2486 u128 128),Z3958⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨(R u1 Z417 1),(R Z1340 u122 122),(R u57 Z2074 57),Z3385⟩,⟨(R u79 Z761 79),Z1530,(R u46 Z2342 46),Z3692⟩,⟨Z967,(R Z1656 u128 128),(R (R Z2588 u116 116) u122 122),Z4038⟩⟩,⟨⟨(R u65 Z130 65),(R Z1206 u56 56),Z1958,(R Z3129 u53 53)⟩,⟨Z479,Z1422,(R (R Z2164 u110 110) u122 122),Z3475⟩,⟨(R (R Z798 u12 12) u15 15),Z1550,Z2390,Z3822⟩,⟨Z1018,Z1752,(R u51 Z2649 51),Z4070⟩⟩,⟨⟨(R Z189 u76 76),Z1235,(R u101 Z1996 101),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R (R Z534 u12 12) u15 15),(R u21 Z1456 21),(R Z2219 u123 123),Z3547⟩,⟨Z896,Z1584,(R u79 Z2421 79),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1076,(R u51 Z1775 51),(R u120 Z2791 120),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1130 21),Z1855,(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z376 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2049 120),Z3321⟩,⟨(R u46 Z687 46),Z1513,(R u46 (R u37 Z2284 37) 46),Z3639⟩,⟨(R Z932 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z4018⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1170 85),(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z434 65),Z1358,(R u121 Z2093 121),Z3418⟩,⟨(R u79 Z769 79),Z1537,(R u46 Z2346 46),Z3749⟩,⟨(R (R Z985 u81 81) u115 115),Z1723,(R (R Z2593 u116 116) u122 122),Z4050⟩⟩,⟨⟨Z157,Z1216,(R u37 Z1969 37),(R u121 Z3143 121)⟩,⟨Z492,Z1429,(R (R Z2169 u110 110) u122 122),Z3493⟩,⟨(R u79 Z806 79),Z1557,(R Z2406 u15 15),Z3866⟩,⟨(R Z1038 u116 116),Z1756,(R u51 Z2656 51),Z4078⟩⟩,⟨⟨Z285,(R u57 Z1248 57),Z2009,Z3231⟩,⟨(R u79 Z555 79),(R Z1470 u157 157),Z2250,Z3560⟩,⟨Z900,Z1588,(R u79 Z2427 79),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u21 Z1081 21),Z1796,(R u120 Z2795 120),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1103 85),(R (R Z1815 u97 97) u115 115),Z2806⟩,⟨Z293,(R u121 Z1268 121),Z2029,(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1490 85),Z2257,Z3603⟩,⟨(R Z908 u17 17),(R u79 Z1596 79),(R u46 Z2439 46),Z3945⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),(R Z1869 u116 116),(R u57 Z2925 57)⟩,⟨Z403,Z1326,(R u120 Z2054 120),Z3327⟩,⟨Z718,Z1518,(R u46 Z2332 46),Z3663⟩,⟨(R u51 Z943 51),Z1637,Z2557,Z4025⟩⟩,⟨⟨(R u65 Z116 65),Z1188,(R u46 (R u37 Z1914 37) 46),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z459,Z1372,Z2117,Z3428⟩,⟨(R u79 Z775 79),Z1542,(R u46 Z2353 46),Z3810⟩,⟨Z995,Z1729,(R u51 Z2610 51),Z4057⟩⟩,⟨⟨Z173,(R u120 Z1221 120),(R u37 Z1974 37),(R u46 Z3178 46)⟩,⟨Z505,(R Z1441 u76 76),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3506⟩,⟨Z817,Z1571,Z2413,Z3917⟩,⟨(R u21 Z1046 21),(R Z1763 u97 97),Z2667,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),Z1821,(R u120 Z2840 120)⟩,⟨(R u79 Z331 79),(R Z1282 u81 81),Z2042,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u79 Z660 79),Z1501,Z2266,Z3611⟩,⟨Z923,Z1601,(R Z2483 u110 110),Z3951⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z408 1),(R Z1337 u122 122),Z2064,Z3359⟩,⟨(R Z723 u110 110),Z1525,(R u46 Z2339 46),Z3670⟩,⟨(R u51 Z954 51),Z1653,(R (R Z2565 u58 58) u178 178),Z4033⟩⟩,⟨⟨(R u65 Z127 65),Z1196,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨Z476,(R Z1392 u123 123),Z2147,Z3449⟩,⟨Z792,Z1546,Z2385,Z3817⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1737 u33 33),(R (R (R u51 Z2618 51) u59 59) u179 179),Z4067⟩⟩,⟨⟨Z180,(R u120 Z1226 120),(R u101 Z1987 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z528,(R Z1446 u76 76),Z2203,Z3522⟩,⟨(R Z829 u76 76),Z1580,(R u79 Z2417 79),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u85 Z1062 85),Z1772,(R (R Z2776 u53 53) u56 56),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1112 85),(R (R Z1843 u44 44) u164 164),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨(R u79 Z344 79),Z1305,Z2046,Z3318⟩,⟨(R u46 Z678 46),Z1507,(R Z2274 u76 76),Z3633⟩,⟨Z927,Z1620,(R (R Z2487 u110 110) u128 128),Z3959⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨(R u1 Z420 1),Z1341,(R u57 Z2076 57),Z3412⟩,⟨(R u79 Z762 79),Z1532,(R u46 Z2343 46),Z3696⟩,⟨Z968,(R Z1657 u128 128),(R (R Z2589 u116 116) u122 122),Z4042⟩⟩,⟨⟨Z139,Z1213,(R u37 Z1959 37),(R u121 Z3132 121)⟩,⟨(R Z480 u12 12),Z1424,(R (R Z2166 u110 110) u122 122),Z3488⟩,⟨(R (R Z799 u12 12) u15 15),Z1551,Z2394,Z3823⟩,⟨Z1026,Z1753,(R u51 Z2650 51),Z4071⟩⟩,⟨⟨(R Z191 u76 76),(R u57 Z1239 57),(R u101 Z1997 101),Z3211⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),(R Z2220 u123 123),Z3550⟩,⟨Z897,(R u79 Z1585 79),(R u79 Z2424 79),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u21 Z1077 21),(R u51 Z1782 51),(R u120 Z2792 120),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1131 21),Z1859,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R Z377 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2050,Z3322⟩,⟨(R u46 Z690 46),Z1514,(R u101 Z2316 101),Z3641⟩,⟨(R Z934 u81 81),(R (R Z1630 u64 64) u160 160),Z2541,Z4019⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R u46 (R u37 Z1907 37) 46),Z3052⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2096 121),Z3420⟩,⟨(R u79 Z771 79),Z1538,(R u46 Z2347 46),Z3752⟩,⟨(R (R Z988 u81 81) u115 115),Z1724,(R u51 Z2600 51),Z4053⟩⟩,⟨⟨Z160,(R u120 Z1217 120),(R u37 Z1970 37),(R u121 Z3144 121)⟩,⟨Z495,Z1431,Z2170,Z3495⟩,⟨(R u79 Z807 79),Z1558,(R Z2408 u15 15),Z3868⟩,⟨(R Z1039 u116 116),Z1757,(R u51 Z2657 51),Z4106⟩⟩,⟨⟨Z286,(R u57 Z1251 57),Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R u85 Z1475 85),Z2251,Z3561⟩,⟨Z901,(R u79 Z1589 79),(R u79 Z2428 79),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u21 Z1082 21),Z1798,Z2796,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1104 85),(R (R Z1817 u97 97) u115 115),(R u51 Z2823 51)⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),(R Z2032 u56 56),Z3257⟩,⟨(R u79 Z645 79),(R u85 Z1493 85),Z2260,Z3604⟩,⟨Z920,Z1597,(R u46 Z2450 46),Z3946⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1143 21),(R Z1870 u116 116),(R u57 Z2926 57)⟩,⟨Z404,Z1328,Z2055,Z3328⟩,⟨(R Z719 u110 110),Z1519,(R u46 Z2333 46),Z3665⟩,⟨Z944,Z1643,Z2560,Z4026⟩⟩,⟨⟨(R u65 Z117 65),Z1190,(R u101 Z1932 101),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨Z465,(R Z1389 u123 123),(R u46 Z2124 46),Z3430⟩,⟨(R u79 Z776 79),Z1543,(R u46 Z2354 46),Z3811⟩,⟨Z1001,Z1732,(R u51 Z2613 51),Z4062⟩⟩,⟨⟨Z174,Z1222,(R Z1983 u167 167),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z506 u76 76),(R Z1443 u76 76),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3517⟩,⟨Z818,(R Z1574 u15 15),Z2414,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u21 Z1050 21),Z1765,Z2753,Z4121⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1109 85),Z1822,(R u120 Z2841 120)⟩,⟨(R u79 Z334 79),Z1288,(R u120 Z2043 120),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z669 u69 69),Z1503,(R Z2271 u76 76),Z3612⟩,⟨Z924,Z1606,(R (R Z2484 u110 110) u128 128),Z3952⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2939 121)⟩,⟨(R u1 Z414 1),(R Z1338 u122 122),(R u57 Z2067 57),Z3375⟩,⟨(R u79 Z751 79),Z1527,(R u46 Z2340 46),Z3689⟩,⟨(R u51 Z956 51),(R Z1654 u128 128),(R (R Z2567 u58 58) u178 178),Z4034⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R u101 Z1941 101),(R u57 Z3117 57)⟩,⟨Z477,(R Z1393 u123 123),Z2152,Z3471⟩,⟨Z793,Z1547,Z2387,Z3820⟩,⟨(R (R Z1015 u28 28) u148 148),Z1749,(R (R (R u51 Z2619 51) u59 59) u179 179),Z4068⟩⟩,⟨⟨Z183,(R u120 Z1227 120),(R u101 Z1988 101),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z532,(R u21 Z1449 21),Z2205,Z3524⟩,⟨Z883,(R u79 Z1582 79),(R u79 Z2418 79),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u85 Z1066 85),(R u51 Z1773 51),(R (R Z2777 u53 53) u56 56),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1128,(R (R Z1844 u44 44) u164 164),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2047 120),Z3319⟩,⟨(R u46 Z681 46),Z1511,(R Z2275 u76 76),Z3635⟩,⟨Z929,(R (R Z1627 u28 28) u160 160),Z2488,Z3960⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2943 121)⟩,⟨(R u1 Z421 1),Z1352,(R u57 Z2080 57),Z3415⟩,⟨(R u79 Z766 79),Z1533,(R u46 Z2344 46),Z3742⟩,⟨Z970,(R Z1658 u128 128),(R (R Z2591 u116 116) u122 122),Z4048⟩⟩,⟨⟨Z141,Z1214,(R u37 Z1960 37),(R u121 Z3137 121)⟩,⟨(R Z481 u12 12),Z1425,(R Z2167 u122 122),Z3489⟩,⟨(R (R Z800 u12 12) u15 15),Z1553,Z2399,Z3825⟩,⟨Z1029,Z1754,(R u51 Z2651 51),Z4076⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1242 57),(R u101 Z1998 101),Z3225⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),(R Z2221 u123 123),Z3551⟩,⟨Z898,Z1586,Z2425,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u21 Z1078 21),(R u51 Z1785 51),(R u120 Z2793 120),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1133 21),(R Z1865 u116 116),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z400,Z1317,(R u120 Z2051 120),Z3323⟩,⟨(R Z692 u142 142),Z1515,(R u101 Z2317 101),Z3644⟩,⟨Z936,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547,Z4022⟩⟩,⟨⟨(R u1 Z103 1),Z1180,(R u46 (R u37 Z1910 37) 46),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2100 121),Z3424⟩,⟨(R u79 Z772 79),Z1539,(R u46 Z2348 46),Z3754⟩,⟨Z989,Z1726,(R u51 Z2604 51),Z4054⟩⟩,⟨⟨(R Z162 u12 12),(R u120 Z1218 120),(R u37 Z1971 37),(R u121 Z3150 121)⟩,⟨Z502,Z1433,Z2183,Z3496⟩,⟨(R u79 Z811 79),Z1560,Z2409,Z3872⟩,⟨(R Z1040 u116 116),Z1758,Z2661,Z4111⟩⟩,⟨⟨Z287,(R u57 Z1254 57),Z2016,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z557 79),(R u85 Z1481 85),Z2252,Z3598⟩,⟨Z903,(R u79 Z1591 79),Z2429,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),Z1800,Z2797,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
