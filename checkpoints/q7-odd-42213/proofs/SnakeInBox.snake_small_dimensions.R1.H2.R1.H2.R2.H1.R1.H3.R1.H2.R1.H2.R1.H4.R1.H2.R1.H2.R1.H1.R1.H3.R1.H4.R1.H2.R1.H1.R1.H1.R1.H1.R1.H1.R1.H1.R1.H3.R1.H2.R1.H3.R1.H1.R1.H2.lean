import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2676426 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15301640227) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 13893165199) (lf 140754200477928)) (node (node (lf 756683911430455428) (lf 117661971955796) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941055115281) (lf 136903762026649) (lf 3408153)) (node (lf 30238247673863) (lf 16845873339) (lf 1585320401457348640) (lf 3424597)) (node (lf 855771350710796430) (lf 125908377182341) (lf 1941613) (lf 3539327))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 1728595) (lf 68726792364093)) (node (node (lf 927837190414786694) (lf 126458870415456) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691421747) (lf 53332555817045) (lf 3408169)) (node (lf 118208171532435) (lf 1548469) (lf 1603340847750594596) (lf 3473761)) (node (lf 1859747) (lf 127008023044231) (lf 1957999) (lf 10604445720))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 1531270608053633044) (lf 210014103650366)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 33538661720085) (lf 139103322218701) (lf 3424565)) (node (lf 119307280490633) (lf 12819292319) (lf 1612349146651181094) (lf 3457383)) (node (lf 99517413499013) (lf 1925325) (lf 1071986469257216176) (lf 138548666662936))) (node (node (node (lf 2751537159) (lf 14228676692) (lf 2751537159) (lf 2751537159)) (lf 4228259887) (lf 1540278906820018198) (lf 3252619)) (node (lf 12147925139) (lf 1396146124410372118) (lf 123710025195735) (lf 3350935)) (node (lf 12684845197) (lf 680003) (lf 16712016103) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 2056403) (lf 16912728188)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 1712209) (lf 2056315)) (node (node (lf 9731940485) (lf 14227955796) (lf 9731940485) (lf 9731940485)) (lf 1450159) (lf 1117012018962530456) (lf 3522841)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 1153045214564942040) (lf 3359063)) (node (lf 999903581552427150) (lf 1630279) (lf 13429720636300764741676) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 11275165736) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 6107619411) (lf 14020088513050138345532)) (node (node (lf 936828446616682632) (lf 138553498501216) (lf 936828446616682632) (lf 936828446616682632)) (lf 3691405331) (lf 68725987057749) (lf 3522857)) (node (lf 118209782210711) (lf 2072765) (lf 130307766132901) (lf 3228003)) (node (lf 29139809902597) (lf 4765294601) (lf 16040911055) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 121510599237781) (lf 17249050873)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 14832804045) (lf 3359031)) (node (lf 118757524684936) (lf 860289795624386718) (lf 13208364209366475784230) (lf 3309933)) (node (lf 8412526040113757855906) (lf 1794243) (lf 1007715) (lf 12080889908))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 9076798002144061571222) (lf 3350935)) (node (lf 12147957909) (lf 855784546461073558) (lf 123710025097375) (lf 3375433)) (node (lf 103364428988556) (lf 1728707) (lf 15638241449) (lf 3375485)) (node (lf 100616656707719) (lf 1695823) (lf 1728691) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 2031779) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 6510223377) (lf 1007707)) (node (node (lf 13758734477) (lf 123159664394326) (lf 13758734477) (lf 13758734477)) (lf 11879686289) (lf 6376104027) (lf 3293473)) (node (lf 118207768879251) (lf 1423171021246464044) (lf 1859683) (lf 3490135)) (node (lf 1335331) (lf 5839052807) (lf 15906676909) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 14295916691) (lf 1153060609606779068)) (node (node (lf 1543675923) (lf 16644866148) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 139103322218715) (lf 3309867)) (node (lf 7896026205551422750854) (lf 16980091053) (lf 1062977070778040484) (lf 3391845)) (node (lf 55528894275589) (lf 180324605132808) (lf 16040960209) (lf 116558433779736))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 972894631594852500) (lf 17249018081)) (node (lf 46730922074117) (lf 99517749035156) (lf 1826911) (lf 3506487)) (node (lf 12550660251) (lf 140750240579760) (lf 9076870068535266394278) (lf 3285391)) (node (lf 30239724216359) (lf 6241787981) (lf 811059) (lf 14228373588))) (node (node (node (lf 84122371432583) (lf 15436636262) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 123709622509781) (lf 3514795)) (node (lf 117110136316053) (lf 1107989974220062870) (lf 1008928926708908190) (lf 3490121)) (node (lf 120958896734348) (lf 6778626117) (lf 893035) (lf 3506557)) (node (lf 127005875364007) (lf 7449731143) (lf 16712130743) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 15101206733) (lf 16846119099)) (node (node (lf 96217938927759) (lf 15772336214) (lf 96217938927759) (lf 96217938927759)) (lf 1450153) (lf 14832853147) (lf 3211559)) (node (lf 100615582834823) (lf 16980091067) (lf 8634112179769926238370) (lf 3318163)) (node (lf 811043) (lf 98531217821735768159698950) (lf 139104127590605) (lf 9664552976))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 1744981) (lf 7449862207)) (node (node (lf 10403094675) (lf 16644882534) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 16980353243) (lf 3326257)) (node (lf 1261025489527685140) (lf 1432179320012849198) (lf 1892455) (lf 3539301)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 17248919729) (lf 126454038577176))) (node (node (node (lf 7305658333200028598407) (lf 15772074038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 47834326425623) (lf 3162371)) (node (lf 10182981059645083369476) (lf 34638307680279) (lf 6510338135) (lf 3326269)) (node (lf 14698373275) (lf 17181409456) (lf 9076870067985174806694) (lf 3359091)) (node (lf 56627600613383) (lf 14027432133) (lf 2023651) (lf 15436333158))) (node (node (node (lf 92918464454789) (lf 2031683) (lf 92918464454789) (lf 92918464454789)) (lf 16040452239) (lf 123709622509721) (lf 3227925)) (node (lf 117110136283269) (lf 8254890043) (lf 53332689952801) (lf 3293515)) (node (lf 105014032031887) (lf 97926681115943859833552900) (lf 1941739) (lf 3408255)) (node (lf 8486322024707362447522) (lf 16040730831) (lf 141303956300009) (lf 14362001443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 16040845519) (lf 140754200477912)) (node (node (lf 756688309476966532) (lf 123159530176596) (lf 756688309476966532) (lf 756688309476966532)) (lf 1369121227842879504) (lf 136904298930329) (lf 3424537)) (node (lf 47830433718279) (lf 12819325083) (lf 1585320401457250336) (lf 3473749)) (node (lf 999886538786652302) (lf 954875284410613892) (lf 68726792429645) (lf 83572547584016))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 483373) (lf 5839167571) (lf 1711436586065690716)) (node (node (lf 927837191354310790) (lf 15033262176) (lf 927837191354310790) (lf 927837191354310790)) (lf 3959857203) (lf 68725987057755) (lf 3424553)) (node (lf 118209782145171) (lf 16980091061) (lf 1603336999258325028) (lf 3490145)) (node (lf 1351717) (lf 963883583311200390) (lf 7449927759) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 1531274456545656852) (lf 1720442135247568958)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 15101305037) (lf 3473717)) (node (lf 84122707067016) (lf 12819226783) (lf 13208364209366475784230) (lf 3506535)) (node (lf 125906229502117) (lf 1695939) (lf 1153052362329948336) (lf 1294371))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 1540282755446259734) (lf 3260675)) (node (lf 14295408787) (lf 1396149973036613654) (lf 123710025195679) (lf 3227973)) (node (lf 14832328845) (lf 811075) (lf 15638257833) (lf 3449251)) (node (lf 100617059377319) (lf 13758931085) (lf 2056371) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 6510223439) (lf 1024123)) (node (node (lf 11611021453) (lf 15772319828) (lf 11611021453) (lf 11611021453)) (lf 11879702673) (lf 1117015867454570648) (lf 3326235)) (node (lf 10256777027746147745798) (lf 1548349) (lf 1153045214564942032) (lf 3408215)) (node (lf 53328528744465) (lf 5839118407) (lf 13429788191944845393964) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 15771959336) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 5839151123) (lf 1711436585126035516)) (node (node (lf 936845489248256140) (lf 126459138850916) (lf 936845489248256140) (lf 936845489248256140)) (lf 92484965266054652776169490) (lf 68725987057741) (lf 3162411)) (node (lf 118209782145159) (lf 12685058221) (lf 128108474179749) (lf 3309923)) (node (lf 55528894308389) (lf 5436383241) (lf 16040911023) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 119311307415701) (lf 17249050849)) (node (lf 46730922074131) (lf 103915996881045) (lf 16980353237) (lf 3408183)) (node (lf 118757524668552) (lf 12819341489) (lf 131407277777095) (lf 3342701)) (node (lf 8412490009117514285188) (lf 1925339) (lf 1007699) (lf 12215107638))) (node (node (node (lf 1677860873) (lf 15301640259) (lf 1677860873) (lf 1677860873)) (lf 11879702695) (lf 9076770979996205891734) (lf 3416479)) (node (lf 14295441557) (lf 1107989974220161190) (lf 122610245099679) (lf 3408201)) (node (lf 120956615032972) (lf 1859779) (lf 136904835899561) (lf 3391869)) (node (lf 127005875314855) (lf 5436465223) (lf 1126035161941164210) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 15101206735) (lf 1007675)) (node (node (lf 918828891648401540) (lf 125358687682646) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450157) (lf 6376087635) (lf 3326241)) (node (lf 87421443301511) (lf 1423205656064114732) (lf 6913040483) (lf 3539287)) (node (lf 303139) (lf 6912794631) (lf 16980484301) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 15101305051) (lf 3326251)) (node (lf 1253401) (lf 1564735) (lf 1044961022799544484) (lf 3424613)) (node (lf 88255274378863047984037892) (lf 180325276237832) (lf 17248936169) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 125356540198966) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 990909030104334484) (lf 2105593)) (node (lf 46732801155093) (lf 846776247694688404) (lf 53332690034775) (lf 3522871)) (node (lf 14698143899) (lf 17181425852) (lf 8781695141208057757862) (lf 3309935)) (node (lf 56628003282983) (lf 7315529805) (lf 679987) (lf 14362591318))) (node (node (node (lf 92918464454791) (lf 1925187) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 136903762043093) (lf 3547567)) (node (lf 12147925125) (lf 9076653868811560468630) (lf 1843297) (lf 3539273)) (node (lf 87421577519247) (lf 6778691653) (lf 909419) (lf 3539325)) (node (lf 127005338427527) (lf 7449862223) (lf 16577781975) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 14027432081) (lf 1135045110511911098)) (node (node (lf 113810124972175) (lf 16644751446) (lf 113810124972175) (lf 113810124972175)) (lf 11879653521) (lf 14967070875) (lf 3309863)) (node (lf 118207768879239) (lf 139100906021045) (lf 1876069) (lf 3375457)) (node (lf 1351843) (lf 127008023109831) (lf 139104127590573) (lf 15771762704))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 1925307) (lf 51132995510293) (lf 210014909087838)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 123709890928845) (lf 3277107)) (node (lf 1261021641035644936) (lf 12819325111) (lf 61029808365607) (lf 3359079)) (node (lf 99517145063557) (lf 1695949) (lf 15906513073) (lf 10201423896))) (node (node (node (lf 1122313) (lf 16644489270) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 52232641372183) (lf 3187075)) (node (lf 10268876947) (lf 34638307581975) (lf 6510338127) (lf 3211583)) (node (lf 102815008776339) (lf 1597507) (lf 15638257893) (lf 3391859)) (node (lf 56628540203047) (lf 14832771277) (lf 2023635) (lf 1294443))) (node (node (node (lf 92919001325701) (lf 2031811) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 136903762043033) (lf 3277077)) (node (lf 1237015) (lf 4228341787) (lf 53332555735073) (lf 3342667)) (node (lf 122606218076303) (lf 125908377247941) (lf 1958123) (lf 3441023)) (node (lf 8486285992611741450374) (lf 14027448463) (lf 136905775456473) (lf 14362632278))))) (node (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 14966972559) (lf 136905708339416)) (node (node (lf 756688309946753158) (lf 125358553464916) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879702697) (lf 1117015867454570708) (lf 3473689)) (node (lf 47832447000599) (lf 16845889723) (lf 1585320401323032608) (lf 3490133)) (node (lf 999903581552459926) (lf 1026932878448541828) (lf 68726792429613) (lf 10604380176))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 6107603027) (lf 1711436586065690684)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 68725718605909) (lf 3457321)) (node (lf 100615985488007) (lf 1548461) (lf 1603340847750348836) (lf 3514795)) (node (lf 29140078370853) (lf 1035941177349128326) (lf 7449927727) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 16644472884) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 117112149942421) (lf 17249050873)) (node (node (lf 7748434236364146507923) (lf 16913465468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136125460) (lf 16980386013) (lf 3506485)) (node (lf 972861642219094152) (lf 105015911309471) (lf 1612345298024710182) (lf 3539303)) (node (lf 125906229436549) (lf 1794255) (lf 1153052362061512880) (lf 1335454))) (node (node (node (lf 1677795333) (lf 14362894422) (lf 1677795333) (lf 1677795333)) (lf 4228243495) (lf 9076798002144061571270) (lf 3293443)) (node (lf 117110136283283) (lf 11437260579116744491030) (lf 123710025162959) (lf 3211591)) (node (lf 14832607387) (lf 1614019) (lf 136904835915945) (lf 3187075)) (node (lf 96218610196615) (lf 14832738445) (lf 1859795) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 5436465169) (lf 8389615707)) (node (node (lf 13758505101) (lf 16644735060) (lf 13758505101) (lf 13758505101)) (lf 11879686313) (lf 1117015867454554264) (lf 3211553)) (node (lf 10256777044238822162438) (lf 68723570860085) (lf 1153045214564909264) (lf 3424599)) (node (lf 158331889188880) (lf 6912860231) (lf 16980484325) (lf 100065222246416))) (node (node (node (lf 11074117765) (lf 16644374568) (lf 11074117765) (lf 11074117765)) (lf 1417379) (lf 14430150867) (lf 1153060609606910172)) (node (node (lf 936845489248256136) (lf 15301697636) (lf 936845489248256136) (lf 936845489248256136)) (lf 12282405043) (lf 68725718556749) (lf 3195179)) (node (lf 6715326495144419672198) (lf 139100905971885) (lf 130307497435301) (lf 3342691)) (node (lf 55528088969221) (lf 180325276237892) (lf 1076488969238724782) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 116560447045686) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 990910679573217476) (lf 2105597)) (node (lf 46732801122323) (lf 103366241173668) (lf 16980353229) (lf 3424567)) (node (lf 155037179535378) (lf 17248542897) (lf 128108608413863) (lf 3211631)) (node (lf 8412526040113556504708) (lf 1053962173398220994) (lf 1007667) (lf 1294403))) (node (node (node (lf 2751602697) (lf 15302418532) (lf 2751602697) (lf 2751602697)) (lf 12819243183) (lf 9076798002144061472918) (lf 3449251)) (node (lf 99516071190661) (lf 1107989974220161174) (lf 122609976598687) (lf 3424585)) (node (lf 120958896783508) (lf 1613893) (lf 16712016041) (lf 3416479)) (node (lf 127004935774343) (lf 6376005711) (lf 16712130791) (lf 12215148598)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 128104984289417) (lf 123709085573265) (lf 16980599003)) (node (node (lf 87420906365063) (lf 126458199326806) (lf 87420906365063) (lf 87420906365063)) (lf 11879686289) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 100615985504407) (lf 12685107381) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 319523) (lf 56630687948871) (lf 16980484269) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 14430134419) (lf 1153060608667254972)) (node (node (lf 1812127763) (lf 15435915366) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 139103053766869) (lf 3178801)) (node (lf 18143619768341) (lf 4228341815) (lf 1062975421309026468) (lf 3457381)) (node (lf 88255274414894044026257412) (lf 180325276221448) (lf 17248919785) (lf 123155503644696))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 990910679573102740) (lf 17249018081)) (node (lf 46732801122309) (lf 103366241058964) (lf 6510338139) (lf 3391803)) (node (lf 12550627475) (lf 140750240579760) (lf 9076843046387410583718) (lf 3342703)) (node (lf 30239321546759) (lf 6241755205) (lf 1666398938913718322) (lf 15033679968))) (node (node (node (lf 92919001325703) (lf 1597547) (lf 92919001325703) (lf 92919001325703)) (lf 12819226767) (lf 119311441764505) (lf 3383707)) (node (lf 14295408773) (lf 4228358203) (lf 53332690051153) (lf 3195211)) (node (lf 105014032031895) (lf 5704818693) (lf 876643) (lf 3359103)) (node (lf 127005875298439) (lf 14027448519) (lf 16577781943) (lf 14227767331)))) (node (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 15101206673) (lf 2072701)) (node (node (lf 96217938911367) (lf 138552827412566) (lf 96217938911367) (lf 96217938911367)) (lf 1450129) (lf 9224371956933029675162) (lf 3326247)) (node (lf 118209782161559) (lf 16980091067) (lf 59930162274341) (lf 3408225)) (node (lf 1368227) (lf 118211393151111) (lf 139104127393965) (lf 16644177936))) (node (node (node (lf 4764803079) (lf 125356405981236) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 1531274456545771588) (lf 210014909087806)) (node (node (lf 14161191059) (lf 2031723) (lf 14161191059) (lf 14161191059)) (lf 33538661834773) (lf 139103322218709) (lf 3375413)) (node (lf 1261025489527685128) (lf 12819325087) (lf 61029808136231) (lf 3408231)) (node (lf 125906229469349) (lf 1679555) (lf 1153052362330144976) (lf 15771828248))) (node (node (node (lf 22541666164743) (lf 138550679928886) (lf 22541666164743) (lf 22541666164743)) (lf 8707709976289488437388) (lf 1540282755446358086) (lf 3195139)) (node (lf 99516071190675) (lf 1396149973036711974) (lf 6376087639) (lf 3309887)) (node (lf 981886983952621714) (lf 565315) (lf 136904835916005) (lf 3473779)) (node (lf 56628540137479) (lf 15906513101) (lf 2023603) (lf 1925278))) (node (node (node (lf 92919001391241) (lf 16912449603) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 136904298930389) (lf 3277079)) (node (lf 30238247673875) (lf 94905178124558541550665754) (lf 1585320401457348688) (lf 3375445)) (node (lf 105014031999119) (lf 117111747289221) (lf 1925347) (lf 3473791)) (node (lf 8486322024707295297670) (lf 14966972615) (lf 141303956185305) (lf 15033172003))))) (node (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 8781650092566125265038) (lf 140754200363224)) (node (node (lf 756688309946753156) (lf 126458065109076) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879702673) (lf 1008925627905638552) (lf 3490073)) (node (lf 47832446984211) (lf 12550824091) (lf 141302345474257) (lf 3539285)) (node (lf 999903581552459918) (lf 1026937276495052932) (lf 68726792233005) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 876603) (lf 5704933395) (lf 1711436586065559612)) (node (node (lf 792713258540826760) (lf 16644833376) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959873587) (lf 53332555767885) (lf 3506473)) (node (lf 118208171532423) (lf 16980091053) (lf 130307766132933) (lf 3539297)) (node (lf 55528357437477) (lf 5436399685) (lf 13503516619794991923246) (lf 92369177608216))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 121510599237829) (lf 141304224751841)) (node (lf 1220629) (lf 1387137825643986964) (lf 139103053717709) (lf 3522869)) (node (lf 118757524684948) (lf 105015642808479) (lf 1612349146650951718) (lf 3178861)) (node (lf 6641602578041397330052) (lf 1925327) (lf 1153051262549885104) (lf 11275583528))) (node (node (node (lf 2751537157) (lf 15033172035) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 8191327264458147414166) (lf 3326211)) (node (lf 10268876933) (lf 105015642841255) (lf 123710025162911) (lf 3227975)) (node (lf 12684796045) (lf 1630403) (lf 16712016101) (lf 3219847)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 1859763) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 2031651) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 6510223437) (lf 8389615675)) (node (node (lf 13758472325) (lf 138552693194836) (lf 13758472325) (lf 13758472325)) (lf 97318390276241) (lf 1794139) (lf 3244321)) (node (lf 87421443301523) (lf 68723570810925) (lf 1153045214430691536) (lf 3473751)) (node (lf 158336117121040) (lf 6912925767) (lf 15906676941) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 14698586323) (lf 1153060609606910140)) (node (node (lf 936845489248239752) (lf 15772450916) (lf 936845489248239752) (lf 936845489248239752)) (lf 12550840499) (lf 123709890978005) (lf 3244331)) (node (lf 7895918115861830975622) (lf 16980091061) (lf 1062977070778040516) (lf 3375461)) (node (lf 55528894341157) (lf 1477224662940811272) (lf 17248936173) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 990910679573217428) (lf 17249050849)) (node (lf 29138736029701) (lf 103366241173652) (lf 9298167940976811344076) (lf 3473719)) (node (lf 10671579283) (lf 12752224432) (lf 9076870068535266394310) (lf 3244399)) (node (lf 1368103) (lf 1679437) (lf 811091) (lf 1597598))) (node (node (node (lf 2751668233) (lf 15435874371) (lf 2751668233) (lf 2751668233)) (lf 12819226791) (lf 9076798001593970114710) (lf 3482023)) (node (lf 117108257235077) (lf 1107986125593821334) (lf 1008928926708973774) (lf 3457353)) (node (lf 120958896783500) (lf 5704884293) (lf 1117020816129425576) (lf 3441021)) (node (lf 100617059360903) (lf 7449747535) (lf 16712130775) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 14027448465) (lf 16980598971)) (node (node (lf 96216999387271) (lf 14362173526) (lf 96216999387271) (lf 96216999387271)) (lf 11879653521) (lf 14967087323) (lf 3227941)) (node (lf 118208171548823) (lf 1548475) (lf 15504023779) (lf 3490139)) (node (lf 417827) (lf 56630687883271) (lf 15906480301) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 8043744303020015894674) (lf 8255168575)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 14832853205) (lf 3211569)) (node (lf 13745439023113) (lf 4228309039) (lf 1062977070777794724) (lf 3506533)) (node (lf 99517413531813) (lf 745551) (lf 17248919761) (lf 125354526933016))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 1761367) (lf 2105569)) (node (lf 10182836929063844724740) (lf 1499191) (lf 53332690001999) (lf 3178813)) (node (lf 14698111123) (lf 17181425840) (lf 9076870068535266164902) (lf 3482023)) (node (lf 56628540153895) (lf 7315497029) (lf 2056439) (lf 15302115428))) (node (node (node (lf 84122371432581) (lf 1925315) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 136904298930391) (lf 3178773)) (node (lf 14295670933) (lf 4094124083) (lf 53332690051105) (lf 3244363)) (node (lf 122606218076311) (lf 6778560517) (lf 1007723) (lf 3383707)) (node (lf 6715398561535624495238) (lf 14966989007) (lf 16577650871) (lf 14228414548)))) (node (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 1008921229322190992) (lf 68727732019293)) (node (node (lf 113811198828687) (lf 125359358771296) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 1810525) (lf 3375401)) (node (lf 100615985488019) (lf 12685058221) (lf 1603340847750594628) (lf 3440993)) (node (lf 1466531) (lf 127007486173319) (lf 9298226494919463764140) (lf 138548129792016))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 1531274456545771540) (lf 210014908956734)) (node (node (lf 12013723795) (lf 2031851) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 15101305045) (lf 3391797)) (node (lf 1261025489527668744) (lf 12819292335) (lf 1612349146651181126) (lf 3424615)) (node (lf 125905424130181) (lf 1794253) (lf 1153052362330144944) (lf 16644243480))) (node (node (node (lf 1677795335) (lf 14227767363) (lf 1677795335) (lf 1677795335)) (lf 3288719399) (lf 1540282755446358038) (lf 3227907)) (node (lf 117108257235091) (lf 1396149973036711958) (lf 6376054863) (lf 3326271)) (node (lf 10403094669) (lf 581699) (lf 128108608659625) (lf 3506547)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 2056419) (lf 2031774))) (node (node (node (lf 684626317392527492) (lf 16913031292) (lf 684626317392527492) (lf 684626317392527492)) (lf 26941189333009) (lf 123709622493337) (lf 3375385)) (node (lf 47830433718291) (lf 12819341499) (lf 12986944728738600452128) (lf 3391829)) (node (lf 122608365592719) (lf 125907840311429) (lf 2056427) (lf 3506559)) (node (lf 1384489) (lf 16040714439) (lf 1153058410315186392) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ca463c38f08b9 0x177417848c98996 0x1d8c38f42e985d2 0x232e28082f18d06) (w 0x3cc0e0832b05a9 0x233e15682ec919b 0x234607981bb05a9 0x117a469c60b0c7d)) (q (w 0x172c31f48d58846 0x23663b6873091af 0x19fc33a870908c5 0xf8c04948db827a) (w 0xa8406982c491bb 0x238619082ce91bf 0x1ba4471c7770e11 0x15142e882e091cb))) (q (q (w 0x19bc33887410da2 0x75c231870f0e22 0x1ddc364466f871e 0xb7c474c67f11cf) (w 0x34c475c2a10272 0x23be3b6876a91db 0x23ce31188f18e3a 0x18c00148f58a02)) (q (w 0x74416e48f780ba 0x1abc0d98229066e 0x197c32d86610d2a 0xe1247cc0030cb2) (w 0x1134227858d0066 0x23ee21786150c5a 0xb7a47ec8e30cfd 0x1dec368863f0b9a)))) (q (q (q (w 0x1c34388866d0ce2 0x24062e9845e91ff 0xb7a481c5e1089d 0x108c21f49058542) (w 0x24263bb8774920f 0x242e0878113002d 0x119e23385db08d9 0x20f2236c5c90c85)) (q (w 0x22a2486c8470b1a 0x2446324890f8caa 0x8f2489c5d70c59 0x14fa48ac33d0686) (w 0x1ddc37e49178a26 0x11b429f49198e12 0x246e3b386f488db 0x1dd448ec7770e35))) (q (q (w 0x1102490c503123f 0x1d642ea49239232 0x1d8c36047598cea 0x1d043ab870e924b) (w 0x24a647386bc924f 0x1bfa495c5cf0a45 0x24be38e892d8eda 0x1c22498c58d0a5d)) (q (w 0x24ce22e891d923a 0xbb2391c7250e45 0x1afc16349358bee 0x182c31d49378cd6) (w 0x24ee00d82c69273 0xb1a49ec7630e01 0x24fe38286710d8a 0x18f24a0c5cb0c75))))) (q (q (q (q (w 0x177416749438c16 0x251e146823c928b 0xb724a4c29906b1 0xa84163494b8d92) (w 0x253e2c68634929b 0xee435887190df1 0x17bc30149518452 0x25562f8860292a7)) (q (w 0x3944abc2b1059d 0x256e0db82d492b3 0x18c24aec3230c61 0x1aca4afc49f0616) (w 0x113a359c2290cd2 0x7a41744961885a 0x174429149638682 0x259e30b823c92cb))) (q (q (w 0x8f24b4c4cb089d 0x1db435f496b849a 0x204443d801692db 0x13342c9863490f7) (w 0x1c1439286c492df 0x24fe49f844092e3 0x25ce39a87570e05 0xb3a4bac5230882)) (q (w 0x78c1744977865e 0x25ee392870492f3 0x8824bec4a90f81 0x67410e497f8532) (w 0x160431a49818336 0xcf4127823c9307 0x1ddc39d49858686 0x18fa4c4c72f130f)))) (q (q (q (w 0x17a4177498b8c22 0x26242a2498d8bb6 0x26462e98440931f 0x2572358c6b10451) (w 0xf7c1e64993898a 0x143428783fd092e 0x265646b845e892f 0x1f163e287cf002d)) (q (w 0x1f3e08b811b0222 0x1fec432890b0fa5 0x17dc17747cf8f9e 0x242e0ce819f0fda) (w 0xd624bbc2ad12ed 0x24943b749978652 0x26663b1876e924b 0xb244cdc9250c4d))) (q (q (w 0x267e3058626933b 0x268635f876d0d41 0x13ba4d1c0e70295 0x6240c083fd0936) (w 0x269e30c85ea934b 0x1c244d4c4d908b9 0x174c16249ab8cea 0xee448d874c935b)) (q (w 0x17b4302491b8b4e 0x26c63b1870c935f 0x1d8c37649b38ef6 0xecc4dac71f0ddb) (w 0x1b324dcc503136f 0xb74366c77b0ec6 0x1b43c149bb8c7e 0x26fe3b0865e937b)))))) (q (q (q (q (q (w 0x8f24e0c0030d5e 0x1d8c35149c3865a 0xc6e18d89c28d47 0xee400189bf0ded) (w 0x270e3298600937f 0x13f24e2c54d0bda 0x23c431348f391e6 0xb0a4e3c50511e3)) (q (w 0x172429049c98542 0x273615682d09397 0x10f44e7c9ab0df9 0x1db437549d186e6) (w 0x12e424e49d38dfe 0x252e33a894a93ab 0x27524ebc1530939 0x166429849d582a6))) (q (q (w 0x276615082dc8b33 0xc7618e83310479 0x199a198c1ab0a45 0xac406246678cd2) (w 0x14c42dc82208cd3 0x173c28f45b9837a 0x19ac37f8731087a 0x1dfc39184fc8e63)) (q (w 0x27761a087a093b7 0x1c424efc8e30ed1 0x278e36889e18e4a 0x8f24abc0e112ad) (w 0x3cc4bb49e58566 0x27a60d5852493cf 0xd4a4f5c5ed0c01 0x24cc28049ed8676)))) (q (q (q (w 0x27be18583549267 0x14024f8c42308b9 0x11cc2ff49f391e2 0x27de4f182e093eb) (w 0x27e608282a108c6 0x1a224fdc7250de1 0x1bc1d946898ce6 0xd5c192891493fb)) (q (w 0xc5c1a949ff86b2 0xa3411e89151403 0xdcc2214a0393fe 0x281e1b9843c940b) (w 0x1dba504c4090a09 0x188c2218a0b927a 0x14c4299858106da 0x189c2e5843e941b))) (q (q (w 0x19b4338876f0e0a 0xa338c6c10d8a 0x237a360c6610cbe 0x1c0421f47058616) (w 0xb143b785d30cda 0x10fa336c6710c4e 0x181a380c423139e 0x9ac1a849cf890e)) (q (w 0x107c2de4a0f84de 0x284e0e782089423 0xec2465c8cb027d 0xf742cf4a1593a6) (w 0x121a2cfc5bf0b8a 0x286621c8a1789e6 0x269a50dc0690279 0x1bc1d849a78866))))) (q (q (q (q (w 0x287e1b9883c943b 0x214a510c6b30ea9 0xf5c3114a2386e6 0x7c44f282ec944b) (w 0xab41664a27833a 0x1aa633986a89453 0x8f2369c6730da5 0xccc31e4a2b83ce)) (q (w 0x28be0a8816e945b 0x1b1a4a6c0d31299 0x1c1c4a686738ce6 0x27064e082288d8f) (w 0x28a2518c5810c45 0x26d42824a338386 0x173433882c4946b 0x1abe35782288ce3))) (q (q (w 0x1da421f85cb0c45 0x1bdc1dc4a378dfa 0xcac18a823c8def 0x10f42e586269473) (w 0x19ae33586ff0ed6 0x1bfe4ae85e305a5 0x1afe35f876d0d01 0x8223b5c8d90dd5)) (q (w 0x23643504a3b8d52 0x28fe01882ce947b 0xb1a520c251059d 0x19243004a4381a6) (w 0x1bbe3ab86ee948b 0x30c15c4a478d0a 0x29264e984408187 0x292e09f82f10a09)))) (q (q (q (w 0x1a02526c59b0a61 0x129c21e4a4f925a 0x196c32c800294a3 0x196e03782088cb3) (w 0x2382529c341069d 0x238c35e4a55818e 0x1a963ab86a494af 0x1bc09f4a598d0a)) (q (w 0x297647e846094b7 0x118252fc4231351 0x4141508a6193ee 0x12a4069870094c7) (w 0x299e3398a4294cb 0x29a621f8a4f0271 0x29ae0c981971485 0xc536c1010279))) (q (q (w 0x197e330865f11ee 0x1a0a330c6db0671 0xacc18446838ec6 0x24ce26c893291ef) (w 0xb1a1d1c3670745 0x18d2537c13f0d7e 0xa841704a718996 0x29d61c0853294e7)) (q (w 0x4f253bc5d308c1 0x33c09f4a7980de 0x29f60d5820894f7 0xc2c53fc333069d) (w 0x19d436482e09503 0x2a0e23986048ceb 0x2aa542c14f02d9 0x24742814a878116))))))) (q (q (q (q (q (q (w 0x291c09e491d88c6 0xa5614a80aa948f 0x24ca544c06f14f9 0x312499c4a30852) (w 0x2a360718a8b829e 0x1812547c0fb0285 0x11ec3024a918902 0x2a563bb869e9527)) (q (w 0x54c0b646c98d92 0x2a6608b87e0952f 0xeca54dc6d305c9 0x6645104a9d80b6) (w 0xfbc13485d50b4e 0x15c4125830d057a 0x189c27e863b11a6 0x1c6c3bd875f0c46))) (q (q (w 0x1ddc3b187250ed2 0x1c04384870d0e22 0x12a4305842314be 0x16c0a1471189b2) (w 0x2a7e13880a09443 0x278e17289e308c1 0x8f2550ca39059d 0xb12551c317064a)) (q (w 0xf8429849299252 0x282c21e4aa58a66 0x10b4228462b8c56 0x1dde3bb872e954f) (w 0x2aa616385d10a41 0x72a555ca59027d 0xb341ac80f3049a 0x4ba556c321059e)))) (q (q (q (w 0x28e2557c013001e 0x2ac61ab8353050e 0x12f430185db0899 0x14a41664ab388fa) (w 0x175c2ee8ab58c5e 0x254a55bc6070c06 0x934166495388ee 0x2ae6127862f0bc6)) (q (w 0x1dea3bac7770ee9 0x11f43014abb8ec6 0x2afe3288600957b 0x1552560c5ed0ac2) (w 0x2b0e2f6855d0a2e 0x254a562c9d30769 0x26643994ac78caa 0x1aa410349998c4a))) (q (q (w 0xab451f8a28840f 0x2b264958440947f 0x234a565c12310f5 0x1c3638687630ef6) (w 0x2b3646a8919087d 0x2b3e19188c31471 0x8bc15781cb0599 0x15402b82ee95a3)) (q (w 0x2dc018887a95a7 0x2b5615682cf1452 0x254256bc76b0761 0x151256cc5a30b4a) (w 0x23941d84adb8b9e 0x2b7e28b855095bb 0xe3c483891908c1 0xa41684ae18846))))) (q (q (q (q (w 0x2a8a571c0ed0296 0x2b961ab8359067e 0xa2411e8aa313d9 0x1cca4f6cae50526) (w 0x25cc28f47338ec6 0x2ba62c0862e95cf 0x117255dcabb0e7d 0xa4c48a4aeb8e1e)) (q (w 0x1d02576c35306b2 0x139428647418eae 0x12cc2844aef8826 0x1cea579c4e115e3) (w 0xccc469473b952a 0x11ac2a682ee952b 0x73c07d82ee95eb 0x1cd63ab873495ef))) (q (q (w 0x1d5e0a48027028d 0x2be62f6855d0c09 0xb5257dc5610c0d 0x9ac1ab4afd81d2) (w 0xc7c51c891515ff 0xd6414889149603 0x26413d4b0386a6 0x2c0448a8287160b)) (q (w 0xc7e581831f1472 0x18c4580c5e3059d 0x110424f80c7160f 0x2ba42924b09887a) (w 0xb5416781a30bc6 0xcfc149823c9617 0x2c361a983590676 0x2c3e0e783890aa9)))) (q (q (q (w 0x1512588c1f105d5 0x13143184b138712 0x2c5e19d823c962b 0xb5258cc1510611) (w 0x5b258dc0270052 0x16343174b1d82a2 0x148c3bb8708963f 0x144c1c7837308c2)) (q (w 0x1dde06382d48e13 0xabc4b5c26d12d5 0x2c861ac82cf05aa 0x1bc639286f10765) (w 0xb32591c0f108a1 0x179c1684b258bce 0x2c8e2168b22964f 0xa594c3dd0a1d))) (q (q (w 0x1b41da46678cce 0x2cb619983529657 0xa2451c4b2f8616 0xcfc57f82ea9663) (w 0xd5c19f8a3895ff 0x7141684b3386b2 0x233c13782ee966b 0x144c2a04b37855a)) (q (w 0x2c462fa8b109673 0xb4259dc5f5119d 0x29241d84a419482 0x2cfe18085ea967b) (w 0x5c25a0c26b05d1 0x144c2a24b43805a 0x19544aa4b45871e 0x12402780a6968f)))))) (q (q (q (q (q (w 0x2d2e05e85ea9693 0xbaa5a6c91506ad 0x2aec3204b4f80a6 0x1cfe3b1873e96a3) (w 0xd5a3b1c5170a9d 0x2b325a0c33f1682 0x23941d94acd8846 0x2d4e015845091cb)) (q (w 0x176c0778b558296 0x2d661a082e896af 0x2cc65998b311619 0x18b4599c5df0a69) (w 0x178c2bc862e96b7 0xc8c1a982cf1642 0x2d761b988b29643 0x4c615682b10261))) (q (q (w 0x2d7e01682530395 0x2a7a46ec02f11b9 0x66c5af4a9f809e 0x7e60ce81f896bf) (w 0x186a15cc19f0571 0x15ec2d6461b8afe 0xe961b383a48b5b 0x10da28cc36b0a31)) (q (w 0xd941c1443786d2 0xe161b283848707 0x7da1c3c365070d 0x6740fe41f7833a) (w 0x7ee0ce81fa83fb 0x71a0e5c19b0395 0x66c0e641c78336 0x7260cd81c8839b)))) (q (q (q (w 0x27d25b0c5f1119d 0xc1c06149f58bde 0xc1e2f886008187 0x2c8a541c5ef1505) (w 0x66c4b54b2388ea 0x2d8e07488e092d7 0x16222c5c5710b15 0x6540ef45898ae2)) (q (w 0x7860ca81e083bf 0xde2155c1970555 0xd7c1cc437986ba 0x169e2b985a68733) (w 0x6ca28ac5750a29 0x64c0da41b38326 0x258e0928962836b 0x2ae2559c6471565))) (q (q (w 0xd9424b432d865a 0x289e2fa8a26892f 0x23ea55cc23915a1 0x15cc56c48fb8792) (w 0x23e60c988f895a3 0xa332c6650005 0x198c001465d8cba 0x198e35582288007)) (q (w 0xaaa114c6ad0451 0x1b5417e42ab8d76 0x1aae37a83b885fb 0xee2356c6f90771) (w 0x1c5424a43b98df6 0x125638b84948d77 0x145236ac7290a29 0x1cac28a46f58e5a))))) (q (q (q (q (w 0x1be63ad85d48a2b 0x175237dc75f0ba9 0x1db417e45d58eba 0x1aee3b686ba85fb) (w 0x1a1a37cc76d0df1 0x1c9424a46878e4a 0x198e3b28662892b 0x8a232ec7670cb9)) (q (w 0x1d9c35542298ece 0x19e63b086788d57 0x1b8a34bc7610d2d 0x1d8437346e38ec2) (w 0x1b563b086d48dcf 0x1a42001c7510005 0x1c6433246918e32 0x1ab638c86ac8ccb))) (q (q (w 0x1a2a36fc6e10dbd 0x1b8434e468b8dc2 0x1b6637086d88d3b 0x1ae2349c6e10d25) (w 0x21dc00b46b98dc2 0xf0e1e180168dc3 0x5a1b4c369002d 0x1fbc00b436586ca)) (q (w 0x1c5e43a80168e2b 0x5a1adc35b002d 0xdac00b436786ce 0xef61de801686d7) (w 0x5a1e4c3c9002d 0x21b400b4719903a 0x1ca643080168e4b 0x5a395c87f002d)))) (q (q (q (w 0x212c00b472d90ca 0x1d6e43880168ea3 0x5a3aec7af002d 0x20d400b475f90d2) (w 0x5e3c880168ec3 0xf3200ac0150799 0x2c1e647658fe6 0x4600883cc8017)) (q (w 0x1b821e6c80d0ec9 0x68428c46e1901a 0x30e0cf80c28a33 0x1c5a38ac1910e29) (w 0x1fc41ad47179016 0xdae0d0836a86b7 0x145237ac1990de9 0x66436a45158332))) (q (q (w 0x1c663f287188dab 0x1ca2392c8030e49 0x205439547298fee 0x1cb63fd872c8e57) (w 0x1d6a3a8c7ed0ea1 0x1e943ae475b900e 0x1d7e3ff875e8ebb 0x5a3b0c7e90ec1)) (q (w 0x289c17440178f0e 0x1d9e1df88fa8ecb 0x2aa22dcc56b0b71 0x2594161476d8356) (w 0x1e1e4b688d90356 0x2c008801510f5 0x17d42aa4791917e 0x1fbe36982de8f5f)))))))) (q (q (q (q (q (q (q (w 0xe3c41f47f38f02 0x10ac1c886c0901b 0x235240ec45f08c6 0xa4458b483591fe) (w 0x212e1ac8353050e 0xa1c430c33f06ad 0x18f2425c84b063a 0xc416648658b42)) (q (w 0x21b655c82af10d3 0xd4c196826d047a 0x5c2438cb2106b2 0x21de16a887596be) (w 0x21fe2138425137d 0x4fc47dca4f0885 0x28d651a83b4944f 0x173c16a81a30a45))) (q (q (w 0x2aa6221843d018e 0xb1255cc92d11b2 0x26464b6892d1322 0x18d4318824f12cd) (w 0x19b6338866c849f 0x19c62f784730c05 0x72a438c32310e1 0xb34167803104aa)) (q (w 0x259e31a86310bc6 0x21b6157886d059d 0x2b6614882870479 0x262a58bc0fd0d81) (w 0x2d40a6498b89aa 0x5360eb8b38816b 0x82a58cc2af1631 0x8125afc13d05b6)))) (q (q (q (w 0x27525b2c1950326 0x275630a84eb0866 0x2d9e21a81210189 0x2da6070814f0562) (w 0x1e725b5c4a10771 0x2db640888bf15b2 0x2d7e354868916bd 0x43608680030cf9)) (q (w 0x199a56ac12b15a9 0x4f406880cb0202 0x32c09c4b6f827e 0x1743334b7181fa) (w 0x2dc45b78b7380c6 0xa9c07e82de96df 0x7540e886b30cce 0x83410581ad034e))) (q (q (w 0x3f415482de834f 0x2dc45b981a696e3 0x2dce1a082ec834f 0x2dd62fb82ad0252) (w 0x1f4a5bbc85b0fbe 0x13542804b798682 0x235c21f4b7b8942 0x1c7438d892d1212)) (q (w 0xc33d4b7d8a02 0x2dfe0eb85448cf7 0x69a5c0c06f0419 0x1e425c1c6d30d52) (w 0xb725c2c4ed09d6 0xdcc1da45cd8b9a 0x7541704b8780de 0x2e2e04580a69713))))) (q (q (q (q (w 0x2dd44294b8d812a 0x6642908800971f 0x40458b4b918326 0x11bc2638b84962f) (w 0xdb406380fb08a6 0x1bc1da813f027a 0x18944604b93885a 0xc425cac5710aee)) (q (w 0x2e3c3eb43118dae 0x2e5e1998354971f 0x114c1f1802f0709 0x188a5ccc0f702e2) (w 0x183c3134b9b8aee 0x2e7e25b8790973b 0x2e86190842d1731 0x21ea5d1c4c90f21))) (q (q (w 0x2b2a5d2c121024e 0x98c31e4acb8256 0xd7421e4ba784c2 0x18244324ba986c2) (w 0x2eae063813e90cb 0x98412f85cd174d 0xa0c33186b48b9b 0x18bc43285c28d6b)) (q (w 0x2eb6122858a90cb 0x28725d7c2ad059d 0x15125d8c35f06ba 0x97c1714bb38ba2) (w 0x6b41044bb584c2 0x2ee613082dc976f 0x8225cdc5711735 0x3625ddc1950326)))) (q (q (q (w 0x1042a240d98cf6 0x98c12f8b388083 0xfce1f9853e8cf7 0x147a020c03f0081) (w 0xc8c5144bbd8a26 0x2eb4359874a977f 0x15cc31d4bad8ae2 0x1bc5dd4bc18aee)) (q (w 0x2f16309863e9787 0x1025e3c32105a9 0x10b42294bc98a26 0x2f362c0862c9797) (w 0x2f3e2c282430c49 0x3625e8c40b0765 0xd41b240d98162 0x16144e58bce97a7))) (q (q (w 0x2f3e2ca81ca9397 0x822536c05d14d9 0x103c1dc40218042 0x54008872497ab) (w 0x3e43954bd78016 0x4fc52c820c97b3 0xc8c40a8ace97b7 0x2f4e0cd8bd2959f)) (q (w 0x169a3c6c29d0f19 0x136c31f474f8e9e 0x15c42ba851e97bb 0x2f86436823c97bf) (w 0x105c0c181630155 0x49c04a801109da 0x26c20b80aa97c7 0x16a41cd840697cb)))))) (q (q (q (q (q (w 0x101e276809b082e 0x2f9e35687490b11 0x9725f4c7550b4d 0x2fae48a808b0b2a) (w 0x2fb62d581f10aa1 0x5400580110e59 0x3dc5d74bef9132 0x2fce19f835097e3)) (q (w 0x140c4dac9b50769 0x2fde079816897eb 0xb6c3578bb70d81 0x26de4db8504976f) (w 0x10f25fcc1d90a89 0x119c2108389142a 0x2234246837308d2 0x1a245d58bca942b))) (q (q (w 0x140c5fa872706da 0x2fee3c0863e9757 0x197a5f0c31b17c1 0x1b4c34486f716e2) (w 0x28d4393837706e2 0x1e4232fc06f0a0a 0x119a5b8c4cd0972 0x82a5fecba5170a)) (q (w 0x13245cc4bff8e76 0x17243144c018642 0x91412082430a42 0x2e62314c8ef11b2) (w 0x2e844464c038642 0x1aca5d0c49f0952 0xcd419b83b90c52 0x141432f83710e3a)))) (q (q (q (w 0xa0a602c06f146a 0x1b4c31489090b9a 0x173637986eb0dd2 0x18a44738bb50505) (w 0x2ed609e86810cfe 0x75c2918a3d0411 0xec41cc8c078a26 0x40436081ad06ee)) (q (w 0x1ae42e68bb501fa 0x103c37b83b90dce 0x17360378c050822 0x141432f8b5f0e4d) (w 0xcdc35946b980de 0x188c0d38585066a 0x1a1447788e70d4a 0x69e30586810cfe))) (q (q (w 0x6443d84b717c5 0xc845b48c011732 0x2dbc44680d9085a 0x69c536813f027a) (w 0x103c3ce83b9053a 0x2e842e686b90822 0x136c26a87df16ee 0x22fc45e880f0576)) (q (w 0x1bc458889b10f2 0x17361908bf0834f 0x284a5afc4a9111a 0x3ec16a82ef0346) (w 0x1aa409f813d018e 0x27cc393830b0d12 0x17dc1568b5f0a02 0x9a419a8bb69427))))) (q (q (q (q (w 0x18ec46980fd0b0a 0x2424536813d0c46 0x1c6c34486a911de 0x2e8428087270e3a) (w 0x182c0d38a1310b6 0x226c43c88bd101e 0xd520d3c06f1162 0x245411e8a138512)) (q (w 0x18d431885950c2e 0x22fc408849f16bf 0x29b41cc4b6f8c9a 0x1a244c3814d0dce) (w 0x1c9c38d86390dee 0x28d4282865f06e2 0x135426d806f136e 0x21e445e880f0cbf))) (q (q (w 0xc8c3ef8b7716de 0x22c444d81a7118a 0x1194263848c8dcf 0x15bc2d4854b0f22) (w 0x170c2eb85e10c2a 0x165431786350b8e 0x1b9c2048355122a 0x7fc279813304fa)) (q (w 0xc8c44d88bf1022 0x13440d388c50c9a 0x203c35c44c78fbe 0x136c4588879117a) (w 0x1e04432454b89aa 0xccc48a8b830b2a 0x1e741dc829d06aa 0x152c2048411081e)))) (q (q (q (w 0x1f7c5bb8b6f098e 0x203c40884db09aa 0x226c43c88bf117a 0x231432683231162) (w 0x2b5417744c7834e 0x1a143528209039e 0x2efc06381a3027e 0xc8c2fb82ad12ee)) (q (w 0x1ae65b787de8a97 0x22e40d181d70411 0x2e4c2ee85f305a6 0x31c1c4888d0fbe) (w 0x1bb409f83b3170e 0x1c9c38f86890d52 0x1e42373c06f09fe 0x18542b785a9099a))) (q (q (w 0x18bc31a85c70b86 0x1f7c1aa89150b2a 0x1024208879d053a 0x152c42d86b90dce) (w 0x2314191864d098e 0x20440ff806f034e 0x69e44d88b1117e 0x18ea263c3370d61)) (q (w 0x16a43c8454b8b42 0x2e646008b9e8d73 0x2aa373c321085a 0x105c1e188658112) (w 0x300425b8be30136 0x20442168b990dce 0xa745b48321117e 0x133c1ed80aa8dcf))))))) (q (q (q (q (q (q (w 0x5a40b8849902e6 0x28545d280f30112 0x22c4279861d1742 0x25bc3c841738642) (w 0x5cc462864d13aa 0xa7419085f3080e 0x261c58949b78dce 0x110c5d286fd08ce)) (q (w 0x177416980c701e6 0x12341908ba102e6 0x144c446837309e6 0x2fac1aa41739162) (w 0x68c0b988c50c9a 0x26dc45c81d7180e 0xa7419088bf1022 0x22c4373888d06e6))) (q (q (w 0x5ec5fb808282e7 0x106c05580af012a 0x1bc0b98b85011a 0xa7419081ff0266) (w 0x62c3ef8b770f3a 0x21b20b9c89b034e 0xf7c1c241a78602 0x394373c44f08a2)) (q (w 0x105c0544007800e 0x185c31749b78136 0x24ae495843c942b 0x1d12536c00b0709) (w 0x13543564ad58da6 0x135437b4b1389b6 0x252c34f4b6f89b6 0x2eec51e85229297)))) (q (q (q (w 0x113a5bbc1930332 0x15125c1c42d08e6 0x2e4e28981d717fe 0x28e252cca590279) (w 0x2c0c18f8ab104ee 0x21345ba87d0863f 0x2b22558c6530ce2 0x4fc340892d11b2)) (q (w 0x28a45d781a3018e 0x2b2603783730642 0x2dd614982890479 0x1f2a5cfc41117e9) (w 0xc844368b7513fe 0x7fc56488590fda 0x2ac65588b8f0ca6 0x2b260cf819b0599))) (q (q (w 0x12a40d18777144d 0x2e3e5ba83588eef 0x1ddc4614ba19116 0x15e445b862f180e) (w 0x1bc1b98b8f0afe 0x22bc5c747779592 0x21b45648ba10eee 0x19c4558832103fe)) (q (w 0x17bc32986010ac2 0x2dd41a8477782e6 0x3ec1c4846e9563 0x4fc1788502971f) (w 0x182c32f88f29743 0x2ede254885c976b 0x19aa4dac9b509f9 0x5ca5f5cab90616))))) (q (q (q (q (w 0xa741ac4bf18ca6 0x1e163c2832117eb 0xd64576829d0f35 0x1e145fbc3211592) (w 0xc8456447858316 0x1ddc5f8878497ff 0x1e160a981688eef 0x15542a7827303ed)) (q (w 0x300619782d297e3 0x10fa28cc57d0a31 0xb3a602c501125e 0xc2c574486990d2) (w 0x302621a836895d3 0x302e280891f0c75 0x2aa606c08d02e1 0x301a145c28b0132))) (q (q (w 0x3dc5504c0f86da 0x304604a80a69543 0x2ed428e8a3b0e4d 0x147632f8a350a02) (w 0x104428e849f1805 0x1fe42798133090e 0x1ddc449889710c6 0xc7c3c9818b00d2)) (q (w 0x17b444a81d70fa6 0x1804303884f0bb6 0x1ddc3fd8899060e 0x1734243465f82e6) (w 0x13cc09985f10c06 0x28d63bb81730ca6 0x17a40d18c0f08a5 0xc8407b82cf05aa)))) (q (q (q (w 0x28ee24f84a91102 0x1f4c208831f0f25 0x1fe43fd88990a3a 0x75c329889710c6) (w 0x158444a806f1476 0x62c5fb87d28a3b 0x28ee4368ab08f27 0x197c51a851d109d)) (q (w 0x1ddc32987931126 0x1124243451d82e6 0x194c2f889770c06 0x21a45e782cc8cbf) (w 0x1e4e2eb85dd0c5e 0x68c16e86c90411 0x75c16782d5053e 0x121c44a806f0892))) (q (q (w 0x1e4c30086030ac2 0x28ec199865f109e 0x147444e832312ce 0x7fc27981330ca6) (w 0x5cc3bb87fb1132 0xdc42c1851e82e7 0x14765d4885e8893 0xe1232fc38908c9)) (q (w 0x25ec21e496787c2 0x7741704a358e6e 0x1ac43578665162e 0xfbc1f5853e9477) (w 0xd7c1ae83ac9563 0x2f3e0f182ea976b 0x180a5fbc3050c35 0x181a601c5ef08f6)))))) (q (q (q (q (q (w 0x10442814c0f8ca6 0x3a41674c138316 0x305e3238602982b 0x16343164c198be2) (w 0xc745ba88609837 0x51a586cb0d0632 0xe3c4dc4c1d823a 0x2c363268b0c983f)) (q (w 0x180a610c0990301 0x26342354c238c92 0x26143174c25823a 0x26164ff832906a6) (w 0x309e0a380470295 0x14c256dcadb118d 0x1802614c5910386 0x30b62f68c2b8ac2))) (q (q (w 0x30be2a789c50aa1 0x1802618c5170a61 0x1dc0a14c338ace 0x145c2974c3581ce) (w 0x10b42354c378aba 0x17c45a78b609873 0x19146194b4f855a 0x160420485c29877)) (q (w 0x30fe1c78462987b 0x27fa620c05303f5 0x1c6218bc31715b2 0xbb417580b700a6) (w 0x157428b8c2e9887 0x15743004c458bda 0x40c3334c478bda 0x1bdc1dc881d01fe)))) (q (q (q (w 0x16344898c3a9893 0x312e56c83589227 0x118c626c9270a89 0xbb417580fb039e) (w 0xc5e18b8b02989f 0x3146289837312e9 0x2582629cad9069d 0x1ba41d9496188e2)) (q (w 0x315e25e863498ab 0x110262ccabb0c79 0xcac5194c5b95ce 0x317e0798b3498bb) (w 0x5aa630c12b1871 0x124c21f4c6382ee 0x65c16e44918922 0x4142304493832a))) (q (q (w 0xd4c181896a98cb 0xa841624c6786b2 0x31ae0a987cc98d3 0x1422636c60b0df1) (w 0xcc2274c6f8caa 0x1d042a24c71889a 0x23ec09c4c738d9e 0x31d603d89a291f7)) (q (w 0x2f4a63bc4a91751 0x31e616a82cf0562 0x114a63dc2a118d9 0x2dfc40d4c7d98f2) (w 0xd7c2b0856d10de 0x311263fc74106c6 0xd7c6324c818b42 0x120c6374c8386c2))))) (q (q (q (q (w 0x321e4b882c4990b 0x322605c80f506b5 0x622645c41d0a15 0x148c4354c8d813e) (w 0x32460de82d4991f 0x1182649c4e70f99 0xd6a64ac36106be 0x2c1ad4c97829e)) (q (w 0x326e2098c99802a 0x217a64ec87307b6 0xfec0c44c9f897e 0x182c3ac4ca18a1a) (w 0x32960a787cc9947 0x329e1b1835d0661 0x18d2654c255038d 0xa644cb4cab8652))) (q (q (w 0xd8c1af8b7e995b 0x326e20c8c9a995f 0xc84633cc6705a9 0x6ec1ad4cb190e6) (w 0x32ce16782d50562 0x323265ac52d08a5 0x1fbc3894c8d89d2 0x1bf44718a5e8fdf)) (q (w 0xd7c23d843d10c6 0x1c0a65bc35d06c2 0x159c4354cb998fe 0x10f43818735194e) (w 0x264a65dc35d06c2 0x3cc63349938c8e 0x30e19486490186 0x206c2eb8cbb0c01)))) (q (q (q (w 0x9b40ae8a03130a 0x217c1ac83530606 0x21cc3f8849f0996 0x572181c3290c92) (w 0xc0c318861716be 0xca432488730fe2 0xca406188691066 0x21e41ad8c6b10e6)) (q (w 0x57633987388187 0xff42354303858e 0x120c0a34a0388d2 0x17bc239846896bf) (w 0x1d6435e82c498cf 0x32f62f685fe9977 0x1142061cca50185 0x175265fc44f07be))) (q (q (w 0x20cc30582a118fe 0xd8c1b08a9116c6 0x21f442485e90bb6 0x12045aa88790186) (w 0x2d561ad8c8910f2 0x31941508c6d0e15 0x59443188691066 0x114422a85e9085a)) (q (w 0x31b61b1836106be 0x31943878c7f0c09 0xd7c2ed842d10c6 0x73c5314cc186c2) (w 0x206c659821d1066 0x1c3c3778c7f1762 0x298e1b0835f18ca 0x1752661cc7f1505))))))))) (q (q (q (q (q (q (q (q (w 0x32cc41982a10c16 0x329a2eac36306c2 0x287441986eb11b2 0x330c2ea881b02e6) (w 0xd741af8a6310c6 0x3304227816510d6 0x31b41c0802b17a6 0x1eb41ad8c8910fa)) (q (w 0x212443c80c316aa 0x31ec41945d590ce 0x2ec440d8cb314c7 0x1c3c377870b06c6) (w 0x1eb41af836118ca 0xc845314c6d90c6 0x3194385836318da 0x1eb4431835f06c2))) (q (q (w 0x21f45aa85d508e6 0x212443c80c31912 0xc2c43445d5994a 0xa7c1508833192e) (w 0xd8430587590c4e 0x1dc437e887d06c6 0x219c63b84a912f6 0x21243e6885f10fa)) (q (w 0x326a2eac0c30baa 0x1d5c1ad4a6390e6 0x1f340bb8b5f0172 0x195430140b98906) (w 0x321464e850c86b7 0x2e605c84830caa 0x120c5aac6550c0d 0x31ee55d853e98db)))) (q (q (q (w 0x9f4642c33306ad 0x21e463580b89913 0x27ec50e40b98baa 0x206c6578c978e86) (w 0x326e1ae835f0ada 0x32c264ec2a10df1 0xa842208833018e 0x117438586f9125a)) (q (w 0x11dc23e886310be 0xd841af8c9b0c0e 0x1944305836306ba 0x2b044374c9b89a2) (w 0x127c2854c9b9936 0x3194385892d0a3a 0xd7c23b847d10c6 0x19442864ca586c2))) (q (q (w 0x19445318c9b194a 0x32962ae8cbc9937 0x175405c8c9b0f59 0x21e4061887d18d6) (w 0xa8437d40b99092 0x30e305836306c2 0x248a2eac4bb08a9 0x218c42f8c8301a6)) (q (w 0xd741b0847708fa 0x329c0d5830298d7 0x119402a84688607 0x329e65c8c769937) (w 0x32c6657856110dd 0x32ce1d886e9130e 0x21241ae835f00de 0x32e42b6881a9973))))) (q (q (q (q (w 0x119c02581489973 0x219a65ec47b0236 0x32f442f8ca71926 0x3ac65f4c9390fa) (w 0x11ac24d839d0022 0x11ec649842d1936 0x21cc65c87ad0236 0x324e2f780b91092)) (q (w 0x11ec43387770f59 0xc0a3bbc45708ee 0x1eb441982a101a6 0xc0e435847b0eee) (w 0x1dde093839d08cd 0x1eb2653c5ef1845 0x27ec653847b143a 0xd7c40d8caf0e86))) (q (q (w 0x1584437856d06ba 0x1802649c8491926 0x11cc64d4cb98bde 0x323a65ec5ef085a) (w 0xc2c16681a3037a 0x1d643138833053e 0xd741b0860b0186 0x1c0c39a84a906c6)) (q (w 0x32bc40d897b0ee2 0x30e63b86fd130e 0x1812549c5ef1525 0x30c42f4c8f8bde) (w 0x323c23b847310ce 0x21f42f78a448187 0x30e64988490186 0x17fa660c12708dd)))) (q (q (q (w 0x17bc661c4770ca2 0x326c0bb87cc998b 0x5de2f285ef08d6 0x2e7a64dc1270f99) (w 0x16c039878f0316 0x126c278817b00b2 0x16a464d846f09a2 0xc0c40d81ed0aae)) (q (w 0x11cc23d885f0f5a 0xe842f7835d02ee 0x330c43385170bca 0x163429841778bde) (w 0x31dc0d1887d173f 0x1bac354892d0412 0xc0c03783b10de6 0x11cc23d885f0f5a))) (q (q (w 0x73c1ae835f191e 0x14ca181c5ef0aaa 0x16662cc8c8f8706 0x206c662830310cd) (w 0xe840bb855503da 0x212464980c310de 0x2baa061c5ef0172 0x5de1b0835f18fe)) (q (w 0x26ba181c91918ed 0x219a4d7c4d902ee 0x212457d89af0caa 0x1eb24d7c0c310c6) (w 0x1c44433848318d6 0x15740e54aeb86be 0x18041688a410aca 0x1be4220829f018e)))))) (q (q (q (q (q (w 0x1eb4641870b125a 0xd8c1ae83610906 0x2bac419860b0bda 0x12a465b4aeb8a72) (w 0x2bac43384871927 0x1802575c85f10c6 0x17b40bbc4d902ee 0xcbc5844c9b90c6)) (q (w 0xd741b08c6b1066 0x320c385892d10fa 0x326c43384830f5a 0x2bae431885f15d6) (w 0x2bac23e817710cd 0x11020bbc8630bda 0x2bae1ae836101a6 0x30c329800502ed))) (q (q (w 0x5de4d788490172 0x21aa181c30310f9 0xb440d181bd0e12 0x31c2b686010bba) (w 0x4141ae83610882 0x1c3c3a08caf1036 0x1c2c4968aeb1066 0x1eb423e885f1906)) (q (w 0x26be43386550906 0x31ae32a85670c0d 0x4264dc5d71325 0x143c24d83f70832) (w 0x1d40a44cb78a12 0x32bc3d680fb1036 0x238c4c38c83192a 0x26bc21c851d0dfa)))) (q (q (q (w 0x330e035813c992b 0x219c24f8c95193d 0x32544398cb6992b 0x21bc4d788670caa) (w 0x2e4061817710c6 0xd7c4d440b99092 0x27844d449af86c2 0xd841af8caf0e86)) (q (w 0x1e3c14d85c4992b 0x14fc20484110b42 0xd8c1ae835f075a 0x1bbc3a08c7f0f1f) (w 0x325440d89af0e1e 0x21bc42480c310c6 0x2e632980b902ee 0x25a2061c39d08dd))) (q (q (w 0x10b423a817781d6 0x325648a834e873b 0x18d205cc0b910f1 0xc846484b299652) (w 0x32de190816c993f 0x2bac24f80c71066 0xd741b0851d0882 0x44531451d90be)) (q (w 0x2bae218844e94c7 0x285264cc0111931 0x21cc5314a158b1a 0x13a43e64a638826) (w 0x21ce4398c98998f 0x257264cc4e30f99 0x321c2204cc98c9e 0x11342f0862c990f))))) (q (q (q (q (w 0x143a665c3d907ba 0x333643c84c30caa 0x143464c8cc710e5 0x12cc24e4cc7999a) (w 0x21e432a8cc6893b 0xfdc64c8872998f 0x333e3018878999b 0x333c283c50718dd)) (q (w 0x31be66388791932 0x21cc1fb85070c05 0x141e663887918de 0x331c05c849d14c5) (w 0x333428385db0bae 0x141e6638419198e 0x1c2c49680b90a39 0x218c1af836118ca))) (q (q (w 0x120c3d6884908ee 0x2e643c850708fa 0x51a283ccb910c5 0x1364463451d81d2) (w 0x1d0c4f08c0310c6 0x158440d886f1962 0xd8432986070ada 0x21ce05c88671092)) (q (w 0x2ed2531c0eb1705 0x231c50389fb09ea 0x21ac381870f0e86 0x159c63f8cb110de) (w 0x219c1b089c30ac2 0x218c240885f0172 0x2ed6424887308f6 0x206c637c56d0c01)))) (q (q (q (w 0x206a5dac653176a 0x1bbc3a08caf0f1e 0x17ec43789a90e1e 0x218c3298bb50bda) (w 0xd841af887308f6 0x21ce05c88671092 0x112e299844b05a1 0x18042f6878f10dd)) (q (w 0x1c3c377874118fe 0x2e443386531906 0x2e643987ad1092 0x106c3c7c08d015d) (w 0x2e45d8881a976b 0x2124641870f0dde 0x253a05cc8730f5a 0x2e42834bb1865e))) (q (q (w 0xd7c0378cb30ca6 0x21cc3d6884906ba 0x21262b689c28a0f 0x218c2f785071036) (w 0x7fc2b740b98172 0x206e1d284648a0f 0x11a205cc0b910f1 0x17c430248738866)) (q (w 0x159c05c887918ff 0x31c0a14c8390f2 0x32be325894e9933 0x26ba658c5f705e5) (w 0x2e42f88c3b0606 0x1204433886310be 0x320c43c848308f6 0x26be24086028607))))))) (q (q (q (q (q (q (w 0x2f3628f849f1799 0x1824641c2bf0df1 0x68c4e6862d1066 0x127c063887d0b02) (w 0x110463b851f0a46 0xd844d7885f1752 0x2e42f8836306ba 0x1be414f8c4e9067)) (q (w 0x21f4469860b0666 0x27843bf88330c8a 0x1cbc26c89a90e16 0xd8c1b0835f0dfa) (w 0xd7c4d580b90be2 0x1584607483386c2 0x324c43e49ab90de 0x2a4442f89ab148a))) (q (q (w 0x17c4419886f0ac2 0xc0c43580b910f2 0x20ce02b83a48607 0x11a423583fd0a9a) (w 0xff617685e90c0a 0x17dc42fc6530c05 0x218c43c847b0172 0x120c5a343038606)) (q (w 0x2e4181886710c7 0x12f4226430390f2 0x21be0f582ee90cf 0x17dc024804b1849) (w 0x13c61df84f09357 0x2ea62f88653135d 0x2912607c5670c09 0x3741684c258ac2)))) (q (q (q (w 0xab452a4c4f837a 0x324e48082e098ef 0x4400580150e51 0xe846044cb39116) (w 0x331e2f9846708d2 0x333606d80e70e51 0x333e0de82af0599 0xe8a4a3c285128d)) (q (w 0x33462a885530be6 0x2d141c782010761 0xcd419b895099a7 0x335e23e85fe99ab) (w 0x3366254860b11e9 0x94466dc035038d 0x337e2988cdd8a5e 0x16344a7862d0bbe))) (q (q (w 0x99c0ef4ce18c8a 0xb420efc53f0a8a 0x193431a4ce381ee 0x3543334ce58652) (w 0x12a43354ce7819a 0x4400a875c8cd7 0xb7a674c7bd0016 0x238c47381051202)) (q (w 0x33b617f823c99d7 0x33be0188027042d 0x189a678c6491641 0x10142374cf3861e) (w 0x51a050c0a10736 0xca43174cf5890a 0x136446a4cf78bbe 0x33e617086d113c2))))) (q (q (q (q (w 0x136437d89e111a9 0x33ee0cc81970846 0x118a384c4230e11 0x33f61c78b45124e) (w 0x28fc16780b70e29 0x159467e880499ff 0xd1c3e14d01832a 0x1c5409287c29a07)) (q (w 0x28fc15682cf016e 0x2024681831b1a0b 0xc145a54d078322 0x7ac11e87150a32) (w 0x20240c881b703d2 0xd6228cc5f1055a 0x14645f0824d0c92 0x28fc2f88d0705de))) (q (q (w 0x340c18d82cd059e 0x146615681911012 0x70c11e83450f85 0x2024681831b059a) (w 0xc6e28c82ad0322 0x2d3c05b89e70e29 0xc6e4bb831b16c2 0xab4029832119fd)) (q (w 0x33ec07b87f480a7 0x195455645198c16 0x4ac3fc85190ffa 0xb3405b81c30e2a) (w 0x28e411e8a3f059e 0x14c175833f0676 0xab4404819103fe 0x3ec18d88130be2)))) (q (q (q (w 0x28e419f8bce80a7 0x64402987e31a0a 0x14e2f882ad1012 0x14c5b083410f85) (w 0x6541c7854480a7 0xdcc291431b8332 0x1c560cc81930a33 0x2b7a029c053101d)) (q (w 0x250422f4aad83e2 0x2b7e034813e9283 0x2c825a5c9ab0291 0x2f3e0c8864f01d2) (w 0x278a5f0c05b1775 0xd4c2118333071e 0x201423e81050fea 0x17bc2f686070ff2))) (q (q (w 0x65c0ca83230c02 0x2f3c3d180530fd6 0xb824f1c80f0c9e 0x254c3fc8cfb820a) (w 0x1bc104869f11ce 0x1fac0c98197032a 0x193c5e787a300a6 0xdb45594cff901e)) (q (w 0x319421185230fea 0x1cf43a188d913c2 0x20143fc8b45071e 0x15ac2b289531002) (w 0x203c4f18cff0fc6 0x6545e787a30c9e 0x14c3f581990326 0x201426c8cfc93c7)))))) (q (q (q (q (q (w 0x3402559c1950bda 0x2ace559860109b2 0x17642ee844b090d 0x15ac0de86010c0e) (w 0x115c0828ab31002 0x1ff409980530fd6 0x17bc637444b93c6 0x112e2258ab38ff2)) (q (w 0xc6a4fbc9f708bd 0xe3c4f8870f0e82 0x120440287f509b2 0x15b430086070bda) (w 0x112c3d18c030ff2 0x1e8a225c9e30ffa 0x118c3fa81050902 0xc6c3a189e114be))) (q (q (w 0x1fe440284d9071e 0x181c30085ef0bda 0x9f4191835893c7 0x1f8c36786a516ca) (w 0xc8c1a9444b8896 0x1fac22584930666 0x159c0b9444b80a6 0x1924225880e979f)) (q (w 0x2d442a0444b901e 0x33fe366863c96a3 0x1502680c3e10705 0x2f3c3f14d03930e) (w 0x31c5064bcf8ada 0x1e8c5e789c2941b 0x217c2f7845708f6 0x2b1c3fe4bcf8bde)))) (q (q (q (w 0x1c2c6324bcf979e 0x1fd430584230df2 0x31b430387a308fa 0x14c3f58199032e) (w 0xe3c32a844b1026 0x2f3c3fc8ac1100a 0x124c6448b649a0b 0x1d1436986a91913)) (q (w 0x15b418d87e31a0f 0x195456088051a0a 0x2f3c3fc80530fd6 0xd5c2fe81489a0b) (w 0x124c170833301f6 0x241a249c197032a 0x2d9425486a1125a 0x1204063827d0fea))) (q (q (w 0x204c0a481430926 0x3ec68287fd0896 0x65417081050f46 0x1fe402987eb032e) (w 0x1b4c3548be1179e 0x1584402831b0e8a 0x1f8a225cbcf0ff2 0x33ea225c44b0ada)) (q (w 0x2012249c197032a 0x1e0418d863b1902 0x136436786d30e82 0x182c26c863a8bfb) (w 0x1ff432989e296cb 0x14c3f5844b1a0a 0x112e254890680a7 0x26e2029c053101d))))) (q (q (q (q (w 0xfd466849e38822 0xc546674bcf8aa6 0x15441ff83a297c3 0x46403a81429903) (w 0x1ff42fe838499a3 0x3ec25f802b05c2 0x51c227814b197e 0x65c0ca848108a2)) (q (w 0x194c4aa45fd901e 0x1fac5d4880e99f7 0x10843fa80eb0bfa 0x17f60cb81990df2) (w 0x194c404819113d9 0x21243f14ba9901e 0xc6c40285ed1786 0x1b3c3a086a5101e))) (q (q (w 0x65c0ca810505c2 0x17f43d18ba90fd6 0x15844e145fd8c16 0xc6c4028ba98bda) (w 0x17f640785fd0e7a 0x1da4313830b15d9 0x12a430587590f86 0x6644048191032e)) (q (w 0x341632985fd0846 0x34166828c6d0ff9 0x20145a289890e29 0x6542b385611002) (w 0x203c2fe8d051a13 0x342e2b68c6c9a0b 0x29aa686c5f11385 0x328c02987e70d7a)))) (q (q (q (w 0x1e8c2118199032e 0x260a2fec5fd1a0a 0x136427e49838616 0x3416684880e9947) (w 0x18042eb89850f85 0x203c40481911a0a 0x203c32485fd1026 0x1e8a0c8c5fd1026)) (q (w 0x1af4473849318da 0x1fac18580c70592 0x176c2f88631089e 0x11f425e8cd70bae) (w 0x14c3f381930c8e 0x17f440981910fea 0x202626586308f87 0x1e8c26c838f13f1))) (q (q (w 0x17b424087eb100a 0x65430086070be2 0x6443fa80530fce 0x204c32487c30ffa) (w 0x111c61b47c38bfa 0x26162f084528ffb 0xc2c06384cb1192 0x308a682c36d0b02)) (q (w 0x6443fa8d098902 0x343e2f885fd1026 0xb0c5c88d050a45 0x1cf433988d9058e) (w 0x20044028b450e8a 0x65c0ca856b0aca 0x14c3f381990326 0x17f440981910fea)))))))) (q (q (q (q (q (q (q (w 0xc2c5384b918f86 0x29c629082c30b02 0xc6c402855d1002 0x1a7c4b688d9130e) (w 0x1f8c3248bc30d42 0x6640c981971722 0x17f440980530fce 0x1e8c3e181910fea)) (q (w 0x31c0a24bc39a1e 0x2eec16380fb00b6 0x1b4c354867305c2 0x1f9c0c98197032a) (w 0x1f8c5e187eb00a6 0x6443fa84811722 0x19242ed89ae9777 0x6443fa85fd1026))) (q (q (w 0x239c3528c889a0b 0x31c16386bd0d86 0x148c1b68d0508a2 0x65c2408bbb0e72) (w 0x6443fa81990326 0x1fac5c887e30c92 0x1f9c2fe88131786 0x23645384bbb80a6)) (q (w 0x1e8c24986cb12da 0x6640c981971776 0x6443fa80530fce 0x204c5e187eb0c92) (w 0x341c18d41918bfa 0x644400855d100a 0x1fac5c887e30c92 0x17f440987c31786)))) (q (q (q (w 0xc6e1fb850e8323 0x203a249c6110df1 0x17d455641918322 0x148c1d485448bfb) (w 0x261c35287350412 0x64c0ca86bd0d86 0xc2c1ac41958332 0x194c0c88ab28333)) (q (w 0x64465c87f88f87 0x29ac3f347eb8ca6 0x300c3d1481380a6 0x1c5439c86731026) (w 0x1fe43f585671002 0x114238ac6530322 0x2ddc163836d018e 0x2004402806f032a))) (q (q (w 0x300c2b385610f46 0x1fd4216847313ea 0x194c3e187e30e2a 0x14c3f38193032e) (w 0x300a029c1910ff2 0x12a433641918ca6 0x171c1fc85ac8327 0xd41c141958b7e)) (q (w 0x14c429784cd032f 0xfe658f85df0c6a 0x2ca238ac27d132d 0xc2c16147a38982) (w 0x1f8e1948b1e8f87 0xd4a3f3c32912dd 0x14c40747eb8616 0xc0e18187ac80a7))))) (q (q (q (q (w 0x1b5228ac3630a29 0xd8c37a46d586c6 0x1eb62168c668deb 0x30ba3f3c64d0fcd) (w 0xf6c66547f58bda 0x1fe62fb8c6087b7 0x1d9a400c6451225 0x193c42544b5896a)) (q (w 0x2862f980a08ecf 0x272a402c5f515e9 0x14043480f8482 0x17642ab4085810a) (w 0xac462740878aa6 0x1e21880068aa7 0x10f22abc56719c1 0x18443f8ce716d6))) (q (q (w 0xeb41d8840f0816 0xee2409c05301aa 0xcc2425c4a1094e 0x13145d843318a26) (w 0x1bfc2f08cb490ff 0xcbc26586310c6a 0xd44b3491381ee 0x1bfc31a85e108a6)) (q (w 0x132c07b832f12ba 0x26f603789bc92df 0x27024e5cc830881 0x98417a80b10082) (w 0xb8410282c70586 0x1b4c354867313b2 0x98602981d70542 0x98410282430585)))) (q (q (q (w 0x75c15086a90ce6 0x9a44a582048487 0x9860a681d70cf6 0x8c02080b10cc9) (w 0x239c163852305c2 0x1a8434f896d11b2 0x144c16b80b90542 0x19ee02981d70356)) (q (w 0xa84339893b0485 0x148a121c2d70172 0x90e12187390752 0x1514358867b0412) (w 0xa84130851303ae 0x14c0a685730356 0x5342b9824284c3 0x144c0eb85450412))) (q (q (w 0x1abc56886d4829b 0x18ec125826905ea 0x1dfc5cd862311a6 0x278447786f90d76) (w 0x41c05988d50e16 0x108c16b80b90552 0xbd435740b380a6 0x234c31d824b04d2)) (q (w 0x23bc3bf8b9b0c46 0x424230870b13c2 0x19dc33c86590722 0x90e02982d70172) (w 0x234c12582f5098d 0x23bc3bf8b9b0c46 0x131e029870b13c2 0x2f04311824b0d5d)))))) (q (q (q (q (q (w 0x1be43ac87790ed2 0x14c16c82f5066e 0x1be415e80d68cf3 0x1bd433c863f0ef2) (w 0x199c263845d071e 0x42408286c10cca 0x14c12182d70172 0x198c3a385888487)) (q (w 0x234c12582f5066e 0x23bc3bf8b9b0c46 0x90c46a870b13c2 0xdd41b984230166) (w 0x1d62059c05306de 0xb6433382438dea 0x234c1c8838f020e 0x238c484845d08be))) (q (q (w 0xaf602982d70172 0x1bf431380b3087d 0xdcc1ba82bd0ed2 0x1acc5f440b38846) (w 0xe3c17a83370496 0x2f0431186270716 0x1dc422e88d30c76 0x1bf44bd88e31212)) (q (w 0x14c21180b3087a 0xaf60d882c68167 0xb2216ccac50879 0x127c185843f12e2) (w 0x2572263c62d0c5e 0x291233cc6150972 0x16341fc467b8ada 0x41433743f98c8a)))) (q (q (q (w 0x1b5666985228d77 0x1c0c4c386ef0e6a 0x144c2118a070dfa 0x239c4718c929277) (w 0x4ec47e8c649297 0x25c6082806f071e 0x270629883df032d 0x29162c688010a5e)) (q (w 0x281c2208ce71095 0x3fc2304a6b80a6 0xc1a538c38f0856 0x5742914aad8ada) (w 0x12242844ab3858e 0x4e447e88d495eb 0x2dae0828ae09653 0xbde17a82f705b9))) (q (q (w 0x14ae01a852b0709 0x144c29fc38f0a7d 0x2e46082813a96ef 0x26fa5cdc8af17ad) (w 0x235422e80ff072a 0xe3c23049bf80a6 0x2d1456a82e09763 0x41c15482e09777)) (q (w 0x12b4512843c8553 0x35a512c8ef125a 0x35e02986590cee 0xe2c4f883ed0765) (w 0x6d612081b48cef 0x2f0e08880dd028d 0x5a5ebc4d91135 0x1e6c008800b002a))))) (q (q (q (q (w 0xc6e18d8508985f 0x414083810901ad 0x1064261850a989f 0x319e46c876c98c3) (w 0x5b413a825719d9 0x95e0c2818302d6 0xb7c16e803f0215 0x11c02584668217)) (q (w 0x184426e863a9913 0x137426f89509927 0x17942294cb580a6 0x140c1e885009973) (w 0x2b460298ad087a3 0xa32cc0530cb1 0x14c32e400380a6 0x199e02986668cbb))) (q (q (w 0x1992360c0530d81 0x14c358466580a6 0x1ace02986b28d63 0x198a357c0530d5d) (w 0x14c114466380a6 0x2076029881c8453 0x2542086c0530219 0x14c35a495180a6)) (q (w 0x36602980d88d6b 0x2c5a5d6c0531759 0x14c51d4b1780a6 0x31260298c489477) (w 0x339a665c05319a9 0x10242e3405380a6 0x3386205895099ab 0x339e3df84751135)))) (q (q (q (w 0x339c23984810f65 0x220423d87b099cf 0x2ab63228aac99db 0x341606d80e710f5) (w 0x341e332869b03c1 0x33b2687c6650d61 0x10443cf4ced99ce 0x344e2d685c09a23)) (q (w 0x190268ac477182d 0x4145944d1789b2 0x2c008875e9a33 0xee268dc8a5002a) (w 0xe2c1d64d1d8cce 0x2a8c1ac4d1f8816 0xcdc67f89d89a43 0xb1a67fc1db0b4a))) (q (q (w 0x34961508d238356 0x349e10f80290431 0x28aa694c4790a1d 0x2b5c28f4a2b833a) (w 0xe4402986f495af 0x134c37b4d2b871e 0x78c4f24d2d89ae 0x27962f882e905da)) (q (w 0x21ba697c36f1a39 0x179c184486f8bea 0x5cc68d43098bbe 0xd346154d3199d2) (w 0x41416f4c2b8bda 0xd043ee4d338542 0x34cc69bc8591a6b 0x34e619987070da6))))))) (q (q (q (q (q (q (w 0xdb41b98c37115d 0x33a40698d390882 0xf2c1e383c10906 0x1fd269cc4230af2) (w 0x34ee2be857b0ac2 0x34f62bc857f0c5d 0xf0429781970a61 0x8320cbc57d0af2)) (q (w 0xe846604d3f8356 0x35061d185589983 0x222a615cc2b117d 0x2eea6a1c4810e12) (w 0xa7c42c8d4583ae 0x6ec4158869175e 0xf041e581c51736 0x351e07682d5078e))) (q (q (w 0x2fbc08b811d0691 0x3b40a180fb1a8e 0xf0411d82371636 0x22fa6a3c3cb078e) (w 0x13640594d4988f6 0x1c3452f4d4b8c16 0x222c68d838f09b2 0xf0445f84810906)) (q (w 0x230c19983cb078e 0x22641a6834b1a7a 0x30ac45b870d9a92 0xb3c05f86e094bf) (w 0x351c0748c27028e 0x30ac45b834b14be 0x52405b814a817f 0x1b26364820a94bf)))) (q (q (q (w 0x85441581d713b2 0xb7a6a3c27d00b6 0x1b2615081d70d92 0x297c37081130691) (w 0x8dc16b8d470292 0x30ac45b83330476 0x22fc30380bf1086 0x255442c423b869a)) (q (w 0x8ee1a688bf0476 0x351c4d1434998ea 0x22bc01985368dc3 0x16c0d181ab0296) (w 0x1a9437086c9040a 0x20ac0eb82df0d9e 0x34d442c82a10692 0x9f411d875701f6))) (q (q (w 0x30ac45b83330af2 0x276205fc0bf1086 0xa74508423b83ae 0x15e41e383c10af6) (w 0x22dc38680be8693 0x72c16640bf9856 0x8ec14f884310d2 0x82c34f88e705ba)) (q (w 0x34dc415823103ae 0x20ac034851b0666 0x9f414e8299185e 0xf1c1e580bf19d2) (w 0xd2c61588b70782 0x65e23e8196817f 0x159c2de8607083e 0x22fc05f88af053a))))) (q (q (q (q (w 0xf1c1e0857b069a 0x65c1a440bf8af2 0x65e32985670c0e 0x4ea118c1290fb9) (w 0x65c45f434981a6 0xd2e344813a832f 0x206a0cbc197115d 0xd362f78cbd085a)) (q (w 0x98220fc1fb05d5 0x8ec16183350496 0x261c473896d0542 0x1a8446c85210d3e) (w 0x34f2130c5130356 0x194c1a946c98c92 0x1c3605f86e18616 0x1f761758c4105d9))) (q (q (w 0x216438682c3053e 0x8dc350896d04c2 0x2fbc2f78539017e 0x22fc1e083c70796) (w 0x1c360cb882b0356 0x75c42c823105d1 0x6ac3868205039e 0x20ac0cb80bf04fa)) (q (w 0xf041e383cb17de 0x300c4a98d308463 0xf2c5f7851b0ca6 0x210a386c3c1078e) (w 0x65c415870d0462 0xab420f4231917e 0x24ea20fc5f1169e 0x17745b1470d86e6)))) (q (q (q (w 0x34f240dc6530c06 0x284611b88c3159e 0x33a41c7806f1725 0xf2c1e383c11036) (w 0x14e420f88590462 0x9f44158237017e 0x18e459c481b832e 0x239c4c3894b05c6)) (q (w 0x414034820b0d3e 0x12a405942e383ae 0x120468d888b09b2 0x206c17187bd0906) (w 0x2844305829d185e 0x9f420f88590ca6 0xf2c1e383c1046e 0x65c4158539017e))) (q (q (w 0x1b22059c8bf0462 0x1a945c042e38652 0x1fac161441f8d86 0x350c6748653083e) (w 0xf2c1e383c101f6 0x1b4103441f8356 0xa745a28c2f0e8a 0xf2c1e383c104fa)) (q (w 0x73c118882b032e 0xa7c42f841f05d2 0x9f445f85f10fba 0x8c429c80bf046e) (w 0x20ac05988430356 0x98410240bf832e 0x2fc42c81d7040f 0x9f405988430356)))))) (q (q (q (q (q (w 0x2ce14c882b032e 0xa8410689a10585 0x158445b40bf8356 0x11dc30341978166) (w 0x15ec0cb87f48463 0x2ce05988b70afa 0x118a0cbc1051295 0x1fac46f4237820a)) (q (w 0xf1e01983828783 0x18b2059c0b3117d 0x14ba1e5c5790afe 0x1be220fc53119b6) (w 0x41c22f457d8856 0x1b2602881888aff 0x50a3f5c98d08d1 0x235c463481b822e))) (q (q (w 0x230a42fc8e31212 0x6ac10343cb8796 0x1b045b7420783ae 0x26861b98330931b) (w 0xf2a508c38f15b5 0xb721e5c49f0952 0x2ecc16e4a5f83ae 0xba2567c6d3130e)) (q (w 0x17741664adb823a 0x7e402b87f89727 0x261c50841f983f6 0x1acc3aa47f991c6) (w 0x7e623981f89423 0x15e42bd80b30b7d 0x176c0bb4bb38ca6 0x30ae2518ad082ef)))) (q (q (q (w 0x2742617c1a30591 0x222c1c783cb0846 0xf2e60189af1132 0x1ba44848a9506ad) (w 0xe3c415840913fa 0x15e42bd856d0b86 0x274626c8bb30166 0x1bac42188d91341)) (q (w 0x20ac2048b8702e6 0x11cc445856d0b86 0xf2c3de89d11132 0x2cc2bc857b0c06) (w 0x146c17188c31766 0xf2e3298d3b116e 0x34e4421c3211085 0x2264059835706b2))) (q (q (w 0x2af4445860312a6 0x1e1c4214a958caa 0x28741ac86eb0616 0x2ecc059856d1056) (w 0x222c1b984830f7a 0x2a5445b838f157a 0x195430189531132 0x5221e5c3cb114a)) (q (w 0x1fe407d86e9153a 0x27440eb866f0f7a 0x170c1c7882b0812 0x2cc2bc857b0ada) (w 0x17ec2fc82e31186 0x21642f688b71766 0x17bc44c84d90be2 0x1bc43a142e38796))))) (q (q (q (q (w 0x75c3cd854500da 0xe3c4158409083a 0x15e42bd856d0b86 0x22942898bb30166) (w 0x22dc42c889905c6 0x17b42fc85f10bde 0x14fa059cbb30796 0x26c439f88c70b9e)) (q (w 0xb8e26c8b650ef6 0x2ecc0598567115d 0xf2e07581468167 0x14fe47f89010fe5) (w 0x331a2bcca0b140d 0xb0a2bdc1170eae 0xc2c33645f98356 0x19b602883a48bf7))) (q (q (w 0x2c5a378c3730881 0x2c5c357478780ca 0x1ef618582c48f37 0x4e211bc4d9046d) (w 0xa8c16147f381fa 0x136c2d1863a9057 0x34c1b989909087 0x203e4078d0e90b3)) (q (w 0x2a32445c6630e8d 0x226621882b5023e 0x103c1da83d50a09 0x196e0eb865a87ab) (w 0x1b02452c06f0769 0x2322457c6af03aa 0x10ac36048b78652 0x3fc08186669187)))) (q (q (q (w 0x183c18686249193 0x23fe19483508c1f 0x2bd21b8c3710759 0x8a434c4901893e) (w 0x2ce05988be8d33 0xd5a34cc69903c1 0x131465548bf8682 0xbc0b849918c9e)) (q (w 0x282e0748cf493a3 0xc4a546c5c90a81 0x1fe254ac6630dae 0x4243604af583ae) (w 0x42c001867c970f 0x10ec1d584fc8217 0xdcc0d943ab9026 0x10ee06a86c08367))) (q (q (w 0x19f602e81030275 0x1d62409c1090ccd 0x89e2bb82270556 0x1bdc4df839507e5) (w 0x108c00186c1044e 0x1bc2001c98711c6 0x18443ac42278846 0x17d41a088ce8557)) (q (w 0xfce45d885d0fc2 0x21fa4dfc6090c75 0x6d4105487f8c96 0xea409d41b58412) (w 0xea6211844108c2 0x21de074832110ed 0x2ece1ba838b1a39 0x3106191864f06b1)))))))))) (q (q (q (w 0x155217cc2f90eb1 0x67411e4cdb83ea 0xbb4177833b067e 0x6c0104d1b8166) (w 0x347630883b88043 0xdbc5d98d2b0555 0xaae066842306e6 0x2cc42988031619)) (q (w 0x2f1619a8bc49a57 0x34c615081a511f1 0x34c269ac59b0a69 0x25402c4d318356) (w 0x184c17a863e80b3 0xe3c35685149a6f 0x129437b45158716 0xc344154d39895a))) (w 0xc2c6178b5a9057 0x2d6e2c68caf0c96 0x2eca617c4c51145 0x5d9c36f0722)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,309052699733092755996385035154167713193690406538231812),(3,1026939476591943827),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(16,1333088032240345093),(32,1612345298024325127),(41,15089819494550180372486),(44,59847953106111429574983815),(66,92369178460297),(67,1071984270166769830),(80,571993285661066193087746924678),(89,235),(90,155037179535383),(92,1491011),(95,30527590802285351592599560),(97,74357129229057803783684231),(107,19949194593122984313012228),(108,25389877416324768745963524),(133,51509329287318229683920247373133037572),(134,25994340335139282386731012),(152,7896021713497137275014),(166,886454532439467932373360123940),(174,2924853),(185,8412530502476195242009),(187,1139546509908025497),(200,16711868569),(201,4612122914324513988628),(202,9445795942810135167150),(203,15237433991081509568537),(204,17181311037),(211,1130528863346401448),(217,88254721089133026606358532),(218,732948758531360015135107252228),(227,810742502202318980),(228,1026919682631073957),(229,1026915284316102788),(230,1026919682631049348),(239,886453927976544622506294968326),(240,10847144907794660253702),(251,819750800968704134),(252,75264118741675602070536359),(253,1035923583082487942),(254,1035927981531652230),(259,3800484172986658979881),(275,1531279404482338836),(276,1769972931565568044),(280,1153058409375604951),(283,12618009843414642122777),(285,11437445230550093045801),(289,124836643967869845626306610),(295,633901773306272447823716139170),(299,579423041885843643565333463188),(304,10957829906074121445417),(325,936844940431990924),(330,936843839980814476),(340,1396163716931960851),(341,562164084189114598562163914559529102254086),(348,837769598330101906),(350,11363649242107861958661),(364,3394583760616229994504),(369,563010433473847383),(372,104465886920854),(376,2892057),(379,1396149423549374502),(380,15237452002731642806322),(382,126035017979635242799349786),(385,548888),(387,140754200363191),(388,1022421581635739802),(392,1747430194417139756),(395,1153050158340235409),(397,1153045214430691535),(398,1139539361270186146),(399,9445786907568770375825),(406,1153060604975915181),(408,13134545706772720951337),(420,10330559516384411435016),(421,1950072384023330824),(422,75264118773202451481403598),(429,136905708282072),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(440,1477236208484065350),(444,11953940565911115702276),(449,116561924366468),(450,125358017388676),(451,125358554259588),(460,12027736550504854511622),(462,139102651064473),(465,117661570228358),(466,126457663250566),(468,846853755896435892686703214612),(469,32156827594431694045257031564982227910384066666505),(476,15053020595190753755202),(478,923326993851793540),(480,93096733699022847878799385),(481,932334193106534532),(483,116561924366485),(484,986377388634980484),(485,118761551241366),(486,119860593524899),(488,1585320401457225760),(490,12987985061900783452168),(493,9445872495206566863053),(505,9297974247153862492214),(508,9335174025162966859964),(510,616568496471987494822306177174),(515,1040449725315408017),(527,71335183677961894102401192),(539,981902380739747986),(541,119989023840511190087385094),(548,1603350193599430733),(549,12544348973408069525524),(563,999917878962077846),(566,115465624137406452391788606),(584,1531276106215890964),(585,1878054926790836274),(586,129661795582611912733114394),(587,77379886544991440625787077),(590,9224385468831423414426),(602,1153060607526371541),(611,5192923331761277002917761473871892),(632,1008928925903593630),(643,1117020816129425449),(650,262473515126851682402793218114),(652,1603336999258464292),(654,118759403757718),(661,128106796458149),(671,14130629346659406372886),(677,210022760923230),(681,1031423831812808851),(683,9335174023513095176360),(700,1715926989540073554),(701,69823657410009289765150873),(702,15385134050510213890067),(703,12617996332616565317651),(708,1639370194458083372),(709,1639378441399271468),(716,76473118411324070242320516),(719,633901471222454571343560442028),(723,1648378493358686254),(726,131407076245678),(732,77682671420237203461447816),(742,14295687349),(746,8302007727800557535380),(764,11363649245956354228265),(765,6973432260398871388180),(766,8781695141208258961583),(775,1711436585125765173),(781,138555311210682),(788,15385147562958698979373),(789,37782916774054983438467132),(812,1751936540138848260),(813,10920936392636995239961),(814,1769950938648330244),(815,9076798002144061571143),(816,1765445692438265902),(817,1751958533056086060),(818,1823994134176776196),(819,1842008532686258180),(820,7748447747163028619411),(821,15385147560759206117436),(822,126457663250575),(823,3800452665381587591190),(824,140754200223957),(825,3547445),(826,1860016886029533206),(827,12619050174929571536904),(828,140754468692149),(829,139104933036201),(830,10330568516986596392967),(833,3449113),(835,3514649),(836,3547417),(837,3350811),(840,3318049),(841,3350817),(843,3252517),(844,262474118076930293647676858374),(846,3350823),(849,3449129),(850,3481897),(852,3547433),(853,14499618272979467206722),(854,14942340130748496445506),(855,1783483730447679532),(856,1819512527466643500),(857,1842030525603495980),(858,3910970979345934680080),(860,1117024114731335884),(861,3800452665381587591193),(863,2531609),(864,1787965337157812228),(867,12581062294478367522841),(868,8191250689517163823239),(870,3137847),(873,3547447),(874,7261984150550986895125064903589929),(876,3350845),(879,3350847),(880,16711663677),(881,3252549),(883,8412688192243149996164),(886,3449161),(887,3481929),(888,1531279404348096532),(890,224307217989731),(891,14610298737421724516418),(892,1878068121400131634),(893,1927607717301207090),(895,77380587498732848476881044),(896,3579082729299831734292),(898,11364045576467592421401),(900,3800484190580992409622),(902,3800484193329906098217),(904,37782695435645196773670965),(906,17181941809),(907,80273342496875),(908,756685010740740136),(913,3514721),(914,1026900988382969956),(916,954843394345042004),(917,1134987379439861884),(918,963850593599782998),(920,15385071001765033975876),(921,3449189),(922,3481957),(925,2941225),(927,3449191),(928,3481959),(935,1783486482179801134),(936,819735405523927094),(939,118757524684933),(940,1860053722890649650),(941,1035908187637710950),(942,684627416702812184),(943,1008886589873487968),(944,810728206269186100),(945,9076870068535266418886),(946,8634116662475879710870),(947,9335106467317178187921),(949,2924873),(950,107605761626495690282967060),(954,3137893),(955,8191327264457945768071),(962,986391683158671500),(963,14647012062339038109705),(966,100067436838928),(967,936861434247258248),(968,136354073264332),(969,77380587620352029118341288),(973,2150098843603716468584700197396484),(977,9445872500154570481852),(982,1121518367436087446),(983,8560329705973257527462),(990,1387212592636117012),(993,1387212592636117028),(994,86871217586308),(999,84122774044758),(1006,74357424264358147099312296),(1009,140754468946149),(1011,2072781),(1013,74357129233564150579642518),(1015,1544768760739938326),(1017,10330424396850718212115),(1018,1121527164670107874),(1020,1860043277261791270),(1022,75264340174670879870623957),(1024,139104932896988),(1026,576949881743031782161245421718),(1028,1153060609606721724),(1030,1035926876180766772),(1031,4237626170582651432904893260144566382616428548),(1033,123615875086332472095555588),(1037,968361341327933576),(1038,119998505593084561080893444),(1045,1387177408666705956),(1049,126457663250599),(1050,3468379745758382317590),(1057,1720442134777831503),(1060,16712122537),(1061,123314344747336099095494722),(1068,15385039467769401614361),(1071,1860043277261791294),(1072,140749770719407),(1073,136904298651801),(1074,936845489248256133),(1075,9335065929974743187652),(1076,103366241173637),(1078,1026924081684324520),(1079,1040432131183288470),(1080,77380587561805233492656290),(1081,9076798003793396162710),(1082,8412706192894945697940),(1083,1026941673467609241),(1085,136349240836228),(1087,139103590686901),(1093,1643872141999194156),(1100,117110270582931),(1106,1477224662806372377),(1111,17613609726801645310645872814238875652),(1115,139105000063189),(1119,140749770719391),(1121,14647106653327127003140),(1123,1540287703718486098),(1124,15089828501747556081668),(1125,29319919527889374464344072),(1126,12148121733),(1127,1107989974220185750),(1128,103366241099909),(1129,210015110283326),(1130,1540282755446382614),(1131,210013029818430),(1132,3416421),(1133,28412966809682178847457288),(1134,108313439240333),(1135,11363577188362450542617),(1136,12148162708),(1137,3383639),(1138,188571613446152),(1139,3383607),(1140,2547993),(1141,18740379584583234373206036),(1142,25691961310803128658108438),(1143,3416445),(1144,1589839396126556220),(1145,37783433354953239219109968),(1146,37783433354953239219109920),(1147,9224227824150620070042),(1148,3456759802112509794809503356636015011421011972),(1149,27808430103891370167156756),(1150,2810137),(1151,140754468454576),(1152,633900261816965557705730359389),(1153,1130524467246309524),(1154,1396149973036736534),(1155,1531274456680013844),(1156,3383679),(1157,118208439959606),(1158,1067452076055625780),(1159,1157563659410440288),(1160,141303955292256),(1161,1153060608197435573),(1162,1053947327709200543),(1163,1612349146651205702),(1164,2810197),(1165,274854729019115366590001463342),(1166,29319919505397767626555414),(1167,3137889),(1168,1724931989905735712),(1169,1544781406935744532),(1170,3121461),(1171,2941271),(1172,1400652473018236948),(1173,107606942186586264648056868),(1174,3416405),(1175,2892117),(1176,1139538264443338948),(1177,4612122917624860950560),(1178,968378385771675798),(1179,1878030185027371028),(1180,210015110414430),(1181,31133566511758590756814889),(1182,3449173),(1183,25692699239112873404039188),(1184,14094852763866106617878),(1185,210015110414398),(1186,135802303979668),(1187,1053944579265732770),(1188,17181409449),(1189,15237433991081509568534),(1190,11363577185613537116185),(1191,1153060608197492924),(1192,262470492037476332793191841836),(1193,140754200305879),(1194,140754200232119),(1195,12617949331),(1196,117110606307475),(1197,846776247359185044),(1198,1153060609606779061),(1199,1153060609605738557),(1200,1013430876867567764),(1201,100616656642183),(1202,1603336997244919844),(1203,130307430326404),(1204,1139529467276443796),(1205,1053947328648847525),(1206,3416373),(1207,1153060608130326709),(1208,31133049957870935476477972),(1209,2924885),(1210,30528992889958886600376340),(1211,139100503318676),(1212,855784546259771542),(1213,3514709),(1214,9297843613625530097688),(1215,127554691563656),(1216,127554691555464),(1217,1153060607592603709),(1218,1130524467044843668),(1219,3383655),(1220,2941285),(1221,210013231210558),(1222,262472608284849956897687650308),(1223,1607841698397339686),(1224,16980476129),(1225,1139548161390158005),(1226,14094852755069543628822),(1227,17181941936),(1228,1607853794636169276),(1229,1391681012522254396),(1230,37783433282875301464145940),(1231,208915598639164),(1232,13134545706773861802025),(1233,118757524570245),(1234,67707742001203571594543246),(1235,9076816018191838306482),(1236,1540284404713799750),(1237,7969961814377993674887),(1238,1387154318989631508),(1239,1153058410315030681),(1240,3449175),(1241,3137879),(1242,3579091739247529984008),(1243,932332543772033160),(1244,3579091732649788833800),(1245,4501428926438655279142),(1246,83572547723273),(1247,210023566131294),(1248,71335183677961896854192325),(1249,16712122600),(1250,136904701436071),(1251,37783433305410893599178784),(1252,1387141674270367780),(1253,8458606640825314068308624958464037),(1254,100617461989524),(1255,77380439978843247753199768),(1256,990900232534524037),(1257,2793801),(1258,139102919516319),(1259,9224371956933029675167),(1260,1396149973036736550),(1261,1724931989905834064),(1262,105015642619928),(1263,3121495),(1264,3514711),(1265,3579091727149680435208),(1266,616564868735153834017265303702),(1267,139100503318661),(1268,13134568224770857803817),(1269,140754200363239),(1270,140753193328802),(1271,140750240481341),(1272,1540282755446382662),(1273,37783433305411993916112928),(1274,1153058409375523029),(1275,28412966863738020437475350),(1276,28412966809694825110355993),(1277,3514697),(1278,1477224662940590105),(1279,1153050159279784095),(1280,17181425851),(1281,9076770979996205965462),(1282,1531279404817883156),(1283,1531279404817883218),(1284,1585381974309830688),(1285,74961665921338911348695190),(1286,4706086072895540253909463344054357),(1287,140750106255527),(1288,1652879341253935148),(1289,140750240579759),(1290,1153060608197230779),(1291,977398781111894113),(1292,977398777084911701),(1293,10330361346455935041553),(1294,1477219165248233497),(1295,1026919676791791668),(1296,84122707066889),(1297,1026920776303419446),(1298,15385147574503101579341),(1299,27808430103891370167140360),(1300,103366375415972),(1301,8634116660276118233255),(1302,210019539697774),(1303,990895284665180300),(1304,1711498158918287452),(1305,1031427681043259565),(1306,1607835650211070020),(1307,15200680126069894455316),(1308,1053946228801650850),(1309,3456759802610970293228846808983953707041439748),(1310,2924841),(1311,103366375415941),(1312,99517749108884),(1313,11363577184513824161817),(1314,9335174025162966974676),(1315,1481701871268839432),(1316,1481731012152557588),(1317,29319845686869884097691656),(1318,9335097462319832473764),(1319,2793753),(1320,12544222866021097775172),(1321,103366375375007),(1322,12148162581),(1323,2810165),(1324,1337586683192983560),(1325,1261030437799796756),(1326,1265559329550417942),(1327,11437445230550093021225),(1328,26297162157928486757777430),(1329,1121517267924459673),(1330,37782510923167362886049817),(1331,15975263202941212065817),(1332,27808430166941764950343700),(1333,462801633332184016474644802299873380966406),(1334,8634103167071704154309),(1335,16020111946448387969286152),(1336,1540287703248216083),(1337,1396146124611698710),(1338,8560320698775009263749),(1339,1540278906014556182),(1340,1261030437799796758),(1341,10330415389651463372805),(1342,10920927384338228887560),(1343,12617908287),(1344,11811676221),(1345,136904768676053),(1346,990895282786042003),(1347,936845491127328910),(1348,10920927384338228887577),(1349,7748434239112925577363),(1350,1612356293946564646),(1351,84122572750871),(1352,1121531562716471449),(1353,136904768675993),(1354,4575269945379467411500),(1355,990912327162519700),(1356,1135025313866244220),(1357,15975159621249294188566),(1358,180329101525062),(1359,113260906021007),(1360,8634035592734449189026),(1361,128655545450658),(1362,1044961022799618212),(1363,972895731307806868),(1364,881516073602648977986883854404),(1365,1337586683192967176),(1366,139104932520105),(1367,963859941059395735),(1368,1612345298024800335),(1369,30528992813381748808515604),(1370,633901773896626827518304231602),(1371,77380587629359780008001717),(1372,126037453485803870320500804),(1373,3137895),(1374,1153058410315129045),(1375,136905708339425),(1376,16711999713),(1377,1121523316177813670),(1378,187472101801992),(1379,16711950551),(1380,12617949347),(1381,1117010917370028164),(1382,3468402264857574031380),(1383,130881457447797740938911782),(1384,33551491928950896100589612),(1385,1107994922022486151),(1386,2941239),(1387,3984951637364395507720),(1388,1053944579265675409),(1389,968378385771577497),(1390,188570942341128),(1391,10330361346455935025169),(1392,3800443658184345960468),(1393,972877037260972165),(1394,1153050159749660834),(1395,1535786853340037188),(1396,1153060609605869629),(1397,990910679572709523),(1398,1153050160085090463),(1399,1153045214162247887),(1400,1153045214564933848),(1401,1153045214363582679),(1402,15237474527328594223145),(1403,1107986125592780823),(1404,136904701681880),(1405,140754200355032),(1406,103366241058969),(1407,1153056756819443887),(1408,138001327235220),(1409,9445786911417061073041),(1410,71938096822548198350643345),(1411,9445872497403912167572),(1412,841876607301413200737071677508),(1413,881490688558545369538071666756),(1414,139103925887138),(1415,9076843046387409543207),(1416,1040435979809603759),(1417,14942340134597927993410),(1418,1153060609606820028),(1419,14647012062339038109700),(1420,9224227824150620053663),(1421,103366240837765),(1422,990895284665180308),(1423,1153060609606852796),(1424,1153060604975792276),(1425,968391031027835033),(1426,124807187701924),(1427,124806717800596),(1428,28412966877236173258014740),(1429,1477224662806372369),(1430,17181409343),(1431,17180385341),(1432,1153050159749701794),(1433,1130533264211607716),(1434,1031423832416747653),(1435,1107986125795221654),(1436,1612349146651205670),(1437,1040435979809628310),(1438,3136315826187538694152),(1439,9076816013242291151026),(1440,140749770711190),(1441,990895283188695173),(1442,1612345298226176038),(1443,136904298922167),(1444,792725353370058887),(1445,7969961814377993781383),(1446,9445786904820662419615),(1447,1121500773102297223),(1448,4058747620860099018790),(1449,7969952822021810364549),(1450,136904768757976),(1451,1112507869511753861),(1452,100616455315606),(1453,762647537207507091267726516244),(1454,1135032458745126981),(1455,1121520012542263444),(1456,1121500773102297238),(1457,12148162713),(1458,1720443784515035223),(1459,7932901679850289528979),(1460,118209647992979),(1461,31133234447846164322787348),(1462,136351925542928),(1463,14610298741271156064322),(1464,139104865722574),(1465,1107986125593763990),(1466,128655344148642),(1467,1612349146651205719),(1468,117660563464278),(1469,1585320401255964704),(1470,29319919527918514005606420),(1471,13208332681418425950249),(1472,1333091880732491801),(1473,1121517267924459668),(1474,1117015317564457119),(1475,119989097627488584571437060),(1476,11437229051169969717255),(1477,792728651904958600),(1478,6494033124102203572359),(1479,9076798001593969074199),(1480,10330568524683177787400),(1481,135802303979684),(1482,208924121587772),(1483,140750106263615),(1484,8412706206641659805877),(1485,1026940575633997924),(1486,1711436584052031547),(1487,1139538264443338916),(1488,29319919473846178935898120),(1489,1117014218254229710),(1490,1117010915759415428),(1491,210014908588079),(1492,2040039),(1493,4462662491399139192998252698083336),(1494,37480722140567033904218156),(1495,103366375415956),(1496,1540287703248683030),(1497,262470492369558261266127536146),(1498,112711754195080),(1499,9297978721614351212598),(1500,11437229051170506792998),(1501,31133566489222998084861974),(1502,1603340847884836932),(1503,139100503318692),(1504,25636462686),(1505,972895729159970963),(1506,210013029621815),(1507,12148048020),(1508,1612345298225651719),(1509,990910129817288852),(1510,881490688558824548731148017732),(1511,71939646596776409890603142),(1512,1477234009393643528),(1513,108312969494662),(1514,123314344747334449559617602),(1515,136353803935839),(1516,76170185763930494244798588),(1517,14508622630536774728974344),(1518,1720442134375030846),(1519,195720251220036),(1520,125906632220841),(1521,4746631082646245205065239020839047),(1522,932341890560434316),(1523,269902968788186869195566759980),(1524,1837529677708247086),(1525,126037194979185259254030404),(1526,9076843046387410460847),(1527,981902380337037398),(1528,609136625549358428175966994566),(1529,1153024870982221999),(1530,17181409425),(1531,138555311210687),(1532,13208332681418425835527),(1533,237502699651134),(1534,74961370777932934717628548),(1535,1482915),(1536,1139510223473770644),(1537,140754200223897),(1538,29319919527918515347783700),(1539,31133566403654604560826376),(1540,968389929234120836),(1541,4501501003276764282912),(1542,990904630581035153),(1543,136905708314840),(1544,6493970066010503446663),(1545,1585320401456799761),(1546,103366241173657),(1547,1139547611433017560),(1548,1139547610023657655),(1549,1153060609606852828),(1550,972895729294188692),(1551,31133418946813199999303688),(1552,7010550965365929853073),(1553,139104933036248),(1554,139104933036263),(1555,118757524668551),(1556,1044961022799421613),(1557,2535576054278599099717986134999084),(1558,17181909223),(1559,139103052849248),(1560,1062977070912282788),(1561,140754200477925),(1562,84122707042437),(1563,1121526065091354820),(1564,9076770979996407218326),(1565,139104933036261),(1566,1153052358302605393),(1567,1540287703718486038),(1568,139103321890992),(1569,609123930057148854216512536616),(1570,136905171460325),(1571,140754200355045),(1572,56826646987983072070380302455355416580),(1573,9445786911418671710353),(1574,1544791303614152742),(1575,26296571794562482562048004),(1576,3800484189481279455252),(1577,8633932013791847137425),(1578,226504764604424),(1579,9445872506202488479932),(1580,197370525368382),(1581,32644723813297375276466196),(1582,125906363785389),(1583,125906229543045),(1584,140752589668557),(1585,8228238736213790589068),(1586,12617964804669589348377),(1587,126041880375618785197236244),(1588,1387141674270367764),(1589,136904567431384),(1590,136904768757913),(1591,140754200477865),(1592,990910679573217413),(1593,1400676115538296870),(1594,118758598451333),(1595,12282404885),(1596,887312492832915590),(1597,1724939137335443526),(1598,66498779337639292866560134),(1599,136904768684215),(1600,609136625549358436973200851078),(1601,126035018141776923609833493),(1602,17181311039),(1603,25692699239116721896177684),(1604,999917878961578119),(1605,1153045214564941969),(1606,8301967182757513912470),(1607,70126147164364328817426564),(1608,1031427680908943508),(1609,210014103625815),(1610,8633922999994583105695),(1611,1616830753696718873),(1612,84122706968597),(1613,1139547611500126389),(1614,15385134050509878386741),(1615,125906229469332),(1616,633893310382795283698187231382),(1617,1585320401323090000),(1618,1153058409308528856),(1619,139104932790487),(1620,1067452079008948356),(1621,140754468831452),(1622,17181941929),(1623,1139536614907412668),(1624,7932955736241568268438),(1625,981901280825409620),(1626,262472003526792244406432153644),(1627,120958427021460),(1628,1022438075987951764),(1629,36875853429412795251048468),(1630,1121518367436087431),(1631,972894631594926228),(1632,74357461301979076927676551),(1633,1261025489527685137),(1634,136904768757975),(1635,69823657410009289765077124),(1636,1139548159779504309),(1637,262470492037476332793527459884),(1638,954847243642388564),(1639,1031427681311695017),(1640,824251650810216583),(1641,886464203846024866999950450725),(1642,1153051262549622865),(1643,9445854497302006997205),(1644,4612172460519766794272),(1645,74357498236005667501957255),(1646,584377824689863841435209760933),(1647,71335183677961894706446504),(1648,2150175605558518084890695901233196),(1649,117110136520868),(1650,16980476124),(1651,119311306506264),(1652,981897982155882520),(1653,15237433991081979469849),(1654,1121515609998917656),(1655,792726454291046533),(1656,1139547607070425236),(1657,14020088513049064284205),(1658,74961665921338909469622420),(1659,140754468831459),(1660,29319661241959791200616470),(1661,16711876791),(1662,3800484194429417340950),(1663,549495783079452719),(1664,130306356584580),(1665,1860047126156558374),(1666,136349710721158),(1667,252559716987521837668862312452),(1668,1139547611432919193),(1669,136904298537113),(1670,16712007863),(1671,262463237744553761983627837444),(1672,1134986279256858705),(1673,71335183682455599869984942),(1674,1139547611433017559),(1675,1720435537305329726),(1676,28412966877248818111520788),(1677,1107986125593870486),(1678,15053097165180512075842),(1679,1477234009930588228),(1680,1153050159279882402),(1681,11363649242107862130708),(1682,11363649243207575085076),(1683,1044931881915957381),(1684,9445746396616157954201),(1685,139103522553910),(1686,119687567288493311217205314),(1687,2150158272886700103058918511525892),(1688,421967748591690496340153399992239440052228),(1689,11437373172956055117849),(1690,9335083949869669654692),(1691,210013029638203),(1692,119688268305299409180672066),(1695,10920927384338698674184),(1696,609138438938087858917432672390),(1698,31133566489222998084886550),(1701,4612122918174616887351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676426,get4 s2676426 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676426 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ee0cf819d05d5 0x75c11d86390a8d 0x75c31b82429a7b 0xeca121c2e105be) (w 0x75c2a3403b8076 0x18de2ad852e8a8f 0x18da6a1c59b038d 0x2cc11e46378a2e)) (q (w 0x125e0598496847b 0x1d9248ac0b31229 0x2cc4ff47658166 0x167e059859e93ff) (w 0x28e218ec0b30639 0x2cc5514a398166 0x2b960598ae49547 0x2cc2576c0b315d9))) (q (q (w 0x2cc4b54b318166 0x2c0e0598b0292d7 0x2a5a6c0b31699 0x2cc438400b8166) (w 0x93e059824e90e3 0x4256cc0b315b1 0x2cc00a40118166 0x2f8e0598be2802b)) (q (w 0x2a82536c0b314d9 0x2cc18f4aa18166 0x2dd60598b74863f 0x27b2586c0b31619) (w 0x2cc62949ed8166 0xc5e059831698a7 0x312a3b3c0b30ecd 0x2cc4a34c4b8166)))) (q (q (q (w 0x95e0598256928f 0x279264ac0b31929 0x2cc69049e58166 0x2ce0598a2a9a43) (w 0xb5217cc2a705f1 0xe442304a2b9472 0x92c2c444618212 0x3526087872a9a8f)) (q (w 0xba26a6c00b0ec1 0x198c1884d4f824a 0x35461b98bde8623 0x1caa6a9cac910e1) (w 0x443ad4d55802a 0x22fa6abc00b002a 0xc844a448bf8532 0x246648c8bb09ab3))) (q (q (w 0x353600a80111a99 0x15a40dc85910a61 0x24544a3834e9ab7 0x2c00a87189abb) (w 0x252619189489abf 0xd641a9833b128d 0xc744a388609ac3 0x77a430cd610632)) (q (w 0x446aa40418082 0x34c41d41df8016 0x66c1684d558f6a 0x144c2914d63833e) (w 0x2a762048a9c9acb 0xbba6b3c0d30f6d 0x29a557c19d155e 0x6f45144d698132))))) (q (q (q (q (w 0x25140db8d1a9ad7 0xd1411e4d6d85aa 0x6dc5144d6f868e 0x35ce12886349ae3) (w 0x85a12bc14f04ad 0x446af4d75808e 0x35de19d823c9abf 0xf4446483eb0771)) (q (w 0x4d4068850316f6 0x35726bcc35f09b2 0x179c1754d5d82a2 0x35f66ae816c9af7) (w 0xd3c1f282970125 0x357448a8d7d02d2 0x2526327894887cb 0x2182583c323160d))) (q (q (w 0x195c6ac48618c9e 0x1d408981429ab3 0x95e08782569abb 0xd4c1ac828d1229) (w 0xc644a38b4c9afb 0x193c18ccd7d064e 0x35de19f8d769aff 0x34ba0f0c26703c1)) (q (w 0x3443334d2f86ea 0x1bd424940cb8196 0x92612482c28927 0x27fa6c0c65713d9) (w 0x361632b8d838532 0x11726c3c31d06a5 0x22fa6c4c38f15ba 0x32b245fc7e10cae)))) (q (q (q (w 0x12845d94cad8c9a 0x34bc33384929b17 0x34ba249c37506e6 0xd526c6c4dd09be) (w 0xa145514d8f96ea 0x364e6b08ae51b23 0x27360cd89cd0fd1 0x3656092811f10f5)) (q (w 0x365e5d889271689 0x2ec2640cc810aa9 0x4543e44927924e 0x23546bc845c9b33) (w 0x35e621189e10e46 0x346a470c2ad11c1 0x3582520c2ad1482 0x19541a083571b22))) (q (q (w 0x358626c883b0f92 0x346c146865315c9 0x50c03d8761056a 0x1d862f88cd11b32) (w 0xc42668c6551b25 0xbd41348d918496 0x234c49c86270c46 0x308a6ccc60b0952)) (q (w 0x36644238d9b890e 0x20ec6bc87710efe 0x35843b087a919a2 0x17c406384570872) (w 0x31c4e68c77108a 0x36766ca87de8ec3 0xd1c6b78a391ae1 0x9b46ba812e868f)))))) (q (q (q (q (q (w 0x28e40f182eb068e 0x1d6a1a3c5f1055a 0x1c9417581eb18a2 0x17c421181251ade) (w 0xb2c1a341258346 0x23446ce42cb81c2 0xab46b643478642 0x35c60db8d769adb)) (q (w 0x7a417782e91726 0xd1c6b680e110f6 0xab4408832111a2 0x2d3c092812e83d3) (w 0x6dc15684571aee 0x115c1658a291ad6 0x49607980e101d2 0x2cdc51c8d711451))) (q (q (w 0x23845ff812516c2 0x4963b081e90be2 0x4be26c84a91599 0x36620f4c6471629) (w 0x1bf44bd89090ee2 0x364a165c4a9087e 0x20ec16588470c92 0x1fa42118cd11ac2)) (q (w 0x4963b08125108a 0x1e72165c56513d5 0x44c43d434780d6 0x1dfc6cc4761821e) (w 0x235438589e111de 0x256c1f248e189b2 0x15421f2c32111a2 0x12cc3c8495b8b56)))) (q (q (q (w 0x142463084130967 0x35644534b158a1a 0x3a43df810511c2 0x216c3ef881107ca) (w 0x313463248e1824a 0x31362748790969f 0x1d821eec3dd0a15 0x282e1978a0b11a2)) (q (w 0x24662118919140d 0x1bc26b0c949114d 0x1f7c40883e5018e 0x136446a870b125a) (w 0xf943ef4d6b8846 0x35b64088acd018e 0x35ae4628d6b1ac1 0x4143ef8a0b0f7d))) (q (q (w 0x23146b084f31ad6 0x115c42d843911c2 0x27841d44a0b824a 0x1b4449686871ac3) (w 0x1cc5c64d6b8d96 0xb342f18cc8971b 0x22c40de84c5065e 0x15a42984cc9918a)) (q (w 0xcbc57e4d718b1a 0x1e726bac1bd15fb 0x794609821700e6 0x166c468823d10f6) (w 0x238c24f871b0c66 0x251c3df88d51ada 0xac42f18be11022 0x13640de8323059a))))) (q (q (q (q (w 0x22c466488a71aea 0x293411e48d1918a 0x33261ef838297c3 0x23440828d750f7d) (w 0x282c45888e1118a 0x2f82468c12510b6 0x9ac1978ccf164a 0x1d42470c21d0442)) (q (w 0x2d7c6ae8a0b821e 0x15e43134be181d2 0x120c63a8be08af3 0xb44613813097c3) (w 0x120c0748be116be 0x2f860748bc68263 0x23425aac56d16a9 0x13646cc4ccf9a16))) (q (q (w 0x25ec3b88beb0ef2 0x21442548423140e 0x146c092885d1446 0x13446c44beb999e) (w 0x256c24f88a104ae 0x8442ed85e50af2 0x19a41858a3900b6 0x43c0a789570286)) (q (w 0x108c3ea8d5d0ebe 0x8461b981bb01d2 0x84212bc4a91a95 0x1d7c08781430426) (w 0x3a412b87d51aba 0x333c5f081bb0c16 0x8460748d6317d6 0x15e603d80750e55)))) (q (q (q (w 0x31446c4801b189d 0x87a334c4230e12 0xac405989470af2 0x22ec2b28b63055e) (w 0x2f840d181b70cd2 0x2d7440a80b909b2 0x2fac10888a90a36 0x2ce4688125199e)) (q (w 0x12a41b685810c55 0xc2c42885330a62 0x6f46488131164e 0x108c22b88530ad6) (w 0x43c3eb413181d2 0x31d40748c9f0e4a 0x3a42418b5f184e 0x1ec2dc8600821f))) (q (q (w 0x2c9c168875f0bba 0x15ac0de85531aba 0x95c074889f0faa 0x16e66ae87d68423) (w 0x494098810f0421 0x227a087c0b311a2 0x3a4515413184ae 0x15e4110821d04d6)) (q (w 0x22cc2b581bd0aa6 0x2344059810f102a 0x43e3608d2c8167 0x2c22108c483182d) (w 0x35a2bccb0b12e6 0x1cdc4fd83b10036 0x1c2429181070212 0x108c289838f18a2))))))) (q (q (q (q (q (q (w 0x19242bc401b86e6 0x234421183730646 0x28d429140d78166 0x19a62d085508c57) (w 0x35a4b9c32f1289 0x16e439240d781d2 0x6ec1978c150562 0x3a44b941bb81d2)) (q (w 0x2bf406b81ba8b73 0x260447040d78166 0xdac2cc41bb837a 0x154c0dd807b00ea) (w 0x10e406b856b037a 0x31ba059c0b311a2 0x6ee46880d78caa 0x1812098c1311165))) (q (q (w 0x6ec24385538ada 0x2cc46884570872 0x6ec1908b928377 0x166600d87b88377) (w 0xa1a5c34b0e25 0x34439784ad094a 0x148c31581030162 0x2154289870918a2)) (q (w 0xdcc05c84230f56 0x31c19089448007 0x18f40f082e48163 0x160c1dc8ccb0d3a) (w 0x14941c584dd0b0a 0x1cd42308c6511aa 0x174436988e31212 0x25d438386fd0e06)))) (q (q (q (w 0x1c2430580b10882 0x108c0018599020a 0xdcc2f681a30172 0x22ec08287088007) (w 0x68c001885d0f82 0x4940ff85530bda 0x356424381bb11a2 0xe059843908ae)) (q (w 0x3564001813110a5 0x326c33d4003824a 0x15b432286068163 0x10e405884870263) (w 0xc05988d108ae 0x264c1978b008007 0x177406b40b1818e 0x340206bc1bd05a2))) (q (q (w 0xce29985310066 0x35c01985d9157d 0x35e21c81bd0ad6 0x17642ee803305a1) (w 0x181406b84868377 0xc2b581bd0376 0x2cc46884570872 0x2ce1478b8c8007)) (q (w 0x280206bc4a914d1 0x7861468947122a 0x9465a6825106b1 0x20fc4068add1761) (w 0xb9612b883a851f 0xc3f48d850f91 0x49441882e508c3 0x10f2172c003108e))))) (q (q (q (q (w 0x15b410e44a595ce 0xa3c0d181cf00b6 0x20f450f87091b2e 0x87641f88450846) (w 0x874147c6490595 0x876001884505ca 0x1bbc5038d1f1095 0x1c2c3878667125a)) (q (w 0x6c4638d89003a 0xa3c41f401b8846 0x87408381090036 0x49441880b909b2) (w 0x118441d884505ca 0x6e0018a1f107a 0x35c429781bf1991 0x24344008c3b0bb2))) (q (q (w 0x21142b5851b0c3a 0xc172801b0872 0x6c082821c8037 0x6e09280031062) (w 0x1f8a092cbcd0879 0x192430085d70c92 0x2114172801b0ad6 0x99c31e40038006)) (q (w 0x8760a987908037 0xeca133c0871171 0x131428442e58dde 0x1d043bf846c88c3) (w 0x168c22e870f13c2 0x18021cac39509be 0x6ee2b581bd0376 0x1292236c4c30965)))) (q (q (q (w 0x2a742e244a586e6 0xd4c2cd8914895b 0x24b44e544b38c5e 0x108c5d887090e16) (w 0x148a292c51306e6 0x236437c8441057e 0x31c62d4553925a 0x181602f813a8b33)) (q (w 0x18ae3f081131a91 0x34ca34ec5a1010d 0xea2384c1051ad6 0x1b14471868712f6) (w 0x203646f83a98d7a 0x14ca468cd6f13c9 0x44c50548e18bb2 0x267c4ef88d492e7))) (q (q (w 0x2ce24c0c4a909b2 0x248c463499398b2 0xb824cfc42306e6 0x212c21e49cb839e) (w 0xa34551834e93bf 0x23461a088d112f2 0x229a0bac17502d9 0x234a4bcc6530cae)) (q (w 0x1dfc4f2c6271502 0xa6438589e111de 0x12a430584d911aa 0x28064bc80fb118a) (w 0x25ec484877113c9 0x33d4063843f0dfa 0x182c21184570872 0x12a427984d90532)))))) (q (q (q (q (q (w 0x28044bc87bf118a 0xa64540862693cb 0x242430584d911a6 0x10fc4bd87710dfa) (w 0x108c46284a901a6 0x25e64bc800313ca 0x25e2445c88b0b11 0x27fc3ef49798ca6)) (q (w 0x7843ef49e59022 0x7864bc881113ca 0x24be21f892f09f9 0x11b44f2c4190a1d) (w 0x2c5427184e90f22 0x168461e4a018fbe 0x13645b2862309fa 0x45442d4a078c16))) (q (q (w 0x414069880c9417 0x28ae2b58306901b 0x180251ac15302d5 0x13645664a698ad6) (w 0x201c6684a81820a 0x2a8c13b859e953b 0x2afe1ab8359064a 0x16c59e4add8532)) (q (w 0x120c5af8149018e 0x2bf66c287a095cf 0x3352580c299140d 0xb2c54e4b098b02) (w 0x66c0ce8218953b 0x15b414c8abf1617 0x2afe0f089790a36 0xa6458589ff0fa9)))) (q (q (q (w 0xa645858afc962b 0x15b458a856d1a16 0x1c6c3bf8a0695fb 0x1c2c47189e111de) (w 0x95c4638854940f 0xb2c50384d90846 0x15b45858d930952 0x7844bc8afd0532)) (q (w 0x2bf64018cd0940f 0x35ac4068b2f05bd 0x2bf442982a1020a 0x1f2a57ec0d3113e) (w 0x2c5614c8b0b1b0a 0x35ac1858b971a65 0x2c545c6c105101a 0x121c00180d30532))) (q (q (w 0x2bf42b58a2b0c0e 0x7844bc84570872 0xc5038133157e 0x1bf44848b00957f) (w 0x25ec3b8892d0e3a 0x108c06984a9087e 0x25e40018a07157e 0x2afe40a8d92940f)) (q (w 0x9bc13b84ad043d 0x1c3c3778d2106ae 0xb2c45d838f118e 0x22a426c856d0532) (w 0x25e421187c11a16 0x9be503881503c2 0x21746998b2f11bd 0x1c1c3698673117e))))) (q (q (q (q (w 0x68c1d48a42895b 0x217447082a1020a 0x2d742b58a2b0c02 0x108c256844106da) (w 0x34c50381e112f2 0x1f820f0c00304de 0x2ca40c5879f062e 0x12b60698815020a)) (q (w 0x13642568abf10b9 0xc13781e11152 0x9be50381e192f2 0x9ba256c3890d39) (w 0x741d8426f8c9a 0x1fbe3f788d48d3b 0x298210ec21d0309 0x93a45fc1dd072e))) (q (q (w 0xccc4f74979850a 0x281e1238a9493df 0xa642ca8d7706a1 0x2afe241850c952b) (w 0x2bf62b6830710a9 0xdb4511849f16b5 0x25b44968441087e 0xdcc33386f49447)) (q (w 0x2c066438cbb06ea 0x1c04429849f1835 0x2bf42eb838f133e 0x15b426c82cb0c02) (w 0x24b446c81248e03 0x2ec4292870b0c12 0x149628983730846 0x23642a986090249)))) (q (q (q (w 0x1a6c0204125925a 0x3fc08186650e7a 0x144c29281b1024a 0x34c2118c5106e6) (w 0x257c1624041871e 0x1a6e24389548aa7 0x49628983730249 0x267e40183190fad)) (q (w 0x29a43f1c5d70fc5 0x26a43858125133e 0x108c137838f0006 0x201c18c87d8933f) (w 0x267e13782cb133e 0x251a57ec91506a5 0xca40f483590c2e 0x267c3d287b5162b))) (q (q (w 0x2c543ea4b2984de 0x175c0f44b158632 0xca458a87ff0422 0x267e594826f133e) (w 0x1c4c19986730781 0xa84211845f0fde 0x1c021e0c4d9020a 0xf061e080d3155a)) (q (w 0x91c3188ad1137d 0x1dfc46f894d0616 0x129c38989e10ce6 0x117c19a849f0942) (w 0x108c26c87ef159a 0x1c12253c2a101a6 0x127c38986310ce6 0x34c2118acd08be)))))))) (q (q (q (q (q (q (q (w 0x152e2a587f48e03 0x35ac1858b2d1a65 0x414069826f101a 0x2142382c99f0006) (w 0x28ac3eb469b8d36 0x28ac40149bf8f96 0x1044df4b158fda 0x2c523e6c1ff0f9a)) (q (w 0xc640ff87f10082 0x267c00187050f9a 0x2a7442a404184de 0x115c099869b0596) (w 0xf0438280410872 0x106001826f133e 0x1af41e0c9870299 0xa840d58261058e))) (q (q (w 0x1c160d48d308d37 0x82a3e6c109117d 0x1f8c61d47158e2a 0xeac10447e3904a) (w 0x1f3419a8705058e 0x1f8c0eb823b0552 0x24b409286ef0e36 0x238c36986a90ce6)) (q (w 0x26a4389870b0e1e 0xe3c150842309b2 0xdcc07d8ae68553 0xeae1c784230a4a) (w 0x1f943e383290965 0x149641182110bae 0x20922a9c55315c1 0x1e9c41183ab0a4a)))) (q (q (q (w 0x261c69e845c8757 0x1e92292c8e711c6 0x93c61187ff0906 0xd4c318826d0bae) (w 0x10fc185849f06b2 0x16c38a47e3858a 0x9b412747159932 0x27fc45fc35304db)) (q (w 0x1e8419484c5133f 0x1f8c38a87a51aaa 0x149434f86bd0dfa 0xeac0eb8a6101f6) (w 0x104211838f0552 0xaa615082bb0606 0x1e9c41185ed0421 0xca40f443ab904e))) (q (q (w 0x1c5610885d70a4b 0x1f8e0d58373127d 0x26fe4508c47113d 0x1c543db8c470f71) (w 0xa8421187e3137e 0x30b445043ab8756 0x2b043dc47158e2a 0xaec1d587151aaa)) (q (w 0x1c5661688268757 0x18444718bb31351 0xb146438b010d7a 0x362c22049bf8846) (w 0x238c4bd89a9087e 0x2a7621186bd0d8a 0x1bf436982f90e09 0x278422e42f98e0e))))) (q (q (q (q (w 0x12843098bb30df6 0xbe421f84410626 0x199c32c86f50dae 0x2a7416382470352) (w 0x13640838109137e 0x91e21182a10fc6 0x19cc1628a07058d 0x235419a83370e26)) (q (w 0x136415082470fde 0x19dc15589de848f 0x238c377897b1352 0x108c35e86c30d8a) (w 0xed217cc0530542 0x184415583b9081e 0x1d6437789a90cee 0x108c37e870311c6))) (q (q (w 0x262a155c0530542 0x10f42498d2f0ef2 0x239422e443d9096 0xccc21e838b0816) (w 0x50c02d82ab06a6 0x31c26c82a10846 0x42402980fb019a 0x1ee457c87b68557)) (q (w 0x1bd419482ab090e 0x14c27984570872 0x29aa029c3030212 0x24b447189fb0cee) (w 0x834350869f0d4e 0xb0c185835904fa 0x108c0a1805b05f2 0xdcc0d580c70542)))) (q (q (q (w 0x121c57d87b88557 0x424155805285f3 0x13cc17c830301f6 0x1f0a029c43908ae) (w 0x1b4c33983530e0a 0xccc19a871303aa 0x14c3f788d513ee 0x136438a8247019a)) (q (w 0x10430e84230756 0x14e15482a10606 0x91e0ea839114c1 0x1ee2154c0510745) (w 0xaae2f886010ac2 0x2b9217cc4571431 0xbe46aa84c5117e 0x308c3d282bb0652))) (q (q (w 0x314217cc7ab0be2 0x30ec3db43ab8356 0x17c415582f90756 0xaae21187a70f56) (w 0x18044f585f110a9 0xbe42b0885485f3 0x15844038b0c8757 0xbe602982f90756)) (q (w 0x22aa1d5c4111655 0x1c2a21ec5610ace 0x49621188c7024a 0x17c41948b1f10a5) (w 0x159c42944938bae 0x18042b38d2a8c23 0x14c26c81250926 0x1494428412585f2)))))) (q (q (q (q (q (w 0x1f5217cc5d70be2 0x214419483530682 0xaac09282f90422 0xd4a029c04100a6) (w 0x1aa41e04125867e 0x6ac29087390e5e 0x2c843d442ab8a26 0xdcc2bc43c18f4a)) (q (w 0x158421e883f0af3 0x1bbc3a086d4887b 0x144c385870f11b2 0x20ec41e8a1f1352) (w 0x19de1c78423102e 0x10f433b8d6310e1 0x30ec10886010846 0x19dc2b0883e887b))) (q (q (w 0x10f6194843c8dab 0x1b5e41e8a1f1275 0x243237ac0fb16bd 0x20fc24f86d70a36) (w 0x25143178631102e 0x10f42f685d70c3a 0x19dc37a8d968daf 0x107a33bc423107a)) (q (w 0x19dc2b3851b121a 0x205c41f883103ae 0x17c436b83270646 0xf0421e85d90bda) (w 0xcb448a43c18c3a 0x1e8421ecc4106a6 0x19de24383230f4a 0x2ada36bc4571846)))) (q (q (q (w 0xc8c36b87930cee 0x1b5233bc4570f52 0xabc55a46d59aa6 0x2b24196823d0c2e) (w 0x180461d86d4865b 0x20fa36ac2110652 0x20f450f88171276 0x12cc3e446d78f26)) (q (w 0x127c36b80e90fd2 0x1b542f685d70c62 0x10e41e086770652 0x14e32480530082) (w 0x366a1e0c18b1435 0x14c09984570872 0x2b641aa467789e6 0x1e5c40383290dab))) (q (q (w 0x62c25386170666 0x346405c8701106a 0x34c26c82d7020a 0x1b5e0c58ade894f) (w 0x200c3ca83170fad 0x19241918d528deb 0x1c562e889748e03 0x1f0e0d587598fc6)) (q (w 0x1f8a384c0d30e11 0x1f8e15080d30846 0x69433f86b30485 0x90e037894d0276) (w 0x253434482010275 0x23541d489f70e26 0x34c21181050542 0xcd419b82428403))))) (q (q (q (q (w 0xa843848d6b0752 0x90e0698423020a 0x1c260d583730eb1 0x1a6c121c2430401) (w 0x1a6e06988511142 0x108c22e8a230e15 0x2ec23acc38f01a6 0x90c3ac434b8696)) (q (w 0x40c07f8b3d1b1a 0x21541c7806f0696 0x108c34d87090486 0x1a6e05c8c2501a6) (w 0x1e2430b83330da9 0x35ac03586311a66 0x20341a5849f0616 0x1f9440c810516d6))) (q (q (w 0x1924211869b104e 0x2c3234dcc2501a6 0x34ec6c346d59006 0xd761ae8d2e8eb3) (w 0x108c3848c3b0da9 0x1d6236ac69b01a6 0x20361a087ef9682 0x1ac1a580fb0f8e)) (q (w 0x1f9441187670f12 0x309434d86d5104e 0x1a6e324842301a6 0x365a36aca0f12b5) (w 0x20fc41881d7020a 0x2642058c4230162 0x33c23b3c61d121a 0x2c43b383231592)))) (q (q (q (w 0x1bc1a540b1818e 0x20fc4b888308ecf 0xd4c1a1832c906b 0x21c2196c3231882) (w 0x20d41918ac91876 0x10e46cd8ac10162 0x1924099842308ae 0xcb43e340b18d36)) (q (w 0x1f94411860110e2 0x1a6c32480b1102e 0x178c57f824e8163 0x7a4262832d95ca) (w 0x192406389cd0652 0xd0407d87ee83d3 0xd2e41f87c90696 0x2efc38085291321))) (q (q (w 0x108c0378ac10696 0x7a60f486490c02 0x28fc62181c31aed 0xab44bb8bbf10e2) (w 0x192440b87e50646 0x1a6c0588d9b03d2 0x10422b84390cee 0x124a058c0530266)) (q (w 0x34c25388190e12 0x192402980410846 0x7a605885f10bda 0x136441f86bb1061) (w 0xc8c58f87928697 0x17b42eb86490696 0x2c402980410be2 0x12cc3e3434b83d2))))))) (q (q (q (q (q (q (w 0x205c3f283230f26 0x192402081e90696 0x90a0f4c0b10bae 0x257c21f434b8fc6) (w 0x1cdc339897b0592 0x131c2c085210e72 0x215442981ab0a26 0x124e06984230696)) (q (w 0x124c28d824305f1 0x17c42f685d70c92 0x90e02981e90162 0x41415083a90aa5) (w 0x34c1218819104e 0x175c32480530082 0x14e05885f10bda 0x90e32483230f25))) (q (q (w 0x175c12185251075 0xc8c25987d48487 0x149432487ff1076 0x2c402085d70486) (w 0x1f72020c05303d2 0x1db2029c2eb141e 0x2f02058c2c91306 0x136446a89e10efe)) (q (w 0xafc10641e98082 0x1e043bc86a90df2 0x16c10a86431052 0xd4c0a1827d0666) (w 0x15dc0638329132e 0x316a10ac5750ae6 0x30ec456824386e6 0x15c42118601042a)))) (q (q (q (w 0x366c26c86490aea 0x13cc02084570872 0x16620f4c1e901f6 0x30ec456857906e6) (w 0xc8c2ba85710846 0x10432481e91082 0x20a43b388b483d3 0x22b453482158aba)) (q (w 0x15c421186010486 0x1eec06986490aea 0x20343ed42bf8422 0x192407d810510ae) (w 0x2c1a17cc2110f76 0x8521d4c0c7185e 0xea412188ad0376 0x15c421184390c02))) (q (q (w 0x8443dd86490aea 0x21020ddc8a305f2 0x228c17c81bb057e 0x190a0ddc04103d2) (w 0x1de422f854105b6 0x1f6a0f4c70b0e7a 0x2e4c12a880b15fa 0x327442083230c5e)) (q (w 0x15dc21184d903d2 0x175c32485750ae6 0x17c442b85ed116a 0x7a429288a283d3) (w 0x10602081bb0bae 0x7320ddc705058d 0x27411e41e9864e 0x8561f487908423))))) (q (q (q (q (w 0x14ca121c3410fbd 0x53215fc52f1a86 0x6ac36786a50e82 0x204457687de85f3) (w 0x10632683290082 0x2c621d4c4d11201 0x25e41aa433d867a 0x129e64e88408927)) (q (w 0x3282263c3411a75 0x28545ba452589d2 0x154e25c86308a53 0x16ac2d483cd0479) (w 0x177c30a86170fea 0x8f22bcc5930b2a 0x2443c845998b2a 0x19de0b6817102a6))) (q (q (w 0x8ea34dc26b0b7d 0x9cc34d46bb85f2 0x145c4e08c368d37 0x337c58f47018ace) (w 0x19142c685d70bb2 0x93429847098ace 0x73c2564737883e 0xfe62b383f8895b)) (q (w 0x30c23b3cd6f0311 0x18242a5476d8ab6 0x35bc3b2454b8bbe 0x17602e813c8f27) (w 0x1f762cd8d731499 0xf9a15fc36d057d 0x69416147e3811a 0x2036030820a8fdf)))) (q (q (q (w 0x3502123c109048d 0x9e604f809d04f2 0x345240cc0eb1999 0x4544b948278bde) (w 0x212e2fa8bec906b 0xd32438c2451759 0x17dc3f5434d88e6 0x22fe0cf8aae8fd7)) (q (w 0x15e2128c19b04a1 0x139c2bd45798ac2 0x23961af8bb28af7 0x2a521b1c3630a29) (w 0x159c52245158c9a 0x9e613882789203 0x259a0a6c1ab0299 0x114c2968c7d000a))) (q (q (w 0xb3c2f186330bd2 0xcbc07b82d50996 0x149c6388384921b 0x176c22683e10c0e) (w 0x175c25e862d08fa 0x25ba49dc647157a 0x11e42bd49139226 0xd8e2ba83628af7)) (q (w 0x2e424afc5ed1849 0x1764480496f80de 0x185c2cc49019876 0x166618e86310c6a) (w 0x25c64c386a50299 0x18ca4b9c4e31899 0x2b3c37e49778bbe 0x19d433f49798e0e)))))) (q (q (q (q (q (w 0x260e0d482c68ceb 0x4145a785d114c1 0x1de03b81449323 0xcbc26288750dfd) (w 0x10644b941458c96 0x21d64b9850a8dff 0x5a220ac4150f21 0x191457d49bf829e)) (q (w 0x27361ec83829383 0x277e25884e30a11 0x27ae28b8cdd0ed9 0x29ba503c5df0c61) (w 0x2c2507c06f0356 0x2c60d5896d11b2 0x2c431887790a95 0x286e4b68c669433))) (q (q (w 0x207c411864719ad 0x277c5cd4a23905a 0x143c18d87d707b6 0x155c3fe8486947f) (w 0x1c023fec9c10b1a 0x16342ab87fd19ae 0x1c062ae85ed0c8a 0x156c2c689eb195d)) (q (w 0x1b5650386d48ffb 0xf54151825f10e1 0x1bbc39382c714fa 0x1a244b68a1b0d4a) (w 0x4fc5ed86810d0a 0x4e21eac1ab00de 0x132c655487185e2 0xf5630e83d493d7)))) (q (q (q (w 0x16fc25a837b0d71 0x1634245852f0e6e 0x23fa25ac5170ab6 0x1f7c3ce8341053a) (w 0x12d445883d50316 0x2114020888d08ae 0x1934279882d0f7e 0x93a1eac95f10b6)) (q (w 0x9ea127c355050e 0x179c18e85ab04f2 0x1f7c1a082f306aa 0x83407d81cf04fa) (w 0x1a04350813b14fa 0x22c40d5806f0162 0x211440884570ffa 0x223425e85f5105a))) (q (q (w 0xf54453864f0082 0xf564af87bf10b6 0x2400784cb0e51 0x284c2cc44b58026) (w 0x67417746b98652 0x17d43c98737833e 0x22407a81708f27 0x257e04d81888ffb)) (q (w 0xca41a9826d06b1 0x284e25e826d8c9e 0x732522c565060d 0x73610c8d2704aa) (w 0x114a2bcc5790c61 0x21a526c37d01ea 0xb943424a6b8746 0x29163248a4485cb))))) (q (q (q (q (w 0x11440158bd3042d 0xacc4a38cef0916 0xbac08f8d950bd2 0x17d44b1834116b2) (w 0x115c3ef881103d6 0x21840208a45111a 0x216a08fca451022 0x47e1ea811f051e)) (q (w 0x85e28b81bf14e9 0x6c415e837712c9 0xf5626388be8363 0x341a151c2a30589) (w 0x12b44a044c78856 0x218611b894b095b 0x131a4a3c0e31509 0x33ac4a5845f066e))) (q (q (w 0x41416b80b911c6 0x238c4848860898f 0x2ba430c4d9020a 0x185412d859d082a) (w 0x93c62b8631122a 0x96e25e88110c9e 0x1f7a20ac6d317f5 0xca4020888d04b6)) (q (w 0x4ec02d879d052e 0x41409d806b020a 0x124a12dc64f0596 0x239c69983330f7a) (w 0x96c340867f12da 0x223425e88110542 0x96e020864f0596 0x2cc48a864d0925)))) (q (q (q (w 0x132c3fe894710f6 0x62c3ce87df0652 0x223440881050272 0x2ce12d88a70082) (w 0x10c45882bd098d 0x21844a582370abe 0x1a0433f896d11c6 0x14e445384d90166)) (q (w 0x96c15081ff020a 0x2112059c11f051e 0x2232059c0b3051e 0x96e40880411426) (w 0xcd422f842b0375 0x75416b80b909b2 0x34cc249c2a105c2 0x19fc4b688e711c6))) (q (q (w 0x25bc45e81050d02 0x2cc416825b114e 0x1584511425b823e 0x13cc2f6804112de) (w 0xc6c1ed8d5e8b3b 0x11f425e89df0a1e 0x1ef6324881f0f8e 0x12f465280b1147d)) (q (w 0x2212058c64908fa 0x1ef40588d230e02 0x25b412d804108ae 0x47c15080b30d02) (w 0x96c059811f0b3a 0xccc20a8d328163 0x132c318824f0c12 0x4ec03587890652))))))))) (q (q (q (q (q (q (q (q (w 0x10440f87e5020a 0x6c4263406b89b2 0x8dc2ae8043104a 0x236447188611296) (w 0x1ac340867f12da 0x1924082853909b2 0x1415f406b9046 0xe241ff83a30762)) (q (w 0x145c2ae8ac30aa2 0x124a0d8c5ed113e 0x73c0d884d91782 0x1bbc6918d3305c2) (w 0x25b447388e31212 0x1bc340867f0d0a 0x41422b806b12de 0x96c08f82a10166))) (q (q (w 0xf6c6a6406b8162 0x1f244ef850f0636 0x10441b847d097a 0x158443040b18c92) (w 0x25bc33f80b11076 0x2cc0358845102e 0x10c231406b823e 0x2ce03587be8163)) (q (w 0xc6c28783db19d1 0x11f425e87a113be 0x6c602087b10c8e 0x68c31884470a65) (w 0x152c16282c70616 0x1edc28b855d194a 0x14443fa424f9a46 0xc742c085ab0a42)))) (q (q (q (w 0x6ac3248a190c5a 0x15842a584cb0ac2 0x93c36187350f4a 0x1364324828f0f4e) (w 0x93e02087b10542 0x115c12dc7010f6d 0x93c03580b3051e 0x1ea408f81b10f6a)) (q (w 0x96a0d8c06b0166 0x6c43c086731a46 0xa8422b828f0f4e 0x1ac08f80b30f52) (w 0x4400a836480d7 0x2ce1c0837b079a 0x29b400a836908a5 0x47e1e680110016))) (q (q (w 0x6c61af836108b9 0x250440e83f10e9d 0x40c02e424f88c6 0x117c13488d680bb) (w 0x259a127c24f1282 0x18c42f0845313a2 0xca426589eb129e 0x31c020864d111a)) (q (w 0x2c4263406b80d6 0x2c647181051296 0xca4265857919c9 0x9b6262826c84b7) (w 0x93e4718909049d 0x1ac12dc64504b5 0x166419486d4851f 0x285c3fb8883098a))))) (q (q (q (q (w 0xa3c4e086450ac2 0x1ac2f6804108ae 0xa3e08287ca80d7 0xe14017802b0151) (w 0xafe214845e8153 0x10ac2bf435f89ba 0xcdc0e889d886c3 0x131e0848b8887b7)) (q (w 0x1d922a5c6b317d1 0x132c4cf45799aee 0x16761c288668aff 0x1e8c262831b1965) (w 0xa842fc46098616 0xfde1fb85c28dab 0x1c0609c86bf18d1 0x1e5a3a7c5cf08b9))) (q (q (w 0x103c1b847658822 0x15fe194857e86e3 0xf023c4c7df1022 0x10a41dc47a7820a) (w 0x208e50d86808f7b 0xae2412c1050f41 0x2ee2f584530176 0x5de24081771a11)) (q (w 0x175c15cc3291011 0x1f6415587d69013 0x96c67285810f8e 0x174c4d448618996) (w 0x73c07d8cfc90cf 0x14a46bc2eb05da 0x178c3e588bf1aee 0xca467286310b2a)))) (q (q (q (w 0x202443084cb04b6 0x132c2ab480988ae 0x33aa404c1771012 0x25b447388e30926) (w 0x201a249c6810cfe 0x16043f288030556 0x96c1948ce5133e 0xb9409f48618996)) (q (w 0x1fb42eb83d485cb 0x132c194899f0c62 0x30ea1eac45710c2 0xf5440448618e12) (w 0x17e21eac86102ee 0x202615082ab15d2 0x1cee5a2873b14f9 0x86469381e90c5d))) (q (q (w 0x111c29741cd839a 0x4c20f4c58d1002 0x291c1d948018902 0xb842e78c7290c3) (w 0x272c2aa48bf94c2 0x1364249896e92c7 0x174c45f4493820a 0x57416449659322)) (q (w 0x26460eb8b4482bb 0x267e0d683770a45 0x167625e8c710b39 0x75c1c7810512c9) (w 0x26a62ed845292cb 0x2552494c9291a65 0x332c16f49558902 0x274624086069397)))))) (q (q (q (q (q (w 0x18c42c985e10b39 0x164e25e832918ae 0x20222cec3cd06d1 0x4ea404c7450ce6) (w 0x175c0e649df818e 0x7362b682990cf6 0x50a509c7e90afd 0x18c4644a1780e2)) (q (w 0x6c41b088129193 0x18e0318a7a9027 0x286631d82690b4d 0x22d250dc107170d) (w 0xde2511c57316ee 0xde61d983ad003e 0x116e1c4845b12c5 0x258e06780c90ccd))) (q (q (w 0x28722bfc64d0afd 0xe5c2314a1d871e 0xcec47b4a3f8206 0x18ce1f086328677) (w 0x2642296c52d05a5 0x1e22404c5d71012 0x1f221eac64d07aa 0x244c32683d51426)) (q (w 0x126426743d58c9a 0x2acc2e989748933 0x22223c4c1ab06e6 0x23de24f84a914c6) (w 0x52406d89ab0e2d 0x11e408e81470eae 0xccc268864092eb 0x329a3f5c2e90fd6)))) (q (q (q (w 0x17dc1fe49ab88f6 0x22221fec47b023a 0x22b42168bdf06e6 0x2d4445a8af9100a) (w 0x19043bc88d90aea 0x11ec08e8c7f0ae6 0xff41738333039e 0x22d462c854285cf)) (q (w 0x119c1c48c7f0a9a 0x15cc2bb82e709a2 0x73c23d811d0aea 0x228a173c3fd0666) (w 0x23bc311897511ee 0x230417387eb0ef2 0x15dc2b8847b1356 0x215c45e811d0ae6))) (q (q (w 0xff609487da85cf 0x1d8a2a1c4771831 0x195c285454d8b52 0x11dc2fb835a8c83) (w 0xd6e42b8897117a 0x4ae091812b0e2d 0xccc3ed812905d9 0x17dc2b985770c7a)) (q (w 0x2be42b581f88ec7 0x11cc5418b3705de 0x1f6a0fcc2ad0bee 0xcbc51481c31ade) (w 0xff440588bd16c2 0x4ae4f3812a8fd7 0x73c59c8abb0ec5 0x201643782ef116a))))) (q (q (q (q (w 0x22b40b988290256 0xab42fb85730fd6 0x4ae3dd88971146 0xff42fb85731009) (w 0x225c45681731052 0x12a451b47eb855a 0x1d8c44480c71212 0x17dc2b881f91482)) (q (w 0x1fac1fe88bd055a 0x225c451812b1182 0xff4235412b8f76 0x7e62fb842d08e6) (w 0x1f6c405812911a1 0x1e64329831687fb 0xc5e405818b0fb6 0x1404460849f0aad))) (q (q (w 0x23023b1c57119b2 0x10fc24f84a90aae 0x1f6c094846f0842 0x24b4393876309a2) (w 0xc5c09f86810d12 0x22240698789115a 0xff4414806f03f2 0x22f442085f70aea)) (q (w 0x27142a488b483f3 0x261c1a082e9039e 0x15cc2b884a9146e 0xc5e06983890aea) (w 0xc2c1fec9ad087d 0xfe44b6892d093e 0x4fc45686810aae 0x2ab4414806f0f12)))) (q (q (q (w 0x210444480d30aea 0x222418b88c10843 0x13443ed81290f5a 0x17dc33d43179082) (w 0x155c24f8c0a8a93 0x15262b985770a92 0x22d42abcc7b1781 0x113407183650742)) (q (w 0x10b42398b8318e2 0x23d466c849f1112 0x202c2b885491182 0xe242ba85730aee) (w 0x2f043ba8bbc8a93 0xdb41b283a1116a 0x2e0c638844d01c6 0x127c444842d08e6))) (q (q (w 0x202c2b888f519b2 0x15cc2ab47638aee 0x11cc4e045578aea 0x23042ab88b50842) (w 0xc5c2a488ad0ec6 0xfd443243178712 0x20cc38b8ad90802 0xad415989c500ae)) (q (w 0x4a41a08b7305d2 0xc5c0c587db0f32 0x22f42fb880b03f2 0xc5e069813883f3) (w 0xd6c451812b03f1 0x215c44b82e70f76 0x7e60e888ae8257 0x1d3a173c3d70b11))))))) (q (q (q (q (q (q (w 0x264a1adcab107da 0x7da0edc33703b6 0x15e2a8854f00ae 0x7de343897b1ac1) (w 0xfb60d48375127d 0x17aa210c4b10a11 0x18d2258c19f0342 0x20e22a4c595064e)) (q (w 0x1fda2abc8370082 0x204238bc7fb0082 0x1d3e58687f71276 0x1bc53e825f0419) (w 0xdcc5de420d8356 0x1dd61ff85c28ec7 0x1d62092c64f0249 0xca45bc81250c9e))) (q (q (w 0x1d3c020889b0be2 0x1d3e408826c824b 0x32ca092c1250a86 0x226a2a1cbef0082) (w 0xca43d147598082 0x138418d8c030f22 0x131432784790a12 0x108627084208f33)) (q (w 0x110a230c4e708c1 0x1a24068813f003e 0x7e38e892d0e4e 0x1fba068c3411269) (w 0x2c9c53a47a3861e 0x128c1dc47eb838a 0x201607b89608fdf 0x20a61b3836908c9)))) (q (q (q (w 0x20ce42780411099 0x27b2420c55d0a65 0xacc5ba486f8ca6 0x22be3fb886e912f) (w 0x344a468c1cf19f9 0x24a247bc3bb07b2 0x15b44bf49298542 0x287c4528816926b)) (q (w 0x173c3784961906e 0x6842aa49758f12 0x32a4297497f833a 0x1c5a4c9c5670a66) (w 0x2c2a38bc93b104e 0xa6458549ad8ada 0x27162b588029383 0x279e11d8ad51321))) (q (q (w 0x6840ce800f1901 0x28de25f844c9427 0x29060d0819b0a61 0x6840cd858d0a69) (w 0x33406a810a948b 0x33421d410b8542 0x291e14e834e8877 0x1e940a380c70bf6)) (q (w 0x20440c887a48bf7 0x2400780130e5a 0x51c007881894c7 0x10e43d288110902) (w 0x1c946a287189033 0x2400985670ada 0x4c43d82a1001e 0x206407d800f0012))))) (q (q (q (q (w 0x194c4e8481994c6 0x20663d288191022 0x108c150838f14c1 0xccc4bc4a6183ae) (w 0x1b0469c843f0bf6 0x524063808107da 0x202c3f88b5f0906 0xa843e68041102a)) (q (w 0x3ec08381d70846 0x20643fb871914c2 0x3c004838f0f4a 0x1ffa040ca630026) (w 0x10440a808104ae 0x20653188190fee 0x2042fdc56d1381 0x134432f40819022))) (q (q (w 0x1fc61fa83a48cbf 0x346c405c8350f89 0x1d440cf822d0be2 0x1e94009800f0012) (w 0x4c1a087c4845b 0xba240cc00f0012 0x2043a888191016 0x67400780090026)) (q (w 0x2ffc3f440818f4a 0x15ac4e040818102 0x151c48b87e51006 0x1040bb87289007) (w 0x4c3248c030ff6 0x202e3d2800f0012 0x20543a0877d1271 0x2044116880b1006)))) (q (q (q (w 0x2041c685a309b6 0x82c03680169007 0x1c6413e829d03ae 0x190c1998d0b06ae) (w 0x1d143a086a90efa 0x195400780090026 0x182c04085a30f4a 0x200c3ff8717102a)) (q (w 0x245c4e287e48c87 0x1f3c23345478a8e 0x4c26884df0e5a 0x151a38cc00f0012) (w 0x168c1c68c6d0c86 0x3c1f483a50e32 0x200c3ff84830a72 0x21ec11687a50102))) (q (q (w 0x20600780090026 0x6860d0819b1549 0x8b609c8787027d 0xe360cd819f19c5) (w 0x186a2a3c38b08c5 0x17bc1a684b1078a 0x25d21a6c42d0472 0x30043f4464381a6)) (q (w 0x66c0cf80c701a6 0x1af44b886c2833f 0x1df652b8c648e33 0x1b1e0d586c70c85) (w 0x186a3c3c0c91a1d 0x12c411c834d09c2 0x1fa21a6c5ef085a 0x12bc284438d871a)))))) (q (q (q (q (q (w 0x1e92270c4e10963 0x20123e7c19b17c2 0x12bc1e64803897e 0x11cc22843cd8976) (w 0x2016563887a895f 0x2a8a1a4c06f0691 0x25ac1ac480b8132 0x11c4226481986a6)) (q (w 0x25bc52786f0906b 0x159454846f18846 0x28da2b2c5ed00d6 0x1724252496f88fa) (w 0xf7c31944a58b96 0x129431146338bbe 0x25c607882ce894b 0x237a32ec0c90cb9))) (q (q (w 0x11423bec4230efa 0x114616a8cbf0a56 0x14ae49688d91255 0x24ae20784ab0a09) (w 0x6522a6c39b0a99 0x936115824d04aa 0x29a4bac1d714e5 0x30ca1fdc0af07f6)) (q (w 0x28de2f889c58ca6 0x22fa527c4eb10e5 0x247245fc1d7071e 0x4f226bc4d70816) (w 0x77602f81dd0cea 0x4f2257c42d095d 0x29f233ac05f007e 0x2a48ec06f14b2)))) (q (q (q (w 0x2aca52bc4c9096e 0x12ec4f24a598a26 0x298618681f893cb 0x164a52cc1ab14b1) (w 0x145c42045938c9e 0x298e27580b29083 0x263a536c4b7089d 0x263e289833103ae)) (q (w 0x1c6615087190bf1 0x29be28182f114f1 0x238c0cb8b0f08c5 0xdec2ea4a73820a) (w 0x12e625c8d4c8bab 0x115c2ab8aad07a9 0x23440e64a85908e 0x176408281e9107a))) (q (q (w 0x200433d856d0f52 0x13642b2883f0262 0x20c432484570aae 0x155c1ea8847150a) (w 0xa2a098c84708ae 0x35f43e441cd8836 0x211c3f486490652 0x49c090882883d3)) (q (w 0x28f41054565998e 0x144413e81cf0a3e 0x1fd42e280870b02 0x12e228fc5610b7a) (w 0x16a42d58599099a 0x10244b044b98fd2 0x1cc41c486eb0a3e 0x281c2c0849f15ae))))) (q (q (q (q (w 0x287c3fa851119ee 0xfe425c8837107a 0x1bc194825b0ac2 0x211c3248c030f52) (w 0x7a440b81311072 0x31c44b389ea84b7 0x11cc21684cb089a 0x240442343f98c92)) (q (w 0x27d429389ea8973 0x11cc21684cb089a 0x20e442386490972 0x27fc3e444b98262) (w 0x1604317861716ea 0xeac37588d90ec6 0x1fa41948bf50f16 0x7a440b825b107e))) (q (q (w 0x20dc50f88470c8a 0x20f4098883908e6 0x325c2a241e98972 0x7a4611425b8a26) (w 0x211c09888390bde 0x11dc32384608263 0x4c441d88470f92 0x7a449d855683d3)) (q (w 0x4c6098883b108e 0x16b20f4c4010cd9 0xed2230c5bd0512 0x108c60244b980ca) (w 0x23c427e44cd8952 0xd5228fc4a90a23 0x225c1a845279546 0xcd419b83108a8b)))) (q (q (q (w 0x118623085c68623 0x155e46388130f79 0x185e329856d0c0d 0x61a29fc53f11a5) (w 0xa24551462f82a6 0x1f24336c9ff15da 0x1cc642286530fd2 0x1e2e26c81050a7d)) (q (w 0x14a6144831d0a51 0x3123d4c15102d1 0x17cc2a647bd856e 0x2cc2c786368a9b) (w 0x1fa643885048f93 0x1fd609485f708dd 0x2006032805f0d81 0x61a409c1290309))) (q (q (w 0x60a0c3c34f1016 0x10b4232480b812a 0xde240bc5ef08e6 0x193429443798dc6) (w 0x13c61dd84f08a53 0x1532371c36f14a1 0x286431f454d8ab6 0xed401e83989053)) (q (w 0x102c27e403d875a 0x230c37b483189b6 0x20de26c85a3118e 0x26e2077c0ef16a5) (w 0x11ac234838909a2 0x1eb405b836688d3 0x2d9a3d6c817197a 0x34dc19c415b82b6)))))))) (q (q (q (q (q (q (q (w 0x182c31f893904d2 0x279236ec6ad0dba 0x12dc4eb48178cae 0x20ee25b8a349073) (w 0x2aa41ec18b1985 0x2a8c517483f812a 0x2f2a143c28715b2 0x1eb45c148458702)) (q (w 0x1eb6216847318e2 0x113a051c2750145 0xf8c1c1427599ce 0x33c32e4871805e) (w 0xd6e1f5835a8cbb 0x6021f5c1cf0cd1 0x5441798669953e 0x9a450848978566))) (q (q (w 0x324c46988291a6e 0x20da461c60b09ba 0x118c1bb84291792 0x1cfc2248523118e) (w 0x1de43bd88d91362 0xb8c1c7851309b2 0x20dc1bb869c8a47 0x118c224803f0852)) (q (w 0x148c5a288c716ee 0x1de446c84d9071e 0x1dec39f86ed1362 0xc0c29c8a230a26) (w 0xbca224c77b0e7e 0x17d40f885fd04ee 0xab417f82ce84ef 0xbfc0608b3a85ff)))) (q (q (q (w 0x48c1d140bd817a 0x2ebc05b8b3a8183 0x2f42f58301060a 0x2f615685170bea) (w 0x14c412c80e105a5 0x145c0f8823d0386 0x48e05e8013055a 0x48c15680b705dd)) (q (w 0x96416940b78bea 0x9da12cc1c30a62 0x2dc12c823d0182 0x48c3d7855107fe) (w 0x17d40068013017a 0x2cd2006c2ad0a2e 0x2cfa05bc1c50066 0xf14169823d086e))) (q (q (w 0x14c41d180330b22 0x7d41b38005038a 0x15442a785fd033a 0x3415685170bea) (w 0x70c0198258817b 0x1eba019c2ad0a2e 0x145c2fa81f515a6 0xc1c43d40c1855a)) (q (w 0xd9429781238b5e 0x2f400685170182 0x2de1568517016e 0x3062d783071021) (w 0x2f405b819b0a62 0x29d41b240b78a2e 0xab455040bd8a66 0x2dc50985171096))))) (q (q (q (q (w 0x48c2a740b78bea 0x7145e983670a5e 0x17d428b800d017a 0x29040608550817b) (w 0x17d428b80bd033a 0x17d41d08cda817b 0xdfc2d4800a8183 0x71409141f586ca)) (q (w 0x269c0fa85330a5e 0x25fc0f88033047a 0xab42fa85550a9e 0x2dc06080bd001a) (w 0x2fb411e41238a2e 0x14cc1bf800b134e 0x17d40198367038a 0x30405e800d055a))) (q (q (w 0x2dc091839b0a2e 0x66c0d08c8e801b 0x30405e800d0012 0x362ad8517016e) (w 0xce6bb8a391465 0x2de3d880410f65 0x223205ec1c31a69 0xbd46c840c18eb2)) (q (w 0xc8c327843c8247 0x44e0898a1683eb 0x140428184a319c1 0xddc1d6425987a2) (w 0x15cc35683ef0b12 0xfbc01d86c084ef 0x10a4215895104ee 0x1d2c49c846308ba)))) (q (q (q (w 0x1ac435986af196a 0x24e201dc90911c6 0x85a134c8d304d2 0xadc0ad42178abe) (w 0x3e607c87ea82b7 0x34213bc5f116e5 0x10bc41c40d18252 0xce19f8032856f)) (q (w 0x1592177c64d0b31 0x4645a542ff8be6 0xc161a088128233 0x152a091c5710245) (w 0xf8447b43238ae6 0xdfe1c584d686ef 0x20721e2c3730a55 0x193435c41b18362))) (q (q (w 0xfb606a83ec87a3 0x42a0eec10103b9 0x2f0436e410b8606 0x15d4253885687df) (w 0x56419d43ff8aee 0x15a0acc6191546 0x15e2e0855104d6 0x1d541dc84dd1051)) (q (w 0x104c5cd426b9a3a 0x404065433b8832 0x1fca215c13f027a 0x19402f86670196) (w 0x2ee4102405f8856 0x10ae07682d4840b 0x163421bcb33163d 0x22c0b7443d8c9a)))))) (q (q (q (q (q (w 0xd0c48a8aa302df 0x129e0718aea88bb 0x7140de89cd00ad 0x18dc3b685170be6) (w 0x159c66240578ab6 0xc8432a835289af 0xb7c59782c48a47 0x138c258452b8542)) (q (w 0x152e26181de8963 0x153e21189231761 0x238c539845b18c9 0x2174488830688b7) (w 0x13cc63687c1020a 0x1546417856d113a 0x25322b2cd0b105d 0x29a4470885d0346))) (q (q (w 0xdb45ae856b1456 0x19cc49680d30882 0x1c4c385826f0006 0x110621188c11762) (w 0x110445d826f0595 0x15943e0882f1182 0xb2e44e8551111e 0x20bc165847d16a9)) (q (w 0xb2c48889528597 0x15b466242cb89e6 0x15462718af08883 0x154420c841303bd) (w 0x13a42a541df8906 0x77c2878abf09c6 0x13cc48887e10906 0x2594563889c83bf)))) (q (q (q (w 0x152e16581df0f82 0xb8436787410299 0x2444301455184c2 0x152c45d85ed09e6) (w 0x157428b845a8acb 0xd244598d6b0cfe 0x17b415086c701a6 0xb5222dc423020a)) (q (w 0x148c1ac886d12d6 0x22cc37880c70642 0x223c22d8131188e 0x159423b847d113a) (w 0x13cc488854b1176 0x77c3e082cb03fe 0x148e63b813088b7 0x4ec50e80fb07e5))) (q (q (w 0x1c1c38186890dde 0x22cc5ae8523044e 0x77c3e082cb00de 0x11f44478477113a) (w 0xfce22d885d0262 0x233c3f08c5d1add 0x4ea291c81501f6 0x2ec4471867f14aa)) (q (w 0xfcc00688bb0a46 0x21742f88131055a 0x1f04165806f08b6 0x11dc44e842303be) (w 0xd22006c47d111e 0x4c62118bb111fa 0xfce2118a491439 0x30ca26fc4df06b9))))) (q (q (q (q (w 0x21742f884f3121e 0x137426f452388b6 0x22cc5ae87c289bb 0x108c00680d30a46) (w 0x11dc23e889d111e 0x360ef87c10596 0x1e2438385d114cd 0x77e06981ab0c86)) (q (w 0x3422d8b4710b9 0xb2e38a893e801b 0x250222dc1530939 0x34462449d8a7a) (w 0x1e9c18f879e89bf 0xe8e1d18bf08a47 0x22a22a5c383000a 0x15760eb84df19f2))) (q (q (w 0x230411d833511f1 0x6a40d581a50542 0x34b4463456590fa 0x1b4449689e10dc6) (w 0x41c50d85650d96 0x1f3443e88c10aba 0x108c26f88a90542 0x1596423882f0352)) (q (w 0x31c02d8a8f0ab9 0x253416382090f82 0x1b2c367896d0d4a 0x211c150882f03ae) (w 0x194c576455d8aca 0x20542bac30b0ad7 0x1a9451082088aef 0x31c2bb89c90d86)))) (q (q (q (w 0xdbc08787f88aef 0x24fc16386bd06ea 0x4143f087c10aee 0x23042ae82e101f6) (w 0x20bc0eb88c510fa 0x22a442382a10f9a 0x43e2b2842309be 0x20bc0878107117d)) (q (w 0xd82087c8470542 0xb1c35e88e309b2 0xa8426f88a9019a 0x137c26c88a886c3) (w 0x128447289f08abb 0x1b14471897b087e 0x230449f82c70d7a 0xa8426f88a90846))) (q (q (w 0x345a1b0c3610aba 0x27c41c480870b42 0x137c45488e31212 0x12862ae88c50ac2) (w 0x128435e85750585 0x231440a87e105b6 0x1b8216dc1cf0542 0x19cc16f82c30666)) (q (w 0xb6c46a87130da6 0x22ec2ae82a1118a 0x15dc1b042db908e 0xb6c4fb80fb0fc2) (w 0x1f041508423118a 0x211c087855d0402 0xf842a54201905e 0x145c3b688410b52))))))) (q (q (q (q (q (w 0x68c0d588b3188a 0x22ec2f685610402 0x10e422b8847021e 0x43e16b882f118a) (w 0x1804100c6531189 0x231445d85ed0ac2 0x1f8433f852285b7 0x205410084d91296)) (q (w 0x75c08784df1152 0x80616d882f020a 0xecc6888653063d 0x1ba4074814300b6) (w 0x3ec3f0838f0ff2 0x75c26f88a9102a 0x8043e0882f05b6 0x20ba087c10f118a))) (q (q (w 0x136416d810f0cde 0x27b2087c4df1152 0x43c42e8653102a 0x9bc6c1410f918a) (w 0x23040f0810e8403 0x3bc2f48ae2821f 0x46c088872a83c3 0x52c0f0862a84df)) (q (w 0x23120f0c0f1028e 0x297a0f0c1e10902 0x109c1ae42db8ba6 0xd76221843f084a) (w 0x14721b0c2410415 0x43c44e88c508f6 0x227454c81e1111e 0x7860f0888f021e)))) (q (q (q (w 0x4fa250c06f1195 0x9a226fc1391192 0xe2c5e8451d89b2 0x238c53b82de8a47) (w 0xdf422a454b91ce 0x174c4938b7e8abb 0xee22b0c8bf0ba2 0x22c14a405f80be)) (q (w 0x1de0738076852b 0x12ac27e83d30c45 0xf4e1b788a481cf 0xf4a2b2c32915d9) (w 0x1240fe43d3881e 0x15de08086048aeb 0x8122ccc30b15d9 0x8160e886d30d52))) (q (q (w 0x2f622d7c9850571 0x70c16a40e581ca 0x17461a189151472 0x17b628b855b1851) (w 0x2c12270c47109c1 0xcd417e45fd8b56 0x35a2153c613054e 0x2a5a17ecaa3050e)) (q (w 0x30845514605896e 0xd0c551461382c2 0x9f40cc87188c33 0xc84398462b840e) (w 0x2274087888e8c87 0x189c28e81228d3b 0x1dc43bf853f0c46 0x48e26c8acd1af2))))) (q (q (q (w 0x1ad229ec53d046d 0x34c0c946b980d2 0x34c2548a808327 0x15460eb85508d8f) (w 0x9141ed82f70d71 0xbe438c82090ae2 0x6ac155820704c2 0x2494679424583ae)) (q (w 0x154444342f78f46 0x2214150806b020a 0xaec419881f1102 0x1a042e9893685f3) (w 0x35e069831701ae 0x154218bc4d90999 0x138c22d44cd8542 0x614202818088b7))) (q (q (w 0x138e152857c880b 0x1cc2029c54500a5 0xa4c1a745459662 0x15461a081150f26) (w 0x9ea2bec5cd0e61 0x2c7204bc1ef012e 0x7be1448b751546 0x10aa2e6c1e10f81)) (q (w 0x1043e841c18382 0x12ac61546b98fa6 0x198611486608dbb 0xb0a02ac0550311) (w 0x1dec33989b110ce 0x370cb650f02 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,761166616981053492),(3,1026939476591943827),(5,119860593524869),(6,138555177050236),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,1720442132025958439),(15,13023815693936053395461),(16,1333088032240345093),(25,1031429330310701218),(29,4605550354733372429246883586282656626857328684),(30,99143944944950097314693188),(32,16979255381),(41,633899657538379061644565479586),(42,8191250689517163757703),(43,589330793846625478553500041397),(44,59847953106111429574983815),(46,10330568516987066195975),(47,46525130010744942251767831228198420505),(49,10330415394599735599109),(53,1139537711398584407),(59,972861642219069573),(64,10939588632),(66,92369178460297),(67,1071984270166769830),(75,71938096854073946101915783),(80,571993285661066193087746924678),(81,927846537203146886),(84,8412652158497456267406),(88,1022569303526504009374862876676),(89,1031444175731146949),(90,155037179535383),(91,1139528367697231896),(92,1491011),(93,41543364900656515875497789603230171316),(94,9335083949869669720237),(95,30527590802285351592599560),(96,139104865665236),(97,74357129229057803783684231),(101,15089819494548301324294),(104,118209782366367),(107,309514329408655926586499080214),(108,25389877416324768745963524),(114,9298118379386046562428),(115,114860939934234693262360653),(119,7969952822022145908869),(124,1044961021927006341),(133,6287759928510736227634058669236230),(134,25994340335139282386731012),(135,138546787311701),(137,716156463324733575),(140,972895729294188679),(143,68916889267328125742186644),(145,170161456337580557861951482926797313744918),(146,16980385975),(149,7181353014),(151,4612122915425703084052),(152,31133049971380634846961686),(162,9335079445719279796372),(166,108209781791927237838544937),(172,986391135013683362),(173,968376734893375635),(174,1607818055877165076),(183,990895283725615249),(185,8412530502476195242009),(186,8117427683325795033236),(187,139104932765849),(195,67102393544082534356435089),(200,16711868569),(201,4612122914324513988633),(202,9445795942810135167150),(203,15237433991081509568537),(204,17181311037),(207,1139500321626857493),(208,127558718431395),(211,1130528863346401448),(216,14648255077280829849604),(217,88254721089133026606358532),(218,732948758531360015135107252228),(221,3457034751261902909926668778704163414525231110),(224,846776247359053957),(227,810742502202318980),(228,1026919682631073957),(229,1026915284316102788),(230,923334141549879436),(237,4501501006575768625199),(238,3800277004653611393031),(239,454910295165706265),(240,138550613057660),(244,15436669071),(247,990889235673505940),(250,1139534412930891935),(251,15827698275141298602004),(252,2150098843603716459575852614696964),(253,1035923583082487942),(254,1035927981531652230),(256,6235729167471751127125),(258,15975128093302922223652),(259,3800484172986658979881),(262,10920927384338631565337),(264,6862963503626974257287),(266,136354073247823),(267,1040457422299537541),(270,74961592098329422049042582),(275,1531279404482338836),(276,1769972931565568044),(278,119996218070701037062397972),(280,1153058409375604951),(283,12618009843414642122777),(285,11437445230550093045801),(286,102266259734690),(289,16644563127),(290,3800484172986658922521),(291,3210102794234831904775),(292,11363685274753373192237),(294,1153049063392125093),(295,124825354434387697194942468),(296,140749300867231),(299,563003285574426679),(300,58488567378209363114481932416573603872),(301,31133566412668950641164313),(304,10957829906074121445417),(307,9150657044827889516646),(308,210015110283311),(309,1010274528383812660026277462082),(310,16980385954),(311,9298127371192272715900),(314,8117526774611486359576),(315,1121496924475875478),(316,74357461319992923332534415),(323,8117364618637360636044),(325,936844940431990924),(327,819741999438700567),(330,114360820310158),(337,1387141674538803220),(339,1878034033922203674),(340,117661570228367),(341,3984960646211910934569),(347,1126021967331893407),(348,140754468946133),(350,11363649242107861958661),(351,1540282755714834454),(357,30528513261094473681895444),(364,3394583760616229994504),(365,11437445242095434915881),(369,563010433473847383),(370,2951794321361308123144),(371,1639370194458026028),(372,104465886920854),(375,139102986289314),(376,2892057),(379,37783433282871452972195881),(380,42041460285990013659393422393940025369),(382,66497893677735027359711368),(383,69823657410009289765150852),(385,548888),(386,999917327058460826),(387,140754200363191),(388,1022421581635739802),(392,3910993503941745344556),(395,4612122915425703165972),(396,1153060604170485919),(397,1153045214430691535),(398,139100905914530),(399,1153021021282099345),(401,4095636594410358423596),(406,633901773933578857513076842658),(408,13134545706772720951337),(413,1026944424730042468),(414,1126003273486475423),(419,136349105725449),(420,10330559516385485201430),(421,32039744336092707045056537),(422,76171514150221969146683555),(429,13209409044479287631951),(430,102762605791365006471888902),(431,188022595969046),(432,10920675176161825038344),(433,3689794720588882346055),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(440,1477236209624916038),(443,8560325190828690899118),(444,119997989111270446650196038),(447,436896997912608790),(449,116561924366468),(450,125358017388676),(451,125358554259588),(454,14295523380),(458,463918595878543422),(460,12027736550504854511622),(462,139102651064473),(465,4990047236500344315688310736748678),(466,126457663250566),(468,633900261816929527805172768861),(469,1477234008655208465),(476,15053020595190753755202),(478,923326993851793540),(480,10330613552982870114321),(481,932334193106534532),(482,1878056576125411364),(483,116561924366485),(484,986377388634980484),(485,118761551241366),(486,1013431426489106595),(488,139102986420386),(489,12101501008251732697113),(490,139102516478039),(493,1396146124611772457),(494,9445800442560935329997),(498,815244452159545492),(501,9076843046387409870887),(502,3136315816840482070533),(503,7748189982017836973216184903639094),(505,31133049971388881184170004),(507,9445804952207943655600),(508,1139547610224976085),(509,932341889620869256),(510,102770058275970783923052564),(511,1878101112252096594),(514,932349587141902486),(515,1040449725315408017),(522,170982246170686),(527,71335183677961894102401192),(528,9445872500154771898583),(533,846776246755074181),(539,77380587570812983510007972),(541,14647097636781151133702),(542,1139536612960993444),(544,136904298913961),(548,115759259378045464332656664),(549,12544348973408069525524),(552,70427898945374173921714324),(557,1126023616599310495),(558,8117427669032143896721),(560,9445795942810135429326),(563,999917878962077846),(564,4990007617582793320960332178653192),(566,136354543149262),(584,1531276106215890964),(585,262472607989607468980878123028),(586,129661795582611912733114394),(587,9445746394416664862917),(588,9298167940976408625307),(590,945889556972060246200029601814),(592,29319919527894322736472084),(594,14020088505353087189077),(595,120960776315027),(598,7748727289708029658852625431715862),(599,1121514519011033236),(600,9445746396066469290143),(601,77380587633863377756111007),(602,139103053307988),(604,1477224662806241285),(611,11437373169107428777991),(614,3800484172986658922518),(619,136904567431383),(622,32040039493021579400593414),(623,1012719580152844817852717539348),(624,1153045214363574485),(625,15385134050510213914643),(632,123160269267102),(643,1117020816129425449),(648,37783433305411993916276796),(650,9335119957775095242914),(652,1603336999258464292),(654,1720443783642538031),(655,37783433305411993446514748),(657,1477234009930588168),(658,77379554463060768196911254),(659,1153025970024071330),(660,139103590293666),(661,93703115367434910857084948),(662,71637304308265030409142420),(670,846784538363160590171068751897),(671,4612109404625277739030),(673,9335034403677772824780),(674,140749770604596),(675,1540282755446333462),(676,140754468700333),(677,15237402456538739040278),(678,127008962699471),(679,3800421139085556629524),(680,1040434880297820313),(681,1153060609606770876),(683,465523892308108916353734754571998040612868),(686,8117540287063461625989),(688,3800421130838347161622),(690,140754468225183),(693,136901815451807),(698,1035927981531652233),(699,1261038133911388167),(700,1040432130780577942),(701,8523409190178344132761),(702,14295687220),(703,139102516428959),(708,1639370194458083372),(709,1639378441399271468),(713,1139536065151566037),(716,140748361293885),(718,65894242622850078675615876),(719,77380550686333686760472748),(723,1648378493358686254),(726,131407076245678),(727,9445872497405590012052),(732,139104798285977),(742,138550612819992),(744,8449469072804477657236),(746,8449622214436684669076),(758,127008962420909),(764,11363649245956354228265),(765,16711491747),(766,69822476638222597294907537),(770,986405429000265876),(772,633901772974222062693200330813),(775,1711436585125765173),(776,1121524412534521910),(777,57430950030625308885000333),(779,16711876777),(780,105016045355167),(781,138555311210682),(788,15385147562958698979373),(789,9445196892029938212905),(791,999919526551478414),(793,1139535514053419196),(795,129757876101316),(800,123709958095056),(801,1548340),(812,1751936540138848260),(813,10920936392636995239961),(814,14499438108649850052614),(815,9076770979996205047879),(816,3910993502292410744876),(817,1751958533056086060),(818,1823994134176776196),(819,1842008532686258180),(820,62266690225089971408257168),(821,15385147560759206117436),(822,17181196447),(823,3800452665381587591190),(824,140754200223957),(825,3547445),(826,1261029338288168967),(827,74961518311344329976963220),(828,140754468692149),(829,139104933036201),(830,10330568516986596392967),(833,3449113),(835,3514649),(836,3547417),(837,3350811),(840,3318049),(841,3350817),(843,3252517),(844,262474118076930293647676858374),(845,1153051262549614759),(846,138552828133500),(849,3449129),(850,3481897),(852,3547433),(853,14499618272979467206722),(854,14942340130748496445506),(855,1783483730447679532),(856,1819512527466643500),(857,1842030525603495980),(858,3910970979345934680080),(860,139102583947422),(861,3800484176835083935785),(863,2531609),(864,1787965337157812228),(867,37782510923167361879416857),(868,8191250689517163823239),(870,3137847),(873,3547447),(874,11363649245956488470569),(875,10330613552982870097937),(876,3350845),(878,309518561313305554164122075180),(879,3350847),(880,309518258860444672981253660708),(883,8412688192243149996164),(886,3449161),(887,3481929),(890,140752789995536),(891,14610298737421724516418),(892,1878068121400131634),(893,1927607717301207090),(895,1117016417612996767),(896,18135916674775919785852948),(898,51509734935509093791522631834990166022),(900,9335174033409303806120),(902,3800484193329906098217),(904,37782695435645196773670965),(907,139104932864163),(908,3800484175735572308009),(913,3514721),(914,1026900988382969956),(916,954843394345042004),(917,1134987379439861884),(918,963850593599782998),(920,1474612),(921,3449189),(922,3481957),(923,135252212474006),(925,31133566489221897969254408),(928,3481959),(935,16980574433),(936,819735405523927094),(939,118757524684933),(941,1035908187637710950),(942,684627416702812184),(943,1008886589873487968),(944,1116980129031184516),(945,1603340847884836949),(946,1035907085978312785),(947,67102135271651103913197710),(949,2924873),(950,129757876101284),(954,9445795929614452318384),(955,8191327264457945768071),(958,26297272838395678129823769),(962,986391683158671500),(963,17613609726801040847736056702350442500),(964,3726683702385613021204),(965,4612122915424159850521),(966,100067436838928),(967,936861434247258248),(968,136354073264332),(972,139103322169497),(973,2150098843603716468584700197396484),(977,11363757328498919055401),(980,846779544954372236),(982,9187478468785342161058),(990,7748474768760792842387),(994,86871217586308),(996,8523427206229543993549),(999,12148039704),(1006,77380587552798587014054061),(1009,8707854109071898083473),(1011,2072781),(1012,29319845686869884097708052),(1015,1010196854899879905402200621122),(1016,126457864577158),(1018,8191322758108935544991),(1020,1860043277261791270),(1022,990909028627521669),(1024,1787965337627672585),(1025,123709488275637),(1026,1013428123457339524),(1028,5192923330849675876343525803466793),(1029,8191070525740255682695),(1030,1333091880732508167),(1031,4237626170582651432904893260144566382616428548),(1035,123709555384525),(1036,140750106345637),(1037,968361341327933576),(1041,10367556613713418330132),(1042,711652309847171095),(1043,139104932864215),(1044,14094960856854770204750),(1045,1387177408666705956),(1048,193520556802127),(1049,1139528367697477686),(1050,8302025743299115630788),(1053,986405427054018700),(1054,1261061223655587857),(1055,7674638255618497020039),(1057,1720442134777831503),(1058,8449599695888791535749),(1060,16712122537),(1061,1044962122311065775),(1068,15385039467769401614361),(1071,1860043277261791294),(1072,2951794321361308139528),(1073,136904298651801),(1074,936845489248256133),(1076,103366241173637),(1079,16711606434),(1080,14228693133),(1081,9076798003793396162710),(1082,77380403053827703516528799),(1083,1026941673467609241),(1085,136349240836228),(1087,139103590686901),(1093,32947139744644019507281964),(1099,609128766018722270408799862928),(1100,117110270582931),(1106,1477224662806372377),(1111,136903426236500),(1115,139105000063189),(1119,3800421122591674408982),(1121,7748189985645057212470684732071980),(1123,1540287703718486098),(1126,12148121733),(1127,1107989974220185750),(1129,210015110283326),(1130,1540282755446382614),(1131,609123930057148818479163097175),(1132,3416421),(1133,28412966809682178847457288),(1134,108313439240333),(1135,11363577188362450542617),(1137,3383639),(1139,3383607),(1140,2547993),(1141,18740379584583234373206036),(1142,25691961310803128658108438),(1143,3416445),(1145,37783433354953239219109968),(1146,37783433354953239219109920),(1149,27808430103891370167156756),(1151,140754468454576),(1152,139104932896980),(1153,1130524467246309524),(1154,1396149973036736534),(1155,1531274456680013844),(1156,3383679),(1157,118208439959606),(1158,16980287669),(1161,140754468642997),(1162,105014904504479),(1163,1612349146651205702),(1164,3800484193329906098198),(1165,274854729019115366590001463342),(1166,30527332484809677464608790),(1167,3137889),(1168,1724931989905735712),(1172,26296424243129542303227924),(1173,1585335794821341216),(1174,3416405),(1175,29319919527918515348176916),(1176,1139538264443338948),(1177,4612122917624860950560),(1178,136900540399752),(1180,210015110414430),(1181,139104932864213),(1182,3449173),(1184,14094852763866106617878),(1185,210015110414398),(1186,135802303979668),(1187,990909028627636371),(1188,139103321890985),(1189,15237433991081509568534),(1190,11363577185613537116185),(1191,1153060608197492924),(1192,262470492037476332793191841836),(1194,1153058408100192409),(1195,12617949331),(1196,117110606307475),(1197,9076843046387410395302),(1198,1153060609606779061),(1199,8191286718314182787217),(1201,15089733919008555704326),(1202,463918594066292761),(1204,1139529467276443796),(1205,105015844151461),(1206,3416373),(1207,1121520016569286852),(1208,959370086871089305),(1209,1117016417612955807),(1210,11437445226701668032534),(1211,1139540463332327612),(1212,12581143367518601535526),(1213,3514709),(1214,9297843613625530097688),(1216,4612122915425703395350),(1217,11363433067675876753413),(1218,1130524467044843668),(1219,3383655),(1220,2941285),(1221,210013231210558),(1222,262472608284849956897687650308),(1223,31133566412668951580811305),(1224,13208332683068834242601),(1225,75264081897717705106325636),(1226,14094852755069543628822),(1227,17181941936),(1228,1607853794636169276),(1229,1391681012522254396),(1230,37783433282875301464145940),(1231,1603336999258103813),(1232,13134545706773861802025),(1233,118757524570245),(1234,67707742001203571594543246),(1235,9076816018191838306482),(1236,1112510068535361684),(1237,139104932782233),(1238,136901010202787),(1239,1153058410315030681),(1241,3137879),(1242,3579091739247529984008),(1243,932332543772033160),(1244,3579091732649788833800),(1245,4501428926438655279142),(1246,83572547723273),(1247,846764151053377676),(1248,15570641059),(1249,16712122600),(1250,16712122597),(1251,37783433305410893599178784),(1252,1387141674270367780),(1253,51509734994936261081140763764432666646),(1255,77380439978843247753199768),(1256,1153058409375506585),(1257,2793801),(1258,139102919516319),(1260,1396149973036736550),(1261,1724931989905834064),(1262,105015642619928),(1263,1261089810957910024),(1264,3514711),(1265,3579091727149680435208),(1266,1153045214162231501),(1267,31133566489226846711226409),(1268,13134568224770857803817),(1269,140754468831445),(1271,140749300031549),(1273,37783433305411993916112928),(1274,1153058409375523029),(1275,28412966863738020437475350),(1276,28412966809694825110355993),(1277,3514697),(1278,1477224662940590105),(1279,140749300842655),(1280,140754133197016),(1281,9076770979996205965462),(1282,1531279404817883156),(1284,1585381974309830688),(1285,1116980129031184438),(1286,4706086072895540253909463344054357),(1287,30527332525343723378384916),(1290,1153060608197230779),(1293,14647106643980540108804),(1294,12101528030948404568089),(1298,15385147574503101579341),(1299,27808430103891370167140360),(1300,103366375415972),(1302,210019539697774),(1304,1711498158918287452),(1307,16711983287),(1309,3456759802610970293228846808983953707041439748),(1311,12618036868861837647879),(1312,129757943210147),(1313,11363577184513824161817),(1314,139103590449315),(1315,12752224401),(1317,29319845686869884097691656),(1318,990909030104408197),(1319,9076784491345179041942),(1321,103366375375007),(1323,121510330744965),(1324,31133566403653505653219348),(1325,1261030437799796756),(1326,1265559329550417942),(1328,170158797070203461017491916287379673071620),(1329,69219231389185426411004063),(1330,37782510923167362886049817),(1333,71939646596769812619509894),(1334,986407079945846932),(1335,29319919473851127208026134),(1336,1540287703248216083),(1338,8560320698775009263749),(1340,1261030437799796758),(1341,10330415389651463372805),(1342,10920927384338228887560),(1343,12617908287),(1345,136904768676053),(1347,936845491127328910),(1348,10920927384338228887577),(1349,7748434239112925577363),(1350,1612356293946564646),(1353,136904768675993),(1357,15975159621249294188566),(1361,12685000866),(1363,972895731307806868),(1364,881516073602648977986883854404),(1365,1337586683192967176),(1372,126037453485803870320500804),(1378,187472101801992),(1379,16711950551),(1381,1117010917370028164),(1384,33551491928950896100589612),(1386,2941239),(1387,3984951637364395507720),(1388,102266460979345),(1389,968378385771577497),(1390,9445868000404038820002),(1394,140749770719394),(1399,1153045214162247887),(1401,1153045214363582679),(1402,15237474527328594223145),(1403,1107986125592780823),(1409,1153024869572796561),(1412,1153049059767722065),(1414,16980041890),(1416,1040435979809603759),(1417,14942340134597927993410),(1419,14647012062339038109700),(1421,103366240837765),(1423,1153060609606852796),(1425,968391031027835033),(1426,124807187701924),(1441,990895283188695173),(1442,1612345298226176038),(1443,136904298922167),(1444,792725353370058887),(1446,1153018273174143135),(1451,1112507869511753861),(1455,1121520012542263444),(1457,12148162713),(1459,7932901679850289528979),(1460,118209647992979),(1462,136351925542928),(1463,14610298741271156064322),(1464,139104865722574),(1466,12483698850),(1469,1585320401255964704),(1470,29319919527918514005606420),(1471,13208332681418425950249),(1472,1333091880732491801),(1473,1121517267924459668),(1474,1117015317564457119),(1477,792728651904958600),(1478,633878496060294049465953886228),(1479,9076798001593969074199),(1481,135802303979684),(1482,208924121587772),(1484,8412706206641659805877),(1486,1711436584052031547),(1487,1139538264443338916),(1488,29319919473846178935898120),(1489,1117014218254229710),(1490,1117010915759415428),(1491,210014908588079),(1492,2040039),(1493,4462662491399139192998252698083336),(1496,1540287703248683030),(1498,112711754195080),(1499,9297978721614351212598),(1501,31133566489222998084861974),(1504,25636462686),(1505,972895729159970963),(1506,210013029621815),(1507,12148048020),(1509,990910129817288852),(1511,71939646596776409890603142),(1513,108312969494662),(1514,123314344747334449559617602),(1515,136353803935839),(1518,1720442134375030846),(1521,547235391754325861582219911303),(1522,932341890560434316),(1523,269902968788186869195566759980),(1529,1153024870982221999),(1530,17181409425),(1531,138555311210687),(1532,13208332681418425835527),(1534,74961370777932934717628548),(1537,140754200223897),(1539,31133566403654604560826376),(1540,968389929234120836),(1541,4501501003276764282912),(1542,990904630581035153),(1543,136905708314840),(1544,6493970066010503446663),(1545,1585320401456799761),(1547,1139547611433017560),(1549,1153060609606852828),(1550,972895729294188692),(1551,31133418946813199999303688),(1555,118757524668551),(1561,140754200477925),(1562,84122707042437),(1564,9076770979996407218326),(1567,1540287703718486038),(1572,56826646987983072070380302455355416580),(1573,1153024871183433873),(1575,26296571794562482562048004),(1577,855787295776981137),(1578,226504764604424),(1583,125906229543045),(1584,140752589668557),(1585,8228238736213790589068),(1588,1387141674270367764),(1589,136904567431384),(1590,136904768757913),(1592,990910679573217413),(1596,887312492832915590),(1599,136904768684215),(1601,126035018141776923609833493),(1602,17181311039),(1604,999917878961578119),(1605,1153045214564941969),(1606,8301967182757513912470),(1610,846773498512949407),(1617,1585320401323090000),(1619,139104932790487),(1622,2072745),(1624,7932955736241568268438),(1625,981901280825409620),(1627,120958427021460),(1628,1022438075987951764),(1632,74357461301979076927676551),(1634,136904768757975),(1635,69823657410009289765077124),(1637,262470492037476332793527459884),(1641,886464203846024866999950450725),(1644,4612172460519766794272),(1650,16980476124),(1651,119311306506264),(1652,981897982155882520),(1654,1121515609998917656),(1657,14020088513049064284205),(1658,74961665921338909469622420),(1661,16711876791),(1662,3800484194429417340950),(1663,549495783079452719),(1665,1860047126156558374),(1666,136349710721158),(1669,136904298537113),(1670,16712007863),(1673,71335183682455599869984942),(1681,11363649242107862130708),(1682,11363649243207575085076),(1684,9445746396616157954201),(1689,11437373172956055117849),(1692,119688268305299409180672066),(1695,10920927384338698674184),(1699,1639370194458083389),(1703,855784545655709831),(1704,195720251220053),(1706,8264952076524132671509),(1707,1035947774888738918),(1709,125909249401001),(1714,1603338098971279396),(1715,8412399899736201928725),(1719,860288145685758111),(1723,105015642783906),(1725,1108010315655078054),(1727,1139534412125585567),(1728,15100993698),(1735,1153025970829476002),(1738,1116993323573371012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676426 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a371c9d30885 0x11dc210444b81a6 0x11f45a346f18c8e 0x1cfe19f8b108e2b) (w 0x21823acc403010d 0x11a407d8a6f0cbe 0x77c459446980de 0x5ce0b987308cbf)) (q (w 0xb2e3c485cf0595 0x227a3c4c3411a9d 0x1e7e3da879383be 0x318a3d3c1df1105) (w 0x2c63084c3011e 0x77c3ae445b88b6 0x1f0e35a8b808f5f 0xb2e1b981ab0595))) (q (q (w 0x5a23e6ca5718e1 0x134c15f44998932 0x10b4239844c857f 0x1cc407b8bc6889b) (w 0x151e2a38c4889a7 0x15723e6c7cd0dcd 0x14422aec00b14ae 0x1f52306c4a30c1a)) (q (w 0x42a100c8a30402 0xa8416f82dd007e 0x194c33687d48217 0x29823f5c7ff05bf) (w 0x1fce16b80b9061e 0xf1437542c38586 0x2aa439843c58756 0x52c077826e8fff)))) (q (q (q (w 0x223c21683cb01d6 0x9be33687d281df 0x19b43e848138ca6 0x33406a87f2902b) (w 0x3562178a6c819b 0x1cc2167c2cf0e61 0xf5444240e981d2 0x4143e9481d8082)) (q (w 0x1676005859c905f 0x11162f484450a59 0xe8a296c0110b39 0x1628b8005042e) (w 0x19453d86bf0579 0x85e0c586f480cb 0xe8e36886870275 0x2472032c0cf00c9))) (q (q (w 0xb822cec10103aa 0x25b44738d23026a 0xa8453e86a10d3e 0x23a41a446bf80de) (w 0x1abc0fc8b1705c2 0x1bd615082d70172 0x1b4c33982c305c1 0x194c33642c38542)) (q (w 0x332c58b8904906f 0x1bec2c184250dee 0x2e430588310c46 0x24b438e86d305ae) (w 0xa8415e897b0ee2 0x1c1c339894d035e 0xaf625480d3140a 0x1a6237dc7fb1025))))) (q (q (q (q (w 0x19fc47382e104ca 0x406488eb0272 0xfa453540018542 0x92431241398b42) (w 0x191c2ff4249861e 0x1f1c3f2883684cb 0x191e56c88648bff 0x176420f824d0a61)) (q (w 0x107e5d48c330ace 0xcf2180c3010c35 0x45c0a343218642 0x14c614e878e867b) (w 0x1cc23c7c24912a1 0x332c1f747c790d2 0xc9404943ef91a6 0x1f961df86051076))) (q (q (w 0x2a1c053804b0fe1 0x6023f8c1e90116 0x20ec08f481382a6 0x2245e5884506fa) (w 0x3dc398411f94ae 0x200e401873081ef 0x1522158c2b10e61 0xc643e845498c9a)) (q (w 0x2a1c0bc845c8633 0x1cc20bcc9150522 0x6dc398432b8656 0x11765b18730836f) (w 0x1cc2166c2cd0e61 0x233439842d185a2 0x210646787309073 0x1cc218ac3150e61)))) (q (q (q (w 0xb4c39840f181e2 0xb5616a873085a7 0x1cc2079c0f30e61 0x37439840e181c2) (w 0x3b6076873081bb 0x1cc2156c2ad0e61 0x6f439842af855e 0x70e0e18730837b)) (q (w 0x71a0e2c1c50e61 0xaec0e441c78576 0xcbe19787308393 0x1cc2423c95d0e61) (w 0x2c6c39848679452 0x21b6591873090d3 0x1cc243ecb250e61 0x2ae4398489d96d2))) (q (q (w 0x23065cc87309153 0x1cc2003c0070e61 0x32dc398431f863e 0x232e63c87309193) (w 0x1cc2466cc5f0e61 0x19e4398487f90fe 0x233e5e187308cf3 0x1cc2468c9130e61)) (q (w 0x21dc39848e19726 0x23965e3873090ef 0x1cc2474c2bb1aa9 0x251439848f19292) (w 0xf961f2873091ef 0x1cc247cc9570e61 0x51439848fd921a 0x16e62dc8730828b)))))) (q (q (q (q (q (w 0x1cc2384c2bb0e11 0xaec035490d92e2 0x2ee15d80ba80d7 0x264a07cc0f90e61) (w 0x1144398490f8576 0x1f3e3e7873088a3 0x1cc2488c9590e61 0xcc39841a7834e)) (q (w 0x7d60fa87308067 0x1cc21ffc2bb07fd 0x15c39840bd817a 0x7860f0873080af) (w 0x1cc2215c42b0e61 0x174439845cd8b9a 0x7060e087308ba3 0x1cc2072c0e50e61))) (q (q (w 0x111439845ed8bda 0xaee15d841e888b 0x221a190c3210e61 0x28a20fc88d1752) (w 0x69416440a382fa 0x2f9c10689508593 0x9be3fd826e8e63 0xf6c3cd49138cae)) (q (w 0x15023cdc2a105c2 0x1c122a0c43f0b9e 0xe8c170491d866a 0x248e06789828747) (w 0x6944ec83350f35 0x1a9432d879b8352 0x249635e86c311ce 0x226a136c7fb04d9)))) (q (q (q (w 0x22523fdc89110c6 0x1992431c41f0082 0x118a406c1f9101a 0x2424471894b095a) (w 0x31ac404881c895b 0x120c40f864b182e 0x992404c88d1a16 0x1c62132c7090ace)) (q (w 0x202444084210c12 0x120c3258265110a 0x9964468d0b103e 0x120c13285b90c05) (w 0xb4a132c64b111a 0x10f41ef85e3078e 0xca4326894f163e 0x43e020810e8843))) (q (q (w 0x2e2a2dcc49f10ed 0x1826117879d16da 0x192e4968a051161 0xff64b6892d07f9) (w 0x162c18986d90e95 0x159632685648627 0x120c30185dd08b9 0x18ac410445d8caa)) (q (w 0x2ea444a845d1a16 0x1fec42786551126 0x31aa22ec89b09e6 0x117644d845d0906) (w 0x2b722c5c7351ac9 0x1bec44d46038ada 0xa3c417884e8c57 0x10c4217852c8db3))))) (q (q (q (q (w 0x7ce0f9895a885f 0x65c11b849d0161 0x242447184d9020a 0x73c0eb82668163) (w 0x137c02e8962832f 0x238c26c894080bb 0x41419c42679212 0x9ac21486df08be)) (q (w 0x29fc482426b9236 0x12762648c0c88bf 0x5c226fc5ff1059 0x3022296c08901e6) (w 0xe241cc846f0072 0xe662f9853908ae 0x17fe038811b0285 0x2a32085c0d30215))) (q (q (w 0xb4a12fcba704be 0xe41ae46df853e 0x21c41ef84988e13 0x10ee21d835c87bf) (w 0x10da24cc6210885 0x291448a859b0386 0xca429483550652 0x1176020845c886f)) (q (w 0x166e25e864f0635 0x1d2e408857f0fbd 0x226a2cdc59b08fa 0x209c3df47fb987e) (w 0x107a404c59b016e 0x20243cc845d04ca 0x35fc35c445d8b36 0x1bec4b284df0d73)))) (q (q (q (w 0x30422e859b0e2e 0x3ec29247178b36 0x1e6c4a648098666 0x1c5c413874e903b) (w 0x2ea441388948e2f 0x2454646481f8082 0x17842598327063a 0xc76272864f08de)) (q (w 0x19fc4b688e70a55 0xc7407d83490d02 0x1174069864f09be 0x17cc1cd87df1afe) (w 0x30440888b11172 0x166c38b841f103e 0x20446bf87de863b 0x166c44681df09be))) (q (q (w 0x9b2193c45d063a 0x20221cdc041104e 0xbe426686bb08ee 0x146c09982d709be) (w 0x1fdc20f87d11afe 0x193c18e83270736 0x291217cc45d0b36 0x355a18ec0090706)) (q (w 0x2da193c7911752 0x10420f826512ca 0x193c13784df07aa 0x26b449d86b8816f) (w 0x1d2c06042658532 0x2de05b826504df 0x99640885650fbd 0xcec65981df19d1))))))) (q (q (q (q (q (q (w 0xe6c659433b8832 0x1304287439b85f2 0x24ec26f833b0736 0x11dc22086f109ae) (w 0x193c05b879904ca 0x354445640b785f2 0x13041ee863485f3 0x10dc0e283828677)) (q (w 0x1fdc0fa439b8842 0x23420fac0b70fa2 0x7d60fa80b70c9e 0x11ba1eac0b711e1) (w 0x3cc3c883f5174a 0xcec28585d70bc2 0x131442381450cf2 0xca432787df09ce))) (q (q (w 0x2dc43f4145958e 0x51605b83d5028a 0xb5c05c880d0d61 0x1040a2826c8677) (w 0x162c381404183ea 0x27620a2ca0506e6 0xcdc47389090036 0x7d612b810e8037)) (q (w 0x2a9a08fc0f5023d 0x1e946c0426d804e 0x3f4080865887ab 0x10865db884c87bb) (w 0x19a21efc3df02e1 0x2aac32d4437880a 0x1bb4452444180de 0x21b432188ca88bb)))) (q (q (q (w 0x46c1e540f181e2 0x3c607884750797 0x52a110c22109bd 0x190c43444b381da) (w 0x229a259c4b30983 0x12ce31584b308f6 0x12cc23c84c10295 0x20120a5c62b01da)) (q (w 0x1f52259c479119e 0xca416744c1913a 0x12cc260875e898b 0xb3a0a5c62b0296) (w 0x6f426f44b38bce 0x18ac0c888a6837b 0x11e40748c268983 0x52e315814b0982))) (q (q (w 0x2392040c081100d 0xac416844c181d2 0x70619581c085a3 0xac606e82b10989) (w 0xf92195c1c50855 0xf9609987cf01d2 0x1f7a215c5ef1091 0xf96315842b07ca)) (q (w 0x25aa215cad516fd 0xd661ac8353055e 0x3a440885d10fbd 0xabc5ba834e898b) (w 0x204426280e9059e 0x1f7a262c6431162 0x18ac32188691036 0x46c43d40ed81da))))) (q (q (q (q (w 0xdcc1e2411b8222 0x137c26081a3078b 0x18ac078888d0b72 0x52c1f284c50a36) (w 0xa7464a44c18f3a 0x24f439987fe89cb 0x37404a887a89cf 0xec402d881b015a)) (q (w 0x22e401e83990812 0xf6315811b1022 0x15bc2e0818d1411 0x1a4c372803d0a72) (w 0x16042c183b90d56 0x18f426885a1094a 0xc0c0f0860b11a6 0x1bac05288bd0266))) (q (q (w 0x139c3b7871d1062 0x314c199898b0522 0x1de440884e5045e 0x146c2dc86431152) (w 0x22340a584c106e6 0xf9426280ed01e2 0x3a42ff403d8c56 0x130401e82b110f6)) (q (w 0x6443ef862b01da 0x23f4060403d8c56 0x1552052c03d08ae 0x12445c85590b66) (w 0x18fc0a184490096 0xccc3b0887b1162 0x32541a781c10386 0x2434157881916ea)))) (q (q (q (w 0xb5409988111222 0xf426c84b311ee 0x33d405288c50c16 0xf422b88a70ec2) (w 0x6dc14c8c94807b 0xc82052c2d50336 0xcac64a8b75034e 0xb540cd80a50382)) (q (w 0xb540cd856b007a 0x194c1ac403d8fbe 0xf616a803d059e 0x195c40c82af059d) (w 0x3a432182d5007a 0x1d603a84de807b 0x29615088bf09bd 0x204437866d0f95))) (q (q (w 0x37632981331752 0x342c10040e984ae 0x3a40998ba90102 0x2ea404082de81db) (w 0x8ea074c0e90266 0xffc47382c7123a 0x82c350869f12da 0x2d7c0a480c700b6)) (q (w 0x75c05280fb020e 0x120c16b81330606 0xf41508423048e 0x20433640f189be) (w 0x3a432a81331752 0x25e469c89068297 0xd5c0638333072a 0x3ec50d827d16be)))))) (q (q (q (q (q (w 0x75c052838f01e2 0xfb40a587d90fb6 0x108c5d481330606 0xf415080ed09be) (w 0x296074865501ba 0x53206ec1ab0789 0x2684130872f130e 0x130c20c8d2881d3)) (q (w 0x3c60c8862a81db 0x43c07840a5814a 0x26ac07780a5814a 0x16643f040ef88f6) (w 0x159c26f88b30e32 0x25544e8885d0c2e 0x1a7445d84810ca6 0x4cc5d48081007a))) (q (q (w 0x5360bb814b81de 0xbd412583d70625 0x1c644f382ab131e 0x221418c838f09be) (w 0x107c457884d1202 0x18ac0a58649029a 0x2ea4040803d01de 0x180a077c0a50266)) (q (w 0x18740998ba90102 0xcea0a5c65301de 0xc3435482050d6a 0x1d14083806700da) (w 0x26445dd873b0e32 0x16140d581d70542 0x146c0a584df0556 0x107c44480ef007a)))) (q (q (q (w 0x29407888af109a 0x92436e86228297 0x1da435e8581066a 0x2bd415d82e31376) (w 0x182c15081ff03ae 0x2045a6414d89b2 0xa643e881331752 0x220c0a684df1ab6)) (q (w 0x27142b385d918da 0x194c078814b110a 0x3bc01e81330606 0x294457884d083e) (w 0x3ac5ab86e6814b 0x159c4d785db0902 0x296052865313a2 0x14a077c29304b9))) (q (q (w 0xbbc28a8d770e7e 0x105448240538a92 0x52e2b4893081e3 0x133452c8137180d) (w 0x1c940b981ab0542 0x135c1a68386829b 0x5de1b2887b1752 0x25944038ba910f5)) (q (w 0x646396836509be 0x69e09280410ea1 0x15b42de417782ee 0x194404085ad0322) (w 0x5dc1b282331752 0xf641dd875110f6 0x1c5440841c187c2 0x20420e0c3650382))))) (q (q (q (q (w 0x6460c887ed146e 0x204099807f0436 0x29042d885bb179e 0xd940ce8bd306d6) (w 0x10740e0838502ee 0x70e2b3887a80ff 0x1fe0e0838500fe 0x27040bb819106c9)) (q (w 0xf320bbc1c306ca 0x143c28684970eb2 0x5dc3d2808108fe 0x195c1b2819d0386) (w 0x1fe0e0838500fe 0x159c0bbc1a10705 0xe1c1b2807f1022 0x15b4541407f80fe))) (q (q (w 0x53467d87ec8323 0x1d7c1b6819109be 0x2ea43ad847300fe 0xd943968811070e) (w 0x646052887a829b 0xd940a6819d8f4a 0x6760ce8364829b 0x1bac46c83310719)) (q (w 0xdb45d4875b143a 0x5341c3872506ca 0x24d20d0c87b033a 0x68426f8bd300b6) (w 0x304a0e0c3651022 0xa6c37780170e42 0xe141c783770762 0x15b40ce823306da)))) (q (q (q (w 0x2ea43ad81a109be 0x13640e083651022 0x1fe0a6807f0ebe 0x53603f817706c9) (w 0x1fc2b389c106c9 0x67651b807e82ef 0x1d444b28a830e59 0x159c0bb84df033a)) (q (w 0xd945d480810eb6 0x1fc2b3814d00fe 0x31c43883de80ff 0x20633584430616) (w 0x1caa03fc07f10f5 0xca45fa414d995a 0x208c36b41778c9a 0x160406380eb0eba))) (q (q (w 0x12d446889eb0b5e 0x193403f8a450e4a 0x137c3fb81a70ebe 0x1cac0a68177002e) (w 0x67c1658172829b 0x137c2fd887a82ef 0x43c0c8875d02ee 0x1fc5228725029a)) (q (w 0x53639581a70ebe 0x1cac0a6857f0f89 0x52e0a5890e82ef 0x77c0cec67b09bd) (w 0x52c39289ab0eba 0x1fc1b587910bde 0xf240bb85430e52 0x5341e183bd0e56)))))))) (q (q (q (q (q (q (q (w 0x209c0b9875e8297 0x300c3ae8729021e 0x17bc33d84df0c8a 0xef41e481770a86) (w 0x1cac0a5814d0786 0x13602680a2833f 0x1dda051c0130299 0x8e40ac414d89da)) (q (w 0x686225810e82b3 0x15720e0c317021d 0xeec3e441e181ea 0x81620d85308403) (w 0x191a119c711021d 0x15c444542398012 0x76e2d281da848f 0x2f9a12bc5731235))) (q (q (w 0x1864309427d8ae2 0x97e131825e8523 0x230a14dc345112d 0x187c64142b1876e) (w 0xc28989190ec6 0x1d043778cd309be 0x153c28d82f90e1e 0x2ec438588d91aca)) (q (w 0xe1b9810f0846 0x137a15dc56d09bd 0x6dc26f428d851a 0xa1614284de836f) (w 0x137a14bc29709bd 0x15a426f42998532 0xbd62af84de8597 0x137a17cc56309bd)))) (q (q (q (w 0x1f426f420f841e 0x1ee03d84de80fb 0x137a03cc07909bd 0x78c26f407380e6) (w 0x7960f284de83c7 0x137a0f3c1e709bd 0x7ac26f41ed83da 0x6e60dc84de83d7)) (q (w 0x137a0dfc1bf09bd 0x86426f42138426 0x87e10f84de8433 0x7ea10dc21b09bd) (w 0x7fc0e541fb83fe 0x71e0ff81c68397 0x2120e4c1ff0391 0x7fc041408583fe))) (q (q (w 0x7fe18e839a8107 0xfba000c0fd0001 0x67c43d43139782 0x2fcc0ff812c833f) (w 0x123411e85d708d6 0x69c2948a15163e 0xd9c3268329007a 0xf0c1e4854306d2)) (q (w 0x2f405183bd02ee 0x1fc2c6852f0ace 0x67c0a5872b06d6 0x2f60de85328147) (w 0x21ec096c5ef1385 0x9540e3414b8386 0x15520bbc52f0a66 0x262428c419f83d6))))) (q (q (q (q (w 0x2f20d3c513168a 0x9cc26c859f13f2 0x9343a881fd0ebe 0x181c2f8847d071e) (w 0x18741b5807f0c02 0xf0c1e483270146 0x73c5d4819b077a 0xaec541872d041e)) (q (w 0x66e43d865310f6 0x67a05ec2cb0179 0xaec636419f8bea 0x7f60c887ae8387) (w 0x7f60fe814b0e49 0x21620ffc56702ed 0x34c1b987630932 0xed2107c8d9125a))) (q (q (w 0x1cd402d87631612 0x1bac0d187030442 0xdcc1078145140a 0x28c25482990ca6) (w 0xaec0c8875d01a6 0x1d7a0a2cba90eb6 0x52c3928145198a 0x51643d81fd0576)) (q (w 0x51439482bb1505 0x75c35f844083fb 0x1c940d58cfb0ea2 0x1d6c06381fd03fe) (w 0x1fc5d48473095e 0x1ca40c8875d06d6 0xfc4074145828a 0x2a241068d3f1056)))) (q (q (q (w 0xba201fc06f0356 0x78c55141fd83d6 0xd0448582e9069e 0x21ea126c2d70252) (w 0x25bc43d4273828a 0x12fc40b831b085e 0xd5a18bc65700fe 0x11f443d43198532)) (q (w 0x1cdc4374317862e 0x118c3a880fb0be2 0xe3c0c8875d046e 0x8de26c8ba90eb6) (w 0x5c199829d06ad 0x1c6c3bf8c1311a6 0x136411b88e313c2 0x194c0c8875d0146))) (q (q (w 0x180200bc2730e5a 0x21ea11bc6530576 0x5e18b875f002e 0x34343a881990ef9) (w 0x1cb414c8653071e 0x1d7400b872904e6 0x2ea43ad82bb0322 0x7fc0ef8724862f)) (q (w 0x5c394887b062e 0x6443ae836b00fe 0xc57b825a802f 0x17c4619872506e6) (w 0x5c4b28751055a 0xe3c32881910eba 0xa0ffcba90eb6 0xc1c3928751020a)))))) (q (q (q (q (q (w 0x19440ff82bb017a 0x6443ae836b00fe 0x7fe5d4875b002e 0xaec63f81f50ea1) (w 0x115c0c884870ebe 0x31fa12dc1ff0872 0x1c343a887250ace 0x1d74243825b12ca)) (q (w 0x115c5d4875b0322 0x7fc3af84a90872 0x95410c41ff8146 0x16840e785bf0b3e) (w 0xa6432982e319fa 0xaec05e872509b2 0x28c30e836b00fe 0x4145d4875b002e))) (q (q (w 0x1d744b281910eba 0x1fe5d4875b0322 0x259405ec2bb0c0d 0x1fc3af847d0ca2) (w 0x2ea43ad81910eba 0x66a03fc1ff0e52 0xbac11a886703f6 0x17ac5fb861b0602)) (q (w 0x17c41c683690792 0x1ca403f8751055a 0x28c30e836b03fe 0x21ec5d481910eba) (w 0x17bc11b407f802e 0x21ec03f872d0147 0x1fc0a5872c8337 0x5cc563875e8297)))) (q (q (q (w 0x1fc396819b0296 0x5c0c8875d10f6 0x52e017898480ff 0x33c09d801d058d) (w 0x18541948552803b 0x66e2d189168323 0x7fe5d480a50f71 0x293212ac64d129d)) (q (w 0x10b441a425b885a 0x195c16585c685d7 0xc0620c858f0532 0x15f2143c287107d) (w 0x363a016c02d038e 0x32e40b3815f0612 0x195c6bb802d0a6a 0x204420c83e70122))) (q (q (w 0x1efc180896510b6 0xbac44d88b908fe 0x163c23e84bb06f6 0x2bc02280aa805b) (w 0xb41df8200808b 0x57e07a8d94805b 0x1fa013c0270105 0x30743ab811901b6)) (q (w 0x37c03f4119823a 0x32415282c681bf 0x5560aa87bc823b 0x59e264837b08a9) (w 0xbd428b81bf14e9 0xa96276895e837f 0x824125806d0d69 0x1c6410382ab04c2))))) (q (q (q (q (w 0x622103c1d70356 0xfda130c46703d2 0x10ac11d42eb8806 0x12e0258c3885eb) (w 0x12a015c02b04d9 0x84403f404b808e 0x6140c4814f02a2 0x9b605288a68423)) (q (w 0x87a184c07d0285 0xa8a18bc1eb05f2 0x1cc60842a3861a 0xe5c52e867c8637) (w 0x6bc290431d8206 0xc3c2c289990b0a 0xc8626c8a3e835f 0x265a193c3f50ee9))) (q (q (w 0x6dc110432b8532 0x7960f28049047a 0xcee17c81e712b5 0x21321a2c58119c9) (w 0x71a020c041024a 0x6f429b4125806a 0x197c3e041c78596 0x259442e434d911e)) (q (w 0x79410c43579176 0x44005807e83cb 0x3c00b400b802a 0x2a008c0130012) (w 0x11c457784e113ca 0x10a44918c48802b 0x2a1acc8c70ba6 0x2a1b2c4b109d2)))) (q (q (q (w 0x3b65778af301da 0xd9e0dc85910ed9 0x5c17980f508b5 0x2742ef85e70bca) (w 0x7c413d8279013e 0x4444c85270b56 0x5a008c3410bea 0xc2203dc07500f6)) (q (w 0xdb4040409d818e 0x2a040c4a9125a 0x1e4139409f8136 0x5940b0831b05fa) (w 0x58614b834f030e 0xb320b2c26d0f69 0x79c10f4187855e 0x1620f3c2f9050a))) (q (q (w 0xe840f68073024e 0x7ee13881fa80b3 0x9b60798b4305a5 0x5a138c2af134d) (w 0x23461a8ad91692 0x1a540da4273807a 0x8601083dd026e 0x1eaa027c04f03f5)) (q (w 0x22c0774137807a 0x7ee15087a2836b 0x2e7213cc03d0f6d 0x91c311427b861a) (w 0x5ee0bd8168859b 0xbce037852306b1 0x5a061c1270185 0x1cc03c816b029e))))))) (q (q (q (q (q (q (w 0xa5c5da84c9011a 0x1fc046831a802f 0x1fa184c11f0016 0x260098009001e) (w 0x3e0f480550749 0x183a009c0f51089 0xfa02ac22304fa 0x2cc5e5411d823a)) (q (w 0xcae326832a8447 0x27e5da809f0159 0x1592056c07d052e 0x105c00543698012) (w 0xdae14b8bb5013e 0x14da1bbc48f0d55 0x16440dc80ef10e2 0xe0e4bb8b9e86f7))) (q (q (w 0x1e521c3c151086d 0x1d9a1c6c78303be 0x105c04d829509da 0x8221cac0090252) (w 0x2c32030c06103b2 0x17e412341d98012 0x2b43ce43978f46 0x2eaa056c4090822)) (q (w 0xe663ce83470822 0x113a131c2630645 0x115c3df8ce701d6 0x45c3ef439b885a) (w 0xe960328b168743 0x35bc11e82b305d9 0x8043c842ed8012 0x211445842018a9a)))) (q (q (q (w 0xe433a807f1512 0x4fc06380c9021a 0x1a8c341806314f2 0x18e037887908ae) (w 0x4360d5815d0661 0x14ba0aec4ed14c5 0x306c2ef8b9f024a 0x49632285670b1a)) (q (w 0x177c3ee43318f26 0x165444f862d0ace 0xcc6322833103be 0x217445d898f1165) (w 0x4343108ad6876f 0x2ea442a86110a26 0x1e542088468821b 0x1d9423443bd8f6e))) (q (q (w 0x2ea41de8a5903fe 0x1b7445543bd8bde 0xa8c0fd8d230c76 0x1bcc37486731212) (w 0xa841de84fb075a 0x26f405c8ba9021a 0x263c428410d8c16 0xedc08688a1113e)) (q (w 0x13c40938c390712 0x27d41c282bb040a 0x12c67d8c0f0ca6 0x129c1b680c7028a) (w 0x10b42268b8318e2 0x13442f78ba9093e 0x436004886e8097 0x12c093c6531029))))) (q (q (q (q (w 0x2f2025c009194e 0x12a43cf41458ca6 0x303c0a2834d070b 0x17bc653804b0872) (w 0x221435d884c8097 0x1dac1da43ad883e 0x1f5c208837313d2 0x26f419983ad071a)) (q (w 0x13b4625835100a6 0x18c42c0800b0bc6 0xca467287e70322 0xa2411a84730bde) (w 0x242a4812505de 0x220a029c49f0c9a 0x67402987b50662 0x12c23985ef093e))) (q (q (w 0x2364477803e80a7 0x33c06486a90ce6 0x2e8453787270e3a 0x49a01fc4111826) (w 0x12a43f041278012 0xb7c0048837024e 0x12c23980530323 0x434210404b8012)) (q (w 0x220c3d88885048a 0x5142f78c0f083e 0x127c02587ad194e 0x5141a683850012) (w 0x1eb42f78ca7181e 0x14e004849f0096 0x914426833f11fd 0x1934676841f110a)))) (q (q (q (w 0xcb431842358512 0xf42144c0090652 0xb7e0048549122a 0x77c3dc80e90f55) (w 0x2ea414482df0fae 0x8d40ce8549024a 0x1524177819d024a 0x1eb42f784570c9a)) (q (w 0x24029849f0096 0x8d60eb892480a7 0x25443cd86cd1085 0x75c15082a3058e) (w 0xa260fd860b19fe 0x83e09f820f0d01 0x12c3d680530321 0x1ec2025c009093e))) (q (q (w 0xc3c4a8405392fa 0xb220c8cc690546 0xc9c23742c9861e 0xcb60c5839885df) (w 0x127c16fc2df0fbd 0x18640c243318096 0x24090814f128e 0x33040df807e830b)) (q (w 0x8b219fc42d0be6 0x258c0c886c50d0e 0x22e40ee8cff0323 0x21e41dc860b067e) (w 0x19b2116c2a1117a 0xc3c665433f8012 0x272a1a6c70111d6 0x25b447788e70492)))))) (q (q (q (q (q (w 0x200409e86810cfe 0x19458b834d0192 0x22c41a6c2a10c16 0x9340c2885b045a) (w 0x13dc26d8b6f0fbe 0x21e445e849f09a2 0x12a444684a30956 0x102c4908842845b)) (q (w 0xee40c886f686a3 0x182c0ee8cff06a2 0x2e9410841918542 0x8040df891509d6) (w 0x5820dfc00906ce 0x240c288d30666 0x23bc02a878e82c3 0x5843c087790ce6))) (q (q (w 0xa843058879117a 0x1fc0a9880a80ab 0xfa408f8309174a 0x146c14c818500aa) (w 0x182c0df88b919fe 0x163c20d87e280ab 0x1e7402a8b8502ba 0x6fc45c81910316)) (q (w 0x1563ef8879117a 0x4f20b0c34d0ded 0x43578801162e 0x242400d8249178a) (w 0x1c6c344867311de 0x102c28187270e3a 0x182c032819102c2 0x1e417e40018542)))) (q (q (q (w 0x19600487fd0112 0x53c4a3829102d5 0x18ba09ec00901c6 0x8141b58915170a) (w 0x1fc04a80730c12 0x1e740328ba5027a 0x15445880010316 0x2443c88bd0fbe)) (q (w 0x1e741a389e28003 0x1ce192816e80ab 0x442d824d0fbd 0xa6446288a7111a) (w 0x12ac24f8299045a 0x229c46284a90946 0x3304061800e8003 0x216c2fb87f50682))) (q (q (w 0xa8c164895107b6 0x1a0433f896d11ce 0x1bc01c8963027e 0xee4216801300fe) (w 0x30e0c288bd10f2 0x19cc46c80190239 0x1bcc375807f0d52 0x6244fe886100a2)) (q (w 0xd04094876f0712 0x58442d80630fea 0x10b443c88bd00de 0x30c45881ab0fbe) (w 0x13dc26d87df030a 0x12ac24f84d109ea 0x146254888d0946 0x1e1a061c5f31981))))) (q (q (q (q (w 0x7ec1448923066a 0x75c11a8cff1376 0x30a08ec2a10c16 0x5be216820109d6) (w 0xa1a0c8c6c90fe9 0x6fe004841b011a 0x2e140df832d0f39 0x47442d83410322)) (q (w 0x22f401c816f1172 0x4c5d2842d10f2 0x6140ae8bca823b 0x4c08e807f01c6) (w 0x29bc5c789b88027 0x47603781610816 0x1ff455186190bf9 0x62c35f879d039e))) (q (q (w 0x91445c85f3023a 0x22c42168879117a 0x2407a81ef0026 0x100412d8790823b) (w 0x1fd4182818902a6 0x47442d83410252 0xd040c8411d885a 0x30c45c824510b6)) (q (w 0x10b408e8ba500fe 0x223402880131162 0x127c25584a30952 0xdc0e68084823b) (w 0x5c455183250392 0x2407a808f06fa 0x1a40c5803e806f 0x1fc0df879d007f)))) (q (q (q (w 0x22f408e8b85006e 0x14400988b110f2 0x128c254888d0002 0x1efc19888c50956) (w 0x6025849f114e 0x179c5c283e30175 0x6140b585dd0bc6 0x22640a7815b018a)) (q (w 0x127c00080e30242 0x2314254888d085a 0x1f7c02588a70662 0x8141a340018096) (w 0x7a4237401380b6 0xdd425c40378306 0x1460048d808097 0x1a632b833f0fbd))) (q (q (w 0xa346bb40858002 0x21205dc00915ca 0x37a000c001158e 0x339c13a8c710796) (w 0x2312042c88d085a 0x212062c49f05be 0x115c45380c50952 0x2160008133093e)) (q (w 0x31623c865701d9 0x15ea042c001010a 0x21206fc7df0012 0xfea000c001014a) (w 0x6245d2808900f2 0xbb2042c2970136 0x934094828d050a 0x38e42d87df0bee))))))))) (q (q (q (q (q (q (q (q (w 0x3b65d2813d00fd 0x266c63440f580ca 0xa841d288ea823b 0x132425b800a8243) (w 0x2c5c00f892a82b7 0x1abc5be88ed1626 0x474186830f0d62 0x134304401f8c16)) (q (w 0x2e145fe846700f2 0x136004879d122a 0x1e741a384111495 0x12dc04a80f482bb) (w 0x2e14042800b0c5e 0x13240df80f482c3 0x14dc22380f4830b 0x119c16585910372))) (q (q (w 0x22c07d88b10636 0x245447581210fe2 0x6145c281610666 0xa6443c800102ba) (w 0x12dc07a41218012 0x2f9418d80f58016 0x6140b089150116 0xa64090818b0f3a)) (q (w 0x6cc47d41218012 0x2ff407d801901ae 0x2e14042800f08ce 0xb9c47a400f8002) (w 0x4c5898a27041e 0x574199800f079e 0x1a5c3588879003e 0x48444686630e8e)))) (q (q (q (w 0x22e467f830f0d5e 0x4305811d061a 0xa641a7400f917a 0x344c109825c803f) (w 0x134102841b0b2e 0x24543f8808b17ca 0x62c3ce801f0686 0xa64090848d001e)) (q (w 0x33fc18786af0616 0x182c08e830d1172 0x231400087bf114e 0x3e00488bd04ca) (w 0x1fa200fc18502c1 0x1e407d80af0812 0x2c17f88730112 0x13600485f3170a))) (q (q (w 0xdcc477801b0599 0x4fc51386810cfe 0x123402683cf0026 0xc3c1868299111a) (w 0x574203860b023a 0x1efc4538265118a 0x3d2026c00f0002 0x1640268085830a)) (q (w 0x1efc000815d080e 0x1b2a026c00f114e 0x16dc17085370c96 0x5f410d8355039e) (w 0x29c05783c70062 0x22403c816901f6 0x2c17f815310e6 0xbe42f98299170a))))) (q (q (q (q (w 0x101c02c8085111a 0x5fc1a740318012 0x234055807905fe 0x1234018841b040a) (w 0x1e742038059010a 0xa8414c804d0316 0x229c305811d0616 0x43df8265118a)) (q (w 0x1aba007c009001e 0x2dba018c30d061e 0xc44f989c7081e 0xa8467f81dd0d82) (w 0x2c5c018404d8c16 0x1a2400d883d014f 0x271c28287270e36 0x212057c60b0822))) (q (q (w 0x2bc3ce840700b2 0x22f4000804d1172 0x2f943c8405990f2 0x186448a86050116) (w 0x62c3ce8185003e 0x33c064888d00b2 0x1efc00780c701a6 0x9944628299114e)) (q (w 0x3e07187df0012 0xa8c311892b0e61 0x23bc35287270592 0x1a04342868912da) (w 0x128409f84d509b6 0x2c0a00fc60b00de 0x117c42d40598012 0x2e1426481be810b)))) (q (q (q (w 0xd0408f807f0322 0x10b444c83950252 0x40407e81ba81af 0x22f442d80850542) (w 0x216a042c7bf10f2 0x408e80e381ae 0x68c0da40f58c16 0xa841a782c7122a)) (q (w 0x35c004829d10b6 0x25b447786230b02 0x3d4185860b0002 0x8d41918a2c823b) (w 0x216c04283db069e 0x35c3df8879117a 0x1b2c38e87791062 0xc2c186830f023a))) (q (q (w 0x62c3ce829d01ea 0x21e445e860b003e 0x229c007874b118a 0x2163ef80010f7e) (w 0x5bc08f84b701d9 0x1a7a076c4070402 0x7e43578a890036 0x2fa07ac0c9019e)) (q (w 0x3d4112830d0506 0x167432e86c10d6e 0x1e7445c80ed1162 0xa84057804d05ee) (w 0x33c43c88bd0002 0x2314305806f0192 0x11ba057c0090afe 0x2e1400581890802)))))) (q (q (q (q (q (w 0xc2c03186050992 0x428289c70e3e 0x4a444c85f7085a 0x35c3ce406390b6) (w 0x216c1a080630822 0x231430580c7015e 0x82a031c0090afe 0x23bc352827b0d6a)) (q (w 0x25d467f86cb0d9e 0x182c15082f703ae 0x7e43b9827a815f 0x22c40d586bf0586) (w 0xbdc05788b901da 0x21e445e80010542 0x15fc462860b00de 0x1e7407180090f3a))) (q (q (w 0x33c031818b026a 0x21445387df0192 0x2312031c00f0f7e 0x69421e827d0c46) (w 0x172c2058a430346 0x124418585050ba6 0x23bc1fe8727087e 0xdb41b7896d125a)) (q (w 0x128451386810d12 0x1bc069887914b6 0x162042c1df1162 0x9f202cc64d0652) (w 0x20c406bc42506de 0x1c9c21f84430c46 0x1a04344892d11de 0x35c31140e38c16)))) (q (q (q (w 0x24b4477843f0886 0x544077823c81af 0x9c04181690052 0x2342c780450516) (w 0x2414e82050836 0x17cc527800a804f 0x245404587f117ca 0x9c5c28467069e)) (q (w 0xc2c071834901f6 0x1644628193061e 0x62c3ef879d053a 0x12340ef88b1010a) (w 0x229c00788790002 0x1efc031888d01a6 0x10c1d9400f8012 0x1ad435784110d82))) (q (q (w 0x83469f8a890c52 0x25b435286ef1056 0x6ac03786810d0a 0xc9c17584648053) (w 0x2c7c5b885d70bc2 0xca42c68529129e 0x173c68140438012 0xdd4371804a808b)) (q (w 0x17a40278cb08097 0x8f2027c1e90fea 0x2448a40598012 0x21600489fe80c7) (w 0x2b92071c0091545 0x242a240ed8012 0x4760048b4c81eb 0x331a08fc00916e9))))) (q (q (q (q (w 0x2464a41218012 0x576004857e8253 0xbfa0b0c0090af1 0x24019416f8012) (w 0x5f600485288067 0xa420bfc00903dd 0x2430c41858012 0x5e600481788323)) (q (w 0xc7a0d2c009106d 0x2410841b38012 0x6e60048526836b 0x9ca0ddc00903c9) (w 0x14442d40098012 0x3e034800e8393 0x6220e6c657067d 0x53c01b404f809e))) (q (q (w 0x1ea01bc117086a 0x176c08b881b1516 0x18c1a941898bba 0x214142828d01c6) (w 0x31c3848d0483bb 0x36c03d41e5917a 0x268a06dc149028e 0x36c088811b00f6)) (q (w 0x22c4165837a8223 0x2b4418585830252 0x189c13d862319e6 0x24243b889431316) (w 0xa6443c86fd12f6 0x247c418411b8c16 0x276c46941479086 0xdc3ce84d10822)))) (q (q (q (w 0x206c0c4807b00fa 0x11d4446811b03ca 0xcac462860b028e 0x46e00088b9001e) (w 0x13440a4c4110a3d 0x1ec03e80370f3a 0x24f40f2881b0312 0xd3c18586270ede)) (q (w 0x223414c811b0666 0x2314305814708ea 0x445c800f0656 0x44400740378fbe) (w 0xbba01bc0370223 0x2e143c885d70bc2 0x27540be858d163e 0x46e32683290fce))) (q (q (w 0xb0401880610875 0x23bc06b86a50c4e 0x18636586cf125a 0xeac16c80450dd1) (w 0x1b431c8b1306de 0xb9c47940458822 0x1b42088045136a 0x2e1410e40458c16)) (q (w 0x27cc26881b481af 0x30d41a7830b064a 0x1143ce818d053a 0x1ac4331868d0e8e) (w 0x8ec19983350452 0x3a417b8cff00c2 0x22f443c81d70542 0x231430581470266))))))) (q (q (q (q (q (q (w 0xc2c0a4417d86d2 0x47c004834f0f3a 0xacc15a84d1170a 0xd040688adb009e) (w 0x2314305817d10b6 0x22e4000811706d2 0x3c23a888d006e 0xcf43ef40098fbe)) (q (w 0xf3c2c4404f81d6 0x9842688b8519b2 0x1a343a38045031a 0xcd411486b10cc6) (w 0x51c030823b0666 0x231430582f719fe 0x21e400081170236 0x22c40eb8133117a))) (q (q (w 0xa84027888d01d2 0x46442d80371172 0x263ef800f0012 0xde0898c3510f5) (w 0x3c0628009114d 0x34140f6821e8013 0x2445c240458282 0x16405081690306)) (q (w 0x2d9c2f3833b01c6 0x10d40aa87df029e 0x50c03d807500fa 0x44414c80450be6) (w 0xe84007800905f2 0xf143ce4045801e 0x1e4445884070356 0x43f389d50236)))) (q (q (q (w 0x13e00781170012 0x1e0410182631285 0x1b3c36984db0d4a 0xb1c066810b1376) (w 0x188c2c085370346 0x23bc040862704f6 0x182c15082f712da 0x27641f5894280c3)) (q (w 0x145c03086cb0ef2 0x35a030c5390ab6 0x2c4c4794075822e 0x1ac403a83cf048e) (w 0x1841998337066a 0x104406e88b10a9a 0x22f443c845700da 0x3c45380090be6))) (q (q (w 0x11415082f7111a 0x18600088c50c16 0x30c0458d050f09 0x1d4219819100c6) (w 0x26fa03acb850f22 0x504145803701c6 0x1d45da841b011a 0x20608b8407053a)) (q (w 0x156c2a8884b01c5 0x18442d40a18a2e 0x1e7406e88b10142 0x11d4446804f0102) (w 0x229c004800f0002 0x13c4464081808a 0x2e8a027c00f073a 0x293c216839b1406))))) (q (q (q (q (w 0x38c0bd40a18be6 0x1c414580ab1a0a 0x4845da841b011a 0x101c14e807700ea) (w 0x1843ce4071822e 0x216c02780a100e2 0x2409980810232 0x3c08b8045114e)) (q (w 0x37c00440458fbe 0x82a004c00f008a 0x2632007c1d304be 0x27f427f84270726) (w 0x24b43778727087e 0xdbc34086850d12 0x12c0378a27027e 0xd742e78bf8808b))) (q (q (w 0x102c4968987087e 0x1141d386810cfe 0x1160378a27027e 0x2072025cac50885) (w 0x13e33986d303ae 0x29a030c10106b9 0x31a467f80af1246 0x182c03782a1046a)) (q (w 0x220c4748a0480e3 0x1de05d831880eb 0x75c38387450a81 0x3f437a4081809e) (w 0x16940fd82a31246 0x75c04082350746 0x236069806f0542 0x2e445680811109)))) (q (q (q (w 0x17bc4e240a185ae 0x2ae0d287d8814f 0x17bc0ce40af9752 0x2ec0d287e08177) (w 0x30e0d287d68177 0x2414c86530109 0x1f6c15e87d0818b 0x31454185130f42)) (q (w 0xaec05780bb0186 0x1f2a05dc009014e 0xa64329808501da 0x652042c0090176) (w 0x68c2c082190d36 0x1c0c39a8d650ec6 0x2284441807506e6 0x194c5418477113e))) (q (q (w 0xaec5d48299028a 0x2400080a7010a 0x8642ba822080eb 0x6c35287c2810b) (w 0x1af4361818b061a 0x6ac6928a0f133a 0x2ee150860b05ee 0x3ec4db83c10f2d)) (q (w 0xa4501802b005e 0x3243e686e7095e 0x1f6405d80c7019e 0x7fc45583f91176) (w 0x159c2f78ba9116a 0x11cc21682d70172 0x241fc88b28053 0x9141fc87c08177)))))) (q (q (q (q (q (w 0x2ee03a80090176 0x2e400f818b00e1 0x26dc3ca401f85ae 0x134015802f0316) (w 0x3243e686e7095e 0x1f5c491801f018e 0xa843db88ad046a 0x11cc21682d70172)) (q (w 0xc340ed8206803f 0xaac2b887190c16 0x401480bb003e 0x7e03a80090ace) (w 0x7fc45581df110d 0x168c03040299752 0x13c05083a30e0e 0x22b4442806f01a6))) (q (q (w 0xb5c05c82a10f6e 0x3a43d8402b83ae 0xae014802b048a 0x159c03a8001003e) (w 0x194c338401f8012 0x112026c009005f 0x21ac4428d67042e 0xcfc3e840458f6e)) (q (w 0x194c095804503be 0xe3414e80ec80c3 0x1843d887ab01ba 0x134022c029008a) (w 0x115c2b3801f0256 0x2432980750002 0x168c383835c803f 0xb5c05c8081009e)))) (q (q (q (w 0xa8403783a30202 0x29c015404d83ae 0x112015c65313ea 0x27d4015812b138a) (w 0x17bc0008457003e 0x7e004865300ea 0x52015c245113d 0xac3da40158ca6)) (q (w 0x33ec00a88a110a2 0x221200acba908e6 0x209c00688ad011a 0xb5c01582450172) (w 0x1e9c44f402b8052 0x13e028884c808b 0x13c0ef805110a5 0x159c00a802b008a))) (q (q (w 0x3a41ea87aa8057 0xac3da87b70f62 0x562b380150052 0x220c42888e90099) (w 0x135c51b88a11146 0x331402240299752 0xa632989f50052 0x5401482310f69)) (q (w 0x240008653003e 0x17244dd400180ea 0x294000401585ea 0x54402c40018012) (w 0x278400e85468013 0x1b2c368896d0d0e 0xa601685d4803f 0xae3ce818b00a9))))) (q (q (q (q (w 0x7429d84e31475 0xa841708bc50492 0x7649c88ef0c16 0xce41b583770db5) (w 0x4ec151805b00de 0x101404b8008808b 0xa544328d9510f6 0x20ea004c4170136)) (q (w 0xd3c3c88d95030a 0xdb450e801700ca 0x31c004815b08aa 0x7442d8899008a) (w 0x1e742d08333053a 0x147449c88d31086 0x1c6c3bf80e71826 0x1a2433988ef0dde))) (q (q (w 0x1c3c47189e10da6 0x122c3fd87130e16 0x22f443c84f309b2 0x574462860b0f7e) (w 0x5e000889b1172 0x25b42a589ef18d1 0x7609d86810cfe 0x1161dd841310e9)) (q (w 0x144c36981af1475 0x3c44588713066a 0x21d426883010ff6 0x195c45e88790c82) (w 0x25943058cff0542 0x32406780011136 0x52c15b404d8f7e 0x25cc3c887e51076)))) (q (q (q (w 0x74063804d0832 0x259414c838f068e 0x114000889b0f7e 0x72027c657097e) (w 0x107443a804d0026 0x259414c84bf009e 0x226c45c838f0f7e 0x72432b88c50002)) (q (w 0x4e0ae8017114e 0x5e41e82f11825 0xb844fb8429003d 0x39c2bb82490d32) (w 0x1da433f86bd0e36 0x14e424982f9095a 0xcdc26c860b0542 0x4e200ec78b066a))) (q (q (w 0x20a449c81cf05f2 0x1b4c3bf89f9098e 0x1c4c4f080390722 0x1acc0d886c10eaa) (w 0x1da435e82490d5e 0x7406780c9049e 0x13643c58337066a 0x216c15085390c16)) (q (w 0x23143df88bd10f2 0x76000889b00d6 0x7ac17c8d7b033d 0x1474135401f8bea) (w 0x1c9c15180e7132a 0x23bc471890904ce 0x1a0433f868912da 0xe2c00f806f0276)))))))) (q (q (q (q (q (q (w 0x136430585390712 0x16c0378316803f 0x118c38986890276 0x5c3ce829d003e) (w 0x23143df88bd10f2 0x444d84d900d6 0x1e2403c807e803f 0x13614e81eb062e)) (q (w 0xee441489b306bd 0xe4432e89630e9a 0x9ec191404f8716 0xebc27d840b19e6) (w 0x240ad845506da 0x1dfc28e89390b42 0x29e4027846313c2 0x1c6c073804d00de))) (q (q (w 0x93c3b4867f0dd2 0x1e7406380cf053a 0x136444c8017003e 0x1efc45e88790c16) (w 0x226c03588c50a72 0xd0400084f30916 0xa6a009c013003a 0x47c0bf804502be)) (q (w 0x400884bf053a 0x229a008c5f50cae 0x27ba009c013039a 0x34cc46f86570532) (w 0x1b4436288a70696 0x22f442d81f70d8e 0x226c08787bf01a6 0x34c097401d8002)))) (q (q (q (w 0x444d810f0f7e 0x10fc1d488d4803f 0x1a0433f892d11c6 0x229c32b83190692) (w 0x108c00e8341003e 0x226c009888d01a6 0xd3a009c7bf0002 0x39c179401d81c6)) (q (w 0x23bc47186ef0e4e 0x19fc342868912da 0x6fc43d401f8d02 0x1360ad81e10f22) (w 0x60404c815900b1 0x56c026815300e6 0xa7444c8009009b 0x1364171802b0b42))) (q (q (w 0x22e41c7815d118a 0x41442d834101f6 0x122c44d87bf0026 0xa6a015c00109e6) (w 0xa7408f8151080a 0x62c5d0404f8682 0x16a400440558822 0x13c44c8341009a)) (q (w 0x85441440098bea 0x24240b3874d01aa 0x22c438d80c70cba 0x136401f8c1300aa) (w 0x226c45e88790c16 0x1e743df806f0002 0x1ac46281fd0012 0x13cc245802b0a72))))) (q (q (q (q (w 0x216c1a0810301f6 0x226c3df8013020a 0x318410e40098002 0x66c1ac402b8cae) (w 0x1cbc33988e3130e 0x11842c085210e72 0x22c428385130356 0xf3c20c8817005a)) (q (w 0x11401584d112e6 0x21e445c838f097e 0x1efc000889b117a 0x195c18c80110cae) (w 0xd0407d8009114e 0x1efc009810510b6 0x1efa004c0011136 0x226c1c7810f14ca))) (q (q (w 0x1bfc28740118002 0x195c292846d0056 0x3ec45c8011114e 0x4c082885b0682) (w 0x1224446889b0f7e 0xc4a008c0010012 0x242418782b1081e 0x1bf41c58193125e)) (q (w 0x12a40d0823309b2 0xae087842301a6 0x229c32b804f0371 0x156c28b884b0056) (w 0x17d40fe81df1162 0x2444680110a72 0x3ec082885b0682 0x226c45e88790026)))) (q (q (q (w 0x28fa004c7bf0002 0x28ec33286d113c2 0x1da435e82490d62 0xa8406780c90162) (w 0xcd419b84d90c16 0x243ef40118f16 0x269420082a88013 0x2314000826e8027)) (q (w 0xb603287608057 0x332c37b858506f1 0x1dfc31288d31086 0x1c3c4f088ef0dde) (w 0x21e41c787fb0e16 0x444d84d9117a 0x38c5a1403f8c16 0x22e417c81e70442))) (q (q (w 0xb43ce8411007e 0x10e424f84a30956 0x50c08a885b0ec2 0xb6004829901d6) (w 0x1da447187fb049d 0x1d8400c802d0c4e 0x226c26c88790286 0x24075860b0002)) (q (w 0x5ac19288dc805b 0x53c218894708a6 0xfc24f8510807f 0x1ec03e879d0822) (w 0x226c26c80eb005a 0xb6004860b0002 0x12140fa8a0b01b5 0x444d802d111a)))))) (q (q (q (q (q (w 0xac3ef84f30012 0x18940738396805b 0x1163b486bd0e36 0x95c19184ab05ed) (w 0x99c15f846307e2 0xcdc19a804511c6 0x136150860b0a7e 0x132027c00117ad)) (q (w 0x45442d80558cde 0x260444680eb0286 0x444d800910f2 0x3152030c7df009e) (w 0x22e4032c38f0ff2 0x104408f801d03e2 0x73c21b879d02a2 0xd0444c82e9006e))) (q (q (w 0x3ac02a885b022a 0x2443c8981111a 0x226c027806100b6 0xac01687df0002) (w 0x251c03d81428057 0x1f7c19484cb01d6 0x231406080fb0012 0xfa016c02b0002)) (q (w 0x3ac0a1807b00fa 0x2424f84a9111a 0xb1404e879c807f 0x19cc39184fd0822) (w 0x182c31387730ee2 0x444d82a109b2 0x3ec004802d007e 0xa6400e402d8056)))) (q (q (q (w 0x216c1a082e903c6 0x1f7c01580fb005a 0xe3c0eb8014805b 0xa9c3bc40158542) (w 0x254434588d3016a 0x3152027c3b91996 0x1044036838f15ea 0x1d4c3bc882880ab)) (q (w 0x11641b186ad0df2 0x2f1412340618716 0x242400d81fb0c4a 0x1bac374867311de) (w 0xa8403083b30de6 0x148c027406b8c16 0x1b0c140827f0dde 0x1b403586d5017e))) (q (q (w 0x136402a84110c1a 0xcdc12b86e080d7 0x65c50d89bb0352 0x21e41f485a90dee) (w 0x226c26c82a1117a 0x1c645c860b0002 0x161c089a90009 0x1d4c35e89091051)) (q (w 0xe2c03086ad0daa 0x25440940618542 0x140bb807f0166 0x1f7c07d801300e2) (w 0x18400480eb09e6 0x21e445e84d90c16 0x444d81f5111a 0x22e42ad851710b6))))) (q (q (w 0x18942c2803a800b 0x6c3778773178a 0x1af436186731212 0x18400288b10daa) (w 0x136442d88bd10f2 0x1630580011136 0x5467f83350089 0x182c26c82a115ea)) (w 0x27245e287048027 0x1da436986731212 0xac6270ee6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,463926292795531286),(2,1520400217440752210262722229172734818189849819950858182679),(3,1026939476591665204),(4,16644243509),(5,14631420108),(6,138555177050236),(7,115465624975075979928346632),(8,170158797820741757707318491162363591598101),(9,309516143240260341882304241705),(10,1393962650317399082769947810234871814629244934),(11,436900842579345425),(14,12752126126),(15,3133424861849890146800422255752533452731523097),(16,49183464248426962298819205536252354581),(19,69218567184771892489887785),(20,1031448024021835924),(21,1116946037928796182),(22,1116946037928796200),(23,16711868629),(24,14610384314609596538926),(25,125906900672564),(27,74959267569855664762273937),(30,1253428),(31,614066319821464523258502488104),(32,139103322144852),(33,9445872512799826706647),(37,3394583759515912667144),(38,170158133085041979987236326952599069990934),(39,1393940870251992984733199174164426660298194967),(40,1843383),(41,9298113859840010592280),(42,31133418946813198321655825),(43,589330793846625478553500041268),(44,12483674284),(46,1012719580152844824450391343129),(47,46525130010744942251767831228198420505),(49,12819202207),(50,3800452665383265288200),(52,2031841),(53,1393940870750392630968948978418076811117387793),(59,17181368360),(63,9798992004),(65,684622468900487209),(66,70126183859674299409661992),(67,1071984270166769830),(79,8043717261627552309384),(81,16711868456),(82,2039961),(84,8412652158497456267406),(85,16711991398),(86,74961444312679606097944616),(87,2039910),(91,139103320858677),(92,1491011),(94,140754200231976),(96,139104865665236),(101,15089819494548301324294),(106,120411020501140),(108,25389877416324768745963524),(112,10000425012),(114,9298118361792853803060),(119,1062952877763625100),(121,10000310324),(122,17181368372),(123,14295408692),(124,1044961021926613044),(134,2039991),(135,8322211925),(142,140749300924575),(143,1523889),(145,170161456337580557861951482926797313744918),(146,76473745600619275146928169),(147,16711843924),(148,103365905580191),(150,16712007895),(152,31133049971380634846961686),(155,100059182432280),(158,8117526746574074568849),(162,16711876648),(166,972895730904850567),(173,14832804046),(174,16980287647),(176,127005875339414),(178,15033171992),(179,1031443076219510932),(183,8523395679932774604932),(185,8412152194057900466201),(186,8117427683325795033236),(188,990906280049893521),(191,120958158626964),(195,103366643712052),(200,12819341471),(204,17181311037),(210,2039967),(211,3800484190580992426020),(217,140748159852596),(218,8191210147224912838788),(219,95118829191208),(221,70124560519167615516966952),(222,125905154768936),(224,436896998315261972),(225,136904298405928),(226,125905155432500),(227,1062975419294580776),(229,1026915284114505769),(230,1843359),(236,2072759),(238,17181171752),(249,9076843046387410395271),(250,53332153114679),(255,16710942744),(268,1044931881714614312),(272,1044931881580167208),(273,69219120722232883017269396),(275,1531279404482338836),(276,1769972931565568044),(283,16712122408),(284,936850986806395013),(289,16644563127),(295,124825354434387697194942468),(296,140749300867231),(298,139103590645948),(299,33551455035463848864268334),(300,58488567378209363114481932416573603872),(307,1860047125753815062),(308,210015110283311),(310,990895284060987444),(312,9076816018191838306356),(315,1121496924475875478),(316,125351036878872),(318,32946918338680239438708780),(327,819741999438700567),(330,114360820310158),(332,1450024),(338,7933032301282249064593),(342,12282388532),(343,12550823988),(348,140754468946133),(349,16712015912),(357,15638241320),(359,103366039601204),(360,90169886793780),(361,846774597487591476),(362,103365100077108),(364,3394583760616229994504),(365,11437445242095434915881),(369,563010433473847383),(370,2951794321361308123144),(372,104465886920854),(385,548888),(387,140754200363191),(392,3910993503941745344556),(394,12685107252),(398,31133049957863237821300743),(400,12618036870511105089543),(401,4095636594410358423596),(405,2072616),(407,16980090932),(418,16980344941),(421,32039744336092707045056537),(424,4501469478079372582944),(427,76170812957718852141391897),(429,13209409044479287631951),(430,102762605791365006471888902),(432,10920675176161825038344),(434,77379554494590914934702239),(436,2072735),(440,1477236209624916038),(447,436896997912608790),(449,76473265998789108605354148),(451,7010605012959840354448),(469,1477234008655208465),(476,15053020595190753755202),(483,116561924366485),(489,12101501008251732697113),(493,1396146124611772457),(505,31133049971388881184170004),(514,932349587141902486),(527,14227914836),(544,31131869181592187378540564),(546,71637304380335269904613428),(552,70427898945374173921443892),(558,1896059428151828505),(585,262472607989607468980878123028),(586,129661795582611912733114394),(590,959379433189441681),(617,14295531572),(619,136904567431383),(622,32040039493021579400593414),(654,1720443783642538031),(657,1477234009930588168),(662,990895281846394932),(670,846784538363160590171068751897),(671,4612109404625277739030),(676,16980345005),(678,127008962699471),(683,465523892308108916353734754571998040612868),(688,3800421130838347161622),(702,14295687220),(713,1139536065151566037),(719,77380550686333686760472748),(723,1648378493358686254),(742,138546787024920),(758,127008962355252),(770,986405429000265876),(789,1753174),(793,1139535514053419196),(795,129757876101316),(801,1548340),(813,10920936392636995239961),(816,3910993502292410744876),(819,1842008532686258180),(823,3800452665381587591190),(825,3547445),(827,74961518311344329976963220),(836,3547417),(840,3318049),(850,3481897),(852,3547433),(854,14942340130748496445506),(856,1819512527466643500),(857,1842030525603495980),(864,1787965337157812228),(870,3137847),(873,3547447),(876,963870386418819095),(879,846766899831668787),(886,3449161),(887,3481929),(893,16711860310),(913,3514721),(935,16980574433),(944,1116980129031184516),(945,1603340847884836949),(950,129757876101284),(965,4612122915424159850521),(966,100067436838928),(968,136354073264332),(980,846779544954372236),(995,103366039478324),(1013,16711942240),(1015,1010196854899879905402200621122),(1017,2535563662182935433296210846433284),(1020,1860043277261791270),(1025,123709488275508),(1042,711652309847171095),(1044,14094960856854770204750),(1048,193520556802127),(1049,1139528367697477686),(1052,11610923060),(1054,1261061223655587857),(1056,1107989974219931700),(1071,1860043277261791294),(1072,2951794321361308139528),(1073,1139537163924963430),(1074,936845489248256133),(1076,103363288014900),(1086,124807187562548),(1100,117110270582931),(1102,118208171499572),(1108,126037453125510951858634804),(1115,139105000063189),(1120,8412706206641659805748),(1123,1540287703718486098),(1124,120956615032884),(1126,125906027847732),(1129,210015110283326),(1131,609123930057148818479163097175),(1132,3416421),(1133,28412966809682178847457288),(1136,135802303840308),(1137,3383639),(1139,3383607),(1143,3416445),(1148,12617670708),(1150,16980287540),(1153,1130524467246309524),(1155,1531274456680013844),(1156,3383679),(1161,15101247574),(1167,3137889),(1169,11363433067675876794373),(1172,26296424243129542303227924),(1173,1585335794821341216),(1174,3416405),(1177,4612122917624860950560),(1180,210015110414430),(1181,139104932864213),(1182,3449173),(1185,210015110414398),(1187,990909028627636371),(1189,15237433991081509568534),(1192,262470492037476332793191841836),(1202,463918594066292761),(1204,1139529467276443796),(1219,3383655),(1221,210013231210558),(1224,13208332683068834242601),(1231,1603336999258103813),(1245,4501428926438655279142),(1249,16712122600),(1255,77380439978843247753199768),(1262,105015642619928),(1263,1261089810957910024),(1264,3514711),(1266,1153045214162231501),(1271,140749300031549),(1273,37783433305411993916112928),(1277,3514697),(1278,1477224662940590105),(1280,140754133197016),(1286,4706086072895540253909463344054357),(1293,14647106643980540108804),(1298,15385147574503101579341),(1304,1711498158918287452),(1307,16711983287),(1315,12752224401),(1319,9076784491345179041942),(1321,103366375375007),(1336,1540287703248216083),(1338,8560320698775009263749),(1340,1261030437799796758),(1345,136904768676053),(1353,136904768675993),(1357,15975159621249294188566),(1379,16711950551),(1381,1117010917370028164),(1402,15237474527328594223145),(1417,14942340134597927993410),(1469,1585320401255964704),(1474,1117015317564457119),(1478,633878496060294049465953886228),(1482,208924121587772),(1487,1139538264443338916),(1490,1117010915759415428),(1492,2040039),(1514,123314344747334449559617602),(1518,1720442134375030846),(1521,547235391754325861582219911303),(1522,932341890560434316),(1530,17181409425),(1541,4501501003276764282912),(1543,136905708314840),(1551,31133418946813199999303688),(1575,26296571794562482562048004),(1589,136904567431384),(1602,17181311039),(1604,999917878961578119),(1605,1153045214564941969),(1617,1585320401323090000),(1637,262470492037476332793527459884),(1661,16711876791),(1662,3800484194429417340950),(1692,119688268305299409180672066),(1699,1639370194458083389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676426 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1ac3ce813d0009 0x4c16b88bd10f2 0x231424f84ab0946 0x3ec0fa888d06d2) (w 0x16000889b0fbe 0x19dc0e883e9009d 0x18c0c889bb047e 0x12ac07580050666)) (q (w 0x22f443c849f0946 0x231430584d90542 0x22343ef800906d2 0x54000889b03ea) (w 0x22f443c84d90c16 0xda44628109020e 0x16000889b0fbe 0x192009c1d91189))) (q (q (w 0x7c43ce88b90822 0xba400e8037039e 0x16c1a0889902fe 0x22343ef80eb0286) (w 0x4c26c849f0952 0x3ec016800510b6 0x444d80090056 0x8fc17d8228802b)) (q (w 0x58421484950e9a 0x1fe445c82570b4e 0xccc20782e9039e 0x24e41348ca31062) (w 0x1dc4484872311a6 0x182c00a86270ed2 0x22f443c84d90026 0x216c000889b01f6)))) (q (q (q (w 0x16015802d000a 0x1e4404787610369 0x332c1f484ef0cee 0x5c445e88790666) (w 0x102c01183ae8027 0x19c0d482c70716 0x1fcc33986ed12a2 0x41c3c0877b03a2)) (q (w 0x4c29f88d31376 0x21e424f84a30956 0x182c15084d9117a 0x3ac302830f061a) (w 0x7d4446830b0012 0x444d84f30fbe 0x1bb429188288027 0x328c38d871f1212))) (q (q (w 0x1364337806d0822 0xdfc1918c0a802b 0x1d543488015031a 0x14fc19b86b30d62) (w 0x182c26c88bd0cde 0x328c48f8828802b 0x6e26c841100aa 0x7628e86cd07b5)) (q (w 0xfa015c0630369 0x2b4651849f02ea 0x1c8c44680eb0c0a 0xd3c19988d30efe) (w 0x1418582990012 0x7d419588c509b2 0xb63ef80011136 0x216c14c8243069d))))) (q (q (q (q (w 0xb6002830b005a 0x1e7433b83e90035 0x251c0bf80370252 0x3ac1b488c50c16) (w 0x4a201bc1f5111a 0x1e7414e8be50116 0xdc0ad83e90036 0x5435980fb0eaa)) (q (w 0xc341878013003a 0x22341b488c50c16 0x4cc45e81f50fbe 0x226c002830b0012) (w 0x47a009c02d0002 0xba41a7829d070e 0x216c3ef8341022a 0x1418580090026))) (q (q (w 0x1403488a6800b 0x7fc0828854800b 0x2943dd40099752 0x5605287b08027) (w 0x307c499805d17a9 0x2943d0401b80de 0x1400086fa803b 0xde26d8350805b)) (q (w 0x21201dc9e506c9 0xfe128811d0456 0x6942eb82b90fc1 0x12022c005046e) (w 0x121c0a2404f834a 0x14329804480b7 0x14099800100b6 0x99c29e894a808b)))) (q (q (q (w 0x10202dc4d911c6 0x14022800d1276 0x1060578004801b 0x2e52022cc851251) (w 0x187402d80110ed2 0x66402287eb020a 0xc1c05c802d0082 0x4600282990576)) (q (w 0x44020c1a50f95 0x3400282bb060e 0x12006c0050ca6 0x140a2847d024e) (w 0x12fc01d85088023 0x36008800c8077 0x1f2a008c0d31719 0x4415d8ba9007e))) (q (q (w 0x1dc0168299000a 0x360028653001a 0x29e4067824f0cfd 0x22d442a80090926) (w 0x2e400680051752 0x492008c02d09b2 0x574426403f8a92 0xd5c00889650f96)) (q (w 0x340028ba9021e 0x7c00d4045805a 0x25941c7803710ae 0x34022860b0022) (w 0x4601684d90172 0x6e431815d0fb1 0x2594419815d0f95 0xa744f7401b8036)))))) (q (q (q (q (q (w 0x1e5c329878b009a 0x136405c88550012 0x4400d83570316 0x145d4802d0002) (w 0x28c42e14009801a 0x1bbc4fe840909f6 0x7e385870f11de 0x1dcc4fe84fb0c4d)) (q (w 0xb1436186730dde 0x217c35e8922808b 0xc3c01886610d82 0x174c09a8045061a) (w 0xc844638a7108c6 0x16842d28653003e 0xe3c17188570f1a 0xd5c305800912ca))) (q (q (w 0x4008818b0036 0x2e400680051752 0x2152004c02d09b2 0x145d488a1016e) (w 0x12f401f85928023 0x2594428883308fa 0xb400280010022 0x11f401d4011801a)) (q (w 0xd2c44387d90037 0x22d445088550ca2 0x145d4802d0012 0x11f4286401f801a) (w 0x218442684d10812 0xe3c037813111b6 0x34e2018c96510a2 0x238c4c3890706b6)))) (q (q (q (w 0x1a0433f86c1125a 0xfcc09f82e506ea 0x1b6400d884d01a6 0x401880ff0206) (w 0x215c1c7806f0172 0xb4006896510a2 0x1f2a000c0050ca6 0x103469c40318036)) (q (w 0x24b4377890713fa 0x1374463870b0e1e 0xdd4360868f031e 0x4c41f9831d01fe) (w 0xc4426842301a6 0x215c42886530002 0xd5c00f8965071e 0xb405c800d0022))) (q (q (w 0x600480051752 0x74000810d0009 0x72000c04f000a 0x1f62002c6530036) (w 0x7343e54009839a 0x4625587ee801b 0x6e302849d0015 0x9c200ec0010079)) (q (w 0xb4403f401f8002 0x864110804901ca 0x6f4165829901f2 0x6f4269402d8002) (w 0x447e40318002 0x190c07b84508077 0x2314239842d1506 0xfe00088fd0002))))) (q (q (q (q (w 0x25a445b844508a9 0x426580f7065e 0x426580f71206 0x74462874f0916) (w 0x28dc1ab4045807e 0x743e0802d1752 0x23f401f80450df6 0x68c169402d8002)) (q (w 0x190c00d403f853e 0xf43df401b8002 0x71453a403d8002 0x426940458002) (w 0x1640f9807e809b 0x88c0b6801f02ae 0x17b407b864302b6 0x153428b855b008a))) (q (q (w 0xa9200fc0010be6 0x127400d8be302f2 0xed43ce8409053a 0x8c4fd807f0756) (w 0x8406c86a70032 0x1bc16b80b90872 0x22740eb8803114e 0x3ec32180f70c0a)) (q (w 0x96200cc0010202 0x90419a8ccb09aa 0x3c105892b05ba 0x24243528727053e) (w 0x1a2416988e7130e 0x4fc0d1867f0d0a 0xb5c05c80370882 0x430581d700de)))) (q (q (q (w 0xa9414a8062801f 0x1e7400d809b082e 0x3ec00c800f0316 0x1f7c32180f7117a) (w 0x3e0008803114e 0x1a94170803f0cb5 0x75c33f868511ce 0x2e9401540198002)) (q (w 0x26c20b829510ca 0xa7424e801b170a 0x3c00c883d0f3a 0x200c45380f70fbe) (w 0x22e2007c0010c86 0xb428d800f003e 0x3e44d803d0062 0x20c024839f010d))) (q (q (w 0xa7420b809e8033 0x13643ef80170f3a 0x11400c801f820a 0x22e428b855b0b52) (w 0x354005803112ca 0x115c279848b02ce 0x3dc01e8133001e 0x16a400540198002)) (q (w 0x107464585c50936 0x23240b88093053a 0x156c02286570c86 0x259445c85170bda) (w 0x12fc018803d001e 0x3dc00c88a70052 0x42be400f8002 0x3c2be885a8033))))))) (q (q (q (q (q (q (w 0x17bc607400f8002 0x3c37d800f08e6 0x8e1c785608043 0x19c10480250761) (w 0x1402012c6e90d3e 0x199c3478011031a 0x168c38d80251436 0x1364171805515ea)) (q (w 0x41c08481d7071e 0x2e401680310046 0x3c0ff80130042 0x1f640d987968023) (w 0x259432984d9002e 0x4140078ba90062 0x4600080210022 0x594012c47d18d5))) (q (q (w 0x944504029801e 0x2ea4018802912ca 0x460088021001e 0x15f40088041001d) (w 0x18cc1e3400f8002 0x21a403f401185a6 0x124000864311f2 0xb2c14c82190442)) (q (w 0x17a010c001037a 0xcbc1c1402596f6 0x127c25488c50b1a 0xb2c0de800f111a) (w 0x21f450640298002 0x2234305864305aa 0xa416581bd001e 0x179c00840298002)))) (q (q (q (w 0x16341978b9f038e 0x6f41658029118a 0x2312008c001001e 0x223424f84a904aa) (w 0x351c3134029801e 0x1a04477802b8c46 0x22f40828122805b 0xb2018c0010c16)) (q (w 0x24ac58980250e92 0x96418860b0a02 0x332c0eb83610cb5 0x1aa448488d31052) (w 0x1d4c01587730ed2 0x1bc30586ad0e92 0x32242968082805b 0xb4247809f099e))) (q (q (w 0x146c27e8409081e 0x20c409984f3001e 0x4d454d402d8002 0xb6402586f30ba6) (w 0xde1b7806f07a6 0x18dc3b6803502dd 0x22e40eb8036806b 0x16042c38311006a)) (q (w 0x223445e86230c4e 0xd6000860b001e 0xdbc01a845d0edd 0xd7201ac00f111a) (w 0x71436f40378196 0x75403f89df05c2 0x24f401b80390202 0x1dcc3b786d30d12))))) (q (q (q (q (w 0x2c4c1dc87490056 0xb426a84f9006a 0x1e7414e8027170a 0x1bc41880250316) (w 0xc444d889d091a 0x13cc28d860b0fbe 0xa400888bd0266 0x3c44688c50c86)) (q (w 0xb6c45c40258002 0x168413e8057144a 0xc444c5894317ba 0x189c44d85810496) (w 0x146c30580310c46 0x23143218029117a 0x1c9c369800f111a 0x1c6c484871d11de))) (q (q (w 0xf442d8011004a 0x10a008c0010172 0x3c060864d091a 0xf409984f30022) (w 0x7d400780148023 0x442b38a930c56 0x18aa012c001026e 0x1eac2b381f5025a)) (q (w 0x3c01287b10022 0x418a8186804b 0x194c2f789ce804f 0x3c014c5671386) (w 0x94099801109e6 0x9600086428023 0x2102015c0011071 0x4167402d8002)))) (q (q (q (w 0xde00082d2806b 0xab201cc00101ed 0x4157403f8002 0x11600080f48087) (w 0x22a2024c0011139 0x4460404b8002 0x1e0008006809f 0x1f1a02ac00102e5)) (q (w 0x446640578002 0x16e0008c4e80b3 0xca02ec00111c1 0x42e640338002) (w 0x18600080e080bf 0x6da031c00101e5 0x40dd40658002 0x1ae000827880cf))) (q (q (w 0x9b2036c001026d 0x135c3df40018002 0x1be008801d0f6a 0x8c038c1cd1049) (w 0x743da806f0f66 0x1efa011c0110042 0x8c00e87b91752 0x3c01488a68047)) (q (w 0xa601181330022 0x1a2031c06300fd 0x244a037c02909ae 0xa4037802112ca) (w 0x122450040218046 0x1ce00786570266 0x840398ba90011 0x86011802900de)))))) (q (q (q (q (q (w 0x84008800d10a1 0x460128034801b 0x27cc063830b0069 0xfc26c81c10952) (w 0x86087860b001a 0x17dc01680591595 0x3401f889b0066 0x1e740128a468047)) (q (w 0x73445380210316 0xcc01187df007a 0x28dc007888d001a 0x15c0e5400d801a) (w 0x3e0068043004e 0xa64010c0250251 0x212011c04d00ca 0xe4008402780ca))) (q (q (w 0xa603080628023 0x16d4005809101dd 0x19c5d2814d149e 0x194015807f00ba) (w 0x774024848d045e 0x943ef80230042 0x229c02a8299003a 0x3400e87bf1136)) (q (w 0x42010c0a30017 0x8dc24380118bba 0x84005801d028a 0x8e017800a8043) (w 0x1fc04487a90471 0xd1402940298052 0x23640258763093e 0xdcc3c183ab0dd6)))) (q (q (q (w 0x1edc3dc865317ea 0x9400e8ba90f62 0x8c0068055001a 0x2a010c00b0042) (w 0x2e31580210fd6 0x27841b8899f0aad 0x1d0c374872f19fa 0x13644c88af503ae)) (q (w 0x216a010c38f0a26 0xec46240238032 0x11540b184048057 0x105c01480a9008e) (w 0x127404d8be5003e 0x5c3ce829d0036 0xe4302848b000e 0x14fc19987df004a))) (q (q (w 0x136422b803d020a 0x34015800b003a 0x43c44640078046 0xc200bc0070016) (w 0x3a00dc88d0952 0x294c14c811f0526 0x6c42d87df004a 0x2c0038017007a)) (q (w 0x7d401d8014800f 0x167c1158026801f 0x168c01082990576 0x3c02f82e30b42) (w 0x4c1818ba905ae 0x34329806b03fe 0x17c44ee88d6801f 0x1ac007806d007e))))) (q (q (q (q (w 0x3400e84d903fe 0x460088236801f 0x2ea400889650155 0x25940a24013801e) (w 0x7d40098487083e 0x1c007801d08ae 0x64020400f8016 0x121c67d80408027)) (q (w 0x3c0098457003a 0x229c003c00b000e 0x5944b28010801f 0x1c5d488a10016) (w 0x9dc3ea4011801e 0x2142009c03f01f6 0x3c3298011008a 0xc450400f800e))) (q (q (w 0x59408288a71752 0x1c0078883113e 0xa008c00d0016 0x229c5d488a10026) (w 0x227c005801110a2 0x34003800f1106 0x1c0e687d6800f 0x1a4003400b801a)) (q (w 0x1f4c0038ac7001f 0x72a008c007039a 0x17a4000803704a6 0xe40128171009e) (w 0x6003800d097e 0x1ec43d580710005 0x2ea4008800b0f72 0xc1c05e847d0386)))) (q (q (q (w 0x3c00386510576 0x1f4400187d8801b 0x11f45d4800b051e 0x194415d8307017a) (w 0x1c008800f001a 0x1a006c007039a 0x89a002c00f000a 0x1cf40d6892d00b6)) (q (w 0x544c88003034e 0x7fc03681d7000a 0x3400780110016 0x400640058172) (w 0x2ea44b280088003 0x440078007001a 0x73436c4009800a 0x2442688550006))) (w 0x2c00380050002 0x3c5d4801108ae 0x700a2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676426 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4001,(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R u101 Z1997 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R Z190 u100 100),Z4114,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1194,Z2265,Z3433⟩,⟨Z520,(R u85 Z1482 85),(R (R Z2458 u44 44) u64 64),Z3710⟩,⟨(R Z771 u80 80),Z1758,Z2753,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u92 92),Z2064,Z3178⟩,⟨⟨(R Z349 u69 69),Z4134,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1239 57),Z2330,Z3509⟩,⟨Z551,(R u96 (R u78 Z1538 78) 96),(R (R Z2563 u52 52) u58 58),Z3761⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,Z2806,(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R (R Z2141 u44 44) u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1305,Z2369,Z3566⟩,⟨Z606,(R u96 Z1585 96),(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨Z926,(R u101 Z1892 101),(R u120 Z2908 120),Z3938⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4082,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1131 21),(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨(R u78 Z491 78),(R (R Z1365 u28 28) u59 59),Z2409,Z3613⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1677 1) 37),(R u120 Z2678 120),Z3854⟩,⟨Z959,(R u101 Z1937 101),(R u121 Z2940 121),(R Z3979 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1013 u28 28) u52 52),Z2011,Z3105⟩,⟨⟨(R u78 Z284 78),Z4118,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u120 (R u96 Z1217 96) 120),(R Z2273 u100 100),Z3439⟩,⟨Z532,Z1496,(R Z2484 u80 80),Z3716⟩,⟨(R Z775 u80 80),Z1765,(R Z2776 u56 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),(R Z3183 u58 58)⟩,⟨⟨(R Z401 u80 80),Z4139,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1251 57),Z2341,Z3515⟩,⟨Z557,(R u96 (R u78 Z1542 78) 96),Z2580,Z3769⟩,⟨Z897,(R u36 Z1822 36),(R u120 Z2838 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z2156,(R u96 Z3303 96)⟩,⟨Z462,(R (R Z1314 u28 28) u58 58),(R u78 Z2373 78),Z3572⟩,⟨(R (R Z616 u80 80) u92 92),(R Z1605 u127 127),(R Z2620 u59 59),Z3816⟩,⟨Z931,(R u101 Z1898 101),(R u57 Z2923 57),(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,(R u21 Z1144 21),Z2219,Z3328⟩,⟨(R u78 Z497 78),(R Z1388 u92 92),Z2417,Z3652⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R u120 Z2686 120),Z3873⟩,⟨Z970,Z1958,(R u121 Z2944 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4012 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R u36 Z2029 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u78 Z293 78),Z4124,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u96 Z1222 96),(R u37 Z2278 37),Z3473⟩,⟨Z542,(R (R Z1521 u14 14) u32 32),Z2488,Z3722⟩,⟨Z830,(R u36 Z1774 36),(R u120 Z2792 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),(R u121 Z2100 121),(R Z3207 u122 122)⟩,⟨⟨(R u1 Z408 1),(R Z4145 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),Z2358,Z3524⟩,⟨Z564,(R u78 Z1546 78),(R Z2589 u122 122),Z3776⟩,⟨Z903,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2888 120),Z3929⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R Z2167 u122 122),(R u120 Z3307 120)⟩,⟨Z474,(R (R Z1338 u92 92) u122 122),Z2382,Z3578⟩,⟨(R u78 Z647 78),(R u96 (R Z1654 u92 92) 96),Z2642,Z3823⟩,⟨Z941,(R u37 Z1907 37),(R u57 Z2927 57),(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z172,Z4090,Z172,Z172⟩,(R u85 Z1167 85),Z2250,Z3337⟩,⟨Z501,(R Z1392 u92 92),(R Z2432 u127 127),Z3658⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z3878⟩,⟨Z980,(R u37 Z1970 37),(R u121 Z3029 121),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R Z1037 u92 92),(R u120 Z2051 120),(R u121 Z3150 121)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,(R u120 (R u96 Z1226 96) 120),(R u101 Z2311 101),Z3500⟩,⟨Z546,(R u96 Z1530 96),Z2537,Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,Z2796,Z3912⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u85 Z1069 85),Z2117,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z437 65),(R Z4151 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,(R u78 Z2365 78),Z3551⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1574 u15 15) u32 32),Z2594,Z3783⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u120 Z2900 120),Z3933⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,(R u85 Z1111 85),Z2185,Z3317⟩,⟨(R Z484 u14 14),Z1353,(R u63 Z2388 63),Z3604⟩,⟨(R u78 Z654 78),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2646,Z3833⟩,⟨Z946,(R u101 Z1932 101),(R u121 Z2936 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z179,(R Z4097 u60 60),Z179,Z179⟩,(R u85 Z1171 85),Z2256,Z3415⟩,⟨Z505,(R u21 Z1456 21),Z2444,Z3668⟩,⟨Z764,Z1737,(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨Z984,(R u101 Z1987 101),Z3083,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),(R u101 Z1998 101),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z191 u100 100),Z4115,(R Z191 u100 100),(R Z191 u100 100)⟩,(R (R Z1206 u32 32) u56 56),Z2268,Z3434⟩,⟨Z521,(R u85 Z1487 85),(R (R Z2460 u44 44) u64 64),Z3712⟩,⟨(R Z772 u80 80),(R Z1760 u100 100),Z2770,Z3895⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1046 21),(R u57 Z2067 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4135,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1242 57),Z2332,Z3510⟩,⟨Z554,(R u96 Z1539 96),(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨Z883,(R Z1813 u100 100),(R u63 Z2823 63),Z3920⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R (R Z2143 u44 44) u58 58),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),(R u78 Z2370 78),Z3568⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 Z1587 96),(R Z2617 u52 52),Z3791⟩,⟨Z927,(R u101 Z1894 101),(R u120 Z2909 120),(R Z3961 u15 15)⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨(R u78 Z492 78),(R (R Z1366 u28 28) u59 59),Z2412,Z3635⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1678 1) 37),(R u120 Z2680 120),Z3861⟩,⟨Z967,(R u101 Z1938 101),(R u121 Z2941 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1014 u28 28) u52 52),(R u36 Z2016 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u78 Z287 78),Z4119,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u120 Z1218 120),(R Z2274 u100 100),Z3449⟩,⟨(R Z534 u15 15),Z1500,(R Z2485 u80 80),Z3718⟩,⟨Z795,(R u36 Z1770 36),(R Z2777 u56 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),(R u57 Z2080 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z403 u80 80),Z4141,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1256,Z2343,Z3517⟩,⟨Z558,(R u78 Z1543 78),Z2583,Z3773⟩,⟨Z898,(R u36 Z1831 36),(R u120 Z2839 120),Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z2158,(R u120 Z3304 120)⟩,⟨Z463,Z1331,(R u78 Z2374 78),Z3574⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 Z1634 96),Z2626,Z3817⟩,⟨Z932,(R u101 Z1901 101),(R u57 Z2924 57),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4087,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1156 85),Z2220,Z3331⟩,⟨(R u78 Z498 78),(R Z1389 u92 92),Z2421,Z3653⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R u65 Z1704 65) 101),Z2688,Z3874⟩,⟨Z971,(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1031,(R u120 Z2045 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z296 u69 69),Z4125,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 (R u96 Z1223 96) 120),(R u37 Z2287 37),Z3475⟩,⟨Z543,(R (R Z1524 u14 14) u32 32),(R u57 Z2490 57),Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1775 36),(R u120 Z2793 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1274 121),(R u78 Z2359 78),Z3525⟩,⟨Z565,Z1553,(R Z2591 u122 122),Z3778⟩,⟨Z906,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2890 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R Z2168 u122 122),(R u120 (R u96 Z3308 96) 120)⟩,⟨Z475,(R Z1339 u122 122),Z2383,Z3579⟩,⟨(R u78 Z648 78),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2643,Z3824⟩,⟨Z943,(R u37 Z1908 37),(R u57 Z2928 57),(R Z3971 u15 15)⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,(R u85 Z1168 85),Z2252,Z3339⟩,⟨(R u78 Z502 78),Z1393,Z2435,Z3660⟩,⟨Z761,(R u36 Z1726 36),(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨Z981,(R u37 Z1972 37),(R u121 Z3039 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4020,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u120 Z2053 120),(R Z3155 u127 127)⟩,⟨⟨Z335,(R Z4130 u60 60),Z335,Z335⟩,(R u120 Z1227 120),(R u101 Z2317 101),Z3505⟩,⟨Z547,Z1533,Z2541,Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,Z2797,Z3913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1073 85),Z2135,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2366,Z3559⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1580 96),Z2607,Z3784⟩,⟨Z923,(R u101 Z1889 101),(R u120 Z2901 120),Z3934⟩⟩,⟨⟨⟨Z141,(R Z4062 u60 60),Z141,Z141⟩,(R u85 Z1112 85),Z2188,Z3318⟩,⟨(R u78 Z486 78),Z1358,(R u63 Z2390 63),Z3608⟩,⟨Z656,Z1659,(R u120 Z2674 120),Z3835⟩,⟨Z954,(R u101 Z1933 101),(R u121 Z2937 121),(R Z3975 u15 15)⟩⟩,⟨⟨⟨Z181,(R Z4098 u60 60),Z181,Z181⟩,Z1180,Z2259,Z3417⟩,⟨Z512,(R u21 Z1461 21),Z2450,Z3670⟩,⟨Z765,Z1755,(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨Z985,(R u101 Z1988 101),Z3086,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1999 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z192 u100 100),Z4116,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u96 Z1213 96),(R Z2270 u100 100),Z3436⟩,⟨Z522,(R u85 Z1488 85),(R (R Z2461 u44 44) u64 64),Z3713⟩,⟨(R Z773 u80 80),(R Z1761 u100 100),Z2771,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u57 Z2070 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R u57 Z1245 57),Z2335,Z3512⟩,⟨Z555,(R u96 (R u78 Z1540 78) 96),(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨Z894,(R Z1814 u100 100),(R u63 Z2824 63),Z3921⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4047 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),Z2152,(R u120 Z3301 120)⟩,⟨⟨Z455,(R Z4165 u60 60),Z455,Z455⟩,(R (R Z1311 u28 28) u58 58),(R u78 Z2371 78),Z3569⟩,⟨(R Z613 u80 80),Z1591,(R (R Z2618 u52 52) u59 59),Z3792⟩,⟨Z929,(R u101 Z1895 101),(R u120 Z2910 120),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4084,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1140 21),Z2217,Z3325⟩,⟨Z495,(R Z1367 u59 59),Z2413,Z3644⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1692 65) 101),Z2682,Z3866⟩,⟨Z968,(R u101 Z1940 101),(R u121 Z2942 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1015 u28 28) u52 52),(R u36 Z2018 36),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z288 78),(R Z4121 u60 60),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u96 Z1219 96),(R Z2275 u100 100),Z3470⟩,⟨(R Z538 u15 15),Z1507,(R Z2486 u80 80),Z3719⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1771 36),(R u120 Z2790 120),Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1061 85),(R u121 Z2093 121),(R Z3205 u122 122)⟩,⟨⟨(R Z404 u80 80),Z4142,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1265 121),Z2346,Z3519⟩,⟨Z559,Z1544,Z2586,Z3774⟩,⟨Z899,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2858 u127 127),Z3926⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R Z2164 u122 122),(R u120 (R u96 Z3305 96) 120)⟩,⟨Z469,(R (R Z1336 u92 92) u122 122),(R u78 Z2375 78),Z3575⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1641 96),Z2630,Z3820⟩,⟨Z934,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4088,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1157 85),Z2221,Z3333⟩,⟨Z499,(R Z1390 u92 92),Z2426,Z3654⟩,⟨(R (R u78 Z720 78) u80 80),Z1712,(R u120 Z2691 120),Z3875⟩,⟨Z972,(R u37 Z1960 37),(R u121 Z3027 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,Z2046,(R u121 Z3137 121)⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,(R u120 Z1224 120),Z2299,Z3488⟩,⟨Z544,(R u96 Z1527 96),Z2511,Z3735⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,(R u120 Z2794 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1277 121),Z2361,Z3545⟩,⟨Z566,(R u63 Z1566 63),(R Z2592 u122 122),Z3780⟩,⟨Z908,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2896 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R Z2169 u122 122),(R u96 Z3309 96)⟩,⟨Z479,(R (R Z1340 u92 92) u122 122),(R u63 Z2385 63),Z3591⟩,⟨(R u78 Z650 78),(R u96 (R Z1656 u80 80) 96),Z2644,Z3825⟩,⟨Z944,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z175,Z4093,Z175,Z175⟩,(R u85 Z1169 85),Z2253,Z3341⟩,⟨(R u78 Z503 78),(R u21 Z1449 21),Z2437,Z3663⟩,⟨Z762,(R u36 Z1727 36),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨Z982,(R u101 Z1985 101),(R u121 Z3040 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R u120 Z2057 120),Z3158⟩,⟨⟨Z343,Z4131,Z343,Z343⟩,(R u120 (R u96 Z1228 96) 120),Z2325,Z3506⟩,⟨Z548,(R u78 Z1536 78),Z2560,Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,Z2799,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4156 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1294,Z2367,Z3563⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 Z1582 96),Z2613,Z3786⟩,⟨Z924,(R u101 Z1890 101),(R u120 Z2906 120),Z3935⟩⟩,⟨⟨⟨Z149,Z4063,Z149,Z149⟩,Z1128,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨Z488,(R (R Z1363 u28 28) u59 59),(R u63 Z2394 63),Z3611⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2675,Z3839⟩,⟨Z956,(R u101 Z1934 101),(R u121 Z2938 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,Z1182,Z2261,Z3427⟩,⟨Z515,Z1470,(R (R Z2456 u44 44) u64 64),Z3707⟩,⟨Z767,Z1756,(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨Z988,(R u101 Z1995 101),Z3095,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1012 u52 52),Z2009,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z193 u100 100),Z4117,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u96 Z1216 96),(R Z2271 u100 100),Z3437⟩,⟨Z528,(R u85 Z1490 85),Z2475,Z3715⟩,⟨(R Z774 u80 80),(R Z1762 u100 100),Z2773,Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1057 21),(R u57 Z2074 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z400 u80 80),(R Z4138 u60 60),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1248 57),Z2340,Z3514⟩,⟨Z556,(R u96 Z1541 96),Z2579,Z3764⟩,⟨Z896,(R u36 Z1819 36),(R Z2829 u56 56),Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),Z2154,Z3302⟩,⟨Z459,(R (R Z1312 u28 28) u58 58),Z2372,Z3570⟩,⟨(R (R Z614 u80 80) u92 92),Z1596,(R (R Z2619 u52 52) u59 59),Z3810⟩,⟨Z930,(R u101 Z1896 101),(R u120 Z2911 120),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4085,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1142 21),Z2218,Z3327⟩,⟨(R u78 Z496 78),Z1378,Z2415,Z3645⟩,⟨(R u78 Z714 78),(R u101 (R u65 Z1698 65) 101),(R u120 Z2684 120),Z3868⟩,⟨Z969,Z1957,(R u121 Z2943 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,(R u36 Z2022 36),(R u57 Z3112 57)⟩,⟨⟨(R u78 Z291 78),Z4122,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1220,Z2276,Z3471⟩,⟨Z539,Z1518,(R Z2487 u80 80),Z3721⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1773 36),(R u120 Z2791 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨⟨(R Z405 u80 80),Z4143,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1268 121),Z2356,Z3521⟩,⟨Z560,(R u78 Z1545 78),(R Z2588 u122 122),Z3775⟩,⟨Z901,(R (R u36 Z1840 36) u44 44),(R u120 Z2887 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R Z2166 u122 122),(R u96 Z3306 96)⟩,⟨Z473,(R (R Z1337 u92 92) u122 122),Z2376,Z3577⟩,⟨(R u78 Z645 78),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2641,Z3821⟩,⟨Z936,Z1905,(R u57 Z2926 57),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4089,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1166 85),Z2222,Z3335⟩,⟨Z500,(R Z1391 u92 92),(R Z2429 u127 127),Z3656⟩,⟨(R (R u78 Z721 78) u80 80),(R u36 Z1723 36),(R Z2697 u100 100),Z3876⟩,⟨Z979,(R u37 Z1961 37),(R u121 Z3028 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1036 u92 92),(R u120 Z2047 120),(R u121 Z3138 121)⟩,⟨⟨Z332,Z4127,Z332,Z332⟩,(R u96 Z1225 96),(R u101 Z2304 101),Z3491⟩,⟨Z545,(R u96 (R u78 Z1529 78) 96),(R u121 Z2516 121),Z3739⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R u120 Z2795 120),Z3911⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,(R u85 Z1068 85),Z2112,(R u63 Z3227 63)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),(R u78 Z2362 78),Z3546⟩,⟨Z567,(R u63 Z1571 63),(R Z2593 u122 122),Z3782⟩,⟨Z920,(R u37 Z1879 37),(R u120 Z2899 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),Z2170,(R u120 (R u96 Z3310 96) 120)⟩,⟨(R Z480 u14 14),Z1341,Z2387,Z3598⟩,⟨(R u78 Z651 78),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2645,Z3830⟩,⟨Z945,(R u37 Z1911 37),(R u121 Z2935 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,(R u85 Z1170 85),Z2255,Z3412⟩,⟨(R u78 Z504 78),(R u21 Z1452 21),Z2439,Z3665⟩,⟨Z763,(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨Z983,(R u101 Z1986 101),(R u121 Z3041 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R Z2059 u100 100),Z3166⟩,⟨⟨Z346,Z4133,Z346,Z346⟩,Z1235,Z2329,Z3508⟩,⟨Z550,(R u96 Z1537 96),(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨(R u85 (R u65 Z873 65) 85),Z1810,Z2804,Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4157 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1296,(R u78 Z2368 78),Z3564⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1584 96),(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨Z925,(R u101 Z1891 101),(R u120 Z2907 120),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4081,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨Z489,(R (R Z1364 u28 28) u59 59),(R u63 Z2399 63),Z3612⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1672 1) 37),Z2677,Z3840⟩,⟨Z957,(R u101 Z1936 101),(R u121 Z2939 121),(R (R Z3978 u15 15) u60 60)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4100,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1188,Z2262,Z3432⟩,⟨Z516,(R u85 Z1475 85),(R Z2457 u44 44),Z3708⟩,⟨Z770,Z1757,(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨Z989,(R u101 Z1996 101),(R Z3099 u122 122),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
