import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2676080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 783718705347707014) (lf 120960574963860) (lf 2072701)) (node (lf 110510650499207) (lf 409622) (lf 123709890863261) (lf 3350935)) (node (lf 83417800140907063963435012) (lf 98531217785703672605851654) (lf 1062977070778040516) (lf 92369177608216)) (node (lf 120409073885339) (lf 15906611405) (lf 139104127590573) (lf 16912769148))) (node (node (node (lf 873787397950718084) (lf 138553766936676) (lf 873787397950718084) (lf 873787397950718084)) (lf 483375) (lf 1108007568553951382) (lf 141304224751841)) (node (lf 918828891648401540) (lf 483357) (lf 6510338079) (lf 3342667)) (node (lf 117110136348821) (lf 40136939708425) (lf 131407143297191) (lf 10940022812)) (node (lf 51679127093270) (lf 8781650092566125265038) (lf 17248936145) (lf 109963242962996))) (node (node (lf 13221798021) (lf 909359) (lf 16846151899) (lf 3211535)) (node (lf 936836693155217544) (lf 1728707) (lf 6510313552) (lf 3178861)) (node (lf 5838659603) (lf 1044949476249731208) (lf 128108608430249) (lf 1335326)) (node (lf 1859747) (lf 15101206733) (lf 67076786634802) (lf 15033172035))) (node (node (lf 1122313) (lf 12148170899) (lf 68725987057693) (lf 3211559)) (node (lf 7748434236364146507923) (lf 125907571875973) (lf 106993846205060452603936802) (lf 92368640737296)) (node (lf 88520954929301) (lf 1794243) (lf 1007723) (lf 12080930868)) (node (lf 6641602578041397330052) (lf 14295916691) (lf 141303956185273) (lf 123158724870216)))) (node (node (node (node (lf 548871) (lf 136353804124246) (lf 548871) (lf 548871)) (lf 22542605918217) (lf 1761367) (lf 141304224653533)) (node (lf 84122371432581) (lf 136901614280873) (lf 139103053717661) (lf 3260741)) (node (lf 117108257235091) (lf 113812943986823) (lf 1062977070777794724) (lf 109961363914776)) (node (lf 981886983818403986) (lf 6376005711) (lf 7449927759) (lf 109962437656616))) (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 1794139) (lf 3162371)) (node (lf 43432789811215) (lf 434205) (lf 6376054815) (lf 3342673)) (node (lf 7822230220957683957892) (lf 43985364631560) (lf 9076843046387410583718) (lf 13087506460)) (node (lf 123705863938201) (lf 53331750395977) (lf 1153052362330144976) (lf 125356405981236))) (node (node (lf 4764803079) (lf 16040452263) (lf 9224371956933029675162) (lf 3326229)) (node (lf 1812127763) (lf 55530505183301) (lf 141302345490593) (lf 3211631)) (node (lf 84023517438318590189256710) (lf 647235) (lf 136904835899593) (lf 1597470)) (node (lf 55528088969221) (lf 123709085524113) (lf 2023603) (lf 15435874371))) (node (node (lf 40134925950983) (lf 3557072917) (lf 105181121531399715726917660) (lf 3162411)) (node (lf 46730922074131) (lf 8412670172896167502018) (lf 59930162520133) (lf 116557896908816)) (node (lf 101715094462601) (lf 5436448837) (lf 2056427) (lf 13423108168)) (node (lf 3154452519) (lf 1744981) (lf 136905708339384) (lf 15772221512)))) (node (node (node (node (lf 1204357) (lf 15033262176) (lf 1204357) (lf 1204357)) (lf 101716168335497) (lf 47834259308566) (lf 139105000063196)) (node (lf 92919001391241) (lf 136351858458792) (lf 53332690034775) (lf 3227975)) (node (lf 86321931657349) (lf 127008023109831) (lf 61029808136231) (lf 125354526933016)) (node (lf 6241361941) (lf 7449862223) (lf 16040911055) (lf 125355600674856))) (node (node (node (lf 9463472261) (lf 16913358972) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 6376087635) (lf 3252619)) (node (lf 1187857) (lf 1423205655862738972) (lf 123710025162959) (lf 3293533)) (node (lf 47830433718291) (lf 128107132035271) (lf 136904835916005) (lf 123155772080156)) (node (lf 123156108116112) (lf 12396644407632502292496) (lf 140753462165712) (lf 136351522422836))) (node (node (lf 10134560903) (lf 335889) (lf 53332555816989) (lf 3293463)) (node (lf 10134659219) (lf 55531042086981) (lf 1153045214564942032) (lf 3342703)) (node (lf 117657945956498) (lf 12175328519692063703106) (lf 16712016041) (lf 15033171998)) (node (lf 10773348927598900822020) (lf 1728595) (lf 1859795) (lf 1597547))) (node (node (lf 40134925950981) (lf 101716973625493) (lf 123709890977949) (lf 3309867)) (node (lf 29139004497941) (lf 8412670172895966150788) (lf 59380406698052) (lf 126453501706256)) (node (lf 720660063086346376) (lf 7315497029) (lf 1639378441399517260) (lf 14362632278)) (node (lf 56627600613383) (lf 50583239802900) (lf 8389615707) (lf 123159530176596)))) (node (node (node (node (lf 1335431) (lf 126459138850916) (lf 1335431) (lf 1335431)) (lf 1044928033423917192) (lf 122609976533143) (lf 999518)) (node (lf 86321394720901) (lf 1007675) (lf 6510338135) (lf 3195211)) (node (lf 117108257235077) (lf 7896134315035445444742) (lf 60480052314150) (lf 136349643374616)) (node (lf 990879889489084564) (lf 14966972615) (lf 1076488969238724782) (lf 136350717116456))) (node (node (lf 11074117765) (lf 15906218125) (lf 14832853203) (lf 3326211)) (node (lf 88520417992841) (lf 680003) (lf 53332690051153) (lf 3318163)) (node (lf 1677910023) (lf 936859236700815496) (lf 15638257865) (lf 15771861020)) (node (lf 811043) (lf 123709085573265) (lf 1007667) (lf 14227767363))) (node (node (lf 11208417415) (lf 3557187603) (lf 68725987057749) (lf 3195173)) (node (lf 10403111059) (lf 117111747322053) (lf 1153045214564843680) (lf 83572547584016)) (node (lf 1677901844) (lf 1925325) (lf 1925227) (lf 1925150)) (node (lf 125906229469349) (lf 5839151123) (lf 16712130791) (lf 16912449603))) (node (node (lf 40134926082057) (lf 99517749035156) (lf 123709890928845) (lf 3309873)) (node (lf 46732801155093) (lf 56630687899719) (lf 130307497681093) (lf 85772107743256)) (node (lf 828750302635262088) (lf 15906513101) (lf 15906676909) (lf 15436374118)) (node (lf 88859811084653856798556166) (lf 121510330785989) (lf 16980599003) (lf 15772319828))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 1035923583082487970) (lf 117112082825364) (lf 68727732019293)) (node (lf 92919001325703) (lf 3355754518) (lf 139103322218653) (lf 3178821)) (node (lf 83418980840616371454885892) (lf 98531217821735768159698950) (lf 1062977070778040484) (lf 98966247473176)) (node (lf 102265051635858) (lf 15906480269) (lf 130307497500845) (lf 98967321215016))) (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 1342130966965370914) (lf 1108003719927611542) (lf 17249050849)) (node (lf 918828892453707908) (lf 1024059) (lf 6376087639) (lf 3178833)) (node (lf 117110136283269) (lf 44535120437257) (lf 9076870068535266394310) (lf 92369446043676)) (node (lf 51679127093262) (lf 1712209) (lf 17248919785) (lf 116560312827956))) (node (node (lf 1105927) (lf 3154436111) (lf 14967070875) (lf 3178773)) (node (lf 1543675923) (lf 1859779) (lf 123710025212113) (lf 3195245)) (node (lf 2080563207) (lf 647245) (lf 16712016101) (lf 11274616862)) (node (lf 1351717) (lf 123709085556881) (lf 2056439) (lf 15033983072))) (node (node (lf 13745036271623) (lf 12550824083) (lf 68725718556749) (lf 3227943)) (node (lf 1220629) (lf 125908377247941) (lf 15504023779) (lf 98965710602256)) (node (lf 101715094462613) (lf 1925339) (lf 1941739) (lf 548899)) (node (lf 8412490009117514285188) (lf 14698602707) (lf 140754200477928) (lf 125357748158536)))) (node (node (node (node (lf 548883) (lf 138552827412566) (lf 548883) (lf 548883)) (lf 2751782921) (lf 52232641372183) (lf 1153060609606910172)) (node (lf 92919001325701) (lf 136901614280857) (lf 139103053652125) (lf 3293509)) (node (lf 99516339626131) (lf 127008023060679) (lf 1892455) (lf 116558433779736)) (node (lf 119859250946194) (lf 7449747535) (lf 7449927727) (lf 116559507521576))) (node (node (node (lf 2483200005) (lf 16643981419) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 6376104027) (lf 3187075)) (node (lf 9961593105863934074886) (lf 1024053) (lf 6375989279) (lf 3227987)) (node (lf 1237015) (lf 43985364615176) (lf 9076870068535266164902) (lf 109961632350236)) (node (lf 123705863938193) (lf 53331750395921) (lf 140753462198504) (lf 126455917625396))) (node (node (lf 2617434119) (lf 385065) (lf 1810525) (lf 3211543)) (node (lf 3422740499) (lf 55531042054213) (lf 141302345474257) (lf 3244399)) (node (lf 118207768879251) (lf 745551) (lf 136904835899561) (lf 13422362654)) (node (lf 55528894275589) (lf 14027399313) (lf 2056419) (lf 15436636262))) (node (node (lf 13745036271621) (lf 29140413874196) (lf 105181121517887267174711324) (lf 3195179)) (node (lf 46731190509587) (lf 7822338331541218279556) (lf 59930162520101) (lf 117657408552976)) (node (lf 101715631349909) (lf 6241787981) (lf 1941613) (lf 14227767331)) (node (lf 56628003282983) (lf 51132995624981) (lf 140754200363192) (lf 136352864600136)))) (node (node (node (node (lf 1335429) (lf 15772418144) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 51682885550102) (lf 140754468831452)) (node (lf 110511187435657) (lf 136351858458776) (lf 6510338139) (lf 3293511)) (node (lf 99516339658901) (lf 118211393151111) (lf 60480052543558) (lf 126454038577176)) (node (lf 88521223397525) (lf 14027448519) (lf 16040911023) (lf 126455112319016))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 8255168603) (lf 3260675)) (node (lf 1140973577) (lf 1597507) (lf 123160269373646) (lf 3342685)) (node (lf 17044108140551) (lf 114912455614601) (lf 128108608659657) (lf 125354795368476)) (node (lf 303139) (lf 123709085573321) (lf 140753327947984) (lf 138550545711156))) (node (node (lf 11208302727) (lf 167128854757392) (lf 68725718605909) (lf 3326231)) (node (lf 10403094675) (lf 55531042021381) (lf 1013431976714698912) (lf 3252619)) (node (lf 117657945956486) (lf 1695949) (lf 15638012073) (lf 15301640222)) (node (lf 99517413531813) (lf 5839167571) (lf 1859763) (lf 1925315))) (node (node (lf 22541666230281) (lf 101167217918116) (lf 139103053766869) (lf 3326251)) (node (lf 46731190542357) (lf 1630279) (lf 59380406698020) (lf 15771762704)) (node (lf 828750302635278484) (lf 7315628109) (lf 13429788191944845590604) (lf 15033720928)) (node (lf 3154436103) (lf 46734747664404) (lf 8389615675) (lf 125358553464916)))) (node (node (node (node (lf 1597575) (lf 15301697636) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 135804653068439) (lf 901214)) (node (lf 95118293082253) (lf 12550824091) (lf 53332690001951) (lf 3244363)) (node (lf 117110136316053) (lf 8486430125394151096454) (lf 131407277777095) (lf 138548666662936)) (node (lf 990878240020267148) (lf 16040714439) (lf 16040960233) (lf 138549740404776))) (node (node (lf 13221601413) (lf 1433647) (lf 16846135515) (lf 3350935)) (node (lf 936828446616682632) (lf 811075) (lf 53332622934096) (lf 3228003)) (node (lf 47830433718279) (lf 8560226109437932765320) (lf 15638257833) (lf 136349911810076)) (node (lf 1351843) (lf 14027448465) (lf 811091) (lf 14228676692))) (node (node (lf 13355901063) (lf 483379) (lf 53332555767837) (lf 3227941)) (node (lf 12013723795) (lf 125907840344261) (lf 1153045214430625952) (lf 85771570872336)) (node (lf 13745371906056) (lf 1695939) (lf 893035) (lf 16643981342)) (node (lf 125905424130181) (lf 102157552558725185994768402) (lf 16712130775) (lf 16913031292))) (node (node (lf 79790579942186610048679940) (lf 101167217803412) (lf 139103322218709) (lf 3178813)) (node (lf 46731190509573) (lf 47833655336967) (lf 130307766132933) (lf 10200793112)) (node (lf 1269787) (lf 14832738501) (lf 16980484301) (lf 1335403)) (node (lf 96218610196615) (lf 121510330785941) (lf 16980598971) (lf 136353669906516))))) (node (node (node (node (node (lf 548869) (lf 14362173526) (lf 548869) (lf 548869)) (lf 1384489) (lf 990909030104334484) (lf 8389501021)) (node (lf 110511187370119) (lf 311318) (lf 139103053717709) (lf 3195205)) (node (lf 86321931657363) (lf 118211393167559) (lf 1044961022799544484) (lf 10201096216)) (node (lf 119857237680274) (lf 1695823) (lf 9298226494919463764140) (lf 11274838056))) (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 1108007568553853078) (lf 17249018081)) (node (lf 1171471) (lf 3959857181) (lf 6376087583) (lf 3211601)) (node (lf 6641530511650192507012) (lf 43985364631620) (lf 9076870068535266394278) (lf 98966515908636)) (node (lf 51679127060494) (lf 53331750412361) (lf 17248919761) (lf 117659824472116))) (node (node (lf 1543577607) (lf 7449468967) (lf 14698569883) (lf 3277077)) (node (lf 3422724115) (lf 1613893) (lf 123710025212065) (lf 3309933)) (node (lf 5838725143) (lf 630851) (lf 15638241481) (lf 12080021534)) (node (lf 29139809902597) (lf 14027432081) (lf 2023651) (lf 15301640259))) (node (node (lf 22541666164743) (lf 837768498751226002) (lf 51132995575837) (lf 3309863)) (node (lf 15944596496403) (lf 125907840311429) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 88520954929289) (lf 1053962173398220994) (lf 1958123) (lf 1335363)) (node (lf 8412526040113556504708) (lf 14430134419) (lf 1153058410315186360) (lf 126457259802696)))) (node (node (node (node (lf 9518817198302440767492) (lf 125359358771296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751766537) (lf 51682885648454) (lf 140754468946156)) (node (lf 110511187370117) (lf 136901614182553) (lf 9298167940976811278492) (lf 3342661)) (node (lf 117108525670547) (lf 118210990497927) (lf 61029808365639) (lf 117657945423896)) (node (lf 1286173) (lf 6375989319) (lf 7449731119) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 16644923512) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 6241869907) (lf 3195139)) (node (lf 113809185431687) (lf 1024029) (lf 105784551419033653416149022) (lf 3178845)) (node (lf 17044108140563) (lf 114912455614661) (lf 9076870067985174806694) (lf 116558702215196)) (node (lf 123705863905425) (lf 53331750363153) (lf 130857723298000) (lf 12080472116))) (node (node (lf 4764917767) (lf 3154452497) (lf 53332555817045) (lf 3227927)) (node (lf 5570224147) (lf 46734143692805) (lf 123709890896033) (lf 3285391)) (node (lf 118207768879239) (lf 876623) (lf 128108474212521) (lf 14227767326)) (node (lf 10773132748219717271556) (lf 15101206673) (lf 2056403) (lf 876611))) (node (node (lf 22541666164741) (lf 101716973740197) (lf 123709890978005) (lf 3244331)) (node (lf 46732801122323) (lf 8412634141899923931268) (lf 55531981545509) (lf 123154966773776)) (node (lf 101715631349897) (lf 7315529805) (lf 68726792429645) (lf 14228414548)) (node (lf 2751782919) (lf 51132995510293) (lf 2056315) (lf 138551887888456)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (lf 828755251310133384) (lf 122609976631495) (lf 8188182622)) (node (lf 110512261243017) (lf 136351858360472) (lf 53332690034719) (lf 3342663)) (node (lf 117108525703317) (lf 127007486173319) (lf 60480052543526) (lf 10201423896)) (node (lf 88521223397517) (lf 14966989007) (lf 16040714415) (lf 11275165736))) (node (node (lf 11074084997) (lf 11611185293) (lf 6376087579) (lf 3293443)) (node (lf 5435957263) (lf 565315) (lf 122610177982670) (lf 3211615)) (node (lf 2080579607) (lf 128106595131529) (lf 128108608659625) (lf 126454307012636)) (node (lf 319523) (lf 14027448521) (lf 1007715) (lf 13422362691))) (node (node (lf 13355786375) (lf 1466419) (lf 51133398294557) (lf 3293467)) (node (lf 12013707411) (lf 97926090784102505085681668) (lf 1153045214564941984) (lf 3187075)) (node (lf 1253401) (lf 1679555) (lf 136904835670185) (lf 15435874334)) (node (lf 125905692598437) (lf 6107603027) (lf 1728691) (lf 16643981379))) (node (node (lf 40133852274697) (lf 101167217918100) (lf 121510733455517) (lf 3178801)) (node (lf 29138736029701) (lf 47834058006599) (lf 55531914428452) (lf 136349106503696)) (node (lf 828746454143238280) (lf 14027432133) (lf 16980484325) (lf 15301640227)) (node (lf 6912598055) (lf 414377900465750036) (lf 1007707) (lf 126458065109076)))) (node (node (node (node (lf 1335443) (lf 15772450916) (lf 1335443) (lf 1335443)) (lf 1044936279962468488) (lf 1108007568553951430) (lf 8188182622)) (node (lf 112710479126669) (lf 16845856923) (lf 6510338127) (lf 3260747)) (node (lf 99516339626117) (lf 8486466157489704943750) (lf 128108608413863) (lf 10469228572)) (node (lf 990879889489035404) (lf 16040845519) (lf 17248936173) (lf 12080144436))) (node (node (lf 11074183301) (lf 385063) (lf 14832853147) (lf 3178761)) (node (lf 936836693155233932) (lf 1614019) (lf 6510329948) (lf 3309923)) (node (lf 5838675991) (lf 1044945627757707400) (lf 136904835915977) (lf 138548935098396)) (node (lf 1368227) (lf 123709085556937) (lf 811059) (lf 14362001475))) (node (node (lf 13356032135) (lf 417811) (lf 68725987057741) (lf 3309861)) (node (lf 12013756563) (lf 125908377215173) (lf 1859683) (lf 9663922192)) (node (lf 1677901832) (lf 1794255) (lf 909419) (lf 16912449566)) (node (lf 125906229502117) (lf 14430150867) (lf 16577781975) (lf 116561655005256))) (node (node (lf 79791760533807327459983364) (lf 3422871575) (lf 123709890928797) (lf 3277117)) (node (lf 46732801187861) (lf 56629748359175) (lf 128108474179749) (lf 10200834072)) (node (lf 10404369013426366930962) (lf 15906480325) (lf 16980484269) (lf 1925283)) (node (lf 127005338443943) (lf 121510330671253) (lf 16846119099) (lf 138552693194836))))) (node (node (node (node (node (lf 155655) (lf 15772336214) (lf 155655) (lf 155655)) (lf 2751782949) (lf 120960574849172) (lf 68727664902236)) (node (lf 110512261111943) (lf 101716973658265) (lf 121510330736797) (lf 3227973)) (node (lf 99516071190675) (lf 127007486189767) (lf 1062975421309026468) (lf 13087473688)) (node (lf 119859250954395) (lf 5436465223) (lf 1957999) (lf 13087604776))) (node (node (node (lf 2483101701) (lf 136354877866086) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 9076798001593970114710) (lf 141304157634784)) (node (lf 17043571204103) (lf 8389091381) (lf 6376054863) (lf 3293521)) (node (lf 7822122132367603810436) (lf 40136872591368) (lf 8781695141208057757862) (lf 10469531676)) (node (lf 88521223381137) (lf 53331750412305) (lf 17248886993) (lf 123157382692916))) (node (node (lf 2617319431) (lf 11745419407) (lf 16846119067) (lf 3293461)) (node (lf 5570207763) (lf 46734412161093) (lf 123710025113761) (lf 3342701)) (node (lf 5838659591) (lf 876621) (lf 15638241449) (lf 548894)) (node (lf 55528894308389) (lf 15101206729) (lf 2023635) (lf 15302418532))) (node (node (lf 40133852209159) (lf 1482805) (lf 68725718556701) (lf 3326247)) (node (lf 29138736029715) (lf 125908377182341) (lf 1876069) (lf 13087408144)) (node (lf 101715631349911) (lf 1679437) (lf 1925347) (lf 1597603)) (node (lf 1368103) (lf 14698569875) (lf 140754200477880) (lf 13422649416)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 22542538801160) (lf 51682885648406) (lf 140754468946140)) (node (lf 110512261111941) (lf 101716906541208) (lf 1826911) (lf 3211591)) (node (lf 117110136283283) (lf 127007083520135) (lf 61029808365607) (lf 123155503644696)) (node (lf 6241361947) (lf 7449731143) (lf 13503516619794991923246) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 16912449643) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 8255152219) (lf 3227907)) (node (lf 95667176464518) (lf 8389042205) (lf 123710025195735) (lf 3277149)) (node (lf 1677910035) (lf 110514274869385) (lf 15638257893) (lf 117658213859356)) (node (lf 88521156264080) (lf 12396576851988690042896) (lf 140753462198480) (lf 15772057652))) (node (node (lf 4765048839) (lf 385041) (lf 68725987057755) (lf 3277079)) (node (lf 3025491222364862709779) (lf 55530236715013) (lf 141302345474209) (lf 3309935)) (node (lf 83573018345606) (lf 745539) (lf 16712016073) (lf 14362001438)) (node (lf 10773348921001831055364) (lf 8265082710607389065360) (lf 2056371) (lf 1925187))) (node (node (lf 40133852209157) (lf 101716973740181) (lf 139103322218715) (lf 3260715)) (node (lf 15944596496389) (lf 8412670170696942895236) (lf 59930162274341) (lf 125353990062096)) (node (lf 6789122479188201341064) (lf 6241755205) (lf 1639370194860933196) (lf 14362001443)) (node (lf 6912548903) (lf 50583239802948) (lf 1024123) (lf 117661971955796)))) (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 1044936279962468516) (lf 135804653068487) (lf 999534)) (node (lf 6198790635083801870468) (lf 483379) (lf 53332690001999) (lf 3162443)) (node (lf 99516071190661) (lf 127008023044231) (lf 56631426072614) (lf 15771828248)) (node (lf 720662262378037388) (lf 16040730831) (lf 131407143362735) (lf 15771959336))) (node (node (lf 13221568645) (lf 15906218149) (lf 14967087323) (lf 3318163)) (node (lf 5435957257) (lf 581699) (lf 1843297) (lf 3244383)) (node (lf 47830836387863) (lf 1044949476249747652) (lf 16712016103) (lf 10469859356)) (node (lf 417827) (lf 15101206735) (lf 1007699) (lf 13423370312))) (node (node (lf 10134610055) (lf 434227) (lf 53332555767885) (lf 3178789)) (node (lf 14161191059) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 3219847)) (node (lf 13745439023113) (lf 1794253) (lf 9150634525732254580904) (lf 876574)) (node (lf 99517145063557) (lf 5704933395) (lf 1126035161941164210) (lf 16644595832))) (node (node (lf 40134926016521) (lf 828761849185206420) (lf 139103053766813) (lf 3211569)) (node (lf 46730922074117) (lf 56630151028807) (lf 59380406452260) (lf 138548129792016)) (node (lf 828750302635278472) (lf 14832771277) (lf 15906676941) (lf 15302156388)) (node (lf 6912532487) (lf 50583239688212) (lf 1007675) (lf 14227955796)))) (node (node (node (node (lf 1597587) (lf 136354743648356) (lf 1597587) (lf 1597587)) (lf 1044936279962452104) (lf 999917328870719638) (lf 17249050873)) (node (lf 112710479093893) (lf 483381) (lf 53332689936415) (lf 3293515)) (node (lf 117108525670533) (lf 1646665) (lf 127008828350631) (lf 10469269532)) (node (lf 17044175241230) (lf 14966972559) (lf 17248936169) (lf 13087703092))) (node (node (lf 13221666949) (lf 385039) (lf 14967070931) (lf 3326217)) (node (lf 936836693155233928) (lf 1630403) (lf 6510329936) (lf 3342691)) (node (lf 2080563219) (lf 1044949476249747592) (lf 136904835915945) (lf 286750)) (node (lf 1466531) (lf 14027432137) (lf 679987) (lf 14362894422))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 53332555702301) (lf 3326245)) (node (lf 14161240211) (lf 117111478853765) (lf 6913040483) (lf 10939924496)) (node (lf 1677885448) (lf 1925327) (lf 876643) (lf 11275624488)) (node (lf 125906229436549) (lf 14698586323) (lf 2039929) (lf 117661166649416))) (node (node (lf 84122371432583) (lf 409638) (lf 139103322218701) (lf 3326269)) (node (lf 46732801122309) (lf 98530627489893313900199942) (lf 130307497435301) (lf 10939990040)) (node (lf 120407060603027) (lf 13758931085) (lf 139104127590605) (lf 16644333688)) (node (lf 127004935774343) (lf 120960574963908) (lf 1135045110511911098) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x56241ac2f90819 0x75c13d483781f2 0x20ee2f786189073 0xfba41ec3d3081d) (w 0x2106303883f8b6e 0x282421c5b70c31 0x16f414140a186fe 0x128441d48458a2e)) (q (w 0xdfc1bd819a908f 0x212e0f4827e9093 0x195c33681cf0446 0x18a4317862b0c62) (w 0x4f40ac484d801a 0x28c05680ba909f 0xfc176485186ca 0x182c1ff84010aea))) (q (q (w 0x572429c3df0bf2 0x16e4140485580ea 0x103a42cc61910af 0x434010485b8b7e) (w 0x21761ff8401007e 0x182c42fc5cd0801 0x218e12b828090c3 0xf4c1f84865828a)) (q (w 0x9e4109827490cf 0x514254840e90d3 0x171c212486b87a6 0x12c4182841f883e) (w 0x21b616f8402884b 0x15d43d4486f8246 0x137c28948718f66 0x21d608d840090e7)))) (q (q (q (w 0x1a6243bc5550bd5 0xf1c26848798dae 0xa1c145879890f7 0x17e186805e90fb) (w 0x140243fc5bb09e9 0x153428048818aea 0x221618585289107 0x1852443c30b0845)) (q (w 0x76428248898b6e 0x223616c83fe9117 0x21f43c1828d0f61 0x76440e823290fb) (w 0x107a447c1bb03a6 0xa2443b4891861a 0x224e2a785ea90ef 0x2256392811b0e59))) (q (q (w 0x101a44bc5c904e9 0xf1c26d489985b2 0x227612b826a9137 0x194244fc5750c25) (w 0x1ae434f46378c6e 0x194611183510ce2 0x1f7c450c5db0bcd 0x98413a48a38fd6)) (q (w 0x43c01048a5821e 0x22a61868020914f 0x19ce111863b0ce5 0x1932455c3dd0801) (w 0x4543d1464d8da6 0x100244ac8950226 0x121c1b248ad8912 0xdd419f48af88ea))))) (q (q (q (q (w 0x18ec32948b1867a 0x1dfc3eb80208ca7 0x22ce2bd86128faf 0x126425f448b8916) (w 0x22de22c871a916b 0x22a245cc2890bc9 0x132430748a9857e 0x22ee0d487508993)) (q (w 0x224245ec56b0c25 0x6a40b848bf895e 0x230e2fa86189183 0x1122462c5750b51) (w 0x175413948c78bf2 0x232e23f860e9193 0xfca466c47f09a1 0x19c411148cf8b7e))) (q (q (w 0x2346241860e8ce3 0xd92469c39b0b31 0xe6446ac43706f6 0x16ca46bc4d909b6) (w 0x210c20748d98afa 0x1d043a4802091b7 0x23760a6814b0e93 0x237e18883070fbd)) (q (w 0x229a42ec8af10b9 0xd413c48a78246 0x101c1bb8341115f 0xf841b2802105b2) (w 0x175a470c5d507be 0xd9413088e38876 0x100416f82d90042 0x238645388e10806)))) (q (q (q (w 0x121c16c811f080d 0xf7c1f083650042 0x121c44c48e590ba 0x239e2c285ac9133) (w 0x23a61d180610681 0x235620188d50801 0x2174475c2ad0df1 0x8b438d870b07ba)) (q (w 0x1c2c14587a291db 0x23c612b827e91df 0x79c38082890e06 0x5e2479c5d90bd2) (w 0xb7428248f58222 0x23e62fe85d691ef 0xb6447dc3bf0681 0x23fe102828e91fb))) (q (q (w 0x1032470c1bd11c1 0x187c2f149018932 0x17a447f88f29207 0x12f2479c51d0bb2) (w 0x21e436448ff8932 0x2172482c58f06a2 0x6f415f831907ba 0xa3c2f4485d80ba)) (q (w 0x24262dc8618920f 0x243624c890b84fe 0x1c34188861f11d9 0x23cc1448201121a) (w 0x176415f85e90bc6 0x147402e81e7037a 0x51437d48ed87d2 0x243e369862e91e7)))))) (q (q (q (q (q (w 0x1a6a488c00d0cda 0x243e1a8800d121e 0x2402489c6d30d35 0x15fc280491587a6) (w 0x24662de827e922f 0x12fa48dc1c709e9 0x18ec31c491d8942 0x18ee13080e08c73)) (q (w 0xb14165888b0e21 0x247e07183f69117 0xaac381888b0649 0x222e385871b05e6) (w 0xfbc490c5bb09e1 0x24962b586069247 0x222c1d185ad0bde 0x116428f85210a3a))) (q (q (w 0x222e476870b0e36 0x174493c1bd0401 0x222e30f888b1253 0x402495c8470df5) (w 0x9741f783f1059a 0x18ac321827f0b7e 0xa8c15682230cd2 0x222c11d82ab08b2)) (q (w 0x1c6c38a86fd03ce 0x1bf630f88ed0e16 0x1c2418589150e19 0x23b438582f30dfa) (w 0x222e2f786068dfb 0xfba476c5f90bad 0x16e413f49158b7e 0x95c0f3827e925b)))) (q (q (q (w 0x24c62ec85e2925f 0x12f237ec6fd0a3a 0x4f4209493388b2 0x4dc0ae49358932) (w 0x24e603c8328926f 0xfba49dc12b02b9 0x3cc392493d8596 0x25061d184c0927f)) (q (w 0x324a1c9250a05 0xfda317c6310c5e 0x1e40af46318596 0x251e03c8326928b) (w 0x12f44a4c4a10e89 0x253609582849297 0x1ea24a7c3e311f1 0x251c4a8c7a10596))) (q (q (w 0xbcc4a349538f42 0x255e2df827e92ab 0x181a4acc12b02b1 0x25042d6495b86e2) (w 0x14742f78459124a 0x7f411949258a42 0x257e07c889c92bb 0x258616982cd0fc5)) (q (w 0x88a488c9110445 0x16d4278466d8cda 0x1a6e34d835092c7 0x259630785cf04f1) (w 0x1d724b3c06102bd 0x15d42814969826a 0x25b6467826a92d7 0x9aa4b7c4a10e85))))) (q (q (q (q (w 0x4d441b497181f2 0x25ce30f85b0906f 0x67249fc0f9127d 0x1d437049758132) (w 0x1604281497780f2 0x25ee09a828492f3 0xfda4bec61f0bc9 0x1764481497f81e6)) (q (w 0x115c1f749818a3a 0x26164bd875c9307 0x18a4006498783ce 0x12843ae46298c56) (w 0x24944c089868c57 0x116c1f849258dfa 0x10424c4c73d130f 0x116c25e498b827a))) (q (q (w 0x263e1e9898a931b 0x5724c8c48f0979 0x38c0ac49938272 0x4f409a874e932b) (w 0x2666037815e932f 0x23824cdc1c7041d 0x1742ec82bf060e 0x17a2470c51f0a3a)) (q (w 0x267628e85d90512 0x267e20885bf0505 0x239c4d0c2e70a09 0x239a4d1c2610042) (w 0x269601088e783be 0x53a4d3c5bf0821 0xd9421d85d704c2 0x1004201842106f6)))) (q (q (q (w 0x176418883dd11aa 0x6f402e88a70a3e 0x269246ac22d057e 0x269613a827b04c2) (w 0x16b24d1c26d1345 0x78c1f0840309fe 0x268c13c88e70042 0x147c290851d134a)) (q (w 0x26044ce81bd114e 0xc641c98353044a 0x8b447082bf11aa 0x6f44ce820100ba) (w 0x25ec3a6420180ba 0x249437e81e70a3f 0x57a100c2010a43 0x239418c46fd81ea))) (q (q (w 0x229e02e81bd057e 0x2176453830b10b9 0x572453c13d133d 0x39c0ac48d580f2) (w 0x2396173840691c3 0x239e03c89370eb9 0x1d0a492c0f102bd 0x1e324cec74b00f2)) (q (w 0x24343d2499f8932 0xc4410081e7125e 0x1c9415687b29347 0x24bc3d7885d134b) (w 0x14844d182011302 0xa2c30f87b28403 0x95413b45218402 0x176429085e890bb))))))) (q (q (q (q (q (q (w 0x14742ec85e30a3a 0x260630f87fc8a43 0x14824d1c1450eb9 0xa342f44521925e) (w 0x26ae1ee84209353 0x17bc4d6c4990c31 0xd4443c86b4935f 0x21e60a2874c8d6b)) (q (w 0x1d124d8c28b0bd1 0x17644d889b3908e 0x24bc29082010a3a 0x14760a284128403) (w 0x140a290c5b707e5 0x134a497c50506fa 0x15ac28149b58726 0x26e61ee8402936f))) (q (q (w 0x13ca4ddc4a90c31 0x18724dec26b0b7a 0x104a4dfc5130b6a 0xce2209c2f90952) (w 0x138c29449c1878e 0x10724e1c5d90a62 0x12bc20e49c58962 0x21fc1f949c787c6)) (q (w 0x1b5c34249c98596 0x272e2a485e88d0b 0x27362c4858b0ca1 0x20ea4e7c53d0bd1) (w 0x153c3f449d18952 0xedc25884d893a7 0x23d604688f493ab 0x275e40584a90eb9)))) (q (q (q (w 0x27660bb803302e5 0x276e2ec85310bd1 0x9d24eec11304f5 0x112c071860f0b9e) (w 0x145a4efc3ef07e6 0x15d430649e185e6 0x279602a852893c7 0x9ca4f3c11b0805)) (q (w 0x174c13b49e98ba6 0x27b62ee852c93d7 0x136a4f7c3dd13cd 0x18e400649f186f2) (w 0x27ce257841e8c73 0x138c29785dd0a51 0x27de26f851493eb 0x5e24fcc30f067d))) (q (q (w 0xf3406049fb899e 0x27fe26f851693fb 0x542500c5ed0c21 0x10020a8c153002e) (w 0x138c291415388f6 0x281601b84029407 0x1cd2503c5ef0c2d 0x282e4148a09855a)) (q (w 0x28363f682ad0e55 0xb5c1a889130d0d 0x1fb416588209227 0xe411a81e2941f) (w 0x28601d80a08073 0x80a01cc1bb0071 0x6fc1324203837a 0x17fe2b485fe84cb))))) (q (q (q (q (w 0xc722ccc5650b31 0xafc18d431d857e 0x139616184e48637 0xba218cc2bf0631) (w 0xaf417842e9857a 0xbae15e82ea85e3 0xbba176c2bd05d9 0x158c2c242ef857a)) (q (w 0x78e0dd81e28b0b 0x7920f0c1bb03c1 0x159446941e58376 0x28462ed85e291a7) (w 0x224a509c5db0bd1 0x156c2b94a158c4a 0x15c62ad85708ae7 0x7e22b7c55b0add))) (q (q (w 0xae41ed41f9836a 0xb5e15a82d687b7 0xc0a17fc2b705fd 0xadc1804303856e) (w 0x7360d981cc8603 0x163a16ac2b505a9 0x157c270458f8aba 0x73e0d981ce89c3)) (q (w 0xa120e8c1b303a1 0xaf446b4a17828a 0x214e1b0885291af 0x273250cc4610979) (w 0x6c42849cd8aba 0x21360d9884c90a3 0x3231ac6350019 0x18cc006462d8c5a)))) (q (q (q (w 0x18ce3348222801b 0x88a334c66b0445 0x1a5c1a842238cde 0x19be34c83508cd7) (w 0xd4234bc69d06a1 0x1a841a846998d3e 0xf6e35583da86a3 0x138234ec6bb09c1)) (q (w 0x1af4270469f8d7e 0x18ce36a863289c3 0x1962335c6d50cd5 0x1b5c36146598dae) (w 0x18b636b862c8d43 0x19ba334c6d70cd1 0x1b4c32d466f8dae 0x198e36986628cb7))) (q (q (w 0x1a42343c6d30d0d 0x1b4c1ed46918da6 0x1a76369869c87b7 0x32344c6cd0d11) (w 0x1b34111400d8d9a 0x1a5e36686968447 0x1952323c6b90c8d 0x1ae434546558d72)) (q (w 0x1a4e35c86928d17 0x1ac2353c6b90d4d 0x1ae431a46ab8d72 0x1a6635c86988c6b) (w 0x199a32fc6810cbd 0x1a0431f46678d02 0x192634086488c7f 0x8233fc6810cfd)))))) (q (q (q (q (q (w 0xd6c01046818fa6 0xb06160802086b7 0x8215ec2bd0041 0xacc01046b18fa2) (w 0xafe15f80208567 0x82161c2c30041 0xd84010435586aa 0x1ae63c3802086c3)) (q (w 0x8235dc7c70041 0x1eec01046bd8f6e 0x1b0e3ed80208d7f 0x82366c7bf0041) (w 0x1c1c01046d38f96 0x1b5e3e180208dab 0x82383c79f0041 0x1ca401046e78dce))) (q (q (w 0x7e00f83648043 0xd92394c76706c9 0x6c1b24015802a 0xd963be87288037) (w 0x1392340c77d0d01 0x1dec35844e58382 0xace3b282b28d63 0x1a7a161c1c10585)) (q (w 0x6e4270469f8372 0x1a760dc869c89c3 0x1aea35cc75f0d71 0x1da435e46bb8eee) (w 0x1afe3b686be8d7b 0x1b32361c7810d85 0x1de436946cd8ee2 0x1b5637f86d48da7)))) (q (q (q (w 0x1c1a36bc7730dad 0x1b7c37347078ec2 0x8639080208dbf 0x2142373c35710a5) (w 0x71c4de4729801e 0x1e1e0e384f68ecf 0x101c1f082df0581 0x1cf23cfc47b0802)) (q (w 0xd023dbc2a90556 0xf1c3ddc54505ba 0x6c00f87d68f7f 0xd023e1c82d002a) (w 0x1f1e2a283c705c2 0x9ea3e5c1450501 0x98413b47d183b2 0x1f6e2a9833e8fa7))) (q (q (w 0xbe43d5482d878e 0x75c13b48518f42 0x26f6156872490a7 0xedc2684a1b8556) (w 0x287e1f082bc943b 0x12f2510c40710ea 0xb142024a238896 0x289e2fb8618944b)) (q (w 0x9ca514c2550501 0xe40ce4a2b807a 0xf544874a2d84f6 0x116c4bf490f87ae) (w 0x28be079815e92ff 0x16ec13d81c309e9 0x28c61fb83ef01c6 0x7ae0f581f11221))))) (q (q (q (q (w 0x9d401e823703c5 0x184c30785cf04e6 0x28ce097862e9223 0x184251ac4931185) (w 0x17342114a378b9e 0x28ee077815e9473 0x12f251ec1ef13ed 0x4d442c4a3f892a)) (q (w 0x290e185852c9483 0x15ce34c86c50ae5 0x3dc07481390c71 0x562522c15f02ba) (w 0x18e2523c12f01d2 0x291c522806d00ca 0x292e12e82809493 0x38c1f94a4d825e))) (q (q (w 0x294622683ee949f 0x1134529c4930979 0x28fe2268a3e94ab 0x4b6074812d02b1) (w 0x56252bc5bf0501 0x13a42e04a59826a 0x296e2fd860e89d3 0x19f252ec4a10eb5)) (q (w 0x1912111c2b10446 0x1144529467d801a 0xdfe1bf80a294a7 0x13c427981c905a9) (w 0x2986247861894bf 0x137c531c1ef0a2d 0x299e250861a94cb 0x29a608781230565)))) (q (q (q (w 0x123c535c12b10b1 0x29be20e842314db 0x1224538c1210801 0x29d6242888c94e7) (w 0x18d253bc1230801 0xb2c1954a7981ca 0x112c1f84a7b80f2 0x194099815c94fb)) (q (w 0x6e427987748267 0x4e45194a7f8366 0x2a0609a82809467 0x1002541c4590981) (w 0x15843034a8581c6 0x2a2612d85c0950f 0x185a545c0e30805 0xad41f74a8d8482))) (q (q (w 0x90430d4a8f8572 0x6d402586289523 0x3a4277815d041e 0xfc41f7807301ee) (w 0x19ac35383d5075e 0xe242b886c10d8a 0x2a3c26084bd06da 0x157430b44ef8ab6)) (q (w 0x38c0af4a938ac2 0x1aa652486a8952b 0x1aa63548251075d 0x83a54bc29504f5) (w 0x2a66032815d0096 0x15c254dca8f0d51 0xdb454ec66b0d82 0xf5449e4a9f8ab6)))))))) (q (q (q (q (q (q (q (w 0xe245478a9f09de 0x1aa2277c4c1097a 0x130425e838905a2 0x248c1658a8f14fe) (w 0x156c54e44ef89de 0x8f44968a8c8d53 0x2a8601684f6953b 0xebc351c66b0d45)) (q (w 0x19bc15d8a5e9547 0x2a961d786a50d0a 0x13dc2de820704fd 0xc2c20e4aa789e2) (w 0x96c13f4aa98bba 0x13d431982071557 0x1d8c15a82bb0d82 0x2ab62ad86a90ae2))) (q (q (w 0xb416a86390d19 0x157c52f42d5856a 0x1a143508571154a 0x2a9a342c3af0d4a) (w 0xc7c342836906da 0x1a361c4849304a2 0x1a860ae820b0505 0x12f426084ef0d19)) (q (w 0xadc15a89468d1b 0x2a7c1b48aa68d4b 0x2abe3da8aa58d0a 0xd44558c55f09e5) (w 0xb3c54b86390386 0x30c09c8a7f154e 0x57c0ae8a9f01c6 0x2abc03c83a90d4a)))) (q (q (q (w 0x124c1c4820502aa 0x12f4277868d04a2 0x163c30b44ef8982 0x29fe2de85168d1b) (w 0x2a1a553c23d0509 0x161c2d74a878ab6 0x18043138aaf8c2e 0x6cc1074ab38bde)) (q (w 0x15ac5594ab5836a 0xe8c25b85ef0c0e 0xb444914ab38982 0x19f40814ab78ada) (w 0x13be55984ee8cfb 0x27da55cc04d0a2d 0x57a4fbc241047a 0x13ca55dc06d01ee))) (q (q (w 0xb444874abd89be 0x2afe54783f107ee 0x2b061c683910a25 0x13d255cc04b1571) (w 0x13c2561c1c9005a 0x7245504ac589be 0x2b1e1d2869a9543 0x2b261b7837309ed)) (q (w 0x1abc07480e508d5 0x2b2e34d86970c5e 0x297e52f83ed09e1 0x1a32566c3730d51) (w 0x16d42af866f0d92 0x2b3e56484f3157a 0x9fc071829510b9 0x70c106820702be))))) (q (q (q (q (w 0x12745668acf040f 0x13bc10281550856 0x19cc363485d8496 0x1852568c55b0ae2) (w 0x40a569c5610aba 0x81a081c44d08a2 0x2b3256ac20502aa 0x16d430c4ad7946a)) (q (w 0x186a56bcad709e6 0x9fa56bcad70716 0x2b5a0dbc1b5036e 0x217456ac4bf15aa) (w 0x137c52f485d89de 0x13430b83290b1e 0x2b2c36486870bee 0x1a1e337869b0ca2))) (q (q (w 0xd141a78aad09e1 0x21741a482b50576 0xdcc278485d8496 0x115c22f867c94bf) (w 0x34322810306a2 0x57c09781390c72 0xc2c291410382ba 0x2ab626f8ab88c8b)) (q (w 0x185256bc3dd0809 0x2b6624e84bf0716 0x19f2558c55b1561 0x5740af80c30272) (w 0x2b3a56dc20d0392 0x99c56c8adb0c0a 0x2a34230844f08b2 0xf745384adb8bde)))) (q (q (q (w 0x2b7e3dc872715bb 0x13d41ee81211449 0x6cc0dc876b0e3e 0x180c27585c08367) (w 0x2b7c0d98ada8373 0x6ce225845908c2 0xaf2275c0c30cf9 0x181427b46038082)) (q (w 0x1d3456e871c8e3f 0x13bc0d9885c944b 0xf7454281588367 0x217609a875289df) (w 0x1702277c44b09de 0x7bc0af84e107d6 0x96c13f82990416 0x264a542c24b0ce2))) (q (q (w 0x18d45424adb80ca 0x1fcc55d8a4715b6 0x1f143ba881b09de 0x26ac3f944ef8366) (w 0x2b7e015820e950b 0x1b440c815f03de 0x4bc54286350bba 0x2b6c3e287750256)) (q (w 0x9740368634950b 0x19c454286a102ba 0x2b6c3e287751036 0x96c42e86a0950b) (w 0x2a62350c24b150a 0x19b431a865b03a2 0x7bc346485d8ce2 0x1b4412d827f0532)))))) (q (q (q (q (q (w 0x2aec5238a4910ba 0x130424783890d42 0x206c133824b097a 0x1aea346c7c50eea) (w 0x1a8600a801f0036 0x6ce0d984ef0d19 0x13be1ee81210809 0x107a301c1bb0c05)) (q (w 0xdb4491468d891e 0xbcc346485d86d2 0x156c2af84f08d1b 0x2a162fb8616948f) (w 0x2a66201837b0919 0x2102570c01f057d 0x15ba420c36906da 0x163a571c6990d8a))) (q (q (w 0x1a4434d4ae58da2 0x243c08183ee95cf 0xe941d48327009a 0x57455d8a7b0596) (w 0x294c1a8410380f2 0x13ae06184eb0c72 0x12e45598493153d 0x2a8427a85b50c32)) (q (w 0xe1c1d484eb0392 0xb14193832b009a 0x38c08187ef080e 0x1f7c03c815d02be) (w 0x20143de876f04ce 0x19c2275c1b31002 0x1a641518ae98496 0x17bc22e844f15b2)))) (q (q (q (w 0x574343815e95d7 0x1aa4567820d0392 0x48454b46878496 0x117c564872f0386) (w 0x10ac24e8686959f 0x1a1e5758ad50972 0x1dbc1028155159e 0x2a92567c8050f7a)) (q (w 0xe242498ab304a2 0xfa456784bd0982 0xc7c0d988010f7a 0x115c3434aa589d6) (w 0x1a1e40287bd0ede 0x217412883891545 0x295434384bd0982 0x13ac18f8aa50fde))) (q (q (w 0x6cc40088050f7a 0x2a14556858e89d7 0x30c077862f0d9e 0x57c34d86990ca2) (w 0x92c03c83a902ba 0xda410384f68d0f 0x94454f86870d0a 0x1ef43b7820502aa)) (q (w 0x124c2608389100a 0x1cbc1f4844b097a 0x2a6a103c80b0912 0x81c3f7810310ba) (w 0x12f426083891566 0x1dbc13384eb0896 0x6cc40088050f7a 0x5400d86cc8207))))) (q (q (q (q (w 0xcaa0d9c807003e 0x12fa103c0790972 0x297425e44eb874a 0x1a1e03c832a8d0b) (w 0x92c328856d0c0d 0xa8c2f7849d0926 0x2a6e51386508edf 0x1842551c3d507dd)) (q (w 0x19040554aa58bf6 0x2b3e16783269567 0x83a56ac4df09e9 0x1b3c2c74aeb83de) (w 0x28f41c7851695db 0x2aa2577c1ef09be 0xc2c19f4af187ba 0x1f0a57ac53915e7))) (q (q (w 0x24ca57bc3b5077e 0xdec1764af98942 0x43c57dc4010806 0x17ec3064afd8022) (w 0x16c57e814e95ff 0x176c1ee8421083a 0x2c0e105897a9603 0xa12524ca4906a1)) (q (w 0x14dc3f28b0583de 0x211c3f6861f1422 0x8144ce813500f2 0x16c0a7499d8206) (w 0x25ca583c421083a 0x2aec31749738b0e 0x12f2099c133025a 0x288c1ff4b098942)))) (q (q (q (w 0x2c3600a82ec9617 0x2c3e200840306f6 0x572580c1551601 0x2c4e3a68b11826a) (w 0x2c5624e84930d31 0xa8c5748b178c32 0x1ee43fb876b0592 0x81c3b74b198bde)) (q (w 0x1fdc3b58b190c32 0x1a6a103c5ef0f72 0x5723b5c49d0926 0xc0c4a34b199466) (w 0x2c762c3861a9637 0x2c045894b1f8b62 0x1dba580c99d0206 0x237c295476f88b2))) (q (q (w 0x1dbc25e48df8b22 0x2c443a5476f88b2 0x29461ea8a509627 0x72458c8aab0cd9) (w 0x2c8612582cb15aa 0x2c8e22b83a90981 0xcac1d283a91491 0xb2c55a8b25946a)) (q (w 0x2c4c1658a470d4a 0x29243b584ea9627 0x28d44b082c71632 0x1f143ba881b164a) (w 0x26745808b130fc6 0x25861ee8b0a8eeb 0x108a524c48f1215 0xb144a382f31276))))))) (q (q (q (q (q (q (w 0x176c1ee89610e96 0x2c7a49dc48f0206 0x1ff425f861f0746 0x1f743fa82070a6e) (w 0x29240f78b111276 0x2c443a9848f0206 0x2c6a103c775133a 0x2b6c522893b8d2a)) (q (w 0x24ea4b0c2cb156a 0x2c8249dca450596 0x2ad41d289610eae 0x123c3a586a5097e) (w 0xe9449d496192f6 0x7b40f781b5097e 0x2c44247874b0e8e 0x2c443a941b592c2))) (q (q (w 0x187c24541b5836a 0x1dd40da82069277 0xeac26041b5933a 0x6fc0dd8272840f) (w 0x109c2e885288eeb 0x258618b8422884f 0x267609081230041 0x2b82522c1210e39)) (q (w 0x107255ac305061a 0xdec23a8ab514c2 0x21bc0908a250806 0x1d043ac83e907ba) (w 0x1d32512c5ef0e3a 0x187c3ae8a250ede 0x1d5c3a387530bb6 0xab43ae473f8e7e)))) (q (q (q (w 0x1cfe39f861f0edf 0x1cfc512cb031621 0x216239fc103036a 0x2c0609a8ae18942) (w 0x107a581c3dd10dd 0x20419f4b0b8616 0x22c4178833c9627 0x2676087899c9633)) (q (w 0xafc0df88ed06c9 0x92449348ed8586 0xcfa124c5290a46 0x1392040c0810796) (w 0xdc19b44e58ace 0xbc419b4b1b867e 0x2c860878402963f 0x178a515ca2b04e9))) (q (q (w 0x6d439f8b258a9e 0x17fa081c1030bb6 0xf9416041b58876 0x2c9e2f786148e7f) (w 0x2ca603c8b110e9d 0x1d3a595c09d0339 0x40e0818b2d9602 0xc0a597cb090e9d)) (q (w 0xe3425f4b318d2a 0x197c0e64b33864a 0x2cce1d28b32966b 0x2cde164856d09e1) (w 0x7e259cca8f0f71 0xdf417646638cc6 0xbde17b83249677 0x12fa59ec97b0eb5))))) (q (q (q (q (w 0x7d413f4ac19582 0x2d060fb8282967f 0x19c433686351466 0x144c0fb82fe9687) (w 0xe2c1c38512968b 0x13c2560cac1168f 0x1ed25a4c2b50576 0x2d2e15b82b5064a)) (q (w 0x12fa5a6c2cb1461 0x12dc3134b4f893e 0xb4c07b83f696a3 0x146c1cd831a96a7) (w 0x2d5616e81e28a37 0x28a5abc3ad097d 0xc605e80bf0062 0x179a051c11304e9))) (q (q (w 0xe6418e40bd8c42 0x132626284c896b3 0x15d45adc6230c15 0x2d7e23d840696bb) (w 0x78a5b0c5750c15 0xb2c1934b638082 0x279602989e496cb 0x17a25b3c56b09e1)) (q (w 0x187c2f34b698a6e 0x2db604282c096d7 0x2dbe21083990635 0x2dc62ed83e50846) (w 0x2dce0b9805102f1 0xb5a5aac2df16a9 0x140a341c6290d06 0x14925bac57903ba)))) (q (q (q (w 0x140a5bbc5230402 0x19241a84b7989c6 0x138c2804b7b874a 0xf742114b7d8a62) (w 0x2e0608586b896ff 0x1ae25c1cb55080d 0x2dda5c2c123021e 0x2e1e2ec853109c6)) (q (w 0x17962ec85310bc9 0xffa5c4c30b066d 0xb2c27a4b8b87ba 0x2e3e16e83fe971b) (w 0x16ca5c8c47b0c25 0x24841f94b93878e 0x2e0608e8b80972b 0xfc25cbc3c709b1))) (q (q (w 0x1b925ccc42b0862 0x2e6e0d5815d00ea 0x67c338865502f9 0x6ac0ae86e50166) (w 0x262a5cec7270ec6 0xfca5cfc2b9056e 0xad415c8ba181f2 0x2e9627185d69747)) (q (w 0x2e9e1ff803f0801 0x13525d4c0f302b1 0xab43934bab8c4a 0x2ebe22c8a8e975b) (w 0x9ec13a82610c05 0x2ece07881589763 0x2ed615a82b7064d 0x13425dbcb9f0f79)))))) (q (q (q (q (q (w 0x34c1594bb98c4a 0x1f2453187849777 0xaec15b85370aa2 0x10440a28746977b) (w 0x1ef45dfc2b9056e 0x2f0e2338a8e9783 0x101a5ddc1191775 0x1d1a5e2c11f05be)) (q (w 0x13c43e24bc7826a 0xad45e4c56b0aea 0x2f243084bcb8576 0x111c5e4c2bb056a) (w 0x183a5e6c7d9087a 0x10f42238bcf8c46 0x2eee5dd840097a3 0x135a5e9c43d088a))) (q (q (w 0x2d2a5eac623079a 0x2aca5ebc3a3078e 0x5740cf86690166 0x1d8c1a482a3154e) (w 0x2ce09a80090f9a 0x1c9c0d48bd709a5 0x2ace21e84431786 0x1ee25e1c1a91759)) (q (w 0x1d1a559cbd31566 0x2f660bd80b38166 0x2f345598bdb8e0a 0x2f645e987049567) (w 0x2acc3e08baf0f72 0xc1c2914ab3979a 0x1f4614387d0979b 0x2f4e15c82b71201)))) (q (q (q (w 0x19a40ca82a10e4d 0x24432080bb017e 0xe8c05a86e50156 0x1f343b18349097e) (w 0x68c11f80a50012 0xa6454440a582f6 0x2ac3208669016b 0x8fc052878504a2)) (q (w 0x1d8c15c83490346 0x5ec15d80090f9a 0x2ae3a380a58942 0x193433641958f82) (w 0x1d8c431829f0292 0x8fe00580090f9a 0x190615d82b90169 0xae45eec2570b81))) (q (q (w 0xf745dd4bdf8576 0x2f3e2e18bce9777 0x123c5a583a309a5 0x2f3c3ec8bc31076) (w 0x26d625889b4979f 0x61400a809f0339 0xc9a04fc7cf0566 0x3640b88be180c2)) (q (w 0xadc53789b5013e 0x2f8e5e787b5056a 0x3643ec84c90841 0x61c0c282ad053a) (w 0x2f3c5f181a90e4e 0x2f960d4818497c7 0x12c45f3c3b709a5 0x2f8c1f28be5013e))))) (q (q (q (q (w 0x1ee415a82b9149e 0xecc2694bbb9776 0x44404f4be38962 0x27e5f182b3030a) (w 0x1b925f1c5dd0c89 0x24c3c28be984a2 0x34c06c8171012a 0x1f1204fcbbb013e)) (q (w 0x188c2684b499692 0x2f0c1de87d90992 0x36414e8425003e 0x27c0d48be5030e) (w 0x104204fc7cf1776 0x2f82264c2b9056e 0x2f025ddc2b5056e 0x27e5598195013e))) (q (q (w 0x2f8600f80150565 0x112c5474beb876e 0x11f45d687d897db 0x2fb65f687b908f6) (w 0x108a04fc195013e 0xad448d41958bba 0x8dc0f04bef8576 0x2fce04a817497e3)) (q (w 0x298a443c5dd110d 0x2faa531c2bb056e 0xb742014beb8782 0x2fde185833c97eb) (w 0x2c7a5fcc4890c21 0xf1c2bd8b1f9636 0x2a043a34bfb9726 0x1f6404f8bda97fb)))) (q (q (q (w 0xaec15a84f497ff 0x30060e181d90f8a 0x177c13a8279052a 0x37604f80dd01a6) (w 0x300e3ce825717f9 0x37604f870501ba 0x11ec5d383dd176d 0x75c14a4c058566)) (q (w 0x62a603c27504f2 0xfcc0718c0704be 0xad415c8ba30f3a 0x301438287b90bbe) (w 0x2ffc04f87051566 0x88a602c0dd0566 0x25fc604ca9d0c82 0xad43e687631746))) (q (q (w 0x88a605c7050c02 0x170454e825b04ae 0x1c9c2448bc90bda 0xaec3e687630572) (w 0x29a46034bc98c02 0x301c154879c980f 0x2acc0c681890536 0x1f0460587b90bbe)) (q (w 0x27c06e82b3180a 0x302c3dc8bc917fe 0x27c5ff8c050f82 0x2e9c2448184813f) (w 0xacc5e987bd07ba 0x6262e6860e81bb 0xacc310847b174e 0xa6c06e87c08537))))))))) (q (q (q (q (q (q (q (q (w 0xa6e5e3815881bb 0xaec15c85ed0b81 0x27c30f87d49793 0x183c2fd818a97a7) (w 0x2a3c2258ab317a6 0x27c3ea80dd0f72 0x188446840dd9566 0x30161dc84d897a7)) (q (w 0x302e21083990845 0x1f02606c5db0841 0x302c00f4c0f897a 0x176c06c80df0f9e) (w 0x183c31084b29823 0x37c2ed842106a6 0x121459c4c1381b2 0x30466088c130896))) (q (q (w 0x2f02609c28b04e9 0x29842104c119822 0x37c5df87bd14c3 0x95c54040df81b2) (w 0x170c2f680de982b 0x14f449840df9822 0x2acc06f80dc9823 0x100a04fc09f0faa)) (q (w 0x100206ec40106f6 0x13d43e240df9532 0x2ace155879c9533 0x305e3e48a630f09) (w 0x30663ec88470e8d 0x23c260dcbaf0f81 0x14f44584c1d83de 0x161c2894c1f8616)))) (q (q (q (w 0x1f3c5f54c218f92 0x308e20687bc97d7 0x20ea612c5ef17bd 0x14dc2f14c27891e) (w 0x14c44984c298bb2 0x30b618587bc9857 0x101a04fc09f17fd 0x16c2104bff88f2)) (q (w 0xc4c20f405b883a 0x5c24181848627 0x30c61d18b4a985f 0x30ce2ed83dd00b5) (w 0x240a54cc1d91531 0xf8c00d4c358bb6 0x22c4211841f072a 0x14c02c85db067e))) (q (q (w 0x30e631285e2986f 0x187c60c4c3b8bb6 0x30ec3e085db0bc6 0x1642114bbd977a) (w 0x160e2c181e09833 0x134261ec44b1671 0x13ec2f14c3f891e 0x31064308b5f0b8e)) (q (w 0x310e2ba857b05d9 0x178c622c5c30c1d 0xe541e0801a988f 0x312626a84db0886) (w 0x14025decbbd1781 0x7bc4864c4b85ba 0x12f42508746921b 0x31361ee84010896))))) (q (q (q (q (w 0x67c12d82430445 0x1f343b1897b1502 0x2ebc5d48ba30e8e 0x1ef40bd8c4d0f72) (w 0x1c140ac80e3177e 0x313e1ee8a748487 0x90e3828bc70485 0x116c11180a5047d)) (q (w 0x1d8c5478a9d0c82 0x22b2052c1550f9a 0x46c626423f822a 0x1c9c3dc82a90f3a) (w 0x2943dc83dd047e 0x8fa052c6010f7a 0x2943134a8f87ba 0x293c0b840a5896e))) (q (q (w 0x90a527c2b50572 0x2965de8bbf014a 0x40a121c3b50681 0x2e2c3de4c4d973e) (w 0x2e7e25e844b173e 0x1f62628c2550bad 0x5ec05587050166 0x17ec223818a8157)) (q (w 0x10f40c240b3802e 0x2ac05980170c1e 0x183a223c09f014a 0x12243074c3d987a) (w 0x2cc2238c3d18a7 0x29605580a5013e 0x2d22055c4430309 0x5c0c240b38afe)))) (q (q (q (w 0x1d8c604418597a2 0x188c3e044478f9a 0x170c2e6805a8ec7 0x2d243b188d09693) (w 0x1f045df87bd030a 0x6820c2c09f014a 0x6142478747026a 0x31220bdc17b0e0a)) (q (w 0x27c430941858c46 0x18442b580b28343 0x62c00d8483053a 0x1f3c22184b10156) (w 0x30bc0c240ab802e 0x2ce00b87cf17ca 0x16a0c2c2a90e4d 0x2cc222843d179e))) (q (q (w 0x534055841f061a 0x27c5df87bd02f6 0x2f3a055c0a50f82 0x53402d89f3061a) (w 0x10f422184451782 0x107a059c7d917b6 0x534186817b984e 0x1f645ec87051782)) (q (w 0x1ef214ec09f0156 0x1116095814d0992 0x1ee408d81151435 0x11145dd8171149e) (w 0x27c623e84008ec7 0x1c1400b8be50ec5 0x2cc14e87b517b2 0x1f0404f80ab0fb2)))))) (q (q (q (q (q (w 0xb6c19c409f814a 0x2f1c5cd40a5877a 0x2ce0ec82768157 0x1f6414ec623113d) (w 0x1541604a4f9786 0x23dc01a833707c2 0xf1c3df82dd171e 0x2e6e3b286a50f6a)) (q (w 0x3cc39381ab17d1 0x1ee43a3813502b2 0x2840cd4b9b9736 0x38c07987270356) (w 0x1d1c04f813502b2 0xab405587268143 0x2843dc88f70f6a 0x15d43ec85790a0a))) (q (q (w 0x2e6c3c281d90a06 0x1f62050ca4f0e0a 0x136c24786231076 0x6c5f540ab89a6) (w 0x2eee5eb80aa9737 0x2f1e08d82dd080d 0x382050c0a11775 0x17442e9814b020e)) (q (w 0x214186833e979f 0x2aa5e7cbcf0566 0x13e45ad87d91786 0x13e61e380a10b96) (w 0x293c18e839909a5 0xd0402a808d179e 0x27c1e384f9066e 0x2aa27cc0a109c6)))) (q (q (q (w 0x13e627c8a4f1862 0x4d412786411739 0x1c9c0d587470dca 0x1f3415c83f301e6) (w 0x2e1a782b50016 0xd3e27c87051776 0x1ee420080e30535 0x174427c8705069e)) (q (w 0x6b405540a18142 0x1dc1d187050dca 0x1ed45da8b4b00f2 0x14bc2a38c1680ef) (w 0x2fa2050c0a10537 0x2ac1a7c785035a 0x9841f280e089f3 0x6a320c14b020e))) (q (q (w 0x16b245fc425117e 0x144c2b58a4f8b0e 0x298c3c2855309e2 0x2efc3de8af50f92) (w 0xf1c15d82b5056e 0x2f3e1f08400973b 0x2c3dc4bd194d2 0x2f4638282b317a2)) (q (w 0xf1c0558095010e 0x2843e28b9d006e 0x2f661ee888697af 0x262c3dc812b0f7a) (w 0x1f24382800b02ba 0x2f5c3c28a6309f2 0xae415b8b9d00c2 0xf1c05580a10f8a))))) (q (q (q (q (w 0x1c144c58c2c8017 0x1f2429c834f066e 0xae415b878514c6 0x23c5e8434f878e) (w 0x154c1a08095010e 0xf1c055800b069e 0x1d45e187048017 0x1a9c36383b10ae2)) (q (w 0xd141a4865d0cbe 0x1dc0e64349896e 0xc9c1d180ab0692 0x1ed427a84f11696) (w 0xadc05087c50016 0x99c15d82b5000a 0x1de00d8be08017 0x2e6a050c57515fd))) (q (q (w 0x2a1a4c3b70f9e 0x1f3c03b400b97da 0xc4e0a6831280ef 0x2343e3434f8962) (w 0xc3405288be89f3 0x2fd2052c085029a 0x138c28247c787c2 0x231e25788c6917f)) (q (w 0x2aa57fc06102e1 0x2eea5cdc3c10902 0x112c07e87270352 0x2e8c3828b3907e6) (w 0x1ee43ce82b50572 0x2ff43824b9d8016 0x12bc6114bbb8352 0x2f7c2f68449091e)))) (q (q (q (w 0xf7c04f82b9056e 0x2e6c23e80ab0692 0x2c3ce82571776 0x2c3ce8185173a) (w 0x2ae04683388017 0x1f620c2c13d10c5 0xf8c02d4349984a 0x14fe29f85e89737)) (q (w 0x221a5cec28d1141 0x30dc2944bbb87ca 0x14f418585db0492 0x2f4609582809787) (w 0x3025ebc4e31785 0x306a04ec3c5013a 0x25fc22343c58016 0x2c3e08baf056a))) (q (q (w 0x9546034ba39746 0x2ef40aa87471502 0x1d1a5edcba30f72 0x984070812b15c2) (w 0x27c5348bdb0566 0x1ee41ee800b0f82 0x2fd43da47479746 0x30043c28c4d0d4a)) (q (w 0x1ee41ee800b0f82 0xc3419e4a699746 0xa6c0ee87b516aa 0x1ee43c28c4d0d4a) (w 0x1d1c00587c11746 0x38c0af80611532 0xaec15a81c314d2 0x123c5a4844894d3))))))) (q (q (q (q (q (q (w 0x130425f80770896 0x22c419f83a3076a 0x27c1868553010e 0x2a661ee800b0f82) (w 0x16cc2d7853b1841 0x1b1c2b8860116a2 0x15ac1d181cd0cbe 0x1f142788b4b09ea)) (q (w 0xaec15a8005056e 0x2ef400587c1068a 0x1f22570c20504ce 0x8640f381ff0a2e) (w 0x2b8414d8bb500c2 0xaec15b8a990f6a 0x29a43a38ba30f72 0x1714247805a9533))) (q (q (w 0x1ed416e88f7173e 0x1e1462686a50536 0x2c3e08a691532 0x1d1c5d187b907ba) (w 0x1302352cc03176e 0x29ba3a3c15f11d2 0xcda474c7c90bba 0xed42a28a6985ba)) (q (w 0x70c2844a6f860a 0x1e74071889d0536 0x1a9438289ef0806 0x16542d54a9987ba) (w 0x2b864c8841e8b2b 0x1e74320835b088a 0x1f0404f87650552 0x111635287050016)))) (q (q (q (w 0x11141cd83930b59 0x15d454c82e70536 0x1dc24487270896 0x16b214dc48508e6) (w 0x11161cd83931796 0x18fc03d8a6311d1 0x2d2c1d685710d8e 0x1418f84f1176a)) (q (w 0xd1415d82b50012 0x23a6352800b0f82 0x1e7458d86410565 0x21404a878517de) (w 0x23a43da83b5067e 0x1a94382809f088a 0x14e460b44458c02 0x8142ab4a638aa6))) (q (q (w 0x2ed41d6831100f6 0x298c3da8b4b11d2 0x13c42b886c70c7e 0xf7414d87c5088a) (w 0xaec15a8009000a 0x2ef400587c1068a 0x11cc03b86010d4a 0xce2002cbc1090a)) (q (w 0x53420f8085072a 0x5340a582b28013 0x1ee002834880ef 0xaca14dc00b181d) (w 0x2fd417387b50ec6 0x27c32083dd0236 0xd16352870513de 0xbb4159808502e1))))) (q (q (q (q (w 0x824142434980ee 0xa1c27a8bb50f0a 0x1ed40b881790256 0x1f141a48b03006e) (w 0x190415d82b5068a 0xf7406e89ef013e 0xd2635287050236 0x1a9438281a71759)) (q (w 0x1dc44882b2888b 0x1b941d687b510de 0x19041a484c1088a 0x2c3e0809f07ba) (w 0xa6c24786a50e0a 0x1ec3ce80779782 0x1600287d90896 0x1ee203dc31b0839))) (q (q (w 0xae4225800507de 0xd145e04005856a 0xc941d686e5088a 0x2f1c3da82b7056a) (w 0x1f0400286a50e0a 0x1dc3dc409f8016 0xad42788605078a 0x1ee404f87c50576)) (q (w 0x1f6455987d9078a 0x27e13483f280ef 0xaa43938a8f0f72 0xaec15a82b909ea) (w 0x1ef403b86a50e0a 0x634223429b977e 0xd1614d80770c02 0xfa41a4c45b1671)))) (q (q (q (w 0x22aa1d6c00b0f82 0xd2439343c58236 0x1e741e287b9068a 0x2c3e087c50536) (w 0x1ef400286a50e0a 0xeb4223400b977e 0x1c1413383c50f72 0x1ef430080050d4a)) (q (w 0x184214dc077177e 0xa6c3ce82571792 0x1dc0058575000a 0x2e16e8b8a800b) (w 0x140203bc3e30841 0x2fc4280429b8ba2 0xd021a2c5d10a0a 0x4243e34349878e))) (q (q (w 0x11160428176875b 0xffa223c0950681 0x46c13b463f88f6 0xdc01f81748d4b) (w 0x1c161ab84b28dcb 0x1842393c48f09a5 0x41c13b47638896 0x5fc07047c183b2)) (q (w 0x2c6c1be82f081c3 0x216c141417f866e 0x5400f86be9123 0x1afa474c7f90036) (w 0x1cfa531c107022e 0x177420f8421062e 0xe6c02a831c8e7f 0xbc254cc3370682)))))) (q (q (q (q (q (w 0x782559c03f07fa 0x187c44f4b398082 0x2a9655282329693 0x2d2e07680ff0c71) (w 0x5400d801f0da9 0x43c31d4b9f8e2e 0xf8c463463b87c2 0x9bc13248c788de)) (q (w 0x11e4446426581aa 0xa0c027841084df 0x126446d488d828e 0x2eb625488da9747) (w 0x25125dac6251141 0x48c4294bb781c6 0x2ef609b8bac90a7 0x2fa5e0c56b09e5))) (q (q (w 0x103a05fc3cd035a 0x1cc0af48899112 0x2f2e23d83c49793 0x20f25edc5d504ed) (w 0x7744bc4bdf827a 0x2f96102829497c3 0x12fa5f4c3dd17e9 0x138c3224beb8746)) (q (w 0x2fb61b883248c8b 0xbaa5f7c28b1141 0xa2c2f34bf186fa 0x14941cd831897fb) (w 0x2da62ec8b689803 0x5c2601c5cd0809 0x6240a94c07812a 0xe5426d4c0988f6)))) (q (q (q (w 0x305e1b5846a981f 0x2b641c385b71201 0x308604581789837 0x16625ddc14b1775) (w 0x308e2d585b3072e 0x16ca612c04105d5 0x682616c57b0782 0xf3426c41a188fe)) (q (w 0xf740a94c2f835a 0x138615d84e09863 0x1a7a34ec2bb0d39 0xdec55942bb8576) (w 0x2ace1ee8c0c8d3f 0x2dda531c11b14c5 0x17644e74b778bb2 0x2e962ec8ba4939f))) (q (q (w 0x1b9a3e0c2870f81 0x118c55b46e788e6 0x2dc600b8b70956f 0x15ca510c11b1441) (w 0x188c5fd45738ab6 0x149c2e2852a97f7 0x14ae13087c08a4f 0x21723e0c3e115f9)) (q (w 0x118c420485d86d6 0xcf401f8b189083 0x1e6404387d695fb 0x30de0e3889c981b) (w 0x30f6226845706a1 0x29e2624c4df1235 0x227a53cc1b701de 0x217c3074c4d8906))))) (q (q (q (q (w 0x9aa42fc4890242 0x1941074c558396 0x6dc34141f183e2 0x315e0f782828d07) (w 0x78c0cd80110315 0x11dc30740398072 0x15444be4c598bf2 0x31761be861298b7)) (q (w 0xa2c08d88970bcd 0x31861bd8c2498bf 0x318e1ec81310821 0x90448cc9190a29) (w 0x10427e82ec98cb 0x319e17c851289fb 0x1a82634c13d02b5 0x15f430946a1903a))) (q (q (w 0x31b614380a298d7 0x31be0a0825d0505 0x31c6231895b07dd 0x6dc31486430201) (w 0x31d6143817298e7 0x31de0a5810702e5 0x9d263cc13d1121 0x12643a74c7b8236)) (q (w 0x5145d64c7d8942 0x16ec2b884f0975b 0x5400f86de98ff 0x1352640c6f30036) (w 0x51c6394c0f981e 0x135a641c13d0282 0x1d9a642c3c10902 0x12c0a44c8781f2)))) (q (q (q (w 0x107a644c28104fe 0x107a645c05900ba 0x271a646c05100aa 0x185a647c5dd0616) (w 0x1a541804c9190ae 0x29f653e84d29927 0x325625f836b0979 0x7aa4e6c1b71399)) (q (w 0x6dc31441eb836e 0x360db800c8c53 0x243a316c1b70c59 0x6dc31c490f836e) (w 0x18be0db862e8c73 0x19c231ac1b70c69 0x6dc3394671836e 0x19b60db866c8ce7))) (q (q (w 0x19a2319c1b70c65 0x6dc55f4669836e 0x2a6e0db8a9a957f 0x2ba2328c1b70ca1) (w 0x6dc1114ae9836e 0x4ce0db81328447 0x19f2565c1b71595 0x6dc16a467d836e)) (q (w 0x2b460db8ad085ab 0x2d0a519c1b71465 0x6dc5a54b43836e 0x2d2e08686b8836f) (w 0x1cd264bc5db16d5 0xb7c19e4c99951e 0x18d433281f89937 0x327634b86ae8ccb)))))))) (q (q (q (q (q (q (q (w 0x10dc2594c17982e 0x19162998644993f 0x1b2a650c6350ce1 0x1e32651c58f0c5e) (w 0x852652c801038e 0x8dc2d6421583ce 0x18f6314863c994f 0x1b5a654c4990c35)) (q (w 0x204c00f80150036 0x32b631c83509957 0x3172657c1f511e1 0x71c1354c5d86f6) (w 0x25760de895c9963 0x32ce0a68c8d02e1 0x32d639f831b083d 0x281c65bc24511e1))) (q (q (w 0xa9c23184530ca2 0x129c17a840c854f 0x32ee09b81589973 0x17740ff83170a51) (w 0x125c248869a997b 0x3306120858e997f 0x101a661c2c71959 0x1832662c2df0232)) (q (w 0x140a663c5630ad2 0x158c1ac8501184a 0x79c2964cc98ace 0x3336071889c9997) (w 0x9d45d885d513cd 0x148a667c11b16e6 0x20c2668c52500ba 0x3440bc4cd3998e)))) (q (q (q (w 0x51c6564cd582ee 0x33660f7897a99af 0x312e2b385631895 0x185c41d84a51399) (w 0x272e2ed89ca99b7 0x176c61983dd00f5 0x33760f78c7880f7 0x149a66fc12b1609)) (q (w 0x126463c4ce185e6 0x148c0f385dd100e 0x31e62b385650a4e 0x1ce2649c6391925) (w 0x33964188ce397f2 0x339e14185bf1315 0x1402674cb771955 0x1a0259cc5031672))) (q (q (w 0x249a675c107022e 0xb2c40e4ced80b2 0x33c65de875899df 0xafa679c9d10eb1) (w 0x334a069c03f01a6 0xe246564cd38556 0x6e606281b899eb 0x8b440e888f0a05)) (q (w 0x8c62b385630462 0x223e09e8a571315 0x2e9a52bc3dd0c7d 0x339267bc47b07ba) (w 0x158c2b482a90556 0x5340a5868099cb 0x33ee13483f699f3 0x27fc67ec40b0509))))) (q (q (q (q (w 0x340601581cc99ff 0x340e0418c770d01 0x30f4682c29f0ce5 0x342631288129a0f) (w 0xcfa685c1350eb1 0x18bc3b54d0d8126 0x7bc53f827e9a1f 0x1f631e807c94ff)) (q (w 0x181a31ec2ad0e71 0x3372688c5f108a6 0x9ca66ec1ef19fe 0x33f44854cff8b92) (w 0x306267ec1ef14fe 0x19cc3684c1980ba 0x344e30888308da3 0x34562b185650b55))) (q (q (w 0x20ec4184d178c3e 0x284c40384991a2e 0x1e5c60e87ae9a33 0x209468c828d0516) (w 0x34242b3856516ee 0x26b46844d199a2a 0x17bc2f485db100e 0x26b668b88311a2a)) (q (w 0x1d6268dc2ab0f5d 0xa243cb81ef12f6 0x20944d68d190e2e 0x346c2b3856516ee) (w 0x34546848d171062 0x34261e287f8935b 0xffc20181150919 0x345e25087589a2b)))) (q (q (q (w 0x34664d685510f2d 0x201c68dc2f914c9 0x14dc41289d31a32 0x22844d68543103a) (w 0x72416784f493a7 0x20944868d189a3b 0x274c31288130a6e 0x12cc03d4d19935a)) (q (w 0x18942a7836306be 0x201c4e989ad0a6e 0x24cc3fc43639a32 0x345c30f883106c6) (w 0xd8e4e986251026 0x22d40818cd30f5d 0x17842b285af0746 0x150c38b856306c6))) (q (q (w 0x22d64d685510f2e 0xf344e9c2510de5 0x1e5c45a881319a7 0x158c2b285510b5e) (w 0x17864d683630bc2 0x1e5c29b8c1d1049 0xa2c3d789ad051a 0xfca1b1c3630bc2)) (q (w 0x107c40345e18596 0x12fc095848f0932 0x1e5c379807302ba 0x16ac2a983310796) (w 0x158c2b285af0746 0x22d609781588663 0x13d24d6c4591699 0x162430a4d19839a)))))) (q (q (q (q (q (w 0x18045a84d1f893a 0x342c0ae4b5186c6 0xf3437980751a17 0x34862b185650b5a) (w 0x281c526858b1941 0x348e15187cf0ab2 0x342e685806f00ce 0x2a8a692c65d0399)) (q (w 0x34a61658d2788a6 0x348429d8d0b1049 0x18cc3604d219026 0x281c28883269a57) (w 0x70c10781eb005a 0x38c15587af152e 0xa8c0ae815f0186 0x1e41b187cf0ab2))) (q (q (w 0x2ba20f5c7170f2e 0xab433e4d2d8c6a 0x29ec02682cf0cfb 0x1e43e789390656) (w 0x1a4c5744d2f8186 0x156420483031a63 0x186420588069a67 0x34ce02683871a66)) (q (w 0x26e4403813b0cf9 0xb1416582cf0ff2 0xaac6978d33128e 0x5740af80c301c6) (w 0x20742f787cf0546 0x334c2d688250a5e 0x19f603c85630aca 0x19f21d8c6a30761)))) (q (q (q (w 0x204c690879703d6 0x189a0f5c71716a2 0x15942a985ad078e 0x1fa41b186010ac6) (w 0x1f3c2ac8d2c8cfb 0x57c55680c31586 0x348a351c4df02ba 0xa8c351806500da)) (q (w 0x1a8e38b88250f2e 0x2b0e0e482d309e9 0x151429c86a31039 0x2d4440983c70b5a) (w 0x15940f587e90cfa 0xcc440941eb8ac6 0x15942d787e9078e 0x334c2d743318ac6))) (q (q (w 0x1a6a33ec5630aca 0x12fc227845d071a 0x18bc33e88130982 0x57c02680c3005a) (w 0x24e403c832b02ba 0xe8c3e785590662 0xcc62b185650b5e 0x20942a98d0b0fd1)) (q (w 0x16ac19887970a76 0x1c5c0f585630aca 0x564065862e83d7 0x295407c89710d36) (w 0x32e3e785591576 0xdc40658ce50ff1 0x71c6248abd03e2 0x2b0467881030f5e))))) (q (q (q (q (w 0x14e440e882509be 0x158c2b285ad0a8a 0x188c40987e90f2e 0x32e38b81eb1062) (w 0x1e5c06583cb13a5 0xea468740cb8fd2 0x70c26084bd03e2 0x1ebc3088a970896)) (q (w 0x15642b48abb01f2 0x30c07187cf0ac6 0x32c03c815d02be 0x20c431188130f2e) (w 0x7c61b1871703d6 0x158c2b482a119c5 0xcac1b784c08663 0x2c5457443638752))) (q (q (w 0x12f233ec7cf0ab2 0xcc433e86a38ec6 0x158c2b481f10ff2 0x32c3cb807906c6) (w 0x20c431188130e2e 0x12c4cd41f183d6 0x40c55087af0c5e 0x127424c876b0d52)) (q (w 0x1e43e785590926 0x2ba2198c81d0186 0x18642fa867d8d32 0xcc451384bf074a) (w 0x15640f888250a5e 0xd8c0af815d0f9e 0x1c5c065879700f2 0x7ac41886231026)))) (q (q (q (w 0x1340168d0e83e3 0xe8c49c832b097e 0x30c1b181f10b5a 0x32c03c815d02be) (w 0x15642b286231026 0x20c438b87cf0ac6 0x1e5a065c79703d6 0x159406585af19a6)) (q (w 0x112c30541f18ac6 0x7c4198c8130982 0x15a406585af0746 0x7ac41885630aca) (w 0x2b2c55682308197 0x156407c80f70f5e 0x22ac3fc84570f9e 0x112c0ae815f01c6))) (q (q (w 0x15942b38be3104a 0x2b2c45a862e83e3 0x1f3c2ac876b1273 0x20724cdc49d0856) (w 0xdcc3fc8c4b158a 0x18c4cd845706de 0x2f8c41281f100d6 0x10ac24e8499100e)) (q (w 0xf2c26084bf0de6 0x1fa42a985ad0746 0x18e2b385630aca 0x18bc167802b09e9) (w 0x5740af8aad0186 0xfca0f8c4df0f9e 0x156448782cb01d2 0x1f3c519499b8f9e))))))) (q (q (q (q (q (q (w 0x5640728ce293a7 0x18bc4cd87f913a6 0x1dac0f8806f00ce 0x1f3c2b185590ad2) (w 0xb2452f84c09337 0x10bc30c42c98752 0x19c49c49d3897a 0x1a6c0f8893980de)) (q (w 0xb244cd84bd13a6 0x1f3c2ac84df1582 0x33943d741f19062 0x20742a382311992) (w 0x19c31686768463 0xca44cdc25300de 0x2c452682f3153a 0x16b41d183cf18f2))) (q (q (w 0x8c40f888250a76 0xd642b28063063e 0x8143e7856306be 0x18e41886231026) (w 0xbe43fc8a57100d 0xcac19482c50596 0xe8c1e686f300ea 0x1fa4412881d0662)) (q (w 0x154c29d85470746 0x32c03185ab0b5e 0x15942b481eb1062 0x134a031c7170ac6) (w 0x7b431740cb8792 0x10ac30341eb8cda 0x4ec31c41f18be2 0x9431742318262)))) (q (q (q (w 0x4ac62882808663 0x159c2b483dd1356 0x1240238ce686bf 0x19a433043c9827a) (w 0x188c66343cf83f2 0x198667985f19062 0xc9a379c3d318e1 0x18438bc52f19de)) (q (w 0x249c3fc81710a4a 0xc5c1af81170fd2 0x20942ee873f0616 0x1df42b2820514fe) (w 0x107c1798567045a 0x201c031883b091e 0x340a116c5f10cc2 0x1e5c143817713b2))) (q (q (w 0x18c3308807045a 0x337c0f68ca2845b 0x914140825d0f9e 0x1a04011812b050a) (w 0xd7e031814d0296 0xd7c3cb82871841 0x5340a58ceb0d02 0x185c41d8391045a)) (q (w 0x198440385f10bde 0x6a431e422d80c6 0x8b62f88063045a 0x204a1afc03702f1) (w 0x8b43d782ab0be2 0x47c472422d9026 0x18f62ee89aa8be3 0x1452330c1e70509))))) (q (q (q (q (w 0xe2c32846818b6a 0x51442d87ca8efb 0x117410347cf8936 0x8b43e78758840f) (w 0x3224006864e8eb3 0x14941798716801b 0x7bc41285dd0a5a 0x201c2b3856503ce)) (q (w 0x263439c464f8eb2 0x18c08d81130ff2 0x17745214717845a 0x15940f381ef104a) (w 0x116411145658ace 0x15644c684bd0496 0x34222acc797045a 0x2aac25e85590896))) (q (q (w 0x1e5c11680630aca 0x82c32745658f5e 0x2aac2ac420b8f2e 0x288c1e2420b8416) (w 0x15943f4820b0ff2 0x8b43ac880700c6 0x112c689420b8f5e 0x1fe41658a31135a)) (q (w 0x15a43f482ed13de 0x8b4031856306b2 0xd6640e8759100e 0x75c1ac8cf917e5) (w 0x201c38b87d104f6 0x1ebc10582870eb2 0x15a4351406380c6 0x8b415588310ac6)))) (q (q (q (w 0xb2c43f406380c6 0x345c031420b927a 0x3fc3174063845a 0x19409d815a845b) (w 0x156631188d086b3 0x158e1688a5f07dd 0x1596311848312c9 0x17022b3c13d1609)) (q (w 0xe3c593442f885e 0x1a5c35784688ad3 0x2e6435984688c9f 0xad4208840d0462) (w 0xf4c1f883f306de 0x1a8e1a584688d2f 0x129c38bccc11509 0x19b23acc66d0e73))) (q (q (w 0x185a365c6cb0e2e 0x1940ae47178b6a 0x2b2a3d7c13b0f2f 0xbec42e8a470856) (w 0xf4c53d82cb127a 0xc023f4c38d01ee 0x1fe634a83511a52 0x1fe2403cbbd0e85)) (q (w 0x157465647f98c72 0x204e0f78a3d18de 0x1a3c1048ab10cdd 0x204c649830118de) (w 0xdbc16582d30792 0xfc41f98c691732 0xf4c4c5838d177e 0x1fe21e4c13d107a)))))) (q (q (q (q (q (w 0xb2c3f4885d148e 0x3dc1c68c9314f6 0xf2466e8adb01d2 0x20f41e9898b177e) (w 0x19aa1e4c807027a 0x11a434b86ad071a 0xfc41f9836f1732 0x8c461e469787a6)) (q (w 0xf4c1f8849702b2 0x1fe6027820e8fd3 0x19609d80650822 0x19209dc6231899) (w 0x19632f863903a2 0x33f414281ed1925 0xe341f6836b0d0e 0x4f42648bdf0822))) (q (q (w 0xf4c42780f701d2 0x20745498350903b 0x13240328411071a 0x213c07b80e9027a) (w 0x10ac1e982670792 0xb1c649481d97be 0xa142ae81ed06a2 0x13242518cfd1922)) (q (w 0x20961e98411071a 0x4f4264806517be 0xf2442780f701d2 0xf4c40e83ef04ce) (w 0x13260e8820e8793 0x207601483210d05 0xe3401483211225 0x57a418c41102b6)))) (q (q (q (w 0xf4c1f987e90052 0x20f45cc88308fd3 0xf4c1f883f306de 0x21fe288828490b7) (w 0xf2440348d19922 0xfbc1b484c08793 0x321a403c351187a 0x3e43a248e58c0a)) (q (w 0x156c15486969317 0xf4c1f982b5190e 0x274e65d87448d2f 0x4f441846978d2e) (w 0x1a0a418c2b50f5a 0xad41ac8131128a 0xf4c1f883f306de 0x157c12c85c093b3))) (q (q (w 0x56c42d881d0ac2 0x207641889d90822 0xad45cc83590d2e 0xf4c1f883f306de) (w 0xfc447289d28d2f 0xf245ef869707a6 0x2e641ac881c8d2f 0xfc41f9836f056a)) (q (w 0x2f7c1e4869707a6 0x1a5e254898a86b3 0x129c2f786f306a1 0x1a5c5ef46f38946) (w 0xd6655d83590792 0x1e5a34bc2d11305 0x32fc1a8862f0462 0x3a407b8491092e))))) (q (q (q (q (w 0x1e745ef87ad0fd2 0x201a118c3d30d2e 0x3dc074823100ca 0xf4c3ce87ad0fd2) (w 0xf245ef8491092e 0x1d5c3f4406586b2 0x126c032800501f2 0x2bb2032c35917be)) (q (w 0xcda118c3010d26 0xf2629c8359878e 0x1a5e2ba85450b65 0x32b23cbcb1d0a4d) (w 0x1fa607d845508ca 0x3302403c02515bd 0xe3c122881d8da2 0x103467e861b1216))) (q (q (w 0x20c65138ad307a6 0x216e2b0855f0b81 0x19b2472c2c706a1 0x17d41a8424d849a) (w 0x262e30d8619071e 0x21360e382571099 0xb5a4e9c5750a0d 0x1abc335868905ea)) (q (w 0xbd61b784690d5a 0x1a6a344c1a91135 0x1cca357c46308a6 0x83a4ecc80d0906) (w 0x19b4126823d00fa 0x1a8a03ec0050c5e 0x71444e424d8686 0xa7c57446a381fe)))) (q (q (q (w 0x239647283ee9487 0x1fe2344c4830d11 0x11410747f98092 0x1fe63fc84110096) (w 0x1ab420881410c51 0xbd61b7846905ea 0x63c4268141019d 0x223442d86a3054a)) (q (w 0x22741e983f104ae 0x33c24c82f4819f 0x1a8c1f883f31732 0xf4c12b888d10b6) (w 0x18d442d8a42819f 0x95c44680cf01da 0x20c4351800507a6 0x63e31a8a42819f))) (q (q (w 0x33c0e3889d01da 0x95c351885b111a 0x15ba067c00507a6 0xaac06742a586e2) (w 0xbd60f488f0819f 0x1e9a234c4a90ead 0x1a2c32e46ad8c46 0x12c19484c905ae)) (q (w 0xe341c48411008a 0x12c208484d8002 0x197417d80690992 0x442686991226) (w 0x244e2e58500909b 0x14023f4c0eb0fd1 0x5045254a438a5e 0x1b3c39c8ae89497)))))))))) (q (q (q (q (q (w 0x33f454984a70d32 0xc0413e84108e73 0xbc1668029041e 0x138452585c10c72) (w 0x83a270c4a707a6 0x31bc31c802f0052 0xdbc5cc8738952f 0x141e983f107e6)) (q (w 0x2af6012832a8e73 0x7b420880490991 0x196632c862d028e 0xc0256fc58103c1) (w 0x7b431c4aed83de 0x20965258825050a 0x33043ac85610c2d 0x20940a3862f0496))) (q (q (w 0xf4c01686590d92 0x33f452584a7000a 0x1d662ae881c8cb3 0xa14648825b03d2) (w 0x17dc1114b058502 0x216c365869d0b82 0xac107824b04fa 0x2c140c88c83004a)) (q (w 0x129c67e865907de 0x33c39c800507a6 0x138c521469d9062 0x1ea43d588710d97) (w 0x8ce03182328e73 0x235a394c0630e51 0x18c00a485b80c6 0x6e031801a802b)))) (q (q (q (w 0x2c3a00fc063003d 0x18c58648d780c6 0x2ad60318ab49487 0x2f0a052c0630149) (w 0x18c5eb4b0d80c6 0x2a960318aa4961f 0x20ba031c06312b9 0xc04208495d950e)) (q (w 0x1b3c66086168603 0x142f784630d32 0x2a225a8c8310856 0x7bc27045f38be6) (w 0x1c1a270ca970d22 0x21342704a89802a 0xf4c37986af0d32 0x129c2518005019e))) (q (q (w 0x138623185ef1062 0x185c1f7855d16a1 0x129c2f7865919fa 0x1966067883107a6) (w 0xf4c1f884e107e5 0x20c425487570cb2 0x191c57444e18d3a 0x13a444546598202)) (q (w 0xb4c32c80c50bde 0xf4c43383ef0546 0x81427080cf00ca 0xa8c03e40c5855a) (w 0x51c412407d8ff2 0x1f427685f31a5a 0x141e982d30596 0x81441884e100ca))))) (w 0x7d9496 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,64987400661665223802036359),(5,1031445275377049801),(6,212945635877918577219155836932),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,62871669666249897889898638),(28,4624934149143186556485144841265300),(45,1108007568553951367),(47,64987179143083960426365063),(49,1040433780048076967),(50,756652571858640921),(59,1108007568822427798),(61,75264118773201901591314632),(62,4612163447822349803561),(64,1044945627757289607),(78,923325895078453384),(79,382851052867067941),(80,140754468774075),(81,828761849185149081),(82,8449622213886123122823),(85,7674750867053080682629),(89,8449437547608159887508),(90,6577340475),(94,1139547611433017528),(95,1013394038529835144),(98,4612163450571263221801),(101,8302034753246343725201),(103,47834460495913),(105,7342691439533838475398),(110,117112082899092),(111,76170591758968490734878868),(112,66196437058138960729112723),(129,8412530502476195242009),(150,46731324760083),(153,14647097636780345909273),(157,139103590686877),(168,14362542231),(169,1139534415078768788),(189,118210788769917),(191,71637415128354257066598598),(194,5838905369),(196,140754468700371),(199,32038969428718724237541380),(202,1040449725517054102),(208,1153060607928934560),(217,981902380337037398),(218,138555311235258),(219,15089819494550180372486),(220,309517956776590750106926620691),(230,1315079681179164676),(231,1315106069458231300),(232,1315106070263537668),(240,810742502202318980),(241,1026915284316102788),(242,1026919682631049348),(245,262463237744553760335769780228),(248,68726725271643),(252,10847144907794660253702),(256,1121523314164293729),(257,126455515512999),(259,68725986926609),(261,454914145604149284),(266,828755251175686183),(273,4575269943729797316636),(278,119989023840511190087385094),(280,33551454981417354465230854),(281,102266259734690),(287,1139527817807241369),(289,1044948926493917320),(292,74357498236005667501834374),(294,12839492374438441771036),(306,102266997989525),(311,1013427028241260745),(333,1062977070777917636),(334,139103590686940),(338,200118431940677),(339,37782842991582287959179317),(345,80273342496835),(349,224307217989731),(350,887298196832829572),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(356,454917444944371785),(362,25390246441303524251942918),(363,11953940561512800755716),(372,1026937276964864197),(373,954875284611965060),(374,1026932878649892996),(375,1026937276696404100),(376,1026937276964839556),(378,3557154857),(379,463914747386470468),(383,12027664488512367419398),(384,807167736432570919158875865094),(385,12027736550504854511622),(393,999917328669024391),(396,963883583378350214),(397,1035941177416278150),(398,1035945575865442438),(408,14647012043646870560774),(418,70126147096801536703266948),(420,1044958822098567304),(423,1013428127551135879),(424,15053020595190753755202),(426,923326993851793540),(428,1044958822098583748),(429,932334193106534532),(431,7268845915344198598789),(432,986377388634980484),(433,53331481927688),(434,119860593524899),(447,887303695062114436),(470,1031441426146336915),(472,262472305868950137102397882384),(482,990910129817165977),(484,1040455222471213252),(487,32040297616812779717844998),(493,14647120165776485146642),(521,463918595274170390),(527,122060220711062),(530,1013428127551529110),(531,609136625549340423124380074134),(535,441403896880578610),(546,7416419867933875028103),(547,8560226109437798326425),(564,7181426775),(581,140754468577437),(612,88255274414892394825711620),(624,54981420556329),(626,15436906723),(629,53332622827593),(631,8117535783463230546077),(636,1031448023216103557),(638,1049450876786745509),(653,1076488417469587590),(654,51682885550111),(655,116553870000153),(656,67625669918740),(659,1071984270166769830),(661,1031423831812808851),(671,1121531562649125033),(684,139104999973021),(689,454917444139106381),(690,9335065910730000933012),(691,56630687637529),(692,68725785616455),(695,200118431940684),(696,200119438647372),(697,37480722248671019093557314),(705,71637304344289428509073540),(706,1135037413527748780),(711,1648378493358686254),(714,1153051262549876911),(716,131407076245678),(752,454910297112125460),(754,1153058409308528824),(760,1031445275242373253),(767,138555311210682),(769,108312969494662),(788,1751936540138848260),(789,138546787393631),(790,1769950938648330244),(791,1787965337157812228),(792,454914145604149268),(793,213862125617198),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,959366236768223379),(798,1040453574143418518),(799,1139534415078768836),(800,968373436022988947),(802,9076870067985376272585),(803,3318037),(804,3350805),(806,3252503),(807,2515281263158786803703400460992540),(808,32039854985043497655418926),(809,3350807),(810,3318043),(812,2150079034749182583168505504481284),(813,3252517),(815,3350821),(816,1368086),(817,14647174186978827886598),(818,252559716987521837668862312452),(819,3350823),(820,216061148872750),(821,14352044320389790793794),(822,217710416314414),(823,14499618272979467206722),(824,222108462825518),(825,224857241894958),(830,32039854985043497655418921),(831,3350845),(832,67627347927078),(833,247610980104290664207699984388),(834,136347495702620),(835,360328106927792153),(836,9445872500153563455641),(837,3318085),(838,118207567093831),(840,3252551),(841,3318087),(843,1153060608197394633),(844,14942340130748496445506),(845,14610298737421724516418),(847,125359158239381),(848,1026940575633997924),(849,46732801286149),(850,7859141737249454194841),(851,3318097),(852,4575283472122610548802),(853,3318109),(854,1157564204535513140),(855,119688268305299409180672066),(856,80273342496875),(858,12950091770787864870978),(860,756685010740740136),(861,1026900988382969956),(862,900800198816596040),(863,954843394345042004),(865,1134987379439861884),(869,129757876101316),(870,963850593599782998),(872,201767497711662),(873,1035908187637710950),(874,684627416702812184),(875,1008886589873487968),(879,657604719426961424),(882,887310291930628229),(883,1153060607526346952),(894,29138735923205),(898,123160269275341),(899,810728206269186100),(907,901219),(911,563005485000196132),(915,1013430876397371487),(916,539804728798092047554146533511),(924,7231934393003637768244),(927,8523395679379461947524),(931,70125114011524982825492500),(932,80273342496798),(940,499955638966108206),(945,139105000063069),(947,486444288650321940),(949,14610298741271156064322),(951,16911679517),(954,12349513891),(958,274854728576352975324143108142),(963,486444289657053225),(971,1044962120431878238),(975,76472860084835697019748486),(983,47831507476487),(987,16912711733),(989,1031441426616492168),(991,1031448024021803144),(992,1026937826452086931),(993,1117012568181407864),(995,1031441426146295955),(997,5838880799),(999,6510272543),(1000,1031423831812808852),(1001,828761848245551251),(1003,1116972980930379896),(1005,936859236700594312),(1012,262471398990104467994314973190),(1027,22542538678277),(1033,17115859191956264768328787596886982660),(1038,4095654622004349714478),(1042,235234904737056147606931161092),(1046,1013420430365892744),(1048,51682885673001),(1050,463922444504809545),(1051,46732801204249),(1052,828761848581095557),(1053,1024094),(1054,51682885672982),(1055,67626139820100),(1056,68725181653069),(1057,770131),(1058,56629546762262),(1059,8389402655),(1060,923346236043640980),(1061,3355828265),(1063,5838675988),(1064,8486403092793753395252),(1065,7859141737249454235781),(1066,40133852315665),(1067,1007638),(1068,770070),(1069,9445746390018014355616),(1070,55531042119757),(1071,1153060607123431581),(1072,9445872506202152935572),(1073,434198),(1074,5838905375),(1075,50583374045204),(1076,815249400431542409),(1077,5839167519),(1078,959382182840926341),(1079,959382182841196677),(1080,1067452076055625780),(1081,60480052568134),(1082,990909030104211609),(1083,1153058407294869673),(1084,116554071703575),(1085,1153045214564942025),(1086,833250051756556328),(1087,61029808136214),(1088,1139538264443338948),(1089,8707894651363880632489),(1090,74357498236005668642955430),(1091,1040449725517078678),(1092,60479448473622),(1093,8389492828),(1094,47834259144711),(1095,5839044633),(1096,51682885287958),(1097,140754200109240),(1098,689132662241525788),(1099,135802035544212),(1100,959379434061930644),(1101,1153045214430568608),(1102,3557064724),(1103,140754468774108),(1104,140754200223928),(1105,9445633786827888050248),(1106,117110337872019),(1107,47833453740057),(1108,7933005284632488460420),(1109,120960709206164),(1110,1139527817807241364),(1111,815249399022166149),(1112,1044947826982305928),(1113,140754468700365),(1114,1677885459),(1115,9297843613625530097688),(1116,9445854497302006636713),(1117,725165861937872926),(1118,140754468700269),(1119,1044962122512498852),(1120,8301741982433502462088),(1121,770139),(1122,9445872507302470000848),(1123,1139534415481462938),(1124,116010826244260),(1125,1153060609606820045),(1126,9445872500154973159629),(1127,46733808001044),(1128,6912794646),(1129,131407076188334),(1130,40134926082070),(1131,68916815457832183499653268),(1132,1153060608398721197),(1133,6308945942),(1134,968358042658701342),(1135,74357498235995219993215048),(1136,29138736037907),(1137,9076816019291618558130),(1138,8275485589386824681509549414883394),(1139,9297717507337063047193),(1140,981901280825409620),(1141,85772108537880),(1142,5132058759699407531524040141357188),(1143,9187433413538822389784),(1144,434214),(1145,83568722378775),(1146,7416419867934143488133),(1147,8560320698775009566884),(1148,9076816018191502762162),(1149,1044947826982289544),(1150,1044952225297277064),(1151,6510313559),(1152,53332153090118),(1153,139104933036264),(1154,274854729019115366590001463342),(1155,9187586561771119640728),(1156,770099),(1157,770086),(1158,56631359103017),(1159,262468981064678267941168398340),(1160,77380587534779237883355304),(1161,1130533264413204676),(1162,50583239688243),(1163,9335097462319832735940),(1164,7382818854),(1165,454917442998018089),(1166,6510215199),(1167,81919790981188),(1168,59380406575172),(1169,486444291267928132),(1170,29139004497928),(1171,95668787273862),(1172,109413085282471),(1173,83571273113624),(1174,1007654),(1175,1044961022799618212),(1176,140754200363239),(1177,68725987065941),(1178,53332152991769),(1179,47830836387848),(1180,540389003854550648213962006998985543458825),(1181,139104932700317),(1182,454914145604223049),(1183,810733700538114069),(1184,14026547292),(1185,70126147164337935236415580),(1186,40134926082068),(1187,328801260268757017),(1188,98962556837940),(1189,98962556813364),(1190,1237030),(1191,9076816018191838306482),(1192,8412616116498780954676),(1193,564561110846324847802897997849),(1194,896256462584881177),(1195,679974),(1196,10133643284),(1197,563017029805252677),(1198,16912310364),(1199,46732801245209),(1200,9076838533990616055943),(1201,67627213692996),(1202,9445872497403442266260),(1203,9194119188),(1204,138546786803735),(1205,1139538264443338916),(1206,382843355278901268),(1207,92365487071272),(1208,382835108740366361),(1209,1139547610493354095),(1210,8117288054694178070661),(1211,756683907134595081),(1212,9335097462319832473764),(1213,2550390809),(1214,1139547611433074872),(1215,436895897662758937),(1216,1157562007659970644),(1217,436895898602676292),(1218,138546786910233),(1219,436895898602283028),(1220,76168082578372321199407124),(1221,15053020597389642752066),(1222,53332622876701),(1223,47834460635161),(1224,14966071388),(1225,1677787143),(1226,9999425558),(1227,14361501719),(1228,40133852299269),(1229,180759194708969774028131794953),(1230,959366236432547868),(1231,963862685744357416),(1232,8560320698775009263749),(1233,138546787311639),(1234,138550545973300),(1235,47833453846550),(1236,1121531562716111001),(1237,1108007568553975958),(1238,55617265986633110162939977),(1239,8389402711),(1240,1121531562716209305),(1241,98964435902516),(1242,8302025743298712887456),(1243,1044961022799282285),(1244,118211795779732),(1245,8187994143),(1246,98966516506676),(1247,60480052510790),(1248,1013420430366113928),(1249,1121523316177813670),(1250,9076811512392852299974),(1251,1108009218089869510),(1252,454910296507842580),(1253,1121522215726686392),(1254,4095641104608263684154),(1255,136904701452472),(1256,8389320735),(1257,1139536614974324900),(1258,1153045214095073440),(1259,138552827412575),(1260,9335079443514820132892),(1261,136904701681848),(1262,828761848245624985),(1263,77380587336599407157723204),(1264,109408319979558),(1265,140754468946149),(1266,9076843046387410083975),(1267,959382182505652377),(1268,124806919266468),(1269,1022418282630906004),(1270,8781690634858913120422),(1271,968391031027835033),(1272,1013427028240867476),(1273,1013430327111630998),(1274,1040457422433992870),(1275,6913040431),(1276,8560329696077853819015),(1277,77681785940469776760602760),(1278,1013397886820515976),(1279,56631627399206),(1280,139104060407931),(1281,9076870068535266418886),(1282,959382179284066437),(1283,1024110),(1284,126454307201126),(1285,138553901416550),(1286,138551888150600),(1287,9298185943824139460677),(1288,140754200363223),(1289,136904768676024),(1290,136904298799288),(1291,5838782495),(1292,68725987065885),(1293,12080873597),(1294,1153045214564942031),(1295,7859263343234412232836),(1296,66498779207020608142491780),(1297,14831853662),(1298,2751717401),(1299,770107),(1300,1466390),(1301,101167217918085),(1302,564567155623429272985993978004),(1303,46731190542344),(1304,6789217026189180969028),(1305,1787965337627713540),(1306,794715),(1307,139104060407987),(1308,1130538760830238870),(1309,15944596389893),(1310,60480052568105),(1311,53332421550111),(1312,6308487193),(1313,8412697195593711812805),(1314,959366236431695900),(1315,7181475908),(1316,1826854),(1317,712723),(1318,204819),(1319,129757943038063),(1320,53332421550148),(1321,6510305309),(1322,6510305365),(1323,1139534415213011140),(1324,2080579604),(1325,140754468700347),(1326,136347495702623),(1327,454917444675936324),(1328,1108003719927218298),(1329,815235655193903188),(1330,56631627399209),(1331,7382769695),(1332,8560320691627848442054),(1333,1237086),(1334,1826967),(1335,1031442526463713481),(1336,990909030104211613),(1337,1139527817807437981),(1338,1139527817807634633),(1339,990909030104211589),(1340,14942159953224739758086),(1341,3726625152843020312601),(1342,68010268644528307246350356),(1343,6912786473),(1344,3355697177),(1345,68725986992208),(1346,901179),(1347,8389484636),(1348,65894058146388948185825332),(1349,117112082825237),(1350,999471),(1351,1139528917520195737),(1352,770095),(1353,107),(1354,9999425544),(1356,72241878047169870420320452),(1357,32040002613040383043059758),(1358,47),(1359,4575283472122811891778),(1360,486444287844851717),(1361,50583642480708),(1362,9335115471767049961634),(1363,385046),(1364,1040453574143393993),(1365,483366),(1366,56631627014151),(1367,140753327751290),(1368,7181475876),(1369,1121518367436087446),(1370,65894390187793823386845316),(1371,68726255427661),(1372,56631425687559),(1373,46731995848709),(1374,360328106927628293),(1375,262473817100029646078455365636),(1376,56631426293839),(1377,454917444138770437),(1378,59380540940356),(1379,980480551227314684194674253890),(1380,55531578957860),(1381,168797668150216573936684183442075429158916),(1382,4575283473772683313218),(1383,454903699236519941),(1384,558506282278404142),(1385,876638),(1386,56631627382820),(1387,990910129817288852),(1388,8188076111),(1389,2751668231),(1390,990910129817165981),(1391,76473302878739515617616004),(1392,968382781602930780),(1393,32947139744651717431099458),(1394,1837529677708247086),(1395,12064648055249806393410),(1396,222108462825513),(1397,56627600588808),(1398,98530332314965985013850118),(1399,56631627472937),(1400,1040453574143418569),(1401,8560329699926614810760),(1402,1040449725382860936),(1403,1117012568382709880),(1404,68725986992159),(1405,8412674679794329354372),(1406,70126110207819738898407560),(1407,720660063086346249),(1408,6509813785),(1409,968391031363379333),(1410,56080327843862),(1411,9076798001593969737874),(1412,6510313503),(1413,1040453574143320214),(1414,9187519004480523280552),(1415,9187519006129790722216),(1416,2080579592),(1417,8560226109437932347527),(1418,14942340134597927993410),(1419,14942412197139902464066),(1420,70126110207819738898301060),(1421,1044949476249747589),(1422,1957982),(1423,70126110207823587592184006),(1424,959382182505652371),(1425,53332018831433),(1426,140754200477897),(1427,8389509214),(1428,963817604156563481),(1429,8117490718327281189009),(1430,117654254436377),(1431,117654254485590),(1432,15053002578593220976646),(1433,53331616145476),(1434,1842000837581512708),(1435,563005485335814217),(1436,71335183677961894102401192),(1437,1067478469435760772),(1438,136347495219225),(1439,6912622639),(1440,56628204453895),(1441,2150190453584585924434241360379908),(1442,807170154874578020768418431015),(1443,56631426162767),(1444,139104932896988),(1445,64381498707634834069553192),(1446,6789217026189180969033),(1447,53331683303455),(1449,454914145603756037),(1450,7859218307238809895077),(1451,53332622778385),(1452,1035950524204638342),(1453,1139548160517742812),(1454,1139548160047980764),(1455,1139534415078654100),(1456,1153060609606852828),(1457,1026929028479910053),(1458,454910296508121096),(1459,130298906689604),(1460,16711999672),(1461,139104933036216),(1462,63778253305456582278062212),(1463,609136020496080754009288392838),(1464,9187514494832574906515),(1465,828750302635262087),(1466,1044961022799421613),(1467,9187550532977523703905),(1468,1062977070912282788),(1469,685850821877394178768682688578),(1470,1121526065091354820),(1471,1108003720128938134),(1472,6678478045741919027240),(1473,66498779297098099254927508),(1474,7859128219301800099880),(1475,1121527164602982497),(1476,8560329699926614810820),(1477,120960709206212),(1478,454917444139032612),(1479,1031445275242807497),(1480,1153060608667295957),(1481,1153051262550024393),(1482,486444290798026772),(1483,1153045214564786336),(1484,52232909922324),(1485,1108007568822427783),(1486,1153058408234295449),(1487,981897982155882520),(1488,382851052867067929),(1489,6510272534),(1490,9224493560170953719986),(1491,120960574963845),(1492,46731190542358),(1493,1121520017173348512),(1494,712735),(1495,68725986992195),(1496,887310293809660038),(1497,29139004497942),(1498,136904298913976),(1499,81918515552281),(1500,1121520017173348560),(1501,1040449724912705683),(1502,5838725145),(1504,130298906689572),(1506,990909029500035205),(1507,8449599694788474871961),(1508,22541666254865),(1509,9335065929424987136153),(1510,74357719601440902302261449),(1511,120960574455955),(1512,1237042),(1513,1139548161390157981),(1514,9335065933273747423377),(1516,1040449725718405270),(1517,950360688592978068),(1518,67076786634805),(1519,51682885672985),(1520,9335097462319832539309),(1521,8781695141208057897161),(1522,136351858229289),(1523,1013431976714690720),(1524,1031442526463664276),(1525,14026547294),(1526,490936345016475718),(1527,1153058408234393753),(1528,1067469673342738564),(1529,7416419872881677353108),(1530,1031441426750709908),(1531,8560329699926145007752),(1532,1139548160517644445),(1533,76473118406819920859439302),(1534,1153058410314768537),(1535,1013427027905642644),(1536,4990047236500344315685013342699654),(1537,1130524467044843668),(1538,9445746397715132317841),(1539,7416352313939464470676),(1540,1153060607929000084),(1541,1108003719927685270),(1542,74960817064825511073480744),(1543,1153045214430617760),(1544,140754200355017),(1545,1121495824964198548),(1546,3557023769),(1547,20605184100368234344513846969725632540),(1548,1108003719927357575),(1549,53332153081935),(1550,6912647209),(1551,9187518998432538239112),(1553,1153051262550065326),(1554,954875284611965093),(1555,1826941),(1556,17181909223),(1557,140754200355045),(1558,1153060608398860493),(1559,1153045214564393105),(1560,1139534415213011092),(1561,1121518367436087431),(1562,139104932921559),(1563,55528894308372),(1564,136905708339425),(1565,136904768757975),(1566,123314344747336099095494722),(1567,1153045214430625887),(1568,5192923331458787924176897119510676),(1569,1139541011276013700),(1570,140754468921564),(1571,1153060609539768540),(1572,463926291520200745),(1575,1139528917520589001),(1577,1153060609606721693),(1578,454892702778163205),(1579,56628204609558),(1580,140754468692125),(1581,1139547611432681641),(1582,140754468577477),(1583,1153058408100176025),(1584,995412079304810661),(1585,47833453633555),(1586,6912598054),(1587,495452590436966473),(1588,47830433693704),(1589,140754468700333),(1590,815249400431616153),(1591,5838782483),(1592,563017029335531597),(1593,163423802254450952530827460612),(1594,6678482550991082406036),(1595,7932928713543084351635),(1597,959367887847833753),(1598,14362091615),(1599,13429788187545255379012),(1600,981897982155816976),(1601,26296571781038489540403204),(1602,9445746397714998100125),(1604,10256777042040268718098),(1605,122060220457095),(1606,122060220211335),(1607,1040455223679312073),(1608,901142),(1609,252563344724350999821138575364),(1610,6510329933),(1611,139104932782264),(1612,76473044561290229835415580),(1613,8560248627436069126277),(1614,12876304794493026664514),(1615,123160269398222),(1616,32038969451239471153463300),(1618,8412679160296561352741),(1619,1071984268623061157),(1620,7382769751),(1621,1008926177124515936),(1623,6912647215),(1624,454892702778335252),(1625,8191322730618124664967),(1626,549710364806472495737670254724),(1627,7449518127),(1628,47834259382345),(1629,47830836387860),(1630,8560329705974398263431),(1631,119687567288493311217205314),(1632,201218077802574),(1633,17614096571487847391846150224063021060),(1634,990909029500002437),(1637,9076870067985174806567),(1638,9999654948),(1639,959367887847686297),(1640,9076870068535266394247),(1642,828750302635253896),(1643,2150158273491163044391430826115076),(1644,56627600547865),(1645,37783433332423694330839071),(1647,10134282281),(1648,1071984270166507591),(1652,5050909320894186727920939218616524),(1654,95668787273879),(1658,2150170653798360943369593620054020),(1659,1139534415213011077),(1661,414377899526103077),(1662,6912925737),(1663,135802035544228),(1664,1315079681179164693),(1666,224857241853998),(1667,262472608211103519599787155502),(1670,8560226109437932413073),(1672,68726725238869),(1674,623989487689469876103349305497),(1676,88255311515560969450618884),(1677,463926292795433001),(1678,454917443333464069),(1679,67077122302031),(1682,1819482839444660228),(1683,68725584339012),(1684,563005484866117705),(1685,200667986083886),(1686,32038969451236722374393860),(1688,179777265156137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676080,get4 s2676080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1962274c6050189 0xfcc2748aa10546 0x3142338a4b00fa 0x814067806507a6) (w 0x6a453e407d89c2 0x1f9c4088737078e 0xb2c1f6845908ce 0x1f438a8a47150e)) (q (w 0x20c4247806507a6 0xc0203ec4e1040a 0x31600381411026 0x18bc0a381ed0509) (w 0x124465f8691018a 0xb4c16880c5892e 0x20c41e9893d07de 0x312180c4e1000a))) (q (q (w 0x20c41e982d30596 0xc0422b84e1000a 0x13a62b88aa0818b 0xfcc2748a4b0201) (w 0x1a6432486c5018a 0xc0422d8457187a 0x20c41e984970922 0x13840328005019e)) (q (w 0x1bea032c20500fa 0x7c36140c58952 0x7c00d86d28603 0x335c4124491802a) (w 0x138400282d305a2 0x292c41884a70946 0x320c0158ac8892f 0xfcc58281910c9e)))) (q (q (q (w 0x129c67e849707de 0x20c41e980650946 0x1f42708005019e 0x2232032c83108d2) (w 0xe24192407d84ae 0x154c1a440cf871a 0x6c5444469812a 0x140a270c01f092f)) (q (w 0x13a62a381d50af2 0x17ce00a801f0d71 0xc02324c535117d 0x19c2180c0150036) (w 0xab43914659853e 0x1bce04a882c8d3b 0x24fc37c80fd0e05 0x1cde45d871c81fb))) (q (q (w 0x1fe638e81a70db9 0x2e4a409c09102f1 0x76432448258aa6 0x213616683f29063) (w 0x1562446c36f07e5 0xcf245dcc6d0b9e 0x6c010493f8aa6 0x13ca53ec015003e)) (q (w 0x154c2d84a898386 0x1abc1f74a97878e 0x6a40d686da8d5f 0x17ce00d85f28db7) (w 0x2392550c0d10e0d 0x3ec07587e90c72 0x2c162b584f691cb 0x1ea443885470b55))))) (q (q (q (q (w 0x7e43338ae496a3 0x1444122804f15cb 0xf4c2088c91050a 0xfcc0128326977f) (w 0xb346614bc3859a 0x3086254874297af 0x27443a14c4b80ca 0x14441228ae4989b)) (q (w 0x19430d890b071e 0x20f41e9840d009a 0x18e2625cc4b18a3 0x2efa636c0e901ee) (w 0x3125dfc4a700ca 0x1d2a062cbbf027a 0x31d263cc75108d2 0x320a63ac0fb0e6e))) (q (q (w 0x2f5c5e183f311ca 0x23960a38a4b07a6 0x1d2a5e1cbf30fc5 0x7644f585050a9a) (w 0xb141688bc39786 0x320c1a887e907de 0xa1c1e98c750c72 0x1fa60a3812b000a)) (q (w 0xd4431c82d31785 0x219c1f982c506de 0x12a424c83d30fd2 0x4ac5258c4b050e) (w 0x2efc20588e5028e 0x128c25380c5000a 0xfcc1628c788fd3 0x102c47287e901c6)))) (q (q (q (w 0x129c0628005177e 0xf4c24c84a90946 0x137c2b140c59896 0x1fa60ec88be8953) (w 0x1d12062c0c518a1 0x31606288bf975a 0x12641b7864f0552 0x239615a84a70946)) (q (w 0x2d842a385751225 0x292e4e6861a9227 0xa025dfc1cf04d5 0xdac192440b8816) (w 0x18d454e865886d7 0x141f98bc381fe 0x312c15388e49897 0x10440a084a7000a))) (q (q (w 0x31412b807d0816 0x2f0a153cc5107a6 0xfc4076800500fa 0x1f606283d3054e) (w 0x208c16588311035 0x1e542af855d18ce 0x316162806500fa 0xfcc40d80e30165)) (q (w 0x2a2434140b3948e 0xa9e071802d04ee 0x32ec40884690e29 0x156c15387570936) (w 0xb1412e87cd068e 0x95405980c50fce 0x1e542af85610b82 0x1f43d683d300ca)))))) (q (q (q (q (q (w 0x13c50b8756854f 0xf4c15381470822 0x2ac440d42a780fa 0x9e21a3c1c303b2) (w 0x32ec3ab440b81c6 0x95414387150816 0x157c1e985610b82 0x1e543d682a7068e)) (q (w 0x206a153c07d00ca 0x324c2a082d30fd2 0xb1406288230fce 0x9f420680b30a2a) (w 0x5040a385c104aa 0xd342b083d3107a 0xa1c3e6855f0aba 0x1eb41538bdf0e2a))) (q (q (w 0x196032807d0f2a 0x157c1e9856117b9 0x14a2032c07d00ca 0x3cc38c407d9802) (w 0x3cc38e40b38e76 0xdbc32740c58df6 0xa9e0ea89788283 0x1f0a1a3c5930a49)) (q (w 0x7ec10e434d88e2 0x102e1e684da87a7 0x17b44dd440d8c46 0x2ce059815888d3) (w 0x140a24dc86b0eb5 0x17aa2b0c5750a8e 0x1f362a886838c4a 0x1fa604580830d85)))) (q (q (q (w 0x17aa418c2ad0e65 0x25e62a888e58c3e 0x2a2630b85870a49 0xd425e1c13d1329) (w 0x161c30b4bdd98da 0x14fe2ec853e97bf 0x2fc2600c5c318b5 0xfe2828503007e)) (q (w 0x2fc62e285c904ee 0x312e2388481003d 0x2f522c7c2450b1d 0x76c1754bd58356) (w 0x7645f888b898a3 0x12041a64bf18a96 0x15dc16d8508869b 0x2fc61448bf098b7))) (q (q (w 0x125e2388c4b092d 0xd1a633c0750dc5 0x138263ac23300c6 0x20ea63cc46f08fe) (w 0xab439d4c83894e 0x324e4e886fa990f 0xcf41a083930639 0x32b62c385269947)) (q (w 0x1d4265dc5c50a09 0x21943a84cbf93a2 0x118c22986509987 0x33262a585e8998f) (w 0x136a276c4ed07e5 0xa343e64cd38782 0x33762408b9e99af 0x85a671c8650df5))))) (q (q (q (q (w 0x32b2672c1bb037a 0x172c1534cad85e6 0x33ae3e5875a99cf 0x33be1f9814107e1) (w 0x33c6237847f0f85 0x25e24dfc9cd137d 0x30b41784cf3851a 0x2c6c19b82130ac2)) (q (w 0x158267cc3c7105a 0x165c5cf45618376 0x71c27945978466 0xad45eb4d0389be) (w 0x342621b84e097af 0x178a3b3c8bd0ecd 0x16442934d0b8a92 0x344e2fc860e9a1f))) (q (q (w 0x315268bc5910b61 0x2b7c2824d2181fe 0x77c2824adf8a02 0x1642944d2385c2) (w 0xb840ed864880b3 0x1a5e1e386968c93 0x7c00a801b0d79 0x34ce0e7895e9a5f)) (q (w 0x245a687c3071a1d 0xed468b491785b6 0x34d62be82329a2f 0x34de29b85390fd5) (w 0x2f3269cc2510de9 0x2f043094bcd8b22 0x7bc50b87449783 0x9641354d3b8f56)))) (q (q (q (w 0x187c2e189e284b3 0x34f630f85430bc6 0x34fe2fc84770c21 0x1d4a656c1e71959) (w 0xb2c27b4d4190ca 0x112c49e4d43838e 0x350e6a1856b0c26 0x112c6a2c8bd09e1)) (q (w 0x140c62e8c249a8f 0x187c4f185cb0a02 0x2e82612c5430aea 0x14bc5bc4ba18596) (w 0x352631a865896f3 0x18d26a5c1a909b5 0xbac56f4d4d859a 0x35462c086129a9f))) (q (q (w 0x25d26a9c7cf0e89 0xec1bf49758222 0x2f62ed80bc86ff 0x316a322c5dd0c89) (w 0x14e46874c5b8a8a 0x30b63118c2c9a1f 0x1582344c6230d11 0x188c34b45618382)) (q (w 0x2f3629c8bcc8d2f 0x31ca487c2b9121d 0x17742134c73800a 0x1ce63008738884f) (w 0x2fea0a0c2b50281 0x7d463242b58d2e 0x262e15b898a97f7 0x1002632c62319f1))))))) (q (q (q (q (q (q (w 0x48424482750baa 0x2e9c44982ec99f3 0xffc1be85eb09f6 0x170c23d860b0b8e) (w 0x262a27dc6210bce 0x154c632498b95a6 0x31a603c8c6898cb 0x17aa6aac3a90d51)) (q (w 0x338c3814d578516 0x184c2fd8d349ab3 0x1d40af4d358c1e 0x22062a288809ab7) (w 0x526aec085067d 0x9aa1dec3bd0766 0x24343894d5f838a 0x358e51382229ac3))) (q (q (w 0x18419d4d658496 0x23ce09e88f29acf 0xe26b4c7cf0eb5 0x184c4b285fb046e) (w 0x4f40ae403998b2 0x1c8a6b6c0791ad7 0x183a6b7c70101e6 0xe631184830072)) (q (w 0x186a6b8c61f1851 0x1264480890b195a 0xcb41ba82ea9ae7 0x35de07f8d489aeb) (w 0xb0a6bcca5b0465 0x35ee00d801f002a 0x1dfa6bec5cb0c1d 0x1faa481c5391206)))) (q (q (q (w 0x188c2f14d7f928a 0x4c609881589b03 0x8dc304803d1705 0x23dc2f1850115be) (w 0xf42034b8385ba 0x361617389a11b07 0x1afa6c3c0650e99 0x4c00c87210912)) (q (w 0x314c37c4d89803a 0x138c29988f698a7 0x11cc24287c29b17 0x17e453a87c29b1b) (w 0x76c4d04d8f8b9a 0x120c3964d9189c6 0xa843384d9388f6 0x29d42e68b5a9b2b))) (q (q (w 0x33844474d978af6 0x198409e8c910b0e 0x32b44444ce1827a 0x23a2444c9351122) (w 0x4f444448918772 0xd9c32848898932 0x12644218d72995b 0x36661548c529ae7)) (q (w 0x170c2e585ed1511 0x366e5de87509513 0xd9400d801f0579 0x1d6a6cec2e705c6) (w 0xb042024937926e 0x6c00a8a43003e 0x1e449b4a4386ca 0x1d326cfc7eb126f))))) (q (q (q (q (w 0xf442074da1977a 0x369609e8ba29b47 0x20726d3c53b19c1 0x3244253825b03d2) (w 0x1e0c42c8281050a 0x142c0c287ad1b4e 0x1214270481d827a 0x294c5634da788e6)) (q (w 0x1942563cc95097e 0x20746ac4da988be 0x3566154871c903b 0xdd61ba83970035) (w 0x1c8a1cbc0e30ecd 0xaf431f4dab8552 0x5400f83650582 0x303c37383c10036))) (q (q (w 0x188c23d889b09b6 0x95c3e58d589b5b 0x36c66d681a91b5f 0xaa439d4db3903a) (w 0x22fc6d98cc29b6b 0x36ce176863e9987 0x330c6dbcbad0e99 0x303c4744db980ca)) (q (w 0x36ee15481a11b26 0x2fd26dec5c918f5 0x15d416e85450536 0x36fe1ef83fe8537) (w 0x95c62b4dc188e6 0x1bd403a87ea98af 0x2e9c59d83fe9b87 0x172c4f14dc58c16)))) (q (q (q (w 0x170c2e38dc49b8f 0x244c2fc8d9c9b8b 0xb143c34dc996c2 0x183c2e6856b080a) (w 0x11ec3b380e31722 0x372e2e683fe8ecf 0x54a6e6c1ad1b59 0x46c6044dcf932a)) (q (w 0x11cc2428caa9ba3 0xa9c2ca82329ba7 0x151c2ba85cb0bf6 0x21842bd8a42854f) (w 0x2e9c6d945958dce 0xa9c6e44a4388f6 0x7bc17c88a69b67 0x37261d984d0914f))) (q (q (w 0x290a6eac0d10249 0x173431f4dd78b9a 0x48c5c8860f1676 0xdc1cf80ba9bb3) (w 0x2cec1bf84d1035e 0x21845af83b7181e 0x37622cac47b0b2a 0x31ac2ca4dd988f6)) (q (w 0x36022cacc5f1bb2 0x11ec2a18b610b86 0x11ec62081529bb3 0x376e1b282c09883) (w 0x20d2209c1450825 0xaa43984ddd9086 0x20d412286629bbf 0x210c30d890b158e)))))) (q (q (q (q (q (w 0x267c3918859028e 0x1302331c4090f2a 0x365222fc3a908be 0x378e34c8de18496) (w 0x12fc60d8a530cf9 0x379609086f88cfb 0x1444122838f0461 0x186c484827f1202)) (q (w 0x12645d181471086 0x2e8e29c8d168463 0x183a68bc0930671 0x1dd43b04dcb9b96) (w 0x37a63e787429bcf 0x6343c286630461 0x17d44dd87428cc7 0x12f425f8c1b182e))) (q (q (w 0x1e140328601192a 0x198c204899f0f2a 0x267e64e846a8cc7 0x28ea0b7c07f02dd) (w 0x267c25e406d80da 0x28ee60d84be9377 0x32545698a270cf9 0x26ea331c663000a)) (q (w 0x198c00280650c02 0x28ec5698c951186 0x19f62048c7c8cc7 0xf4c51046638cc6) (w 0xa1c04a8553198a 0x1d143a0874b1a6a 0x20d465c8ae487a7 0x186c4218147048a)))) (q (q (q (w 0x198c10288591216 0x2a446ca41478462 0x15341a0423195a6 0x245a331c2dd012a) (w 0x19f40a348358ba2 0x153416e833a828f 0x6c41a8a748677 0x370419e8393063a)) (q (w 0x198e16e80950cc6 0x203c3c78c1d0f4d 0x1ea468d87a08cfb 0x1c4241ac7830f56) (w 0x230e31187010ece 0x19f441a8db1030a 0xbe453f4835828e 0x203c3c787e1122f))) (q (q (w 0x188c6e849bb828e 0x28ee17c888e9443 0x288453ac2951221 0x188c23d85df182f) (w 0x373a4ddc8351376 0x11ec43d848f1b46 0x32766d587829837 0x34ec31187671a81)) (q (w 0x306a64ec689193a 0x1c0a60dc623027a 0x19f464e8c1b1186 0x33f43c7467d828e) (w 0x12d2461c147101e 0x1e7c1ef8d5d0612 0x21ec1e3811b10ea 0x188c53a862308f6))))) (q (q (q (q (w 0x26ec33e88c308f6 0x31ea3cfc5df0812 0x306c19f86ff02da 0xbcc3b483c71136) (w 0x1d9c3b085171a36 0x11ec31184df03de 0x1dcc3af87770ef2 0x5b60a3879f037e)) (q (w 0x155c33e847b182d 0x230c31185df02da 0x155e3118b9082db 0x5b60b685751186) (w 0x19f63f084130ea1 0x372c2bd811905d9 0x365a3bbcb911812 0x6b4269479f88f6))) (q (q (w 0x230e08c83449137 0x36524ddcbbd0ea9 0x15419b4c1794f2 0x2eb43a84c1b8682) (w 0x1dda65cc147193b 0x14723bbc62308f6 0x21ec1e982f3091e 0x36bc3bb831f0de6)) (q (w 0x11ec3118dad0352 0x1d4a1e9ccb902da 0x2eb437d451d975a 0x223a1e9c3d30eef) (w 0x52468c13d11a2 0x2b3a69dc3b5077e 0x23441e94acf80de 0x32e0d580ca91a3)))) (q (q (q (w 0x158423d8db316b9 0x19f42a686629a83 0x5b40a384090e1e 0x188c6a0466391a2) (w 0x23440b686630cfb 0x35060a38d9a8cc7 0x35026cbc2130681 0x198c0b688d10cfa)) (q (w 0x51c33e880e8cc7 0x5b6331816d07a6 0x5b60b686631375 0x51e0b681471985) (w 0x29d21e9ccb91442 0x188c1e9847b0bbe 0x18d21e9c1471972 0x183a331ca791332))) (q (q (w 0x266631188d188f6 0xd1c43a86ff1af1 0x26642e185cb0b9a 0x31ac52d80630a76) (w 0x14ec670862308f6 0xf4c0a38cb902da 0x51e23d829c80c7 0x1cd2031c0631972)) (q (w 0x229c3f0416d8552 0x94c319867487a7 0x188c3b3881e9333 0x1e6462f87008ecf) (w 0x20540318d689377 0x24343874a2180c6 0x18c4dd8a2118be 0x24d43c749bb906a)))))))) (q (q (q (q (q (q (q (w 0x26ee4dd88a705f2 0x187c40a890d0f31 0x1c4a4ddc0631376 0x18c4138c5f1ad6) (w 0x209c62f871300f2 0x26ec41a879300c6 0x18c4dd88270c3e 0x317c6d287089377)) (q (w 0x20d43f080630fd6 0x26ec3f5861f1376 0x374438c49bb80c6 0x24dc03189bb106a) (w 0x165403187eb0f32 0x26ec23d883510be 0x1bd22cac9bb0c46 0x30a42ca483596ae))) (q (q (w 0x24de51085958c3e 0x1e646e887670f61 0x367c3cc476780c6 0x18c2ca87670e32) (w 0x165649b8623126e 0x14a23b3c4991bb9 0x2e3249bc30b0a82 0x71c55849bb838e)) (q (w 0x296e07c89449443 0x1072510ca211035 0x123c30d4a7587ba 0x157c2ae85149563) (w 0x31ae1658a468abf 0xaf2501c5911405 0x288c5d34cb99636 0x350629e85229987)))) (q (q (q (w 0xd4c1df8599194d 0xa2c4d24599844a 0x7ae0f481ea9ad7 0x189440b4d7984fe) (w 0x35ae3db8d6a9b37 0x230e20388c307fd 0x1ff441087bf0fd9 0x24a42914d9f902e)) (q (w 0xb2c56249298a4a 0x36be11781829b47 0x1ea26d8c46f1a25 0x175a5cac951172a) (w 0x36ba6d9c1bf0382 0x1943d24daf803a 0x19435f4dcf8f46 0x1dc46eec0631ba3))) (q (q (w 0x37ae00e80130032 0x37226f6c3050839 0x12c46f64dc98962 0xaf455a83c89bdb) (w 0x6c00f80150922 0x6cc03288e89bdf 0x37c62e8852c91d3 0x10726f9c5dd083a)) (q (w 0x6c18d4df58ba2 0x12c46024df78726 0x28e62e18a38980b 0x10fc2594df98c16) (w 0x56221fc41f0846 0x19b26fdc15d004a 0x14c42914dfd8546 0xffa6ffc5d909c6))))) (q (q (q (q (w 0x2982700cd9d08f2 0x29862e185cd0bda 0xfc40228029121d 0x380e0ac815f07ee) (w 0x57402380490a2d 0x11c6504517955a 0xa146fd815d04b6 0x38165268aa70502)) (q (w 0x381e2e485d50839 0x82704c6251851 0x116423086bf09de 0x14c428244ef8896) (w 0x19403187f09c17 0x383e081878c9c1b 0x25443d086870f05 0x16ec2f04e118f46))) (q (q (w 0x70429449bb9376 0x17741858e13837a 0x306465c4e158ee2 0xc2c2ee8bbb066e) (w 0x1e940318dce9973 0x386623883649c2f 0x386e17f86910cd9 0x27b60e081bd13d9)) (q (w 0x176c4d882ab0e0d 0x387600c8013003a 0x1ae270fc5ef17bd 0x742a88e21983a) (w 0x1de2711c0190026 0x1dd2711ce230a6e 0x388c3b087758516 0xa2c5b54e1d9c3a)))) (q (q (q (w 0x30743694b6b8bb6 0x325c14686b91ae2 0x38743c08b6b0e0e 0x2dae00c8013003a) (w 0x1d7c66b87670ee5 0xaac3c04767983a 0x38763b488930c3e 0x1d9c70e828d1c41)) (q (w 0x1dc400c8013003a 0x643ba870716d6 0x1e023b3c01d0026 0x14dc29289031c3e) (w 0x6f40e0877f0bb2 0x14942c883190ef2 0x1de42ec85370a52 0x2dac0e081bd0ece))) (q (q (w 0x1d9e37f80190efe 0x2d923bac57516f1 0x9fc3b68b8d0412 0x36cc2dc85b507ba) (w 0xbcc2928a8917be 0x7040de85dd0a52 0x1b343ba86bb0d72 0x4c00e81bb1bba)) (q (w 0xf746d942098032 0x33c25c864e9207 0xb2c49e8563064a 0x1c1c481876d0552) (w 0x16d42db8ce5050e 0x186c5448bdf0866 0x6ec3ba86bb0412 0xbcc35e877b0eca)))))) (q (q (q (q (q (w 0x177429285870a52 0x4c3c08ddd0d9a 0x6f40e08019003a 0x8262408e18819f) (w 0x7042ee8e1f0a49 0x33e3bc80cf037a 0x7040de801900f9 0x1dc45d6874880fb)) (q (w 0x7400c8013019e 0x10ce4e88740819f 0xab43b0889504f1 0x240e0dd81bf0556) (w 0x1e021b5c36f06d5 0x1dc46ee80651206 0x2a2600e80190026 0x12141e282a90e0d))) (q (q (w 0x1e0454788ed0042 0x4c35f83dd1206 0x2a6a476c019003a 0x31fc49e84b90496) (w 0x1a6429d86c50d72 0xb2c19283a510ba 0x7451a852f0d76 0x1dec3b280190026)) (q (w 0x1ad635a84ac96d7 0x82426a85a709a5 0x123c3b987210352 0x169e41d8847055a) (w 0x6a4241862309a9 0x2a7465683649c33 0x840c188c70542 0x123c25584a51c32)))) (q (q (q (w 0x8bc00c8013003a 0x60e188877b0eca 0x8c431a80fb1099 0x386420a8db28463) (w 0x12c09f82310e42 0x210c48588590bda 0x2dac3b981830c32 0xbcc3b285a70f02)) (q (w 0x17744f6831111da 0x1af40678a890ef2 0x1d0400e80190026 0x8c60958c908307) (w 0x33c28d8ab1083e 0x33e00c81830b0e 0x1dc46ee84330f01 0x64009801d019e))) (q (q (w 0x38540328902819f 0x60e06787790a72 0x377420ac5391c29 0x4c00e81830f02) (w 0x33e06787790032 0x240a0c1c0650ed9 0x646ee878107d2 0x60e0c18013003a)) (q (w 0x146e0e081bb0a05 0x60e37f81830ecd 0x8217bcb4705ed 0x1e042d3ca8f0552) (w 0x7400986bf1206 0x151447b484d8032 0x7442686cc918f 0x9e2426c0190026))))) (q (q (q (q (w 0x6fc426876114c6 0x9e2426c0190376 0x23b63b081bb037e 0x7bc53f868d1215) (w 0x33c6f381630d1b 0x7400c80130d9a 0x1d7c1438de69207 0x60c47687611206)) (q (w 0x274a476c6ff0ece 0x32481c1c10376 0x3612b80ed01fe 0x2c544c58a35137d) (w 0x1d9424586230ee6 0x196433983670ef6 0xaa414f87810e42 0x95c59f877b0556))) (q (q (w 0x23b437f8767019e 0x5cc60382909317 0xd943118db0937f 0x27b6095886293a7) (w 0x12c44da8a89883e 0x26d624181a913a6 0x21741eb891d1911 0x1d7c2b086bb0952)) (q (w 0x1d9451a8c1d0ca2 0x2cfc32c8637053e 0xaa439089b50ee6 0x33c42682ab0f02) (w 0x1b344c5877b04ae 0x7437f87670306 0x213647680190026 0x299a116c0ed0459)))) (q (q (q (w 0x1dcc3a4884d0b12 0x1e041548721136a 0x262c06788ed0556 0x4c00e81830d9a) (w 0x33e3b386ff0032 0x231a0c1c3d707e1 0xc6a37fc1c10376 0x267413c47218726)) (q (w 0x6ec49747678ec2 0xd742ff484d8382 0x8bc2ed807b1b66 0x3e44dd407b87ba) (w 0x3e413c8760918f 0x23b60dd81bf01c6 0x1dec3b28ae705fd 0x14565a2851485ff))) (q (q (w 0x17fa3b2c47d080d 0x36cc117807b095e 0x1d9a03dc5db07ba 0x640df82ab055a) (w 0x177449b41bf8376 0x17fe23e8adc845f 0x10723b3c5bb1a8d 0x4d43a4477b8bb6)) (q (w 0x3a407b8634925f 0x176429e8248926f 0x2676258805a9317 0x100a4dac4af00b5) (w 0x45c36649d38232 0x119c5a64b45820e 0x2dae0618280968f 0x13f606e84fd0805))))))) (q (q (q (q (q (q (w 0x308a603c3111405 0x360a611c225046e 0xb741a24cad8082 0x150c2bb85009a8f) (w 0x351e6a38bf49b07 0x32b26d9c5430bd5 0x27ee08c803513f6 0x108c21b83991b39)) (q (w 0x379e2ee83dd0e7e 0x1774291839d0839 0xe6c1ce841e9c2b 0x2bae03c8aea9c33) (w 0x92270ec12b11a9 0x11d400a405980b2 0xc444e24e21890e 0x11b420049c58bba))) (q (q (w 0xa1c5f94e2387ba 0x264e033899297e7 0xeba590c3e11641 0xebe26084bd0712) (w 0x36ca11ac23506fd 0x1544508437f8c4a 0x3896149828f0c42 0x35161f985bb1a89)) (q (w 0x31463ba8c510d95 0x2ee2713c4af00ed 0x138c7054bb9876e 0xf2618583c89c17) (w 0xd024e9c2df13a5 0x11d42004e298b4a 0x2fd42e885049c57 0x1d92716c2dd0a92)))) (q (q (q (w 0x43c2004765822a 0x153c61a4e2f87c2 0x100c267835e9c63 0x30743cd435f974e) (w 0x366c61487cd1052 0x287a719c4fb096e 0x2dcc0bc8401006e 0xde0d4847d0eca)) (q (w 0x38cc3d98d9b18bd 0x1a9250fc4fb096e 0xaf419a80db09fa 0x133c0b98b7302f2) (w 0x9d219ac40113ce 0xcd619a84cf8baa 0xcd44fd8bdb06bd 0xd7e07e815e866b))) (q (q (w 0x1a9622c88410981 0x12324fdc14b0845 0x29a2719c35306ba 0x123c65a4a698a92) (w 0x2ad418280149c6b 0xe541bb84e0956b 0x22542004e37886e 0x38e61f4844b08c2)) (q (w 0x13825ffc2e317fd 0x1e921dcc3c30772 0x150c3a28c3b13a2 0x228450f8dce9c77) (w 0x38fe390841e9c7b 0x13440b38393083d 0x1eca720c4b1181e 0x38ee71d8e439a7a))))) (q (q (q (q (w 0x1b8a722c11102e1 0x21445324e4784a2 0x1ea429b854f0f56 0x214666b87831c76) (w 0x373a532c83b0f65 0x102461387b308f6 0x12c463c8a649c77 0x38ee2478e3b0f4a)) (q (w 0x1382205c1ad0815 0x392625888b39166 0x1ecc3108dcf1b62 0x178a725ce3b184e) (w 0x10043d285c710a2 0x392c6d6816b1156 0x1ecc3108e3d1c76 0x52c3834851984e))) (q (q (w 0x1b8c12887829c77 0x21464288cd7185e 0x214271dc14d1c75 0x123c42c48518c4a) (w 0x392e51184009c7b 0x2842726c5550bc5 0x187c5924e4f8a86 0x1e8471887b29ca3)) (q (w 0x394c5d687a49ca7 0x36943814e538e8a 0x395272bccf31cab 0x395610285df10fa) (w 0x1eaa72bce570f65 0x1e0c2ca890d13b6 0x373c729831f1cae 0x227a72bc7b30812)))) (q (q (q (w 0x165424c861f1446 0xc7c3d984091b9e 0x395672b8e551ca6 0x254272bc5511869) (w 0x1d12489c2c51226 0x2e7472cc7031602 0x39543d287b30c3e 0x396e4a484be973b)) (q (w 0x2e743c189451ca5 0x49272ec15501fa 0xc6c46b8e5f801e 0x176c2118c0b16e2) (w 0x34f43738e1d07ba 0x39743d1861f1ae2 0x394c18f87b302aa 0x2e743c18e550f4a))) (q (q (w 0xf746618e3a96e3 0x1e945b887031292 0x34f41764b719caa 0x12dc18f84b306ae) (w 0xffc5d38e530f66 0x2dc45598c0b1b4e 0x1e942ed87b307ba 0x210c49e4b719caa)) (q (w 0x2dc44c687a29987 0x1eca5b8c9490e4a 0x31fc2f04d3d9ae2 0xd44636815e9c3b) (w 0xe941d482fd14aa 0xfa44a88e11128e 0x1e418f87ad0f3a 0x2a544554e5d8f06)))))) (q (q (q (q (q (w 0x1e472e87a30912 0x394c5b88b9d0f06 0x1e947218d3d0f56 0x13c272ec7b31caa) (w 0x2a7e26f832b153e 0xfda730c25d04fd 0x398431c8c73187a 0x1c403487ad0f3a)) (q (w 0x7bc3ce8a35153e 0x1e8c4a88a3d0b12 0xc7c72e8703151e 0x2e743c18b71031a) (w 0x1eac72187a91ca6 0x1ecc72a87a51a7a 0x31e466984e0953f 0x13825b8cdb113aa))) (q (q (w 0xd7a5cec3b70782 0x3924268435f8906 0x373c6d88b9d06be 0x1e43d9862107d2) (w 0x1e9c42887031ca6 0x38943d2435f953e 0xd7c3d1859509f6 0x2144729831f040a)) (q (w 0x139c3d98a9f0f4e 0x1e0c72b87b286bf 0x15446c04cd386be 0x373c23d8d3d9b8a) (w 0x139c1af878319a6 0x1ecc3108e53063e 0x373a1afca9f0f4e 0x1e9c3d986211bb2)))) (q (q (q (w 0x334e1af87a9153e 0x26743bd872109b1 0x334a390c5db0962 0x18841af87a91c9e) (w 0xd7e3d98a9f0f4e 0xee23bdc1ab09b5 0xee626a84db095e 0x11c4602848109c1)) (q (w 0x13521dcc1ab0772 0x125e4ea8c85092e 0x9443c185511875 0xd7c50d83b90dc6) (w 0x2a7e17e83268773 0x254a642c25b03d5 0x34224a9c2f30616 0x142402d8c0b0aee))) (q (q (w 0x38ec0f087071976 0x100c46181190212 0x38042704cd387ba 0x108422085d69a13) (w 0x175a06ac0d101aa 0x100c21d8de701b6 0x17741ee80d50802 0x177460340db89c6)) (q (w 0x175e2bb86ca8877 0x1c92603ccc51c75 0x112c2308405021a 0x1ecc2b585ef0c0e) (w 0x2a826c0c7390a02 0x389c4da8401174e 0xf744e28d0908da 0x4406d4aa18bba))))) (q (q (q (q (w 0xc5c71d84229a13 0x37162ee8707024a 0x36c3d38d9d1b01 0x10ec28584e71542) (w 0x32f46c8870707ba 0x2a863b084e30a5e 0x42406d8d9d0805 0x34242704d8187ba)) (q (w 0x138c3b08b390aee 0x373e550852f0876 0x15e42808d091b39 0x10ec27187611b9e) (w 0xf42024dcf8a5e 0x15e444581e10896 0x1b2c28287b30ad6 0x138c28584e70e72))) (q (q (w 0x2a7433644058a5e 0x161c1818a850d22 0xc9c3438523070e 0x1e84021831700f2) (w 0xb1417382dd0e0e 0xf7420487ad080a 0x14bc27185dd0a16 0x101655087831b9e)) (q (w 0x38ec6c0896106c1 0xf743b082e71b3a 0x15e466949618bba 0x1c0c4b0852f0d96) (w 0x14bc21d8aa1080a 0x25861568894880b 0xfa4445844b0802 0x139c438856b07ba)))) (q (q (q (w 0x334e1798a7e9543 0x1e0c20287ab083e 0x1eca6c0c2e71c76 0x1e9c25e8e390c22) (w 0x123c2578441086e 0x36741ee8aa11b02 0x36065db84008883 0x13226e7c3dd086e)) (q (w 0x4ac0ad81ef100e 0xbcc34d841f0cb6 0x1a1c19383870752 0x1eac27387ad0f3a) (w 0x1e8403c82c5080a 0x11b46c04de785ba 0xf746e78de70f4e 0x1c0c6ce84290f06))) (q (q (w 0x110616e87a10882 0x1e9c4a280e31c95 0x36061ee848f0962 0xc9c1798cdf083d) (w 0x10143d580791b02 0x1e0c16e87a1058a 0x37dc20f4cdf8882 0x140c59c8ca7072a)) (q (w 0x2a846058e190b8a 0xd7466f87031c76 0xb9c20283dd0882 0x21c2220c2dd05c6) (w 0x112c2d6856b1116 0xe4c38381090802 0xf742738e190626 0x2a861738e3b083e))))))))) (q (q (q (q (q (q (q (q (w 0x184227fc4ff0431 0x337e6d38b398bf2 0x16ac31389611c45 0x281c2c383e90bbe) (w 0x25863008d9d0f66 0x36744b08cdf0f65 0x322c04184fe92c3 0x25844388c27196a)) (q (w 0x38ec16e84e70ec2 0x16b2220c44105ce 0x123c1ca883b10e2 0x38ec2208e191542) (w 0x18ba220c2e709ce 0x250227fc06f00ce 0x25863d389418896 0x385c26584cd16e1))) (q (q (w 0x7ac1414aa192c2 0x29d265ac5bf07ae 0x252425d4cdf8bba 0x373e16383f69b03) (w 0x133471b84971379 0x1ecc4a087a70996 0x11b45ce44979542 0x1e9403287a312c2)) (q (w 0x3f44334497892e 0x2e7423684710f46 0x125c3d888510896 0x219c1dc87a490cf) (w 0x1e9c26584970f62 0x354c3d244cb9282 0x25062ed8a7490cf 0xa044e685bf18e1)))) (q (q (q (w 0xb5a4b0c5ef0c2e 0x7bc48542d78d16 0x183c2d286108d17 0x28e4247883b0f66) (w 0x1f6c2658c07083e 0x1aa427847db812a 0x112c1ff82c5137b 0x12fc25e8c950716)) (q (w 0x385c3d4879d07ba 0x16346954aa18f66 0x1e9a603c6a90ae2 0xb4425d87a314ae) (w 0x1ec470b836f06d2 0x34ae16287b306be 0x242a223c553088d 0x111c3c1868b0b1e))) (q (q (w 0xe8c1c5866f0d92 0x1c0c25f87ad0f3a 0x18642fa861b1482 0xf244e687aa888f) (w 0x1e744a884470f4e 0x186c30c85f5144e 0xd7c3d887b31c2e 0x111e16284e71076)) (q (w 0x186c52b8aa10f4d 0x385c30c85f50b6a 0x20ec3d9835f0f62 0x1b2634587828b1f) (w 0x1e8a520c5530f56 0x139c162858f088e 0x111c60384f0888f 0x186c51387ad0f3a))))) (q (q (q (q (w 0x20ec30c85f50b6a 0x1e9c23d8b5a888f 0x15ac1b683730976 0x158c69587a309e2) (w 0x17b43d98843088e 0x111e41d86190b6a 0x161c5ae84970b5d 0x1ec430c861b0bda)) (q (w 0x125e3d9857506be 0x1eb438180fd1c05 0x163e55c8b408ac7 0x18403a83490f41) (w 0x301e71d88869683 0x1734308859d0c1d 0x1d12695c5d117c6 0x1ab46d84d5394ce))) (q (q (w 0x29bc6d34de78f4e 0xd7c3d88e170016 0xe2c6a94df78c02 0x12fc54886511aa7) (w 0x1eb43ce8a27192a 0x1e8c34b87a714aa 0x161c28a4df79bee 0x1e9c4a48df69c03)) (q (w 0xbcc2894df78d2e 0x2db60468b6c9c47 0x1342382c3530e09 0x1e9c35683c718f2) (w 0x37dc22387a89c4b 0x2732223c48f0e8a 0x12845138c95146a 0x1eac179879d10e6)))) (q (q (q (w 0x38946fb87a90616 0x1ec470b8305088e 0x111e3a2860106be 0x38962bd847f0c25) (w 0x16ba71bc7a70d5a 0x1a4e6ca86931c02 0xe8416280b91381 0x15ac2cd86e3158a)) (q (w 0x137c125869304a2 0x154c29c87830f56 0x11ec2418b1f0e4a 0x13841c284b11b92) (w 0xc7c20487ad1c6e 0x379c2238df70f52 0x1e9c3568b71078e 0x18041af87b11c2e))) (q (q (w 0x26322cdc9490173 0x313c3d186939292 0xd7c3d880b91c2e 0x31fc1f94de78c02) (w 0x19ac33d82b09c03 0x12fc33dcd53144e 0xd9c3d6879d14aa 0x313c3d18de70b36)) (q (w 0x18041af87b11c2e 0x21746c04d538172 0x2e43d48d8188ae 0x263433d4de79bee) (w 0x1eb43ce8e5b0b36 0x379c30080b90852 0x1e8c34987248cf7 0x138405c8da708ee)))))) (q (q (q (q (q (w 0x258c30c44779aa6 0x1a2c3ed87828d27 0xb144a486928e4b 0x15ac33d87a307fe) (w 0x13841f184771672 0x37dc3d48e171aa6 0x2e4300835f0f62 0x17745208b1a88ef)) (q (w 0x1c0c20f841d1c76 0x11dc1da84471602 0x18041af87b11c2e 0x166e3a2859b0172) (w 0x1e0c2a987db163d 0xd4c22387ab0d16 0x2c04381848f076a 0x166c3a280b91bee))) (q (q (w 0xd7c3d88e1708ee 0x32e446f459b8c02 0x1c0c2cd85dd0a72 0x10243b087451602) (w 0xd7c3d8831f1c2e 0x11dc1da80b90c02 0x19c42fa8b168b37 0x7bc5558bfb0ca2)) (q (w 0x12a43d6879d0f06 0x17445e687ab07a2 0x166c1ee87a30b8e 0x18041af87b11c2e) (w 0x1ea405c8477070a 0x154c58f40b99bee 0xd4c2238df70172 0x11dc70b83dd076a)))) (q (q (q (w 0x18041af87b10b36 0x368c25486a88173 0xb3401583f2888f 0x289c52541d183a2) (w 0x12a6163898288ef 0x1aa221dc52f0875 0x2e43d0879d1666 0x13c46c0859b8c02)) (q (w 0x12e430c467b94a2 0x4040038303064a 0x19ac34d86430d22 0x18541c78324800f) (w 0xc9a30ac49d074a 0x1a4400080250606 0x116c30a869b000e 0x137c254893d0bc2))) (q (q (w 0x294433d85b50b76 0x10243d6879d12a2 0x2e43d087a91c2e 0x1e300835f0f62) (w 0x2b1417b8a530d51 0x37141b387ab09be 0x42444a82c505da 0x10041ff8ba7151e)) (q (w 0x1c3d183dd1b4e 0x1ea405c87a10f3a 0xd7c3d881551c2e 0x36c445944a98c02) (w 0x12a43d386ad18f2 0xc9c026815c8953 0x16d430a8acb00ce 0x166c5ca84f101ee))))) (q (q (q (q (w 0x1ea452887ad0f3a 0x254430087a10e06 0xc0a321c4570172 0x19ee192832b0092) (w 0x1a2e24e83a50975 0x1a4e27185351979 0x1f6e07b890f07dd 0xcea0cac3170329)) (q (w 0x396219dc0870612 0x22ce186841f1c76 0xc3405c817b0f65 0x20b466c878282f7) (w 0x106c3d588b30f4e 0x1c0c186800f0bba 0x5ee0bd874500a2 0x16c24780b914c9))) (q (q (w 0x5ee1ee87a102f6 0x1eac20f848f0e49 0xc340bd8c07029a 0x5ee3d083dd001e) (w 0x1ecc392c47d1435 0x1c1c08481530802 0x237e08c8a049167 0x1eaa459c3dd1166)) (q (w 0x20c0ca87830d1a 0x1a361ee88b3029a 0x1d14459c44b1611 0x1c1c08488ab1293) (w 0x1e840bd808d12c7 0x1b8c2478b5682f7 0x5ee0bd807f191a 0xf740bd88df12c5)))) (q (q (q (w 0x5ec34687a682f7 0x304265819c82f7 0x46450d8099034e 0x67c21a817c8133) (w 0x195431a80a7034a 0x264371824f0ce2 0x96c12e8a1b031a 0x8c3d6879d0502)) (q (w 0x1d1471d812b02f6 0x2e9c45987a68133 0xf7404c87b319ee 0x1b2204cc7451c76) (w 0x101422087ab0a8e 0xf744598aa107fe 0x18642fa85b50c36 0x2cec5ad40a79076))) (q (q (w 0x33dc23d8a57092e 0x2e405387a70d5a 0x20ec30c87b30bda 0x3062478745014f) (w 0x23420cfc1151181 0x67c50d87b30d5a 0x1d1405384a10f4e 0xf7406084210b86)) (q (w 0x1002053c09902f6 0xfa444a80c1993e 0x2acc4288c0b055a 0x29c3d8835f0bb6) (w 0xbb204cc3dd0132 0x34415f40a78e0a 0x5ee4a08c331566 0x67e45589490f4d))))))) (q (q (q (q (q (q (w 0x11f41ee81531349 0x67e1ee8401033e 0x1122202c0171cbd 0x1382069c3ff01a6) (w 0x1c0a21ac4af0962 0x1c0c0ac8099026a 0x67c3a2809901c6 0x67e3b58ac68133)) (q (w 0xf745d3817b1155 0x132e1d28b4e8883 0x137c4fb85171941 0x1b2649085e08d1b) (w 0x21463cd828d0e35 0x84c294832f1c15 0x176427185490422 0xcbe1f2814e8427))) (q (q (w 0x1bf407a80271139 0x1c34078872e9183 0x238e1f388e291bf 0x1cb247cc3e711f1) (w 0xb942834921855a 0x1214308494983be 0x1c2c032870c92c7 0x1e2c032878c9307)) (q (w 0x29066ce8500940b 0x29963fd80651011 0x100c1ff84750809 0x160c7054aa187be) (w 0x14c42718d9d1482 0x2b2e16589228b07 0xafc15e85390679 0x1940318da0962f)))) (q (q (q (w 0x1b43d7862e9673 0x1b2c6308774969f 0x117c3284b578aea 0x15142814b958542) (w 0x7040dd8575180f 0x24dc1eb85e09867 0x1bc32b865d0c52 0x1f6c1fb4c6180ce)) (q (w 0x330454e86d08fb7 0x222c1b68bec8da3 0x12bc26c436d86d6 0x327e09e828497db) (w 0x364265cc47b1ba5 0x176c4d84cbd8a6a 0x25d60d389749aa7 0x31025eac48317a9))) (q (q (w 0x17646a04c418c42 0x280e2978a029a83 0x27ea4dac3e31369 0x158415349fb87ca) (w 0x15861888e14854f 0x31426c0c3651bdd 0x39c12c4c518aea 0x36465438dfc84b3)) (q (w 0x32d2006c0050019 0x3e46a242b98572 0x351616d85d6996b 0x359a6d3cbad0eb9) (w 0xedc1d04d67858a 0x323c16d8d809b8b 0x360628583c90876 0x20046e9c0650fe5))))) (q (q (q (q (w 0x57409c8c6c9bcf 0xd4427f8def82be 0x37ba6fbc49d0ed6 0x116434d83511272) (w 0x22d249cc457089a 0x1bc033863918da 0x53436b4dfd9bde 0xa5c1404e158296)) (q (w 0x138c2998884852f 0xf4c40748858bba 0x26e47058e2d0ffe 0xf4e0ef82e70246) (w 0x360c00d83151405 0x1d2a501c5d909c6 0x1e2445181ef142e 0xa2c2ef87cd0c4a))) (q (q (w 0x18942f385d90fca 0x2f3a451c7a10516 0x35d42d64bcf821a 0x177429181df1aeb) (w 0x14bc3658b7909c6 0x38b62a18c3a9b07 0x321271bc2890a7d 0x18c3fa4e4384ba)) (q (w 0x11a45e94e4980ca 0x200c72488270eaa 0x2ee62588bb888d3 0x124450ec4b11439) (w 0x11a42418db10916 0xe342b444698c46 0xa0472182848ad3 0xe245934e43800a)))) (q (q (q (w 0x18c3c543898716 0x2ff41af4e4b8f36 0x394e1db83009c9f 0xa0272ac37708da) (w 0xc04257880b1346 0x1ecc12b84d5181e 0x202a607ca1f0516 0x131c559886590ca)) (q (w 0x39541e08c0f02ce 0x287c14587b30eba 0x2ace60a875c898f 0x1eca607c211067d) (w 0x153c61d4e559566 0x3966154873c9caf 0x29643ae4e5b8352 0x1d7272fc0f31cbb))) (q (q (w 0x1edc7274e61906e 0x1cf42ed8e5f0e36 0x243c27f8a9e9c9f 0xf541eb82f70d36) (w 0x397e3e6879a953f 0x3952409c1ad1025 0x1e6c72f88510512 0xa0464282849cab)) (q (w 0x275c4d1883c990b 0x287c3fe88a11016 0x1ecc432875c907b 0x136a432c83d0516) (w 0x302a450c8ab02d6 0xc044e2872102ce 0x395c450846d08f2 0x176c41e83dd098e)))))) (q (q (q (q (q (w 0x6a472744c790ca 0x131e26387fd10ca 0x12c418084810f6d 0x219426384d917da) (w 0x131e41e828b0f66 0x1ecc2638d4b1cb1 0xc02263c83d0516 0x396c26a84af0782)) (q (w 0x20f414587b31c82 0x1da26ac4c710ca 0xddc729825717a2 0x176c26384d50986) (w 0x20f414587b310ca 0x131e0468e448987 0x130e25b8d9b0985 0x135619b837b163d))) (q (q (w 0x20a4390c1ef1309 0x130c38d8e551852 0x246a261c4b71b36 0x11f45e2483d858a) (w 0xf7c2368b8e90cb 0x20e608b88389143 0x1bdc41c82510f35 0x20e608b8179035a)) (q (w 0x246e08b81070d85 0x262218cc3190491 0x31ea4c2c0e30226 0x1943fe87cb04aa) (w 0x1b0a4c4c75d050e 0x3432044c08900fe 0x299c3ae49a38616 0x5340a586c293af)))) (q (q (q (w 0xf7c2368874943f 0x2fb66d3880a97a3 0x1bda686c479078a 0x366e0d68d4b84a2) (w 0x29fc179894d083d 0x12c44148e4583de 0x369c40583dd138a 0x343418082870f36)) (q (w 0x333c727c81717a2 0x333e40b879b1b36 0x27bc25883131761 0x393c66789891016) (w 0x205c5e88d0d0602 0x18ac25e49898236 0x202c1e2844b199f 0x1f3e3ae89890f9e))) (q (q (w 0x26265658d550981 0x70c0a18ad503f1 0x9ec11082971556 0x199c33f81130562) (w 0x2ccc22d8c3d0e7a 0x20bc4108a0f1462 0x1f3c3fe82670fb2 0x2f5a0fcc31f040a)) (q (w 0x263402183f7093e 0x1cf436183d708b6 0x38c0898117130a 0x28fc0fc852b0fa2) (w 0x7e63e787fd105e 0x92c513898d0445 0x99c41781f90f36 0x7e625087cf0ffa))))) (q (q (q (q (w 0x63455382970445 0x8860958267105e 0xa14140825d03d5 0x1f64417879b0542) (w 0xac6315898c852f 0xa5c1438839102e 0x8c04682210e7a 0x194405812b143e)) (q (w 0x2bf2046c7cf0ffa 0xc3404a81d90aa6 0x19440581070d86 0x88608b87cf0ffa) (w 0x88467f88c90845 0x41c50f86c3061a 0x1ff4032880b022e 0x287a110c2870f9e))) (q (q (w 0x8845f9827b03ae 0x1f3c3fe80651016 0xa1c0fc4221850e 0x205c0fcc2210fda) (w 0x1f4c3f4449f9072 0x1d72295c28702ea 0x14ac50f8165093e 0x1f3c3fe80651016)) (q (w 0x31dc3f44165850e 0x194405816502f2 0x59614387cf0ffa 0x2b420fcc1f90eb9) (w 0x93c15084f708ca 0x1bdc0d4873d0416 0x7e440b881302e6 0x76450f8821141e)))) (q (q (q (w 0x202c0b281c303ae 0x8843f6828700ca 0x243a0b2c7cf0ffa 0xb1c16688430956) (w 0x38c41783f707e2 0x1ff411087ed0086 0x41c361875d0f9e 0x36520fcc165022e)) (q (w 0x12ac41486990b16 0xf444218617032a 0xf463ec882f0b6e 0x123c64585470435) (w 0x764349882908ee 0x1f641e885e11042 0x1944058a1f01c6 0x1d7411087ed0fd2))) (q (q (w 0xa1c08b81070d86 0x1cf40fc845508ca 0x1f3c3fe81650226 0xf541eb8bd682cb) (w 0x11120fcc3f707e2 0x29fc414421b829a 0x378409f8d4c8443 0x12ac1e8885907e6)) (q (w 0x38c089873d0eba 0x10c3ec882f02e2 0x94437b8089029a 0x19440581650f36) (w 0xd0c00b87cf0ffa 0x378a1e8c7ed0696 0x7e439e846508aa 0xf440b880e30226)))))))) (q (q (q (q (q (q (q (w 0x1fb412886f70112 0x5c3cd87d9105e 0x194405814d0086 0x2263e787fd02ca) (w 0x20a444385dd1be1 0x186c0f381ef0b0e 0xc3420f848f1216 0x194405814d0112)) (q (w 0x5943e787fd0f36 0x17741858df08113 0x7bc2c38829110e 0xf46485861b03ce) (w 0x107c179830b0441 0x202c04683d1091e 0x1ff40b2879b00ca 0x15dc4a4408d8f9e))) (q (q (w 0x5c40308b651042 0x1dc08b85d10602 0x177439f83110842 0x107c1798a7f1052) (w 0x1e6c032880b0f02 0x8863e787fd02ca 0x1845b2852f1041 0x1494271882087a3)) (q (w 0x17742c383d116ca 0xf4603080651016 0xbcc29685d10845 0x20a42ee817107a2) (w 0x186c0f381ef0b0e 0x202c110848f1216 0x1e6c044891b00ca 0x1fb43e787fd02ca)))) (q (q (q (w 0x92c5ca4089811a 0x33ba046c98d093a 0x7b4252829718e6 0xe4431585bf04ba) (w 0xa04142875d0046 0x4ac50f8c9110b2 0x99c3ec882f0112 0x1e6c032880b02aa)) (q (w 0x2263e787fd02ca 0x116c2618ccf102d 0x1e6c6a581a70e7a 0x130c40b808902ca) (w 0x8863e787fd1066 0x69c40b82b10e79 0x22412886f7035a 0x1f3c3fe81650f36))) (q (q (w 0x18d453c88b48113 0x94a036c06d1bc2 0x5960af806b80d6 0x18cc31a8a790cea) (w 0x4e40978a9d1b2a 0x352214bce050542 0xa5a158c0051182 0x14702813900da)) (q (w 0x2a1456c8ae480db 0xac411182991556 0x2a740028e050272 0xa5e285806d149a) (w 0x281c1518ad90da1 0xa5e28582970bde 0x1470281350ea9 0x243a14bc2970563))))) (q (q (q (q (w 0xb2c1fb85e106e6 0x1d3a222cda307a3 0x13463644559502 0xd441d88bc902ba) (w 0x2adc6948a7b070e 0x11de03c82cb128e 0x1e9408188050f7a 0x1cba24fc4e7118e)) (q (w 0x251407180f30072 0x1ffc102849f1016 0x139c46387a50206 0x14ae6368b30893f) (w 0x2cdc23185bb1279 0xd443298c888a5b 0x194e2df83d507ae 0x8e611c83830b09))) (q (q (w 0x2e221c1c30f1625 0x118c30346678a7a 0x332c107467f8ada 0x1bde68e81c909ba) (w 0xee23e7c9a70501 0xee645f87a50c4a 0x1e9a3f4c9370ce1 0xd7e1af83b91366)) (q (w 0x17441a2803511ed 0x204e45f87a48773 0x344241ccdfd06a1 0x22fe36383510ade) (w 0x1942464c9af0f49 0x10ac30c48f7950a 0x9441d8491b8bea 0x294c04649499236)))) (q (q (q (w 0x2ccc48288f6811b 0x2c8c52a8739058a 0x142c3ce87ad0496 0x139c05c87a10f46) (w 0x1c1e082870691ef 0xcac34a83870605 0x26160ab8c6d064e 0x1bc63085bb1a31)) (q (w 0x158a4d3c15f0bc2 0x120c1c280fd1b9e 0x2e43d0844b18f2 0x15ac4a88ac481fb) (w 0x3f414e86130f52 0x158e25b80b90d5a 0x1ecc35684970951 0x12c424784b7184e))) (q (q (w 0x9043408606892f 0x19444fb856f047a 0x12a634c86c50546 0x1462340c0991025) (w 0x22fa28cc23d0482 0xb1c34346ad8ce6 0x11644a549b38752 0x29346fb494b8f46)) (q (w 0x1e743d68d651366 0x28d43d980b90f42 0x88c0f78aaa9367 0x23412588f70f56) (w 0x1e8c3d980b90f42 0x26cc00387ad0f3a 0x1e8c3ce87ad011a 0x1e0c3d980b90f42)))))) (q (q (q (q (q (w 0x219a046c7a71296 0x2363d3808d0132 0x2e43d980991191 0x26bc3d948678f4e) (w 0x154c31385aa9193 0x281c2c3888b0ad6 0x1ecc43387a308b2 0x1e9c1af808d0172)) (q (w 0x1ea455b89cc90cf 0x16ac29d85470f56 0x2343ce82a30c4e 0x222c2b586010f46) (w 0x281c04c858706be 0x1ea247bc7a7146a 0x252e3d0879d1312 0x139c3ce8b230ae5))) (q (q (w 0x1a2c51a88f71296 0x219c04c87a30f42 0x2ae45eb45738f4e 0x9745eb494b8186) (w 0x252c142828103ee 0x151c39c850109ba 0xfbc3d48871058a 0x2343d6893d07e2)) (q (w 0x243a39cc7b30f46 0xc9419383a9004a 0x14444fa87aa90e3 0x21c43d481e705e6) (w 0x12c5eb81f91596 0xf5c13f82810c2e 0x1eb439c85bf0b6e 0x219c3d0868b0f46)))) (q (q (q (w 0x23dc3d38099146a 0x12846b145738ae6 0x116c11d87450f5a 0x2643d187a708b2) (w 0x339c30847398ae6 0x2343b08739154a 0x15cc22c87b30896 0x1ce63d380990f46)) (q (w 0x1c4a88b331271 0x1e843ce87ad0e72 0x15cc3d184590f66 0x1ce604c87a710ce) (w 0x15d400381550c85 0x368a003c4590f66 0x1eac3d489510b36 0x1c39c853b0a8e))) (q (q (w 0x1ecc22684570f42 0x219c2b987a308b2 0x1e04c87a7011a 0x1c3d28e171191) (w 0x1e1af87b10f4e 0x16bc5a8856b1595 0x2e43d080070c46 0x8c470c408d8f66)) (q (w 0x112c63c808d0b0e 0x188c6d88b9d09a2 0x1e8c0038a1b0f66 0x1c0d484970132) (w 0x23470b89a4811b 0xd7c3d880070352 0x385c3118b70811b 0x8c6003835f0f62))))) (q (q (q (q (w 0x20ec1b684a50951 0xbcc18887a10f56 0x1e743d6841f084a 0x13841c284350896) (w 0x1d14003848108e2 0x10d611887b31436 0x1d6442c84a512c1 0x12a61518a07154e)) (q (w 0xe143a284350256 0x1e74240847109c2 0x8c43d98a1b000e 0x27ca21ac0990f46) (w 0x1944095836d05e6 0xe4412784a90546 0x1d142148a071076 0x134c1e68b9d0dc6))) (q (q (w 0x1c3ce87ad184e 0x2643d182310f66 0x5c426387068953 0x2542698419061a) (w 0x12a43d083c70de6 0x1ecc50d8007086a 0x23604688130462 0x8c600383cd1c8d)) (q (w 0xbcc1888a7f0f55 0x38ec0118e428833 0x138420c841f0256 0x1ecc50d848108e2) (w 0x30bc0d6862309a6 0x8c412884970dc6 0x1e8c03287a50f5a 0x2343408783000e)))) (q (q (q (w 0x1d6411d8928811b 0xa8c29784e30463 0x20ec3d485870722 0x1e743d68477140e) (w 0x17740468703096e 0x1e8c03287a50f56 0x106600387830d02 0x4e41c589490fb5)) (q (w 0x29342c386f7190a 0x20fc30b438b80f2 0x21741c583871292 0x25444a98e1116ca) (w 0x188c07e889f0f52 0x1eac2ee84190f66 0x1e9425b879d0f5a 0x1a043d1800700ca))) (q (q (w 0x2343818079063e 0x2b0c0e8438b8f06 0x18cc33686571466 0x92c2de85bf04b6) (w 0x7bc575827f050a 0x1e8c3ce87ad0716 0x23438187830d02 0x14e46fa8be283a3)) (q (w 0x39143d585dd0616 0x1ecc5038c270b0e 0x1e940e887a10172 0x1e0c34087a300ca) (w 0xe2e09a8e0483a3 0xe8c1e68c670655 0x25446d1856b0b5e 0x10663d080070f52))))))) (q (q (q (q (w 0x222c21ac2a3198d 0x281c2b5858b0b12 0x151c5a885ab08ef 0x1e743d6841909ce) (w 0x1c0c3d187ab03a2 0x264c3f44419811a 0x266224bcd5b0546 0x281c2c584970546)) (q (w 0x1e8420c86230f66 0x814003879d0f5a 0x1c0c3d187ab03a2 0x16b220cc099011a) (w 0xf1c2a987b308ee 0x2643d184190172 0x744003879d0f5a 0x21fc44744198f56))) (q (q (w 0x385c09e87b3140e 0x11de1af87b10f4a 0x161c50385630f65 0x11dc04c84190f46) (w 0x23438180070f56 0x4e44c285208833 0x1b8a23bcc910c2e 0xe8c1e6832b1682)) (q (w 0xba423b85870b62 0x3f44898c2d18a2 0x188c3d080990f46 0x1e7405c8b391c2e) (w 0x142c0468703000e 0x1ec40e884190a76 0xe44368400786be 0x1ecc503883b0546)))) (q (q (q (w 0x106428587ad000e 0x23648783f2800f 0x1cba04cc3651569 0x244205cc7ff131a) (w 0x188c46240fd913e 0x210455e863483a3 0x331c328867107ee 0x50c5eb82a3151a)) (q (w 0x129425585ef027e 0x31c432842e99076 0xa142df825b048a 0x17bc50382e90502) (w 0xba641d84a50956 0x289c64a877d097d 0xd7e5338a91146a 0x6ca20cc38d0a25))) (q (q (w 0x256a23bc46f08fe 0x24b430b436f86de 0x127c3f7449783de 0x12a60978b42893f) (w 0x13864da899d0035 0x2dd20cfc363033d 0x23521b1c4e30a5e 0x67c4a280ef1466)) (w 0x188c46640ef80f2 0x144e0318dd2833f 0x290c14d0329 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,1474612),(4,64987400661665223802036359),(5,1031445275377049801),(6,25995041306914332415795206),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,62871669666249897889898638),(27,68009936495049693761577108),(28,76472970819332340091953300),(31,70126147164364328548991125),(44,74357498236005667501834391),(45,1108007568553951367),(47,64987179143083960426365063),(49,139102516093015),(50,712789),(53,11215827584390176776197),(54,7113777177),(59,1108007568822427798),(61,623997043918618371249631985827),(62,9076843046386605293731),(64,1044945627757289607),(68,138550613057660),(70,262468980880201815603684622340),(76,8043748803320638677191),(78,923325895078453384),(79,382851052867067941),(80,140754468774075),(81,828761849185149081),(82,8449622213886123122823),(83,8412724226537056411780),(85,7674750867053080682629),(89,74959156884871125974327318),(90,6577340475),(92,8265105201110352314453),(94,1139547610023649464),(95,1013394038529835144),(96,8265145764850865651860),(98,702645110458007573),(101,8302034753246343700625),(103,1335320),(105,41542878107970445532528149560772698246),(106,74357276821027540949966995),(109,571997517233660919837176782980),(110,117112082899092),(111,76170591758968490734878868),(112,66196437058138960729112723),(119,32040113216937032216191001),(126,9445872497403643732136),(129,8412530502476195242009),(150,46731324760083),(152,47830433693715),(153,14647097636780345909273),(157,139103590686877),(160,307041169819187842248950194204),(163,139103590686933),(168,14362542231),(169,1139534415078768788),(178,11215827584390176866309),(182,126454307012661),(183,55616491349509745386070151),(189,75263823593770421912248452),(191,71637415128354257066598598),(193,50583239294995),(194,5838905369),(196,140754468700371),(199,32038969428718724237541380),(202,1040449725516660871),(207,1139534415682732237),(208,1153060607928934560),(217,981902380337037398),(218,138555311235258),(219,15089819494550180372486),(220,309517956776590750106926620691),(223,14295523453),(230,1315079681179164676),(231,1315106069458231300),(232,9335124485567065891024),(240,810742502202318980),(241,1026915284316102788),(242,1026919682631049348),(245,32038969451236723783778308),(248,68726725271643),(252,32039928803546089866297350),(256,1121523314164293729),(257,126455515512999),(259,68725986926609),(260,1013431426018992285),(261,454914145604149284),(265,75264155698207547941265545),(266,828755251175686183),(269,7933005276386017091719),(272,1135006622168350840),(273,4575269943729797316636),(278,14647097636781151133702),(279,8523413693780588830886),(280,40878588658345834222537146021316247610),(281,102266259734690),(282,108312969576589),(284,138554371768461),(287,1139527817807241369),(289,1044948926493917320),(292,74357498236005667501834374),(294,12839492374438441771036),(300,29139474259987),(306,102266997989525),(311,1013427028241260745),(331,477437642104176665),(333,1139536614101950612),(334,139103590686940),(338,200118431940677),(339,9445872514449094074537),(344,126450951569433),(345,80273342496835),(346,9335097460119869923526),(348,32039670540110861414088708),(349,224307217989731),(350,887298196832829572),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(356,454917444944371785),(362,25390246441303524251942918),(363,14942313101453748117508),(372,4612163446722032844831),(373,954875284611965060),(374,1026932878649892996),(375,1026937276696404100),(376,1026937276964839556),(378,3557154857),(379,463924642991120452),(383,403595656811166602008797437958),(384,1135026966690889852),(385,12027736550504854511622),(393,999917328669024391),(396,4990047236500344315688311944708230),(397,1035941177416278150),(398,1035945575865442438),(407,968389928563171462),(408,14647012043646870560774),(410,5213156216206722781222686029979796),(413,69218862422775455957721223),(418,70126147096801536703266948),(419,9076843046387410395302),(420,1044958822098567304),(422,9150598491985956544632),(423,1013428127551135879),(424,15053020595190753755202),(426,923326993851793540),(428,1044958822098583748),(429,932334193106534532),(431,477434893123993631),(432,986377388634980484),(433,127008962420909),(434,119860593524899),(437,51132458672198),(438,68724644716614),(439,68727664648261),(442,1076480171736342663),(447,136904567431352),(449,8560329696077853892743),(452,8389271631),(453,58278545711129),(459,77380587498711402630520873),(470,1031441426146336915),(471,12396648917279309365264),(472,262472305868950137102397882384),(476,4706086068968265568331064403099785),(478,1013429776953188485),(482,990910129817165977),(484,1040455223410761924),(487,32040297616812779717844998),(488,2211045120614873819911350741155844),(489,5050887035554963666348059941740569),(493,14647120165776485146642),(514,810733705035423879),(517,1153045214430175377),(518,1139534415548121233),(521,56630687899679),(522,127007083225174),(524,495452590437032015),(527,122060220711062),(530,1013428127551529110),(531,70126220933327874010955926),(535,441403896880578610),(537,10939768919),(538,37782842991582287959179310),(541,127008962699471),(543,9076807008792956420246),(544,9187478468785342161058),(546,2150190464163683096357859592552452),(547,2515273837029597662959796297998402),(554,117653515943961),(559,53331481927709),(564,1139537164662710374),(571,9335065932723589333078),(581,140754468577437),(584,1035947774888738918),(587,7382818857),(589,136347495620693),(591,64685353223780759960363033),(596,2150190453584585924434241360420868),(609,138555177050236),(611,7416311779893550694533),(612,88255274414892394825711620),(613,53331616145439),(615,116010826244244),(618,70126110248358183530209478),(624,9076811512392852275335),(626,15436906723),(628,125909249401001),(629,53332622827593),(630,3726688205987186515988),(631,4361203391989789400602839052197981),(636,1031448023216103557),(637,1139547610023633080),(638,8597142120531425009812),(639,14647043593583743614985),(649,1139536058171293783),(650,98531513046213137300832328),(651,463926293533237255),(652,6912786479),(653,129757943210147),(654,15301640279),(655,116553870000153),(656,1040449725516685447),(659,1071984270166769830),(661,2069018730951779147328130038013958),(662,563005484463398985),(671,136904701313193),(683,139104060448981),(684,139104999973021),(687,7181492262),(688,8560329705974398599375),(690,9335065910730000933012),(691,56630687637529),(692,8389255239),(695,200118431940684),(696,200119438647372),(705,41376907172466382389112919395623305348),(706,1135037413527748780),(711,56631425908743),(714,9335079439123485098071),(715,4848067889464883355353859535077400),(716,8560325190828959309989),(723,626462647500208811833696485429),(747,127008962617540),(752,454910297112125460),(754,1153058409308528824),(760,1031445275242373253),(761,981897982156013608),(767,1013428127954018461),(769,108312969494662),(778,549492486155345988),(788,1751936540138848260),(789,138546787393631),(790,1769950938648330244),(791,1787965337157812228),(792,454914145604149268),(793,213862125617198),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,959366236768223379),(798,1040453574143418518),(799,1139534415078768836),(800,968373436022988947),(802,1071983720276877513),(803,3318037),(804,1040457421494231173),(806,3252503),(807,2515281263158786803703400460992540),(808,32039854985043497655418926),(809,2150148369366570327995353839943704),(810,3318043),(812,222108462784558),(813,3252517),(815,3350821),(816,1368086),(817,122406432757869485536460806),(818,252559716987521837668862312452),(819,9187518998432739565764),(820,216061148872750),(821,14352044320389790793794),(822,217710416314414),(823,14499618272979467206722),(824,222108462825518),(825,224857241894958),(829,98531217821736868141146180),(830,1139536614907355305),(831,563017030409297997),(833,136904768757944),(834,136347495702620),(835,360328106927792153),(836,1139534414273028249),(837,53332488609865),(838,262474421894895267332113973252),(840,3252551),(841,1040457422433755271),(843,139103590686921),(844,14942340130748496445506),(845,14610298737421724516418),(846,92369446740008),(847,125359158239381),(848,1026940575633997924),(849,46732801286149),(850,68725986992205),(851,3318097),(852,4575283472122610548802),(853,3318109),(854,2535563673971069091792501822930990),(855,980486293956976729561779175490),(856,80273342496875),(858,2150173131189928875084353894891550),(860,756685010740740136),(861,1026900988382969956),(862,900800198816596040),(863,954843394345042004),(865,1134987379439861884),(868,3984951630217771253780),(869,129757876101316),(870,963850593599782998),(873,1035908187637710950),(874,684627416702812184),(875,1008886589873487968),(877,1013398437112283152),(879,657604719426961424),(882,887310291930628229),(883,1153060607526346952),(894,29138735923205),(895,125908377215139),(898,15034212557),(907,901219),(911,563005485000196132),(912,1134975282730835993),(914,1013431426488893565),(915,1013430876397371487),(916,539804728798092047554146533511),(923,725163659088871452),(927,8523395679379461947524),(931,70125114011524982825492500),(932,80273342496798),(940,499955638966108206),(945,139105000063069),(946,1013427027301343385),(947,9445872431976594169924),(949,14610298741271156064322),(951,16911679517),(954,139103724937380),(955,10201260056),(957,9445746396615687774353),(963,486444289657053225),(971,1044962120431878238),(975,1139534415078727881),(983,47831507476487),(987,16912711733),(989,1031441426616492168),(991,1031448024021803144),(992,1026937826452086931),(993,1117012568181407864),(995,1031441426146295955),(997,5838880799),(998,136904298660009),(999,5839044630),(1000,1031423831812808852),(1001,828761848245551251),(1003,1116972980930379896),(1012,262468980437398880947070476294),(1020,725163654659670032),(1027,22542538678277),(1038,127005673848919),(1042,1153051262080065705),(1046,1013420430365892744),(1048,125354795573348),(1050,9150233644883486949449),(1051,46732801204249),(1052,262470492295739762522945241113),(1053,1024094),(1054,887264658506293289),(1056,68725181653069),(1057,770131),(1058,56629546762262),(1059,8389402655),(1060,923346236043640980),(1061,3355828265),(1062,127558718431395),(1063,5838675988),(1064,9298280511169976664088),(1065,7859141737249454235781),(1066,40133852315665),(1067,1007638),(1069,9445746390018014355616),(1070,55531042119757),(1071,1153060607123431581),(1072,9445872506202152935572),(1073,434198),(1074,1013427027636887685),(1076,815249400431542409),(1077,5839167519),(1078,959382182840926341),(1079,959382182841196677),(1081,60480052568134),(1082,990909030104211609),(1083,1153058407294869673),(1084,116554071703575),(1085,1153045214564942025),(1086,833250051756556328),(1088,1139536614974365892),(1089,8707894651363880632489),(1090,1040457422434017446),(1091,1040449725517078678),(1092,1044962113653235737),(1093,8389492828),(1094,418881500093194260),(1095,5839044633),(1096,68010121088617062100770900),(1097,140754200109240),(1098,689132662241525788),(1099,135802035544212),(1100,959379434061930644),(1101,8302034753246813429905),(1102,3557064724),(1103,140754468774108),(1104,1031448024424554697),(1105,9187491968584946090036),(1106,117110337872019),(1107,463918595274252313),(1108,7933005284632488460420),(1109,120960709206164),(1110,1139527817807241364),(1111,815249399022166149),(1112,1044947826982305928),(1113,14831853599),(1114,1677885459),(1115,9297843613625530097688),(1116,9445854497302006636713),(1117,9335065910730336477337),(1118,140754468700269),(1119,1010196854899893411803036221506),(1120,3556974597),(1121,574473397349116151990498689177),(1123,3726625148993387438105),(1125,1153060609606820045),(1127,46733808001044),(1128,1153060609606820053),(1129,131407076188334),(1130,40134926082070),(1131,68916815457832183499653268),(1132,1153060608398721197),(1133,6308945942),(1134,968358042658701342),(1135,7895909108658213396501),(1136,29138736037907),(1137,9076816019291618295955),(1138,139104932921528),(1139,9297717507337063047193),(1140,981902380739707084),(1141,85772108537880),(1142,89615902122005),(1143,9187433413538822389784),(1144,434214),(1145,10201260055),(1146,7416419867934143488133),(1148,9076816018189959184531),(1149,1044947826982289544),(1150,1044952225297277064),(1151,6510313559),(1152,53332153090118),(1153,139103590449315),(1154,274854729019115366590001463342),(1155,9187586561771119640728),(1156,770099),(1157,770086),(1158,56631359103017),(1159,32039670540121858879045636),(1160,77380587534779237883355304),(1162,50583239688243),(1163,56630687899689),(1164,7382818854),(1165,761947),(1166,6510215199),(1167,81919790981188),(1168,116558702551124),(1169,486444291267928132),(1170,29139004497928),(1171,95668787273862),(1172,74357719601440902301991080),(1173,83571273113624),(1174,1007654),(1175,657599221733728279),(1176,140754200363239),(1177,68725987065941),(1178,53332152991769),(1179,14942245541958624911366),(1181,139104932700317),(1182,454914145604223049),(1183,905332389907341448),(1184,1121518367436087494),(1185,70126147164337935236415580),(1186,40134926082068),(1187,328801260268757017),(1190,1237030),(1191,9076816018191838306482),(1194,896256462584881177),(1195,679974),(1196,10133643284),(1198,16912310364),(1199,46732801245209),(1201,1139548160517644493),(1202,9445872497403442266260),(1203,9194119188),(1204,138546786803735),(1205,1139538264443338916),(1206,382843355278901268),(1207,92365487071272),(1208,382835108740366361),(1209,1139547610493354095),(1210,990878239953133701),(1211,756683907134595081),(1212,139104932528297),(1213,2550390809),(1214,1139547611433074872),(1215,436895897662758937),(1216,1157562007659970644),(1217,117661972496408),(1219,436895898602283028),(1221,75264155684696749931561094),(1222,53332622876701),(1223,47834460635161),(1224,14966071388),(1225,4899151879),(1226,9999425558),(1227,14361501719),(1228,477413449425813520),(1229,180759194708969774028131794953),(1231,2515281262251981731506388558430236),(1232,8560320698775009263749),(1233,70126220901798828529885329),(1235,2048733841840902489892577561747476),(1236,1121531562716111001),(1237,1108007568553975958),(1238,55617265986633110162939977),(1239,8389402711),(1240,1121531562716209305),(1242,1108009218089869447),(1243,1044961022799282285),(1244,118211795779732),(1245,3726625148993387438100),(1246,307039658735686782861233913922),(1247,74960817217960544197329044),(1248,1013420430366113928),(1249,1121523316177813670),(1250,1040455223410835663),(1251,1108009218089869510),(1252,454910296507842580),(1253,1121522215726686392),(1254,4095641104608263684154),(1255,136904701452472),(1256,8389320735),(1257,959382182840967301),(1258,1153045214095073440),(1259,138546787500129),(1260,9335079443514820132892),(1261,136904701681848),(1262,828761848245624985),(1263,77380587336599407157723204),(1264,109408319979558),(1265,140754468946149),(1266,9076843046387410083975),(1267,959382182505652377),(1268,124806919266468),(1269,1022418282630906004),(1270,1237045),(1271,968391031027835033),(1272,1013427028240867476),(1273,1013430327111630998),(1274,1040457422433992870),(1275,6913040431),(1276,8560329696077853819015),(1277,1108003719121936531),(1278,1013397886820515976),(1279,56631627399206),(1280,139104060407931),(1281,9187519006129992007815),(1282,117661972627496),(1283,1024110),(1284,126454307201126),(1285,138553901416550),(1286,138551888150600),(1288,140754200363223),(1289,136904768676024),(1290,136904298799288),(1291,5838782495),(1292,68725987065885),(1294,1153045214430683343),(1295,9298127371192272715900),(1296,125351506649129),(1297,14831853662),(1298,2751717401),(1299,770107),(1300,1466390),(1301,101167217918085),(1302,564567155623429272985993978004),(1303,46731190542344),(1304,6789217026189180969028),(1305,1787965337627713540),(1306,794715),(1307,139104060407987),(1308,138003139313814),(1309,56630687899673),(1310,60480052568105),(1312,71335183677961896652873934),(1313,76472970819349935096955080),(1314,959366236431695900),(1315,7181475908),(1316,1826854),(1317,3800452667032264523834),(1318,204819),(1319,129757943038063),(1320,53332421550148),(1321,6510305309),(1322,6510305365),(1323,1139534415213011140),(1324,2080579604),(1325,382846104058011673),(1326,136347495702623),(1327,454917444675936324),(1328,16846086294),(1329,815235655193903188),(1330,136353804877944),(1331,7382769695),(1332,9187509990133973196998),(1333,1237086),(1334,1826967),(1335,1031442526463713481),(1336,990909030104211613),(1337,1139527817807437981),(1338,1108007568553976006),(1339,990909030104211589),(1341,3726625152843020312601),(1342,981897982155915292),(1343,6912786473),(1344,3355697177),(1345,68725986992208),(1346,901179),(1347,8389484636),(1348,122060220710965),(1349,117112082825237),(1350,999471),(1351,1139528917520195737),(1352,770095),(1353,107),(1354,9999425544),(1355,1153052361591693481),(1356,72241878047169870420320452),(1357,32040002613040383043059758),(1358,47),(1359,144296839372810255352891677163454158020612),(1360,8080633278769633886343),(1361,50583642480708),(1362,9335115471767049961634),(1363,385046),(1364,1040453574143393993),(1365,483366),(1366,56631627014151),(1367,140753327751290),(1368,1826926),(1369,138546787033113),(1370,8043748802220925706402),(1371,68726255427661),(1373,46731995848709),(1375,262473817100029646078455365636),(1376,56631426293839),(1377,454917444138770437),(1378,59380540940356),(1379,119687567288492760521785373),(1380,55531578957860),(1381,486444291267928137),(1382,4575283473772683313218),(1383,454903699236659205),(1384,558506282278404142),(1385,876638),(1386,56631627382820),(1387,990910129817288852),(1388,8188076111),(1389,2751668231),(1390,990910129817165981),(1391,626467786025566774630070681732),(1392,968382781602930780),(1393,32947139744651717431099458),(1395,12064648055249806393410),(1396,222108462825513),(1397,463910896545333273),(1398,98530332314965985013850118),(1399,56631627472937),(1400,1040453574143418569),(1401,8560329699926614810760),(1402,1040449725382860936),(1403,1117012568382709880),(1404,68725986992159),(1405,8412674679794329354372),(1406,70126110207819738898407560),(1407,720660063086346249),(1408,6509813785),(1409,968391031363379333),(1410,130298906443812),(1411,9076798001593969737874),(1412,6510313503),(1413,1040453574143320214),(1414,9187519004480523280552),(1415,9187519006129790722216),(1416,2080579592),(1418,14942340134597927993410),(1419,69822882403525879189782660),(1420,70126110207819738898301060),(1421,1044949476249747589),(1422,1957982),(1423,70126110207823587592184006),(1424,117111143178387),(1425,53332018831433),(1426,140754200477897),(1427,8389509214),(1428,963817604156563481),(1429,8117490718327281189009),(1430,117654254436377),(1431,117654254485590),(1433,53331616145476),(1434,1842000837581512708),(1437,1067478469435760772),(1438,136347495219225),(1439,6912622639),(1441,2150190453584585924434241360379908),(1442,7896021699202881994838),(1443,55617265986633109357535261),(1444,139104932896988),(1445,64381498707634834069553192),(1446,6789217026189180969033),(1447,119989097627480888392753170),(1449,454914145603756037),(1450,7859218307238809895077),(1451,9335092958719869878472),(1452,1035950524204638342),(1453,1139548160517742812),(1454,1139548160047980764),(1455,1139534415078654100),(1456,1153060609606852828),(1457,1026929028479910053),(1458,454910296508121096),(1459,130298906689604),(1460,16711999672),(1461,3355615251),(1462,7785431311701242953865),(1463,609136020496080754009288392838),(1465,828750302635262087),(1467,9187550532977523703905),(1468,129757876101284),(1469,685850821877394178768682688578),(1470,1121526065091354820),(1471,1108003720128938134),(1472,6678478045741919027240),(1473,42041886295825899222089921275677278376),(1474,7859128219301800099880),(1475,1121527164602982497),(1477,120960709206212),(1478,454917444139032612),(1479,1031445275242807497),(1480,1153060608667295957),(1481,1153051262550024393),(1483,1153045214564786336),(1484,52232909922324),(1485,1108007568822427783),(1487,981897982155882520),(1488,3726625153942532038681),(1489,140752992198857),(1490,9224493560170953719986),(1491,120960574963845),(1492,46731190542358),(1493,1121520017173348512),(1494,712735),(1495,68725986992195),(1496,887310293809660038),(1497,29139004497942),(1498,136904298913976),(1499,81918515552281),(1500,1121520017039089871),(1501,1040449724912705683),(1502,5838725145),(1503,88255274419400942389723140),(1504,9445872497398073016356),(1505,9999933465),(1506,990909029500035205),(1507,8449599694788474871961),(1508,22541666254865),(1509,9335065929424987136153),(1510,1108012517094449353),(1511,120960574529683),(1512,1013430326977274009),(1513,1139548161390157981),(1514,1139534415682314385),(1515,262470492295739760873408970758),(1516,1040449725718405270),(1517,950360688592978068),(1518,2150158272886700134584116373004294),(1519,1958010),(1520,9335097462319832539309),(1522,136351858229289),(1523,1013431976714690720),(1524,1031442526463664276),(1525,14026547294),(1526,16913186940),(1527,1153058408234393753),(1528,77380439965325850861543593),(1530,1031441426750709908),(1531,8560329699926145007752),(1532,1139548160517644445),(1533,843823),(1534,1153058410314768537),(1535,1031448024021835924),(1536,1139548711145636009),(1537,1130524467044843668),(1538,9445746393866841620625),(1539,1062975421309067428),(1540,1153060607929000084),(1541,1108003719927685270),(1542,74960817064825511073480744),(1543,70125372288515544475574439),(1544,140754200355017),(1545,1121495824964198548),(1546,3557023769),(1547,32038969397186930246066182),(1548,1108003719927357575),(1549,1044949476249731207),(1550,6912647209),(1551,9187518998432538239112),(1552,92365352788008),(1553,1153049063392125093),(1554,1139547610292060360),(1555,1826941),(1556,17181909223),(1557,140754200355045),(1558,139103792013517),(1559,1153045214564393105),(1560,1139534415213011092),(1561,139103590490275),(1562,139104932921559),(1563,55528894308372),(1564,136905708339425),(1565,136904768757975),(1566,123314344747336099095494722),(1567,1153045214430625887),(1568,9335174023513430990996),(1569,1139541011276013700),(1570,140754468921564),(1571,1153060609539768540),(1572,463926291520200745),(1573,1013431426018943123),(1574,92367366053928),(1575,1139528917520589001),(1577,77380587633854579246071832),(1578,454892702778163205),(1579,56628405936150),(1580,140754468692125),(1581,125907840344228),(1582,140754468577477),(1583,1153058408100176025),(1584,88557542911920581306949641),(1585,47833453633555),(1586,626465972489200352451836190889),(1588,391853302507315220),(1589,58830650777673),(1591,5838782483),(1592,563017029335531597),(1593,15717068780756244143063044),(1594,609136625549358421578226147490),(1595,7932928713543084351635),(1597,959367887847833753),(1598,14362091615),(1599,13429788187545255379012),(1600,981897982155816976),(1601,8389320783),(1603,136349911851128),(1604,10256777042040268718098),(1606,122060220211335),(1607,1040455223679312073),(1608,901142),(1609,83571273031704),(1610,6510329933),(1611,139104932782264),(1612,76473044561290229835415580),(1613,8560248627436069126277),(1614,15033172055),(1615,5838782489),(1616,32038969451239471153463300),(1617,70126184003803232857030790),(1618,8412679160296561352741),(1619,1071984268623061157),(1620,7382769751),(1621,1008926177124515936),(1622,120960574595205),(1623,6912647215),(1624,454892702778335252),(1625,8191322730618124664967),(1626,633901772789227628772026916889),(1627,7449518127),(1628,1139532216055480416),(1629,1112516666678870180),(1630,1040457422299537541),(1631,123153691705431),(1632,201218077802574),(1633,454915245585637449),(1634,990909029500002437),(1635,309517049787042102961597005870),(1636,1121531562514907305),(1638,9999654948),(1639,138546787393628),(1640,9076870068535266394247),(1641,13355507753),(1642,828750302635253896),(1643,136904298537113),(1644,56627600547865),(1645,37783433332423694330839071),(1646,68010231796101449700802584),(1647,1040453574143418566),(1648,127558851682329),(1649,83568722616344),(1650,127555698237603),(1652,5050909320894186727920939218616524),(1653,136347495620658),(1654,95668787273879),(1655,20605184107795874617124120365495451668),(1656,9335169517714511872120),(1657,139104932405401),(1658,2150170653798360943369593620054020),(1659,1139534415213011077),(1660,1139527816062607517),(1661,414377899526103077),(1662,6912925737),(1663,135802035544228),(1664,1315079681179164693),(1665,486445391383273513),(1666,224857241853998),(1667,262472608211103519599787155502),(1668,69823915677937124003561619),(1669,1153058410315161801),(1671,127007486189734),(1672,68726725238869),(1673,140754468700379),(1674,623989487689469876103349305497),(1675,7674750867053080682641),(1676,88255311515560969450618884),(1677,463926292795433001),(1679,67077122302031),(1680,454910295165779973),(1681,8560320698774204096645),(1682,1819482839444660228),(1683,68725584339012),(1684,563005484866117705),(1685,76473118420327971163889865),(1686,32038969451236722374393860),(1687,981897982156275784),(1688,179777265156137),(1689,88255274563517779733061636),(1690,1153060607593136290),(1691,128108607766600),(1692,136349106503721),(1693,119860794826885),(1694,5192923331458751030688749700317353),(1695,139104060399773),(1696,9187550532427432140998),(1697,633901768398830479986183807017),(1698,127008962617545),(1699,574473397090807682966138028164),(1700,32038969428721473016610820),(1701,138548129792041),(1703,42041541452770861791971978035911262340),(1704,1153060608197492909),(1705,1121523864993964185),(1707,1153058409375244441),(1708,10469416990),(1709,40133852299281),(1710,8560226109437932413063),(1711,238718270792957957),(1712,8486186874381906812952),(1715,8560226109437931724809),(1716,136347495702615),(1717,1135044007711441049),(1718,47833655091225),(1719,6198808653876867432469),(1720,16980582631),(1721,127558851764311),(1722,71939794175224901942157444),(1723,262468980437376362948665163782),(1724,32038969451241671720321028),(1725,124809201172684),(1726,140754468757724),(1727,9150485846458861035540),(1728,1040457423105220809),(1729,71939794170730649237487797),(1730,8560320698775479427205),(1731,14227791902),(1732,1139532212699037724),(1733,1040457422299799716),(1734,9335169515514951745656),(1735,76473819473160116897390712),(1736,217711691661358),(1737,1139534415614607388),(1738,222108462727197),(1739,70125372288514444963946661),(1740,77380587633854579246276632),(1742,1031444175731146949),(1743,76167344708611022822998088),(1744,116554071703577),(1745,486445391383535689),(1746,6510272537),(1747,16912449623),(1748,2150175606465544500002193808932893),(1749,92369446150184),(1750,139103322153120),(1751,10940022939),(1752,140754468741339),(1753,140754200338616),(1754,136349911810101),(1755,14227791956),(1756,1139537711398125655),(1757,633901772974222060490687414325),(1758,1112506218298384537),(1759,120960977641668),(1760,139102919499972),(1761,9150485859658302169097),(1762,8781663611061588770958),(1763,140754468774115),(1764,9445746396616157946057),(1765,1153060607593455812),(1766,1139534415078301841),(1768,954843394345042007),(1770,6641530511650326749316),(1771,76473819383094721889534152),(1772,9445872513349582594261),(1773,65894242622850078675615876),(1774,9334710100518767632471),(1775,123155772080181),(1776,222108462686237),(1778,7859128210505706209304),(1779,125358688600164),(1780,92365487005736),(1781,139102583545977),(1782,9076811512392852299977),(1783,1842018981268103176),(1785,8781690632659889864870),(1786,1108010317802823878),(1787,17614238573117500959458954058261536786),(1788,77380587570808036982833302),(1789,1677901829),(1790,1842018981738201113),(1791,1121527164602982598),(1792,110016824832371831576494100),(1793,32039928803546090067664916),(1794,58278545661974),(1795,122060220711091),(1796,16711999713),(1797,1121523316177797284),(1798,1139533859148005463),(1799,68916667739741308687400985),(1801,1108013067185733795),(1802,8265109703064537825376),(1804,131406069620886),(1805,262469283111638706514286723078),(1806,901257829026790044274975604756),(1807,1958013),(1808,995412629462950021),(1809,109408789782626),(1810,140754468741325),(1811,1108009218089869462),(1812,9482693934555235647624),(1813,986405430476644500),(1814,136904567431383),(1815,120960574726291),(1816,139104932782281),(1817,1135030266232430748),(1818,532376483951850966704941203551),(1819,136904701288617),(1820,64383048216109430539526196),(1822,1826838),(1823,69521425950598736859283590),(1824,77379554481079565893968025),(1825,58276867915780),(1826,122060219932713),(1828,1139537157682937943),(1829,6198664521646495924264),(1830,1153058410314932393),(1832,139104933036233),(1835,136904298913993),(1838,138546786803732),(1840,1134975281522974745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158e40580650ff9 0x31222b9c11f10d9 0x1541a4459b858a 0x16ae1e3885b16b2) (w 0xcda321c8c11465 0x4e467a46818612 0xf5c1ea802906d2 0x26340ac84c102be)) (q (w 0x116c079898712fe 0x1b8e5d889b88da3 0xe82379c3810b09 0x136a1d0c3050962) (w 0x1cb226cc4d9086e 0x161237bc72f00ca 0x22438d4703844a 0x1ce6019835a8e0f))) (q (q (w 0x200a3a2cc95133d 0x38343ff47619c92 0x144e28988008efb 0x1e0e18b80590329) (w 0x1e7607a80e7031d 0x36c23d0c8f9003d 0x3e45e447a38c42 0x1e9e26188168f4b)) (q (w 0x2e923d4c0650ffd 0x184a21cc5fd0872 0x99c14745fd8906 0x1fbc46387de8f57) (w 0x1eb650288011306 0x1a3d8c4891155 0x174444347b38206 0x120423880148fb7)))) (q (q (q (w 0x136466e84da9027 0xcfc2d0852689b3 0xc3c147808703fe 0x1c0e38185ac907f) (w 0x2c2437d4859924e 0x219e40e87de90b7 0x149a438ce21174d 0x1eca43fc5910622)) (q (w 0x2c243a148c58556 0x2326155871a918f 0x14c466c5a1067d 0x23de27189c31316) (w 0x1dea47cc59d0a05 0x84c466477b8906 0x98408782789227 0x101c091828e9273))) (q (q (w 0x17647284949998a 0x254615580069297 0x6524a9c9c511ad 0x21c457d495b92b2) (w 0x25fe1ba833e92c3 0x21424c2c28912a1 0x261610289851ae2 0x14fa4c3ce090e1d)) (q (w 0x12c0064985930a 0x218c478826b001b 0x1943a7498984ae 0x161c558841c931b) (w 0xa04006827e933b 0x50c6bb400d84ae 0x144c4886304d6 0x267429349a584ae))))) (q (q (q (q (w 0x109a4cec5d90616 0x218c478812b03ce 0x26ce6b8871a884f 0x1d324e1c7a90fe1) (w 0x8c2507c0650b2a 0x174c30b850b0b0e 0x44c3ff8c131906 0xa8c00387311aa6)) (q (w 0x17bc29b82ab055a 0x8c64c289870bb2 0x38241188d710f4d 0x1b8e37180068463) (w 0x307c2e881690845 0x261e2ec8b0d0616 0xc1c6878d5d10b1 0x1a42cc591076a))) (q (q (w 0x37942004a1b9462 0x1c341ee844b08c2 0x28fe00a8d4e9463 0x15846ce80d50579) (w 0x2e2c4558d850f06 0x138c4c285d907ba 0xf7c71545618a62 0x2ac63bb870c94f3)) (q (w 0x26c24fcc9e513f1 0x254455885370bb2 0x149c09586609563 0x28c438546618846) (w 0x1f6c5864a3188b2 0x16fc1eb8d788fb7 0x18c449e82a30056 0x1c0438a80050416)))) (q (q (q (w 0x14dc6a98a31130a 0x28c61188ab10812 0x2c7c2e887050839 0x1c241e58b0d0616) (w 0x176412886d91462 0x1c042738231096e 0x261455885371aa6 0x1c0c6764a3187d2)) (q (w 0x164443f83bb1816 0x48406e8a79173e 0xab412886f90db2 0x1c04518870b07ba) (w 0x18044c285d91aa6 0x254427385371562 0x2ac46a989508e07 0x2f7c5c3487f8a6e))) (q (q (w 0x8c42f7887f0e22 0x16543f947038e06 0x1c0c4f1871a90ff 0x17e42fd85969463) (w 0x8c45c380cf1462 0x26142f2828f17c2 0x138c29887030e36 0x15fc62e8b7c8b2f)) (q (w 0x165e381871b0b2e 0x17962fc84730c21 0x1c4438d861f0b2d 0x19443f45978e06) (w 0x28c66b8882090ff 0x8c43818591170e 0x28c63818a309563 0xf7430483811a29)))))) (q (q (q (q (q (w 0x12dc2b08d9d1482 0x14c427180cf0462 0x35c43fe43819856 0x2ac42cb87030702) (w 0x36dc3f743819462 0x15844d885828ac3 0xe0418c800f0036 0x2ac42cb89850bb2)) (q (w 0xc66518853109c6 0x15fc5be837b1691 0x2ac4381856311d2 0xe0618c83e91462) (w 0xb9450f87050e7d 0x33c25b8d710bae 0xb962cb82310e06 0x354c1728a3f0601))) (q (q (w 0x14c418c83e90702 0x26145588a3109c6 0x23a2172c5970e06 0xe6c6a283011706) (w 0x2e1c5878c2b11ee 0x8c44c285d909c6 0x26c4518853d0e06 0xb942cb85d90a7a)) (q (w 0x1c0c6b88bec85cb 0x180c06d82ea8633 0x16742818b7d0082 0x2c3c1f18c2b0f06) (w 0x138c2988b870632 0x176417283571462 0xb960678231130a 0x1c0c118858713ad)))) (q (q (q (w 0xc0408280e08633 0x287c0ca8c0b0d86 0x1fb45c687fc81c3 0x20f44dc4195838e) (w 0x13740708111032a 0xc645bb85d30ba2 0xaa439e85370bb2 0xb942ef8221000e)) (q (w 0x1c0c11889850f36 0x137446b819481c3 0x65218cc4e70ba2 0xf744b041958e2e) (w 0xc645bb8587032a 0xaa439e853709ce 0x8c44c2879b05ca 0x26ec3fe41958e06))) (q (q (w 0x8c63f680e3022a 0x3841a983570329 0x1c154873d0462 0xb943cd85df0442) (w 0x1c0c5f689850e06 0x1e24165878a81c3 0x3866b880e0832b 0x283a118c4890e5d)) (q (w 0x53c6054319975a 0x38438189b28703 0xc0226ec94b01c3 0x45453c889910b2) (w 0x14f427382a90e7a 0x177c110800701c2 0x261426e82e50e36 0x10dc0ce42218e06))))) (q (q (q (q (w 0x2fdc1ca803b0602 0x261c20e8b1b1ad6 0x287c0b3816302d2 0xc2c3ed89cf0ba2) (w 0x176438d8563161a 0x38429e8703130a 0x8ca070cd710442 0xd8c6a285930f42)) (q (w 0x1b344c582610736 0x138c69187710bb2 0xc3c47b41638a7a 0x1e340818b8702c6) (w 0x304471b80e1135e 0x1c6b885630a7a 0x14f447b8dfe82c7 0x88670487fe82d3))) (q (q (w 0xb964098c4b057d 0x32fa1dec3bd1635 0x35c42b18c110c4a 0x1e9a0b1c1630442) (w 0x2c342e8841d184e 0x1e2a110c5d90616 0x384081879b1266 0x123c58784091ae2)) (q (w 0x38dc58685d1083a 0x58c11085d90616 0x58e0038e371ae2 0x88618789e50679) (w 0x14f41df85a119d1 0x158600a8dda89bb 0x22bc36189af0d99 0x160e15687308aff)))) (q (q (q (w 0x121c2bf85978f4e 0x35c426e83410ac2 0xfe4110898b060e 0xf7c1ee83e107f6) (w 0x304471b85d50ba2 0x1b321fcc5d90a7a 0x2c841fdc6d7126a 0xbcc1fd44dd85e6)) (q (w 0x3840aa815087f7 0xfec00f843d0c76 0xc2c18784dd05b2 0xfe443780e1060e) (w 0x11cc23a859682a3 0x24e46538b5489bb 0x38dc29e83b50b22 0xb6426e801f1642))) (q (q (w 0xe74330457f9642 0x1e345788437003e 0x14f471b80e10206 0x2c8416e82d90bb2) (w 0x182634e879a8baf 0x3842bf88890bad 0x15fe0a883f90a7a 0x175e29e888901c1)) (q (w 0x10dc293897f17ed 0x1f6c5788c1900a2 0x5a4081878d0d72 0x21bc6088e3701c2) (w 0xfe42eb853d0bb2 0x58c704857f02a2 0xed400d4151800e 0x1bb22ebc37702d3))))))) (q (q (q (q (q (q (w 0x175c1c1863b84a2 0x1b5c26e878f0a7a 0xfe4437857f02a2 0x38240b180071c6e) (w 0x14f4040863a82a3 0x21bc15e830f0f1e 0x1dcc71783df1b7e 0x343c00d40819c6e)) (q (w 0x14a42e883ff05b2 0xe0e29e80810bb2 0x14c19f88b102d1 0x206040853d0706) (w 0x262c36b85d110dd 0x2067178e370102 0x2020b4c2df1291 0x5a471786d7061e))) (q (q (w 0x38dc2ec853d0bd2 0xe0e5e180e08103 0x17441ef83750a45 0x40a1bac401080e) (w 0x3821c1c0e10706 0x29b457843f9909e 0xe0c1fc878d0fb6 0xdd407182711b16)) (q (w 0x14f42ec85e91c6e 0xe0e654878c86eb 0x3841c18ca90205 0x1f6c29385871c6e) (w 0x29a419f805100a6 0x20429e8e3706ea 0x14c161898a80a7 0x14f42f481691c5e)))) (q (q (q (w 0xfea029ce370bb2 0x5a4029830b061e 0x58c70481511c5e 0x3842ec853d0bd2) (w 0x40a029c0071c6e 0x1494204859d0a36 0x80429b8c2900fa 0x1b5c35c82c3057e)) (q (w 0x1f671b80e10bb2 0x2063c789470fc1 0xb9c04089351c1d 0x48c1ee8407058a) (w 0x384179807d14ee 0x92203ece2f1c6e 0x29dc2e881518a6e 0x58e03e8e370bb2))) (q (q (w 0x1f40b182c302a1 0x1f67178e370bb2 0x383a0a8cc9d0ffd 0x58e0708e371112) (w 0x2e2a0b4c53702a2 0x3c0b48941014e 0x9c447c416980fa 0x17642f489310802)) (q (w 0x3674501420189c6 0x9c470543758b22 0xf7c1ba4383880e 0x14dc0b48dff0402) (w 0x36741c1416980fa 0x58c040437593b6 0xc541ef8375058a 0x5a4179807d062e))))) (q (q (q (q (w 0x20629b80e11c6e 0x1e3c3f08c690ffd 0x38c0b1c53702c6 0xf7c1ba8081080e) (w 0xc5c18a8e3701c2 0x382040c07d02d2 0x5a418b8e3702c6 0x20420080e300fa)) (q (w 0x14c4100852482c7 0x174040816309c6 0x1f62ec807d02d2 0x29dc0918cad17b5) (w 0x58e156872e8103 0x14c0038e0900f9 0x5a670787fe80fb 0x2904119826d0871))) (q (q (w 0x164c2ce851b16f2 0x8061b184e30a6e 0x38cc1008b870b2d 0x2224081860884db) (w 0x35c4614826d0b2e 0x1f47048b690a6e 0x9b60038e3701c2 0xc4425e848f1281)) (q (w 0x22240b481030be6 0xc5629b8e3701c2 0xe4c11286f30b59 0xdd62c885231252) (w 0x9e457d80410805 0x32ac1ba85d30ba2 0x38dc704844b062a 0x2e9218ac5d90a6e)))) (q (q (q (w 0x8ac13083e1036a 0x164466889290dae 0x17643c783d31956 0x6d6271853701c2) (w 0x6d45c385910401 0x14dc61485e9062a 0x121c7048e370bb2 0x9b4244812108ea)) (q (w 0x1f6029800700fa 0x6d640681030f21 0x1d0a100c49f1001 0x107a115c159026a) (w 0x37dc30d405980b2 0x23540978a35000a 0xbec2518bdc84db 0x263c41d8c830cfe))) (q (q (w 0x1fc4408878f18d2 0x17bc4d787e1101a 0x1c002856302d2 0x25546fa805882d3) (w 0x1e3c41d82cb091e 0x17643f087a70fe2 0x1164463405981c2 0x40c18ac78b0f36)) (q (w 0x5a420481b500b2 0x35c4704807d00a6 0x1c71b80e10a6e 0x1d343ab826c80b3) (w 0xbac1b3874b0e86 0x16745be8b7903be 0x3845c384a10b0e 0x1d42081cc291c6e)))))) (q (q (q (q (q (w 0x1f843c780791622 0x38dc0708e090206 0x35c441d87a68207 0x2c745c341698206) (w 0x14c02c810302d2 0x1d42029c07d000e 0x2aec650405992f6 0xa8c1258a4d15b6)) (q (w 0x6c2b0407d800a 0x5a60b1880a8207 0xa7c1e741b59112 0xdd603786fc84db) (w 0x19121c1c58d0c35 0x14f41858b0f1226 0x2df21e9cc2b13b6 0x84c615853d1c52))) (q (q (w 0x5540298267051e 0x37fa1fcc9db01c2 0x1e82196c32d0b42 0x7463a826384c6) (w 0xcb44fc833f07f6 0x84c32484e907f2 0xf4c6a28bcd051e 0x176427189db1856)) (q (w 0x384029826702aa 0x6d42cb42138a7a 0x35c40708a79036b 0xf4e4278168865b) (w 0xcb41fcc0e3021a 0x14f46b880e10616 0x14a410888cc865b 0x554147832d1a82)))) (q (q (q (w 0x3044029826701c2 0xcb629e85d90bd2 0xbc221cc10d14f1 0x7c0088213065a) (w 0x100c13288e2865b 0x14f42ec85e907fe 0xaac2b1426587ce 0x2fda1f3c0531ae2)) (q (w 0xf9c29e822f0422 0x99c0708155051e 0x98c196826500a6 0x14f42ec85e9003e) (w 0x35042d08b1e84cb 0xc2c1f3432d8a7a 0xcb66088213065a 0x15cc2d08b770b2d))) (q (q (w 0x5416f834107be 0xc2c18783fb011e 0xa3c1328c111ae2 0x17642f4805304ce) (w 0xcb407081550a7a 0x84464d8b16861f 0xc3c709852903fe 0x554132828f065a)) (q (w 0x17a4029826701c2 0x17645e6853d0bb2 0xc3e155805284cb 0x14c0708c150ea1) (w 0x38460a874c865b 0x1164730449f80a6 0xe8c196849f0976 0xc2c20e8b1f091e))))) (q (q (q (q (w 0x38402985d907ce 0x1744109853d1ae2 0x844147421384ca 0xe741ca8527067e) (w 0x384029826702aa 0xc2c20e853d0bd2 0x30644ce432d8bb2 0x2e2c5d380d1057a)) (q (w 0xcb46bd84371156 0x17641858887083a 0xcb62e881c10a7a 0x14f42ec883f0bd1) (w 0x99c07081551822 0x11d40da439580a6 0x5a20dacd7101c2 0xaf421c8583135e))) (q (q (w 0x35c40da83ff174e 0x70429e8d7b072a 0x994109832d0ba2 0x343c1da8c0e836b) (w 0x3840aa828f060e 0x17642f4805304ce 0x202a0dac1b50a7a 0xcb40da81c1830a)) (q (w 0x14c07082650426 0xddc33341b59ae2 0x307a109c2d91716 0x372117c22f0422) (w 0x14a41fd83e107f2 0x35c40708211011e 0x8bc1f382d90442 0x176429e81b50a7e)))) (q (q (q (w 0x8bc1f382d911f6 0x84629f81b50a7a 0xffc071848707a5 0x38416c821301ba) (w 0x1072109c1b51ae2 0x84c1f3830b0966 0xd5c1a985d90ba2 0x14a0dac211036a)) (q (w 0x241a108c13d10c6 0x5540da805304ce 0x382429e85d901c2 0x14c4b48bb2836b) (w 0x84e0708d71061e 0x1b0c2ce80db1481 0x32f45c3843b0d26 0x30a46b8878109c6))) (q (q (w 0x17a40298267051e 0x3840aa85d90a6e 0x3c1c0887081b7 0x3840aa85d90022) (w 0x256c361422187ba 0x6d457d80e3021a 0x8841ee80e11ae2 0x398407040db81b6)) (q (w 0x36c0298d710ffa 0x84c1558d710e7a 0xaac3d340db80a6 0x36c0298d71036b) (w 0x35c4187880a80a7 0x844070405380a6 0xa24003405380a6 0xd242bd82f081b7)))))))) (q (q (q (q (q (q (q (w 0x3c0438b5b16c2 0xe642d5831d098a 0x170c2e288d118ca 0x15440298c350bc6) (w 0x2c9a070c625142a 0x161c07084c3091e 0x2e4a070c625152e 0x16c446982250b0a)) (q (w 0x1a108c3c7163e 0x1f7c144813d10c6 0x18942a88a110f9a 0x384109ccd70e12) (w 0x88615584c281c3 0x8be144810f0fa5 0x176c1548bd30ded 0x88431085e30b86))) (q (q (w 0x1f32110c2130aaa 0x88611080070512 0x189443d88770e49 0x99607082130442) (w 0x1e9c310847b10f5 0x38425b822104ca 0x365c62d40e18426 0x271a109c3bf05b6)) (q (w 0x12245e242218bb6 0xa266ce83fe84cb 0xa3e2ed83dd1bd9 0x1a183cc5f000d) (w 0x7dc3f4430f9456 0x127425d41f583ea 0xc14004432d8712 0xd5e64783bc8013)))) (q (q (q (w 0x16f42dd84ed12e1 0x14646ca438181f2 0xd7e250835e872b 0xe5208fc11f1695) (w 0x392a1cac45f0d32 0xb74461439980ca 0xf4e23e8608877b 0xf9e1ee81531156)) (q (w 0xf9e1f381150d39 0x1a1fcca590e01 0x44c4a843fb8bfe 0xfe607183f90d3a) (w 0x17ca090c121000d 0x67a21cc9d50342 0x3674365419f8782 0xfe43a1449f8aea))) (q (q (w 0x128e6f4878c87f3 0x1e6a089c113000d 0x112c46343f987f2 0xc561fc83151156) (w 0x21d2130c261000d 0x1c2ef887d099e 0x12ce22784bc87f3 0x1fda25dc3150945)) (q (w 0x3682262c82f00c6 0xf0c44844cf80ca 0x29f415683008787 0x13760a68bd88603) (w 0x9c610c82710439 0x1a0e9c1d3000d 0x9cc003428b8516 0x9de13b800684e7))))) (q (q (q (q (w 0x1a13ac275000d 0x9e4003411b8236 0x9ee13d800684f3 0x1a092c2670249) (w 0x99c094411d823a 0x42e08580068253 0x1a083c107000d 0x45c003410f821e)) (q (w 0x48e0918006822f 0x1a143c287000d 0x21a400341d783ae 0x97e12f800689d3) (w 0x1a0ecc1d9000d 0x77c00341dd83ba 0xa4e133829283bf 0x782148c2670521))) (q (q (w 0x99c0f241e184ce 0x13b643a800683cb 0x1a28cc8b9000d 0x27bc003451b93ce) (w 0x14a64ef80068a4f 0x1a298c9e9000d 0x29cc003453793d6 0x14fe3e080068a7b)) (q (w 0x1a2b0c8a5000d 0x2594003457390de 0x160e5c280068aff 0x1a2c6ca2d000d) (w 0x2b7400345979222 0x168652280068b3b 0x1a2d5cbc7000d 0x1f4400345d79702)))) (q (q (q (w 0x17fe32080068bb3 0x1a31dcbef000d 0x298c00346419796 0x198642980068c93) (w 0x1a1a2c2670689 0xf1400346679606 0x19fe63b8006878b 0x1a349cb4d000d)) (q (w 0x33fc00346f390be 0x1c0e4d680068dfb 0x1a2b2c565000d 0x225c00347179176) (w 0x1dce4ee80068e4b 0x1a3c1cbf1000d 0xe400347a199f2 0x1f061338ade8073))) (q (q (w 0x1a3e6cd57000d 0x99c6dc47d19a46 0x1f6e6de80068fa7 0x2072277c4ef000d) (w 0x99c6ea47e984ce 0x207613389be9027 0x1a41ecd53000d 0x38bc003483f98f6)) (q (w 0x2166590800690a7 0x2a8219ac335000d 0x99c202485f84ce 0x21a65e88006880b) (w 0x1a437cd83000d 0x99c1dc40898112 0x21c65a380068773 0x1a383c707000d)))))) (q (q (q (q (q (w 0x24e40034875968a 0x3f607e800690ef 0x219a43ec2671a8d 0xd8c003486784ce) (w 0x28e051800686c7 0x1a443cbfd000d 0x29c400340818102 0x8be11780069113)) (q (w 0x1a133c2670779 0x2a746ca400784e2 0xb4c4678c5484e3 0xfcc2df8970877b) (w 0x1fd2014c029004e 0x1ad2448c7fb00a6 0x17bc30b883b0722 0xe242b48328912f))) (q (q (w 0x22965cc86b48713 0x368a457c0f51abd 0x22ee30688b98ad6 0x1d32461c0631b0d) (w 0x19440148c7931a 0x97c13c48cd9122 0x61e21e8186919f 0x19ca144c3dd0511)) (q (w 0x394098443d8546 0x3943ea8b4e81cb 0x4c61ee826e81cb 0x107c00e80d3003d) (w 0x2e9c4098125084a 0x34e09883dd0b86 0xa5405d823504e5 0x172420f882d00ae)))) (q (q (q (w 0xf1c270830d191a 0x389c04c84228177 0x2666f684e1029e 0x36bc1b284af0891) (w 0x170c0a782bd084a 0x27cc00d42358132 0x6ba137c30d084a 0x4c41e384d30176)) (q (w 0x9bc20d83dd07fe 0x2e9c1ff8125046a 0x4c41ee80990bb6 0x12bc06980768177) (w 0x214c0688425003e 0x5e05d8131002e 0xffc15e814d04dd 0x5546628109019e))) (q (q (w 0x6a03bc13107ba 0x64c2cf84491b8a 0xf1c43d84d3067e 0x9bc20d805100ae) (w 0x5c09883dd061a 0x339205dc5c300ee 0xa4c658875f0aa6 0x2ec35d82bd04ae)) (q (w 0x2c1ee85db07fe 0x4341fd8bc501c6 0x43404c8077002e 0x4c41ee8077002e) (w 0x336a00bc3dd0802 0x13a441640778bde 0x12c409588631c0e 0x7c21280d1156a))))) (q (q (q (q (w 0x5c23c801d08da 0x26414a85608133 0xa3c095814b10c6 0x11e4236801f084a) (w 0x323439c4099802e 0x208205dc3fd0672 0x387c1d040d1940e 0x100c16f86d300ae)) (q (w 0x11ec41487790176 0x10941e38099002e 0xf7418284b1138a 0x281c51e879a81a7) (w 0x53c028882d01a2 0x29bc04c801708f6 0x1460698305084a 0xf7405d886d06b5))) (q (q (w 0x15c0a740bb860a 0x26402885871b8a 0x14618284b1084a 0x55418980cf0175) (w 0x26400b84b100a2 0x11e423e8301078e 0x5e00b847b08da 0x146237847f1569)) (q (w 0x1b0431a8acf0add 0x2734319867103e2 0x14440fb825b06da 0x281c2c582850502) (w 0x1fba02bc83b149a 0x346c43f40999b42 0x1fbc50a837f0fba 0x1e2c311863b0516)))) (q (q (q (w 0x30743c540bb99ae 0x1fec05d87fb19ae 0x34606c88488177 0x1ee43fb838b0e99) (w 0xf6c35b84ac81a7 0x3662e086190862 0x155c67b8c4314ad 0x189431d4131802e)) (q (w 0x8d62e482768327 0x315c0ad80e304ed 0x9be20f8e070256 0xa3e0f681430505) (w 0xb7e4ea8cf109b5 0xe86165871f0415 0xb6c2bb85450a01 0x2140a6817087b7))) (q (q (w 0x444082835482e3 0xf411b81e08837 0x171c65d85010806 0x8c440544498b8a) (w 0x200a118c2ab0552 0x1862236c053183a 0x125434c44798d6a 0x125626084bd0752)) (q (w 0x12b62a28d3b0681 0x134e1458235110d 0xaac39785fd1015 0x340c2b584db8552) (w 0xaa439744e18c4a 0x167e12886ea89d3 0x14c40184e10f19 0x13864048cd71002))))))) (q (q (q (q (q (q (w 0x46c19a87db0bd1 0x221a19ac28b060e 0xfd22fec5c90c4a 0x22e44ab860b0896) (w 0x1e342e182cb03de 0x28543ef81691002 0x9d407186250bce 0xcd43f785fd0146)) (q (w 0x14c401877119ae 0x5a640484e10516 0x1e341bf846d0515 0x202466b880902d2) (w 0x20242a889a882d3 0x5a459787fe866b 0x38e422c87ee89c3 0xcd42e387ff09c2))) (q (q (w 0x13f219ac2ab02d2 0x2022270c4d30b8e 0xcd619a880b19e6 0x1e322f3c61f1b65) (w 0x3f22fec33504a2 0xaa4145861f1446 0x17f437581a70e5e 0x1ffc25083351012)) (q (w 0x20ea07ec80b02d2 0x17f60b487ff18fa 0x202207ec74f01fa 0x11b619a878d08da) (w 0x16340e1844b0415 0xa2c07e87730226 0x2004404833508da 0x1cbc22d8a1a81fb)))) (q (q (q (w 0xb2c0b487ff01fa 0xc1c3f785e71002 0x202c30f88930fbe 0x17f4404846d0516) (w 0xcd608d85d881fb 0xa04375812b02dd 0x77c12a86cd04a2 0x1e3413d82750ac2)) (q (w 0x12520b7c11b066a 0x11cc3ff8d9d070a 0x58c6ca880b02a6 0x112c3de88050e5e) (w 0x12560d3859e88db 0x1f7c28d846d0801 0x8ec24a811b17ea 0x7742ea825f0466))) (q (q (w 0xcd43c6827b04ea 0x1dc408d874f02de 0x4ac03f817482df 0x1b3412882810dd6) (w 0x1e340ef825504c2 0x7762ec827b04ea 0x227c05f80ad08ed 0x2b612886eb0c46)) (q (w 0x9cc12a821504fd 0x77443a81d90106 0x1ffc63e80b8817f 0x944375807f015a) (w 0x58c40580bf0f1a 0x1fbc0ee811310ea 0x98413a40ad82de 0x2fe08981788173))))) (q (q (q (q (w 0xa14026825d0291 0x19340f78a7f04fe 0x2e820b7c66d0eb2 0x4545fa4179921e) (w 0x1edc23e881683bb 0x2db43dd41df8556 0x123210ac3ad0dfe 0x1514133433586ee)) (q (w 0xddc1da810284cf 0xeb41ef821508db 0x11462288da8892b 0x40a133c49504cd) (w 0x220c19e83790726 0xf7c2e882dd0a9a 0x8541d686ff16da 0x11b42d5426784ce))) (q (q (w 0xeb41ef821504ce 0xcdc04282be842b 0xabc39842678682 0x11cc2608d9f06f3) (w 0xc7c27380850036 0xe8c22581dd07d2 0xed41e38b8f06ee 0xeb44e9854504ce)) (q (w 0xb7410a851b0dfe 0x123404a87c08727 0xafc1b082c3067a 0x99c1bb83c70726) (w 0x7745c789d30a8a 0x1bfc1d682150a36 0x15d452041dd85ba 0x1c3a10ac48d1af6)))) (q (q (q (w 0x774133c4c102be 0x38c1e383a300c2 0xed410a83df17ea 0xcf419b8377078e) (w 0xdde225854505ba 0x12341ef8ccd17e9 0xc746c58d450386 0xddc20480631c66)) (q (w 0x370410a4393896e 0x29bc2a282dd189e 0xeb43a3871a875b 0xb745f480e30556) (w 0x12dc225854503ba 0x237c3a3870c88db 0x77416e839308da 0x1df21c9c44b0a8a))) (q (q (w 0xde440b446d88f6 0x259a1bcc39308da 0x1bfc15f87c701c6 0x12561bb83790f7e) (w 0x23c01983b917e9 0x125446443b985ba 0x11b41bc87bf0772 0xde61c9854503ba)) (q (w 0x1cc41d682af102d 0xde61c98379002e 0xabe41982af0e75 0xd0428485a51422) (w 0x151416e8033007a 0x5ec157403397d2 0xce5f486ff0066 0x17a42cc821303c1)))))) (q (q (q (q (q (w 0xd41578c5b0a8a 0x123419a8c5b0682 0xeb40198437082e 0x151416e80170616) (w 0xaba019c37906ee 0xe6c2d6403586f2 0x37042ba8d8d15ee 0xddc2a282dd006a)) (q (w 0x1124592403586f2 0xb7418f80e10c4a 0x187c2d4417b8a8a 0xe6c0bd8e330aea) (w 0x14c651831d0666 0xb741bb8033006a 0x1efc24640338a8a 0x21f42e8808707b6))) (q (q (w 0x101442f8bf50536 0x77416e8033001e 0x361409240338a8a 0xffc20385d107c2) (w 0x15140ee82dd0066 0x21c121801a8067 0xf7c1a282c107b6 0xffc2f88bcf0ba2)) (q (w 0xcc2a282dd0dfe 0xb041da833a806b 0x1bfc1f08103068a 0x1a020bdc54505ba) (w 0x1b5a109c01b076a 0x38c08686d50e8e 0x112c0ee817b17ea 0x121c23a821308fa)))) (q (q (q (w 0xb742a28033006a 0x4341dc84ac821b 0xb74019803508ea 0x1f441ad40338a8a) (w 0x29e42e881030426 0x1bfc090889917ea 0xb7401988590a8a 0xffc1e38214806b)) (q (w 0xd541ad82c1066e 0x21642a286ff057e 0xd601a82dd0066 0x43610983bf1835) (w 0x5ee3e885d10ae5 0x5ec16e810d0069 0x1c3a01ac5450066 0x2f243c742138982))) (q (q (w 0xe8c10984c10dda 0x2fd407188a103ba 0xd8460d83cb0896 0x216437f854502f6) (w 0xf7c16e803307fe 0x15402e8007006a 0x216437f817b06c2 0xcc01a83df17ea)) (q (w 0x99a003c2dd0a8a 0x1c19e80610746 0x2fd407188a103ba 0x306c1ef83ff0896) (w 0x1bfc0bd803506c2 0xb742a2803310b2 0xf841ef8102800f 0xd61af874e8067))))) (q (q (q (q (w 0x14444804055900a 0x1840af86d480bb 0x84e626839882f7 0x1e6a10ac2a90c81) (w 0x856391821507ce 0x8541ee811513e1 0x1004071822a842b 0x8ac23d83d28457)) (q (w 0x85610a870107ba 0x84e10a82130f19 0x1d0a10ac0490c71 0x124c259422b86be) (w 0x99e1c587428487 0x8ae3c287950455 0x84e109829b8f1e 0x4415484d3029d))) (q (q (w 0x2bec27e87231816 0x176c1ee87b111ae 0x187c3738c350a86 0x160a008c2130f32) (w 0x3944008811f1b56 0x4610987990bb6 0x47e1098e310f31 0x1c1417688b307fd)) (q (w 0x4402d800f096e 0x150c3a183dd0bb6 0x47c1098799186a 0x44098878e8023) (w 0x1d7c1e984408023 0x84c3cc83150f1e 0x443cd8c270022 0x16e08d83f88023)))) (q (q (q (w 0xf3417c89770651 0x21ec26887890746 0x1e3402987930c4a 0x47e10987990022) (w 0x1c0402d81a91b55 0x2eac1098799023e 0x1e6a02dc2130f32 0x1d0c02d847b13a2)) (q (w 0x165202dc0110f1a 0x187c72885e30a86 0x446d2878c823f 0x187c1548306829f) (w 0x1e3c25d814f0e02 0x53e109879900b6 0x224c2e3823f0f55 0x1bcc44f85951ca2))) (q (q (w 0x53c39184890c3e 0x1e3402d878f0976 0x16e10987990022 0x47a0a7c0110945) (w 0x53c3c7847b188a 0x1e6430f80110f1a 0x309c02d40118426 0x1e6a008c0110f36)) (q (w 0xa743c7405b9076 0x16e02d811f8456 0x53e00880650f15 0x16a109c79504cd) (w 0x2414503426792de 0x249c11d87430956 0x17cc445842908c6 0x15ac2ba85770f36))))))))) (q (q (q (q (q (q (q (q (w 0x142c02d87850f2a 0xc4466880110f16 0x177427185250a46 0x140c0208d74855f) (w 0x148c00882af0a02 0x2d72157c5dd09c6 0x99c3c786170bda 0xaba133c2af0b0e)) (q (w 0x14bc133879b1c3e 0xabe331827084cf 0x3216ec2e90e85 0x26d418d42f981f2) (w 0x1842110c5db0442 0x185c3cd85ed0aea 0x99c3c9858b140e 0xb1c1d48324860f))) (q (q (w 0xcac17e8330862b 0xfbc420836d07ae 0x222c152856f07ee 0x10ac4e68616854b) (w 0x19b436382a508c6 0x1e6c2f782a3087a 0x1e143ca8307023e 0x16c27380110f16)) (q (w 0x331a08fc2670f26 0xa8c3a184ab049e 0x32c37087850f2a 0x1c8c22c878f091e) (w 0x16c008878b08ce 0xd42065c11f0f12 0x293a133c4a50956 0x12843c78a07078e)))) (q (q (q (w 0x222c2b585450e86 0x47c3c4805b0196 0x16d434785148197 0xa9654286170cd2) (w 0x1e3c183c62310f5 0x32c3cd87430942 0x47c3c4805b091e 0x47e30185028197)) (q (w 0x16c0658c210f19 0x14c1ae822080b7 0x17341cd841c8197 0x278c2ba85af0b86) (w 0x11bc2f984b1099a 0x1943c6805b08fe 0x11bc21c80110f16 0x1e2c032878d00b6))) (q (q (w 0x1a743cd86230022 0x1e143ca82dc8443 0x1e6c3c480110f16 0x886110805b0906) (w 0x84e38087850425 0x38c2eb804303f1 0xb76008878b0f2a 0x23c218dc58b140d)) (q (w 0x12c43141f383e6 0x88414d404b91e2 0xfdc1b48e028443 0xcc648f82788653) (w 0x16c24084710be5 0x2aa199c22b0f1e 0x10940a586b905c2 0x1442f980ab8766))))) (q (q (q (q (w 0x16c3af847f08de 0x8ac3c78213014a 0x1824110814f0f1a 0xccc55a80aa866b) (w 0x29419a848108e2 0x1e3c0a7878d0426 0x1d7c02d82210456 0x12c424585f280b7)) (q (w 0x120c1838623095e 0x99a055c22b0f1e 0x2adc30c8213887a 0x8862f78a070482) (w 0x16c3c887850f2a 0x2ac3cd80110f16 0x3e401c40ab8e86 0x16c008878b01c6))) (q (q (w 0x3fe07f83bc8457 0xd4401582691669 0x15b41058a5107ee 0x1e6c22c888b0d16) (w 0x1e440ca87850f2a 0x443c5878900b6 0xcac0248628860f 0x73442e83150cae)) (q (w 0x24f401583d70d52 0x2944491868b0416 0x197c68084f6862b 0xcce22b8c3d0d52) (w 0x17b42da8b670c21 0xccc3608e00866b 0x115c19a86150cd6 0xcce52886010896)))) (q (q (q (w 0x1804199831507ed 0xcce67d820a862b 0x13d435485b50c29 0x18544de433b89ee) (w 0x9a41f985b70b76 0xc5419984570676 0x1e143ca8a510c02 0x1e2402d8791032a)) (q (w 0x2ac18380110f16 0xc566d88438860f 0xcca19dc7010352 0x6543c4878b06e6) (w 0x16c3c880110156 0x1a540db85e0868b 0x13c4024867b0b76 0x2174192832b1b46))) (q (q (w 0x10243c58785068a 0x4405581950f12 0xd161a1805b0f22 0x165c2f98e410529) (w 0x1e6c311848318b2 0x443c58053156e 0xc1c3c7805b0f22 0x70c2b2435d86ce)) (q (w 0xdcc3cd82dd0416 0x1e243c58ac50ada 0x1e4400880ab032a 0xd0c183878f00b6) (w 0xb761a2835d0f26 0x269c07b89371a49 0x2a7a1a1cad5155a 0xd161f9815b004e)))))) (q (q (q (q (q (w 0x2a7c3cd865b0d5d 0xd1407b822b039a 0x1e3c3c287950686 0x137c17b82dd060e) (w 0x6543c58ad50f12 0x16c3c880110156 0x3fc54f83f28457 0x1e143ca822b01f2)) (q (w 0x440ca87890f16 0x16c3c884df05ba 0xf54354422b8156 0xd0e13483f30556) (w 0x3464015860507ed 0x1e6c69383510cbe 0x1c041a181130aca 0x2b5417b81c30456))) (q (q (w 0x1e143ca84df158a 0x440ca87890f16 0xc1c3c7805b0f22 0x2d92115c2dd0156) (w 0x346400080270606 0xd44337865f0d1e 0x62dd8b8d07aa 0xc0e195838716c9)) (q (w 0x18a402280470505 0xc0c01381cd0cae 0x16ec1eb8b8d0002 0x1e2c3c287950b7e) (w 0x440ca87890812 0x8ac16e805b0f22 0x6e408040018156 0x346432e8c610c8e)))) (q (q (q (w 0xfbc0c6878509e2 0x15943cd802b032a 0x38c183878f0386 0x1e2c02d87910bc2) (w 0x6e605587890022 0x31843238b6b0201 0x6e42de81cd0cba 0x1784015818d0f0a)) (q (w 0x1e2c02d87910002 0x6e605587890022 0x6e41818b3506a1 0xac2b2879b1a4e) (w 0x6543c287950386 0x38c16e83070f1e 0x16c3c880010bc2 0x2ac3c480110f16))) (q (q (w 0x6e631186128057 0x15ac0dc83a10f35 0xfbc225802b09ee 0x6543c4878b0002) (w 0x1e3c02d87910022 0xaac000c0ab060e 0x120c65a833a8057 0x4015879b0c46)) (q (w 0x1e4400881950f16 0x2ac183878f00b6 0x40088a048003 0x36c471285f28003) (w 0x56409584250c12 0x443c587011ade 0xae0a7878d0002 0x109453088cb0be5))))) (q (q (q (q (w 0x2ae0a7878d1b62 0x59c0b08a2904e9 0x1c8c15480ab0256 0x1e3401583150002) (w 0xae0008609029e 0x1b22055c0f3134d 0x34d411d819115a2 0x1832079c44b08ca)) (q (w 0x286c2b5816714c2 0xc5415080f31596 0x1e6c15480ab0e02 0xac3c48195055a) (w 0x16c3c887850ebe 0x439180110f16 0x4614d814f0f1a 0x4400086230c11))) (q (q (w 0x297c0bc40018536 0xe040e58333148e 0x14c24840118596 0x229c4c1402b8f86) (w 0x1943ee88910176 0x3ce25787c280b7 0x1cbc2418c010c1d 0x36c27d87ef1752)) (q (w 0x13ec4638135175a 0x335c4c1414f81b6 0x53e06d84fb029e 0x9ec13081d71bb9) (w 0x194143864904ea 0x2a9c15083ce82c3 0x1d340a28413142e 0x14a20a2c1610086)))) (q (q (q (w 0x5861658a1b0ece 0x5120cacbad118d 0x1bdc0b087ef0fee 0x29944c182870e2e) (w 0x5160a782051bce 0x13b438680630e31 0x51423d860f0b9a 0x26542bf4145829e)) (q (w 0xa042de84f30386 0x736031813d103e 0x8ae4c98a4d055d 0x15ac0e688050e5e) (w 0x1423d8b910de6 0x231a0e6c145029e 0x15ac27885bd1502 0x2ac37b84830c26))) (q (q (w 0x2ae00287ef0596 0x17e430c83c3187d 0x305a141c60f0bda 0x364c4278993154e) (w 0x4f442a86e90506 0x29940558065098a 0x53c0a281cd1bce 0x2ae1028601000a)) (q (w 0x2aa0a2cbad0eb5 0x188469e40ab8c46 0x51423d831f029f 0x7340a78808839b) (w 0x1d3a0a7c31f08f6 0x6140e6c7ef106e 0x53c5328cd71306 0xbdc008414f8156))))))) (q (q (q (q (q (q (w 0x137c2c782cb12be 0x17dc5a1401184ae 0xbdc0e58a4d01b2 0x201425b800515aa) (w 0x95c5408b3f09be 0x29346a440d98022 0x3641678805000a 0x95c26f858f167e)) (q (w 0x1fbc3b284e881b3 0x22b2141c2c50596 0x45414dcbf90b9a 0xaa41e8872f0fde) (w 0x72c134856b100a 0xa0c5628ad505ee 0x137c2c780d90e1a 0x53c28980ab04ae))) (q (q (w 0x11c0278b6481b3 0x11c11e8664808f 0x1407f80ed11e2 0x9a45828610808f) (w 0x72e02583ce809f 0x11ec0a985cd009d 0x81407180470fde 0x36b2023c70d0506)) (q (w 0x188c26d404f8352 0x17842dd84f10ad6 0xaa4397804f0fde 0x2ac3868283008e) (w 0x115406c814f0a26 0x231a023c0ab04ae 0x53c02380630f96 0x375a023c0ab04ae)))) (q (q (q (w 0x11ec6e5860f18ba 0x2024055c621009f 0x229c46640d98b2a 0x29944c1820100a6) (w 0x11c000831f01b2 0x5a42ca805a81b3 0x11c000831f01b2 0x36618f831880b7)) (q (w 0x36201cc1130071 0x2b2456840d9808e 0xccc3c3884b053e 0xb2c0008257194a) (w 0xae40268b64829f 0x82c49e8635041a 0x1415081911bc2 0x144c40280fb01d6))) (q (q (w 0x5a602d80470002 0x13c4566820d0605 0xfdc2dd83d5171a 0xe439781690bc2) (w 0x3643f782cb029e 0x42898601000a 0x1baa01cc05b008e 0xe403182511b9a)) (q (w 0xe602d80470002 0xe40008b290e19 0x35b44c140d9808e 0x401c80d90b2a) (w 0x65201cc31f008e 0x24c2ca40d980c6 0x9410a414f8122 0x31ca0b4c32b064a))))) (q (q (q (q (w 0xcac19280250092 0x4bc09c8628804b 0x34cc32b82810093 0x1e943d9419584ae) (w 0x112c58488c6841b 0x172c30642159692 0x15d42a1861f0a06 0x3c1788c1a8507)) (q (w 0x13442bd817f16b2 0x170c1e380530c16 0x5fe310854f0bc6 0xf1c0bf89e109a9) (w 0x16c26f87df0a9e 0x14c40182831bce 0x2d8c1a4417f8bbe 0x153c34b83c711b2))) (q (q (w 0x83c57580610fbe 0x3f438680531006 0x70c30f82050bbe 0x153c02d87de8507) (w 0x5fa157c5df0a86 0x14c40181ef0506 0x187c2f185c311a2 0x136c3c1417f855e)) (q (w 0xc7c02385750cfa 0x187c0bf800101c2 0x1cbc2448bc0808f 0x1eb46528079124a) (w 0x20043d987df09be 0x14c40185430a9e 0x81402387ff0c3e 0x5fe2ef80fd0e1a)))) (q (q (q (w 0x81430f87ab0bd5 0x5fc2ef80fd0507 0x140c2e285e2855f 0x3f438687b30aea) (w 0xabc02387ff0bbe 0x8520bfc17f0c3e 0x3f438687b3000e 0xabc02387ff0bbe)) (q (w 0x85457587de842b 0x14c401817f0386 0x5fe2ef80fd0e1a 0x154430f80db0bd5) (w 0x300a10ac17f0002 0x308c0f2803d0082 0x14c118889f0c1e 0x5fc00085510c3e))) (q (q (w 0x8c406d403d842a 0x7960bf800112f2 0x198410b81fb0d99 0x14641178d350b92) (w 0x154430f877101b6 0x79430f8c4483f7 0x18d451988e0842b 0x34d411d86590cda)) (q (w 0x1f7c4c98375053e 0x7940fd82151c9a 0x1dc43de8805007a 0x1c340bf80010c3e) (w 0x311a01ec5df01fa 0x5fc00085510c3e 0x1c3401e81cc83cb 0x2afa0e6c5df01fa)))))) (q (q (q (q (q (w 0x2d4c4ca8139093a 0x146439280e3097a 0x187c40281cd01b6 0x1fbc0bf80010aa2) (w 0x177c07e870d007a 0x79422580470ffe 0xa9c1ed81b2808f 0x278c61285cb0bf2)) (q (w 0x430f80471002 0x68a01ec03d02fe 0x1d82023c4ab0152 0xb140d98ac5179a) (w 0x372c2b585c30bf2 0x1e7c2ab8d7d0c1e 0x11ec40080390fbe 0x188c23d889f0c46))) (q (q (w 0x17b41db8aae82ff 0x15d414e89e308ee 0x6b426b41a38c46 0x1864375870d091e) (w 0x16d422582510402 0x14ec2788acb0002 0x16bc2d882cb0ad6 0xfa45d185910fbe)) (q (w 0x68c4008623076e 0x1a3448780b48367 0x1ef4402812d0a2e 0xe7c01840b589be) (w 0x1c340d68b970d12 0x412886eb016a 0x1f7c16982d10aa6 0x15ac2be8da3158a)))) (q (q (q (w 0x188c1db838506a6 0xf440481b30ec2 0x1f7a018c1a31002 0x205ac7bd088e) (w 0xc7c41285151a62 0x16dc2fa85f7016a 0xc42d78aaf0b0e 0xedc1c28601100a)) (q (w 0x6cc3b084df0c46 0x68c400803d1012 0x14541688ae68063 0x185c6d18ac50bea) (w 0x16c42d985870ad6 0x6cc3b084df0062 0x202431187bd100a 0xe140d18801007a))) (q (q (w 0xe43ef4031876e 0x344c25a40b58346 0xf1c311847709a2 0x5fc3f740b5816a) (w 0x3f405a874f0062 0xd44546843c8063 0x2d62f782070486 0x1ab2096c21f0001)) (q (w 0x151417841b398e2 0x7660ec8000839b 0x796083826104ed 0x194a0fdc415162d) (w 0x8060028af9065a 0x1f5a05cc1070171 0x2103c14b029a 0x1c3f042159992))))) (q (q (q (q (w 0x20c000421f8fe2 0xde08a80368107 0x436239869f0219 0x7ee2048bbb03f5) (w 0x8be15e82bf127d 0xb2c4dd83eb0665 0x92c68242319a86 0x36346c7860e8487)) (q (w 0xabe1c88758854f 0x16e448482b98c2e 0xb760298802859f 0xc1e2b6836f1589) (w 0xc56241857d0371 0x122c25784b1173d 0x74218ccbd50c46 0x19b20e8c3c70a8a))) (q (q (w 0x188c71241338266 0x3402581f88657 0xcb61af874c801b 0xd7c3a543338fee) (w 0xcb619687f08677 0x345a1a1c095045d 0x94400043458796 0xafc15e83450dbe)) (q (w 0x1afc545815e8693 0x1b7c36b8073041a 0xb52039c3cb078e 0x4bc09c837101f2) (w 0x340c62b8c49113a 0x29f2106c7b3038e 0x188c3bd86bf145e 0x18404b8cab002e)))) (q (q (q (w 0x83408180730672 0x102418f86d50d76 0x23b40af40738002 0x40e62783550d7e) (w 0x12c40938e0704e9 0x25c081877b00e6 0x5c14a89c100c2 0x30743118db1078e)) (q (w 0xc7c718820d0dae 0x435d86d30812 0x43698cd30daa 0x1774185824880e7) (w 0x29643a441038a72 0x1b5c00b86bf11da 0x1aec039820d057a 0x1b5418f84090002))) (q (q (w 0x1ce16181030da6 0x15d42a2811f1101 0xd92039c2c300e6 0x3914081c4af0962) (w 0x163a08fc2db057a 0x2fec17f867304b6 0x137c57789ff06a2 0x349c60386bb156e)) (q (w 0xb1415982c30d62 0x1b4c0f7831f0c06 0x1afc15e8409082a 0xbba093c001002e) (w 0x1ee0298e2d00f6 0x2bec0718a590e81 0x83615e82ef07ba 0xb8c081829504dd)))))))) (q (q (q (q (q (q (w 0x40e0aa86030002 0xbac69383671071 0x27d436981030d7e 0xc9c1c382f3041a) (w 0x1af403c807b0d0e 0x415986b1024e 0x180415e81bd058a 0xdf408f858480f7)) (q (w 0x89c03986c300f6 0x105406781550da6 0x1ee00082bd0812 0x21ca08fc6230b65) (w 0xa8c23c89cd0ad2 0x1b0c69385ef0442 0xacc3588553023e 0x1aec1e384b7058a))) (q (q (w 0x1b4c178837d06ce 0x102420a80170d7e 0x222a03dc07b057a 0x1dc3a4411f936e) (w 0x1b0c08f84630546 0x1afc03d8c330a8a 0xb0c20a80170da6 0x102415e86030566)) (q (w 0xaf40df82ea80f7 0x47e15e884d00f6 0x1b0a093c0f912b1 0x180c161896b023e) (w 0x251c1798102823f 0x403c86d3058a 0x47c29780cf0a8e 0x1ec35e8e2d057a)))) (q (q (q (w 0xfcc1ea83b08207 0xc9c1c388ed1ab6 0x1afc17583670d0e 0x406780790206) (w 0xacc358811f0a8e 0x1af425b82bd058a 0x6fc15e410380f6 0x47e03d810305de)) (q (w 0x47c3c08623009d 0xaf403d810305de 0x1ee031805a809f 0x1ec081c1bf0d85) (w 0x1b3416c82e30d7a 0x1b3203dc2bd009e 0x47e15e804f0866 0x11ec3bf8c451ca1))) (q (q (w 0x47c3c0862300c6 0x1ec02786cd05da 0x25ac081407b857a 0xaf430182c30a86) (w 0x3774081407b80f6 0x1ec3bf4103857a 0xaf402786cd0206 0x13e02786cd1ba2)) (q (w 0x1b042498a270c65 0x86203dc5710d52 0xd7c3a0410392ce 0x1b5c15e82b30d62) (w 0x2edc56b404f809e 0xfa403c89251b12 0x102452b86d70f66 0x47e0278903019e))))) (q (q (q (q (w 0x55408f80730ed1 0x1b5a08fc001019e 0xffc31f844b11fe 0x16543bf8e510b8e) (w 0x13c48186cd1bd6 0x2514067411f823e 0x1cc06788ed0d7a 0x47c35f80650d9a)) (q (w 0x33c0aa86c30002 0x23b44dc876c823f 0x6ec2a9810301c6 0x2aba081c04f037a) (w 0x13c41e681bf8ad6 0x356c2db85bb0dbe 0x1afc47682cb0bc2 0x40c35e8a570c46))) (q (q (w 0x83602789030d76 0x12fc2498395133d 0x13c419183210982 0x2b04164844500f6) (w 0x14ec36984df13ee 0x114030806f0432 0x6f40dd815902be 0x1ac435e820d0dae)) (q (w 0x1aec159811f0206 0x33c361804f1206 0x2b5c0368d88808b 0x11407188ed0eda) (w 0x1b0c067804f0d62 0x1b5c02d80e0808b 0x1b346f5877f1b4a 0x240c067811f008a)))) (q (q (q (w 0x2272022c6c3009e 0xb0c2ba85070386 0x169c361405b809e 0x33cc60e800080f7) (w 0x1b3403187c30056 0xd541b0835b00f6 0x13c28d86c3008a 0x32e2015c0450582)) (q (w 0x13c1ff844b11fe 0x1141ad86c30582 0x5640958ae080f7 0x26e41ff80e30896) (w 0xb0401586d5057e 0x13c52b86d7008a 0xae03d86cd0d86 0x1ee02283430691))) (q (q (w 0x1afc07c817b045d 0xac47480730daa 0x1141ad835506c2 0x2039c07b0d86) (w 0x1cc69740e18aa6 0x1141b0835506b6 0xac09386be80e7 0x16c00886ba8207)) (q (w 0x40c21185dd0da6 0xd8447482c1057e 0x1141ad83550d86 0x1cc01586bf01f2) (w 0xacc358835e8023 0x15d428381c31312 0x1afc032804f0586 0x4600886c30056)))))) (q (q (q (q (q (w 0x1b1427b8c7f013d 0x2c8c59986990d52 0x4435d82cb14a2 0xac35f82b30d62) (w 0x368c369401180e6 0x37e42ee86bb0ad6 0x120c2118a3916c2 0xaa443180210256)) (q (w 0xafc00886d70c46 0xac47486bf0582 0xd6c1aa86c306c2 0x1d22008c073008a) (w 0x1b5c15986b106be 0x11603284c48043 0xb9202dc7611199 0x120c0dc40738412))) (q (q (w 0x40e00b82b4813f 0x35208fc04f09dd 0xadc29540d581ae 0x49e2ae890481af) (w 0x16c20bdc55b15c5 0x3dc01441b9879a 0x6f626f85168053 0x17ac104c28d0001)) (q (w 0x8862a88000841b 0x20e9c1d30001 0x155400042278a96 0x9262a38000845f) (w 0x2137c5350001 0x150400042758a76 0x2460488000851b 0x204ac0950001)))) (q (q (q (w 0x21c000408b8116 0x75e0eb8000810f 0x20fec1fd0001 0x75400041ff83fe) (w 0x76e0ed800083ab 0x2047c08f0001 0x36c0004287850e 0x85e10b800081b7)) (q (w 0x210ec21d0001 0x81410140018432 0x86610289268407 0x7820f1c20503c5) (w 0x81404b41e1840a 0xa5610287aa812f 0x330a102c2050521 0x30bc206848f0896))) (q (q (w 0xa1c12886df035a 0x1afc35d862302c2 0x1ec35e80110056 0x1d22008c0210d86) (w 0x1b5415986b10716 0x34b2008c0110043 0xa1413f813f04b6 0x1ee12d816e8057)) (q (w 0x1c4034802b0e91 0xacc35881ef041e 0x141c0e188810d7a 0x140436586d30492) (w 0x1b0c161804f0aea 0x4ac71a40118022 0xd6c00882851076 0x92429786d303de))))) (q (q (q (w 0x764282402b8a8a 0x47c584874880d3 0x1afa08fc01100e3 0x1b5c18083fb05d2) (w 0x180415986b1023e 0xd6c1b083550022 0x8dc0f0411f8e92 0xb0c08f85010a0a)) (q (w 0x2a2208fc02b009e 0x1a415f883b091e 0x44161804f0056 0x8242f4411f823e) (w 0x2be465541618bb6 0x1af400383590d7e 0x440278749023e 0xd6c1b08355057e))) (w 0x2b8056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1044926384022028328),(2,67),(3,15369674953),(4,7933032307332046069895),(5,1031445275377049801),(6,2150163224949346994436954621460504),(8,80273342496892),(10,119860593524869),(11,123709488275657),(13,119860593524871),(15,119860593524883),(16,83572682702980),(18,198092471690860207566194122770),(20,382835107062423557),(21,8449577148749100138628),(24,1139534415145410646),(25,117112150016204),(26,963828600883822658),(27,8301994201055870820505),(28,1139536065151549513),(30,139104932773974),(31,70126147164364328548991125),(34,68177841971287),(35,43432789884945),(36,1751936540608749572),(37,434183),(39,108311694327940),(40,76472860120872193237770402),(41,2040039),(42,117654254436418),(43,37782843036611686357475350),(44,123151745073177),(45,1139537163924963430),(46,4095641108457292709927),(47,64987179143083960426365063),(49,139102516093015),(50,712789),(52,8560320698773867495464),(53,11215827584390176776197),(54,7113777177),(56,64985149857110767554011188),(57,8302030241950000717958),(59,4612149930974878580767),(61,2251609935288446961175321968361496),(62,563008233242173465),(64,990909028358987828),(65,84121834545192),(67,110510113611816),(68,138548733771828),(69,84121834528808),(70,262468980880201815603684622340),(71,110510113595432),(72,84122371432488),(74,110511187370024),(75,5608458792079585214505),(76,117661971939353),(78,923325895078453384),(79,139104060448925),(80,140754468774075),(81,828760198508388404),(82,8449622213886123122823),(83,8412724226537056411780),(85,9335174022963675177160),(86,8449572657244570042420),(89,74959156884871125974327318),(90,4612163453319438155793),(92,101165338615860),(93,76472860080305706294370388),(94,1139547610023649464),(95,6789122481387425824820),(96,8265145764850865651860),(98,702645110458007573),(101,1121520016971981000),(103,1335320),(104,7564052365669305581715),(105,14227767321),(106,9076816018191837995155),(107,252565763055637102942576877574),(108,139102583201879),(109,136901613223976),(110,117112082899092),(111,76170591758968490734878868),(112,15638011944),(114,119995037722292292319158297),(119,32040113216937032216191001),(121,74961702855361106359713912),(126,117658012811350),(127,55531041890309),(129,9335097460120071250118),(131,84122639949876),(133,86321663205428),(134,626467785988650777831772692615),(135,117107988783156),(137,86321931657268),(139,84122639835188),(141,117108257234996),(142,86321663090740),(144,117108525670452),(145,117107988668468),(146,5756068780064155664437),(147,33551455035463848864268334),(148,7822122130718134927413),(150,1044936279626678312),(152,139103322169557),(153,262468980437398880948144300057),(157,139103590686877),(160,307041169819187842248950194204),(162,16643981399),(163,139103590686933),(167,76472970765273749857050711),(168,15034138720),(169,1139534415078768788),(176,1121523864993734696),(177,117658214178902),(178,11215827584390176866309),(180,123615616863447787264712722),(182,126454307012661),(183,2251609935288446992700519359954968),(184,7933005263191407755399),(188,17614319677993487670919285338238140420),(189,4021840617514677665858),(191,9335065928875230830678),(193,50583239294995),(194,5838905369),(195,121508518396059),(196,140754468700371),(199,32038969428718724237541380),(201,1121520016703037492),(202,30226281734124975140577284),(207,139103322226893),(208,1153060607928934560),(209,1139536614907363414),(217,20771662150584470628220521474970566702),(218,138555175993397),(219,15089819494550180372486),(220,1153052362061652113),(222,56631627030535),(223,140751447998573),(224,1135024762163470361),(229,32040297616816628411203623),(230,8597137613633330126980),(231,1315106069458231300),(232,1139541562978214089),(233,95118829191208),(234,125905692565544),(235,90718635196456),(236,125905154768936),(237,125905155432488),(238,125908377215129),(239,1135028616427208757),(240,774709854475821097),(241,1026915284114505769),(242,828752501658509364),(245,32038969451236723783778308),(248,68726725271643),(249,3557154823),(250,262474421304599456974347902997),(252,32039928803546089866297350),(253,69823399088004176815374468),(254,127005338427432),(255,127004801294376),(256,2535563673064633017532307837911064),(257,126455515504681),(258,136351857418281),(259,9150553418602596302968),(260,136901614051368),(261,454914145604149284),(262,1153058409375014952),(264,5192920850440811527055868341878985),(265,37782843000584538606125087),(266,1121531562514907176),(267,1044936279761125416),(268,95668719894569),(269,7933005276386017091719),(270,1044936279760896040),(271,1031447466413293640),(272,16712015912),(273,4575269943729797316636),(275,136904835899432),(277,477421697105109017),(278,14647097636781151133702),(279,136904835670056),(280,77380586962747860722294825),(281,102266259734690),(282,1112490274037334068),(284,138554371768461),(287,1139527817807241369),(289,224857241853993),(292,15638241320),(294,12839492374438441771036),(300,29139474259987),(303,12550823988),(304,12013690932),(305,9076816011044274528403),(306,1139527817203261573),(307,15053020597939398524959),(310,32040297594294781580992518),(311,128108608659496),(312,27112849437),(313,101167016476724),(314,15638257704),(315,828760198978109492),(316,97867541938228),(317,101166076821556),(321,9335174025157798174761),(323,101715093651496),(324,8449599697538193727694),(325,136901614051380),(326,128108608430120),(327,27490542411783),(329,136351858229301),(330,101715026550825),(331,477437642104176665),(333,1139540462392287380),(334,139103590686940),(338,33249371213063974583599150),(339,77380587624847383616626808),(343,499955640106958894),(344,126450951569433),(345,80273342496835),(348,549495236008034350),(349,224307217989731),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(359,56078985748526),(363,14942313101453748117508),(366,136903559790678),(367,633901773822803814731207671928),(372,4612163446722032844831),(373,954875284611965060),(376,1026937276964839556),(378,3557154857),(379,463924642991120452),(380,387356300755058709),(385,3726625152293264719880),(387,563017030543646797),(391,101167016222772),(393,999917328669024391),(394,139103321825437),(396,76472860093818706347565080),(397,8389451823),(398,1035945575865442438),(404,32039928803547739469324308),(405,16980385997),(406,1008922871877763138),(407,968389928563171462),(408,6567779531162728824884),(409,116554742792258),(410,1139531660259008580),(413,900778206100521026),(418,905332389907210385),(419,9076843046387410395302),(422,9150598491985956544632),(423,1013428127551135879),(424,15053020595190753755202),(426,923326993851793540),(427,70126220946838673094656133),(428,1044958822098583748),(429,932334193106534532),(431,58280626372639),(432,986377388634980484),(433,127008962355252),(437,51132458672198),(438,68724644716614),(439,68727664648261),(447,136904567431352),(449,6308880431),(452,68724778934280),(453,58278545711129),(459,77380587498711402630520873),(471,12396648917279309365264),(472,262472305868950137102397882384),(482,990910129816936500),(484,1040455223410761924),(487,32040297616812779717844998),(509,1013428127953821748),(514,702645114753835061),(517,1153045214430175377),(524,495452590437032015),(525,7563894739682481840262),(527,122060220711062),(531,8560329703775375245365),(535,441403896880578610),(538,37782842991582287959179310),(541,127008962699471),(542,224858517356590),(543,9076807008792956420246),(544,9187478468785342161058),(546,2150190464163683096357859592552452),(552,262472608211071987804788867101),(559,53331481927709),(564,1139537164662710374),(581,140754468577437),(584,1035947774888738918),(587,7382818857),(589,136347495620693),(591,9335092958719668560078),(596,2150190453584585924434241360420868),(609,138555177050236),(611,7416311779893550694533),(612,88255274414892394825711620),(613,53331616145439),(615,14227791897),(618,70126110248358183530209478),(620,633893309866241387797308178456),(622,8523364153085175996551),(624,5192913427334158251225778343804980),(626,15436906723),(629,53332622827593),(630,990909030103982132),(636,1031448023216103557),(637,1139547610023633080),(638,8597142120531425009812),(639,14647043593583743614985),(649,1139536064412590180),(654,15301640279),(655,116553870000153),(656,1040449725516685447),(659,968391031027605556),(662,563005484463398985),(664,124806919127092),(667,1022418281489924148),(670,1139527817807241268),(671,1026937826451808308),(684,139104999973021),(687,7181492262),(689,138552828133500),(691,56630687637529),(692,8389255239),(717,887265758219247657),(718,990910129816969268),(720,959348637736091676),(754,139104060399829),(767,968358592548855860),(769,108312969494662),(789,138546787393631),(790,1769950938648330244),(791,1787965337157812228),(792,454914145604149268),(793,213862125617198),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,1153058408234164276),(798,1040453574143418518),(800,9335065929424986906676),(801,1787965339506778135),(802,1071983720276877513),(807,2515281263158786803703400460992540),(808,32039854985043497655418926),(810,3318043),(812,222108462784558),(813,3252517),(818,252559716987521837668862312452),(819,968391031362986036),(820,216061148872750),(822,217710416314414),(824,222108462825518),(825,224857241894958),(829,98531217821736868141146180),(831,7932928701997742448692),(833,136904768757944),(834,136347495702620),(836,1139534414273028249),(837,53332488609865),(840,3252551),(841,6788856733270719143988),(843,139103590686921),(844,14942340130748496445506),(845,14610298737421724516418),(848,1026940575633997924),(849,46732801286149),(850,68725986992205),(851,3318097),(852,4575283472122610548802),(853,3318109),(856,80273342496875),(858,2150173131189928875084353894891550),(862,900800198816596040),(863,954843394345042004),(869,129757876101316),(870,963850593599782998),(872,3911146639523953483801),(873,1035908187637710950),(874,684627416702812184),(875,1008886589873487968),(877,1013398437112283152),(881,7933059319580740075572),(882,887310291930628229),(894,135802035404852),(897,55615199843208263807606836),(898,15034212557),(899,138546787024920),(912,1134975282730835993),(915,1013430876397371487),(916,539804728798092047554146533511),(923,725163659088871452),(927,8523395679379461947524),(930,20605184110272963916698432820180697116),(932,80273342496798),(940,499955638966108206),(944,1139537163924217958),(945,139105000063069),(949,14610298741271156064322),(951,16911679517),(953,828752501926993972),(954,139103724937380),(955,10201260056),(957,9445872500154033217681),(963,486444289657053225),(971,1044962120431878238),(974,32038969428718724707426310),(976,1139527816062410804),(977,139104932864219),(979,138555176222816),(980,123159664394325),(983,47831507476487),(984,1139528917520195732),(985,8412152194057900466201),(987,16912711733),(993,1117012568181407864),(998,1153058409375014964),(999,5839044630),(1000,8560320698774203703348),(1001,1139537705760907317),(1003,1116972980930379896),(1012,127003794268213),(1020,725163654659670032),(1027,22542538678277),(1033,5756068781163868618805),(1038,74960817127884703157878837),(1048,125354795573348),(1050,9150233644883486949449),(1051,46732801204249),(1053,1024094),(1054,1121523864993734708),(1055,959367887646302260),(1056,68725181653069),(1057,770131),(1058,56629546762262),(1059,8389402655),(1064,9298280511169976664088),(1065,120960574447668),(1067,1007638),(1069,83569394024472),(1070,55531042119757),(1072,9445872506202152935572),(1073,434198),(1074,1013427027636887685),(1075,8523359642335434047541),(1076,1013430326977044532),(1077,5839167519),(1079,71939794170730649237487668),(1080,55615199843201665932361757),(1083,117108995416116),(1084,116554071703575),(1085,1153045214564942025),(1090,1040457422434017446),(1091,1153058410314539060),(1092,990909030104014900),(1093,8389492828),(1094,418881500093194260),(1095,5839044633),(1096,116556286443604),(1097,140754200109240),(1098,689132662241525788),(1099,309517049897745089800708833310),(1101,8302034753246813429905),(1102,3557064724),(1103,140754468774108),(1105,9187491968584946090036),(1106,17614218290706688381977924330357768212),(1107,463918595274252313),(1108,7933005284632488460420),(1109,120960709206164),(1110,1139527817807241364),(1111,238718270792998917),(1112,1044947826982305928),(1113,14831853599),(1114,1677885459),(1115,9297843613625530097688),(1117,77380587633794102684459081),(1118,140754468700269),(1119,1010196854899893411803036221506),(1120,3556974597),(1121,139096341798942),(1122,8412278300897062494233),(1123,14363033630),(1127,102815344263220),(1130,40134926082070),(1133,6308945942),(1134,968358042658701342),(1138,139104932921528),(1139,9297717507337063047193),(1140,981902380739707084),(1141,85772108537880),(1143,9187433413538822389784),(1144,434214),(1145,10201260055),(1146,7416419867934143488133),(1150,1044952225297277064),(1152,53332153090118),(1157,770086),(1158,56631359103017),(1162,50583239688243),(1163,56630687899689),(1164,7382818854),(1165,761947),(1166,6510215199),(1168,116558702551124),(1173,83571273113624),(1174,1007654),(1175,657599221733728279),(1179,14942245541958624911366),(1181,139104932700317),(1182,454914145604223049),(1185,70126147164337935236415580),(1186,40134926082068),(1187,328801260268757017),(1190,1237030),(1191,9076816018191838306482),(1193,4685801187111571103467229456957588),(1198,16912310364),(1201,1139548160517644493),(1205,1139538264443338916),(1206,382843355278901268),(1209,1139547610493354095),(1210,990878239953133701),(1213,2550390809),(1214,1139547611433074872),(1216,1157562007659970644),(1217,117661972496408),(1220,3173222815785843671064),(1224,14966071388),(1225,4899151879),(1227,14361501719),(1228,477413449425813520),(1229,180759194708969774028131794953),(1231,2515281262251981731506388558430236),(1232,8560320698775009263749),(1233,70126220901798828529885329),(1234,262469283369807541407928483858),(1237,1108007568553975958),(1239,8389402711),(1244,118211795779732),(1245,3726625148993387438100),(1249,123159665344608),(1252,454910296507842580),(1253,1121522215726686392),(1254,4095641104608263684154),(1256,8389320735),(1258,1153045214095073440),(1260,9335079443514820132892),(1264,109408319979558),(1270,1237045),(1272,1013427028240867476),(1274,1040457422433992870),(1275,6913040431),(1277,1108003719121936531),(1278,1013397886820515976),(1280,139104060407931),(1283,1024110),(1284,126454307201126),(1285,138553901416550),(1286,138551888150600),(1288,140754200363223),(1289,136904768676024),(1290,136904298799288),(1292,68725987065885),(1293,6788856733270719103028),(1294,1153045214430683343),(1296,125351506649129),(1298,2751717401),(1299,770107),(1305,1787965337627713540),(1306,794715),(1307,139104060407987),(1309,56630687899673),(1313,76472970819349935096955080),(1316,1826854),(1317,3800452667032264523834),(1318,204819),(1320,53332421550148),(1321,6510305309),(1322,6510305365),(1323,1139534415213011140),(1324,2080579604),(1325,382846104058011673),(1326,136347495702623),(1328,16846086294),(1330,136353804877944),(1331,7382769695),(1333,1237086),(1338,1108007568553976006),(1340,120410818715796),(1341,3726625152843020312601),(1343,6912786473),(1344,3355697177),(1345,68725986992208),(1346,901179),(1347,8389484636),(1350,999471),(1351,1139528917520195737),(1352,770095),(1353,107),(1354,9999425544),(1356,72241878047169870420320452),(1357,32040002613040383043059758),(1358,47),(1361,50583642480708),(1362,9335115471767049961634),(1363,385046),(1364,1040453574143393993),(1365,483366),(1369,138546787033113),(1370,8043748802220925706402),(1371,68726255427661),(1373,46731995848709),(1377,454917444138770437),(1378,59380540940356),(1379,119687567288492760521785373),(1385,876638),(1388,8188076111),(1389,2751668231),(1396,222108462825513),(1398,98530332314965985013850118),(1400,1040453574143418569),(1401,8560329699926614810760),(1402,1040449725382860936),(1403,1117012568382709880),(1405,8412674679794329354372),(1406,70126110207819738898407560),(1407,720660063086346249),(1408,6509813785),(1410,130298906443812),(1411,9076798001593969737874),(1412,6510313503),(1413,1040453574143320214),(1416,2080579592),(1418,14942340134597927993410),(1420,70126110207819738898301060),(1421,1044949476249747589),(1423,70126110207823587592184006),(1425,53332018831433),(1426,140754200477897),(1429,8117490718327281189009),(1430,117654254436377),(1433,53331616145476),(1437,1067478469435760772),(1438,136347495219225),(1439,6912622639),(1451,9335092958719869878472),(1453,1139548160517742812),(1455,1139534415078654100),(1456,1153060609606852828),(1458,454910296508121096),(1463,609136020496080754009288392838),(1465,828750302635262087),(1468,129757876101284),(1469,685850821877394178768682688578),(1471,1108003720128938134),(1477,120960709206212),(1481,1153051262550024393),(1485,1108007568822427783),(1487,981897982155882520),(1491,120960574963845),(1492,46731190542358),(1494,712735),(1495,68725986992195),(1498,136904298913976),(1500,1121520017039089871),(1501,1040449724912705683),(1502,5838725145),(1503,88255274419400942389723140),(1508,22541666254865),(1511,120960574529683),(1515,262470492295739760873408970758),(1516,1040449725718405270),(1522,136351858229289),(1523,1013431976714690720),(1524,1031442526463664276),(1525,14026547294),(1533,843823),(1535,1031448024021835924),(1538,9445746393866841620625),(1540,1153060607929000084),(1541,1108003719927685270),(1542,74960817064825511073480744),(1546,3557023769),(1547,32038969397186930246066182),(1549,1044949476249731207),(1550,6912647209),(1554,1139547610292060360),(1555,1826941),(1558,139103792013517),(1559,1153045214564393105),(1560,1139534415213011092),(1562,139104932921559),(1563,55528894308372),(1564,136905708339425),(1565,136904768757975),(1566,123314344747336099095494722),(1568,9335174023513430990996),(1570,140754468921564),(1575,1139528917520589001),(1577,77380587633854579246071832),(1578,454892702778163205),(1580,140754468692125),(1585,47833453633555),(1589,58830650777673),(1591,5838782483),(1592,563017029335531597),(1593,15717068780756244143063044),(1598,14362091615),(1600,981897982155816976),(1603,136349911851128),(1604,10256777042040268718098),(1606,122060220211335),(1608,901142),(1609,83571273031704),(1611,139104932782264),(1612,76473044561290229835415580),(1614,15033172055),(1615,5838782489),(1621,1008926177124515936),(1623,6912647215),(1625,8191322730618124664967),(1627,7449518127),(1628,1139532216055480416),(1632,201218077802574),(1634,990909029500002437),(1635,309517049787042102961597005870),(1638,9999654948),(1639,138546787393628),(1642,828750302635253896),(1644,56627600547865),(1647,1040453574143418566),(1648,127558851682329),(1649,83568722616344),(1653,136347495620658),(1655,20605184107795874617124120365495451668),(1662,6912925737),(1666,224857241853998),(1667,262472608211103519599787155502),(1668,69823915677937124003561619),(1669,1153058410315161801),(1672,68726725238869),(1673,140754468700379),(1677,463926292795433001),(1679,67077122302031),(1680,454910295165779973),(1684,563005484866117705),(1685,76473118420327971163889865),(1690,1153060607593136290),(1691,128108607766600),(1692,136349106503721),(1695,139104060399773),(1700,32038969428721473016610820),(1701,138548129792041),(1704,1153060608197492909),(1708,10469416990),(1712,8486186874381906812952),(1715,8560226109437931724809),(1716,136347495702615),(1721,127558851764311),(1726,140754468757724),(1727,9150485846458861035540),(1728,1040457423105220809),(1736,217711691661358),(1738,222108462727197),(1740,77380587633854579246276632),(1742,1031444175731146949),(1745,486445391383535689),(1746,6510272537),(1747,16912449623),(1750,139103322153120),(1752,140754468741339),(1754,136349911810101),(1755,14227791956),(1757,633901772974222060490687414325),(1761,9150485859658302169097),(1762,8781663611061588770958),(1763,140754468774115),(1764,9445746396616157946057),(1772,9445872513349582594261),(1775,123155772080181),(1779,125358688600164),(1783,1842018981268103176),(1785,8781690632659889864870),(1789,1677901829),(1790,1842018981738201113),(1794,58278545661974),(1802,8265109703064537825376),(1804,131406069620886),(1805,262469283111638706514286723078),(1806,901257829026790044274975604756),(1807,1958013),(1809,109408789782626),(1811,1108009218089869462),(1814,136904567431383),(1816,139104932782281),(1820,64383048216109430539526196),(1822,1826838),(1823,69521425950598736859283590),(1825,58276867915780),(1826,122060219932713),(1828,1139537157682937943),(1832,139104933036233),(1835,136904298913993),(1838,138546786803732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e208fc0950679 0x13c54186bf152a 0xcdc03083a30022 0x32ac08f86d5067a) (w 0x13c35e80e106b2 0xd6c1b08355057e 0xacc35882e8846f 0x8de11b87490022)) (q (w 0xa4604a80e10679 0x100a15ac2ab0021 0x46c0aa80cf0582 0x1a215bc04f056a) (w 0x8dc47440698492 0xd841aa82b70d7e 0x8de0aa80cf06b6 0x32041a282e90d79))) (q (q (w 0x1ac4159874904a2 0xafc00886bf009e 0x33c1ad836106aa 0x33e11b82b702aa) (w 0xab40808b7b0049 0x18c449e81c9018e 0x1164165820b1a52 0x88434140c7956e)) (q (w 0x6ec28241018412 0x2a640dc80968377 0x28541e380db0682 0xad4067804f0a9e) (w 0x1b5204bc62500a6 0x17aa0dcc0cf1b4a 0x1af4453822101b6 0x6e436b8625012e)))) (q (q (q (w 0x1b4c15a80cf0daa 0x25e3eb840900a6 0x88461d80710dad 0x25c36682b50022) (w 0x150c0dd40118fae 0x1f5c161804f0056 0x1b52015c0970d9a 0x1e40ae80cf125e)) (q (w 0x1ecc36b8e570d7a 0x25c36680110056 0xad406786d50fae 0xae54689988023) (w 0xb3a010c0cf0041 0xa04142825b048a 0x27dc3178d90809f 0x13c30b4071837a))) (q (q (w 0x102406c404f8bde 0x6e60d589fc812f 0x30f20ddc3c715e5 0x6f626084bf093a) (w 0xe9411bc91d0eb5 0x29443c384570d52 0x2054002820b0556 0x73a159c1c70596)) (q (w 0x18cc0a486570006 0x9ac32c829f0c6e 0x9fc17c828103ee 0x38419f414984ae) (w 0x12c4079426b812a 0x1244258805a81e7 0x14c3d3847f08f6 0x142215ac437096e))))) (q (q (q (q (w 0x1fea15bc57705c6 0x18c38542bd8936 0x18c02d42bf8e36 0x1f72160c4090fd2) (w 0x388c20f42c380c6 0xb26095848f0b6a 0x582048c09102ed 0x21c00842cf844e)) (q (w 0x108c45883e5011e 0x21e5b78b7e8023 0x9bc27181db1341 0x76e5d38812811f) (w 0xf3a16ac2e70a4d 0x4fc6a442d9848a 0xb8e5248e4485b7 0x221c08d84e10bd5))) (q (q (w 0x88410642e58516 0x75c13d420d8c3e 0xa5411042e7822e 0x21a14acc35192e) (w 0x76413b408787ba 0x986143853f04c2 0xb6017802d1139 0xbe208838d081d)) (q (w 0x17a213bcaab15d1 0x8844be422f845e 0x74e0e9812c85d3 0xbb613a81fd068d) (w 0x5400d801f0041 0x7e23f846f002b 0xc4c6f98247015d 0x12c41888dc5185e)))) (q (q (q (w 0xbbe6e3896a815f 0x78217fc24903b2 0x21ba0f0cd510082 0x76428443018aea) (w 0x29401043218492 0x275400a40a589f2 0x7542bc8b78867b 0x16040ea85028683)) (q (w 0x3fc17b844483ab 0xbde0a484df0596 0x5a607683ed02d1 0x10ba1a1c0050715) (w 0x22c0104345885a 0x1dca1aac12d0693 0x1cd21acc1d9050e 0x1d721aec82908d2))) (q (q (w 0xa1c05643618686 0xd9e0d1803886cb 0x7400980190041 0x6641182b08027) (w 0xbf40a181f71089 0x143218158803b 0xb142e9833083ef 0x15ac158c5090a06)) (q (w 0x2fe0d480be85fb 0x23c411e804b04d9 0x47c17081fa847b 0x7fc185828d012a) (w 0x7dc336411f910a 0x7ee1a1875283ef 0xe9c1a880b71bdd 0x8720ffc3ab000a)))))) (q (q (q (q (q (w 0x1c420fec27503fa 0x3b40c1421d83f6 0xb861b0871a84db 0xcc615582a906b9) (w 0xd0a1aec1a71655 0x218a1b4c7511022 0xa3c47881e905b6 0x14c401f42db84ae)) (q (w 0xdc612f894e807f 0x97612e83d70b81 0x1240ab86570991 0x368c3844049900e) (w 0xebc1d288be82af 0x19cc35386a50982 0x2ebc22c82a30ce2 0x31e06383ae86eb))) (q (q (w 0x1431a89371169 0x2adc46280c686ef 0x2ba41ba86a709ce 0x14128824b0546) (w 0x1164300895d00ca 0xdd61e589a2818f 0x258a1bcc38b0e95 0xe0624283ff06fa)) (q (w 0x5203ac0751335 0x924000438788e6 0x141bc439383b2 0xe561c2801486f3) (w 0x4be56d812f031d 0x63e12b88af11aa 0xb82067c119019d 0x46c06e4119905e)))) (q (q (q (w 0x2a3c39840dd87ba 0xe6615582a9102e 0xe6e070809511f9 0x5f21bcc7e706f1) (w 0x2fec68240c98192 0x13fc0e7825882fb 0x12743b581790cb6 0x232014c0670052)) (q (w 0x23625f83a50646 0x93c5df85b90055 0xa7c32c82cd0596 0xd440b4817d0cf6) (w 0x1a442608b2314aa 0x10243b58b150cb6 0x2a4c24e8b23000a 0x1284204800c82d3))) (q (q (w 0x2a4c0b484b9093a 0xe945488a9a82d3 0x5e65918a55097e 0x5a6002816915a6) (w 0x5f615180b50055 0x73e31780c3177d 0x5a600281690665 0x140148c6b0329)) (q (w 0x3e40af806f1646 0xa4569808c8053 0x2c8c0af806f00ce 0x1ee4199402981f2) (w 0xa60b4802900cf 0xa43f387b50675 0x1be65b861a8053 0x192c1fb802d0c59))))) (q (q (q (q (w 0x140258c8905f2 0x2a92046c26d04ae 0x90c61e416983aa 0x5e60bc8195893a) (w 0x5e20eac1c70415 0x5e601480051526 0x2a4c1af868b0019 0x5e4002840914b6)) (q (w 0xb5c1f9400d8052 0xbe44218659186e 0xbd435182db032a 0x1f9c002840908ae) (w 0xbd40258d4882f3 0x1f9c0bc826d032b 0xa400680050d46 0x5e65498194801b))) (q (q (w 0x186a064c0c90349 0xe543284195893a 0x8ec14f8d130916 0x30d20d2c0131a6a) (w 0x12741c142438442 0x90c41b875a84b3 0x19441d281bc84db 0x5a20dec29f1a0a)) (q (w 0x4c13a857509c6 0x18bc09f875a82d3 0x95c62a81f30faa 0x207a166c2570502) (w 0x32bc41382cd02d2 0x6f411d82590d36 0x115c12187d51056 0x6da0dec44b089a)))) (q (q (q (w 0x269412c8c3d03e6 0x10240de80ed04d2 0x9b412187d51056 0x6564e6819481db) (w 0x6544138beb15e9 0x20ac32c8651162a 0x10720cac0950faa 0xec1f1819b0886)) (q (w 0xa4458c8afd15ee 0x1774185811f15ea 0x209a0cdc09501c2 0xa7c0cd8195195e) (w 0x9b438c80ed0fd6 0x113422b824307d2 0x128452540ed8896 0x12742c4861a832b))) (q (q (w 0x95c540875a8337 0x6f61d48236836f 0x127435983831a09 0x1f54415899f08d6) (w 0x8de41a87ea83e7 0x7ca120c2410eb1 0x18043f58a35037a 0xa9a0dec0ed031a)) (q (w 0x2bdc1da8d3f0b4a 0x2f3c60688a9067e 0x6f4009826501c2 0x90c07687fb0896) (w 0x1c720decdb501db 0x7ce22d86f9106e 0x8240f982a90e59 0x3b40de85db05d2))))))) (q (q (q (q (q (q (w 0x5427280d483e7 0x21c6058c4f0016 0xf744098405024a 0x82411780a68017) (w 0x22ac5d3800b059e 0x7cc1ee84411716 0x3b40de80530bb6 0x2e00984b70896)) (q (w 0x1cec38c81150801 0x11840db87fb07ba 0x112c005883308b2 0x22ac0718e5c81ab) (w 0xa7c0ca40ed8896 0x1d7422b844d024b 0x20a43ec80ed0ffa 0x214450940ed80a6))) (q (q (w 0x354155822101da 0x132c4cf400b8016 0x3b61d484be81ab 0xd2c14f824114cd) (w 0x20ac06ac0ed01aa 0xaac24783e90faa 0x2f62076c75b0fd6 0x209c24780ed14d6)) (q (w 0xaac25080d481db 0x1fac1f487d51056 0x1d6c41380ed15e2 0x66c51a874481ab) (w 0x1f54415875b0942 0x35606a83e90556 0x2f62076c0f11afd 0x55407688ab03b6)))) (q (q (q (w 0xffa076c18d07ba 0x35fc003881f0b36 0x35407880ed104e 0x356005844b07ba) (w 0x57a076c0f91afd 0x3e442183f31ace 0xc2c12886f50796 0x297441380ed0a72)) (q (w 0x3b600580d50ff6 0x113422b81250eb5 0x3543fd80ed0faa 0x20cc5478db481ab) (w 0x35438c82ab0ff6 0x1fac25b82b281db 0xbac1ae8d38824b 0x1dd42ba86cb0082))) (q (q (w 0xfa44198125103e 0x2fac58d412581c6 0xc2c5dd85210042 0x1d6c29c84a11a56) (w 0x2c2258125031b 0x35438c82ab1066 0x496076845b0e76 0x1b2c0e182c512d9)) (q (w 0x26ec40f87750aea 0xaac419800b0fd6 0x112c0c6812501da 0x35438c82ab1066) (w 0x307400540d5904e 0x29a06ac0d50017 0x2e2c5d38a110a86 0x38c430f83dd0882))))) (q (q (q (q (w 0x69439a40a78026 0x115c3e4844d08b6 0x14c22588230c3e 0x112c41480a71122) (w 0x35402982ab096e 0x3562a18c34814f 0x203a005c00b014d 0x307412140a788d2)) (q (w 0x3b60058053014e 0x6d2092c22102c1 0x82076c00b01da 0x25447a821b19aa) (w 0x6561958014831b 0x1e9c0d2c7a31772 0x2c1558ddf0896 0xaac41940ed81da))) (q (q (w 0x287424587c2836f 0x112c0dec6231b62 0x6dc076800b102a 0x287400a400b81da) (w 0x67e311819f1b62 0x2e076800b1b69 0x342a048c1ad0121 0x22dc38540ed8bb6)) (q (w 0x12bc258828883b7 0x22e045820683e7 0x82624384750029 0x86e40a800b0d09) (w 0x181c1ea82c702f5 0x8ca0bdc3f107ee 0x4c1ad422f8026 0x90e0098ab48467)))) (q (q (q (w 0x34d212cc0130e7d 0x4c68442658026 0x146009805084db 0xda144c0130835) (w 0x4c45440378026 0x11ec0f9819e8027 0x6f624181bc83e7 0x36c461682430205)) (q (w 0x14426a41038c46 0x90e185835680a3 0x6dc10d81bd1b69 0x2be2c880ae836f) (w 0x6f61da830504d5 0x50e0a1813f0c5d 0x37146f982470431 0x37f451a83508433))) (q (q (w 0x8cc0a68c0a8437 0x91e15588288467 0x1fb2148c2ab199d 0x3e43a642a7984a) (w 0xa5614a81b68567 0xb1e14a800b0521 0xb1c0db82950369 0x8fc60e816c852b)) (q (w 0x91a163c3dd00a6 0x14c16382cd983a 0x75440c42c7824a 0x150c60e87e50fea) (w 0xb1c0928053186a 0x30bc37841d58522 0x203c0d282b504a2 0x69630f860100a6)))))) (q (q (q (q (q (w 0xa460d68c05003d 0x7540da8c1d0349 0x153c0b04125824a 0x14c1664161824a) (w 0xa540b081251c62 0x33a005c00b036e 0x33ac40440cf8212 0x2992084c2570016)) (q (w 0x3f4386412588f6 0x69601e880a82c3 0x1d4a09bc1370ea9 0x30543a741b783ba) (w 0x25aa0eac1850016 0x31f214acb610b96 0x224c3f042b58016 0x1f72163c61f09f6))) (q (q (w 0x1e9c16389c3142a 0x4dc46a42c780ca 0x150c61c87e0826f 0x189459242cd800e) (w 0xb3e16687e3101a 0x1fd216bc8f310c5 0x622174c053121a 0x20a4456861f0912)) (q (w 0x1c4c0b682ab022a 0x5b60ea810900a6 0x62638480070e21 0x178c15485c318a5) (w 0x424110820d0c3e 0x2c0b08da703aa 0x83615a883b03aa 0x584106887910c5)))) (q (q (q (w 0xa0a106c00b03aa 0x754384871b0a9e 0x24340b042838212 0x5b4106800b03aa) (w 0x424029824682db 0x14c60e87f4848f 0x5b6106816d0212 0x5440b0810119c5)) (q (w 0x836084800b03aa 0xe415ac6251bb1 0x2c0a881090f4e 0x180460e82468073) (w 0xe60b6820d0072 0x42431281d51b31 0x8842f185c3036a 0x4240a886250202))) (q (q (w 0x5ac60441018016 0x1e9c16382831b5a 0x7540a8862502c2 0xaac08081090016) (w 0x6d201cc03902da 0xe43fa870b0176 0x424029816d02a2 0x584032800b03aa)) (q (w 0xc72005c00b03aa 0x1bea01cc3371836 0x1c5400280bb86be 0x4263b088288203) (w 0x251c09582f316fd 0x295c07182c502b6 0x56e2ee80791862 0xafa097c12f10c5))))) (q (q (q (q (w 0xa5c3a8416b80ca 0xa43f7416d982a 0x4c417041b58fe2 0x7541b3880a83ab) (w 0x79c10b41d582da 0x70c13a825704fe 0xcc414982b3113a 0x2c2ef8c1503aa)) (q (w 0x1ef401a416d82da 0x5b6549816c83ab 0x8363118b57113d 0x63a0b6c18502d9) (w 0x208c0b68185800a 0x91e00687f4831f 0x251c0f382f313e9 0x1b2c0e182c5041e))) (q (q (w 0x83e03c85750eea 0x83c0b68a210309 0x6120c7c18f02da 0x63e0b6818f100a) (w 0x1412b88af025d 0x5b441781848507 0xb044734185831e 0xaac005816d030a)) (q (w 0x61612482ee82db 0x7da0c7c47b033d 0x5b45498bfb053e 0x3d44c98d4883ef) (w 0x145498bfb01ce 0x12a2073c16d03ee 0x1a6207ac257167e 0x117c5298b1509d6)))) (q (q (q (w 0x39c38a823c82db 0x1c3c073810083ef 0x18442d182168567 0x70c2e085ed1b32) (w 0x3340e7889d09be 0x196c64480030186 0x2cfc334866d0c96 0x177c149886304ae)) (q (w 0xd7c47881e70096 0x1be424480050e2a 0x39c00581f70552 0x29841c04003853e) (w 0x30e1ee81f31486 0xc7c06180030e1d 0x39c38688630256 0x1c4445e8da28007))) (q (q (w 0x1be431184830276 0x1c2c01482a90e1e 0x39c386831f0006 0xaac073871b03ee) (w 0x19415582be8007 0xc0e7c0e7019b 0x10ec24f40038016 0x1b2c00f81e083ef)) (q (w 0x188c21d87750aea 0x11ec1cb8c3083c3 0x78438882310e16 0xacc00180e70c46) (w 0x1c4c15580e70e36 0x12141c341e181ce 0xc60e81e0842f 0x2c0e780e70e1a)))))))) (q (q (q (q (q (q (q (w 0x20a405387348007 0x20645f487f4814f 0x23c2073c7e50212 0x2a4c11e41cb8396) (w 0x79c2478796839f 0x1cd20f0c8f1084e 0x3e407887f50f62 0x22cc3aa40f181c6)) (q (w 0x22740e2812e81f3 0x3c6002882301e2 0xc0e787e70505 0xa0c2998a20825f) (w 0x73c078830b03c2 0x92c09940f1825e 0xf1c311877a825f 0x3c60788ab28267))) (q (q (w 0x1baa118c7bd00a9 0xaa43978bc90266 0x2f3c01080430f3a 0xaa4397848310ca) (w 0x1d3a021c7bd100a 0x10c3f7829f025e 0x219c0e782310ffe 0x1fa440287bd0006)) (q (w 0x70400580f10212 0xa7c07a404381e2 0x23040028a9310c6 0xd7c46340438086) (w 0x11440240f1800a 0x186c2da8418808b 0x3d65498617054a 0x4be395813b0fc5)))) (q (q (q (w 0x10a099c2c30fbd 0x38408140438556 0x1c6c00187090207 0x141af41c18086) (w 0x7043878715039f 0x1c3415586fb0086 0xc2c0f041c18086 0x324c15f4283851a)) (q (w 0xb5c0e0428d80ca 0xc2c29c81e08383 0x1c240e08c1d0e26 0x1c32001c0030086) (w 0x10c0058003019a 0x544018880a8007 0x845ff82628087 0xf741178521019e))) (q (q (w 0xbb421d808f0682 0x1c9a047c5dd09c6 0x161c00a861b0782 0x149471381a900e6) (w 0xaa40f3812b0e7a 0x78418b88f110c6 0x138c21d808f041a 0x10a039c0030bba)) (q (w 0x6ea047c0030556 0x1eda066c275012a 0x14840678c3113e2 0x2bfa0e0c00307ba) (w 0x1cf45b281a90512 0xcac3f688210ffa 0xc5c71380150552 0x78409582f30622))))) (q (q (q (q (w 0x177415581c110c6 0x23c00180cd04ea 0xaac15480a6819b 0x1ba066c0cd0383) (w 0x4fc332863904ce 0xc9407f885d0ea2 0x2a3c3f081b50596 0x205c39882f30616)) (q (w 0xaa443181e10096 0x204400282ab11e2 0x2034001880f04ea 0x1ca037c08f019a) (w 0xc137811f0556 0x1ce0e0808f00de 0x2a3c1a38b5702d1 0x23c440b873103ce))) (q (q (w 0x138c13782ab0552 0x54440785dd023e 0x1be039806f0006 0x2c03182ab1b4d) (w 0x158a047c06f00e7 0x1bc20482ab0fa6 0x4543db408f811e 0xaac08440cd8006)) (q (w 0x2c0378409011e 0x123c31e8c7c811f 0xa7c0e582450c36 0x218c095827f1526) (w 0x42612b850b011e 0x8f208fc2751ae5 0x2c28582ab008a 0x5a4141802882d3)))) (q (q (q (w 0x23e285808f0212 0xaac02180730461 0x158a039c0730006 0x1cc155800b012e) (w 0x186c421805c8213 0x3c202ec4991216 0x10c0398109100a 0x1ce08480030556)) (q (w 0x1d740018a8f0e39 0x2a4c002835f0552 0x30a078c2ab00e6 0x30e00b88630256) (w 0x30c06681df0801 0x1cc1ee80030732 0x2a4c0e740c381e2 0x1d34683808c819b))) (q (q (w 0x145fd80f50b12 0xa418f800302aa 0x1d5403984091526 0xa604780c3019a) (w 0x131c13581050025 0x1cf40d483c7103a 0x1cc00585df0006 0x336344872c811f)) (q (w 0x3c63118db11b75 0x1fc2047c08f102d 0x38400040cd819a 0x3344d281c30003) (w 0xc0aa8095011e 0x2fec1548a930186 0x4ac204802900de 0x218c09f88f103ce)))))) (q (q (q (q (q (w 0x144430b410980e6 0x9c1f983270b6e 0x19641348635005a 0x1fb44d28027800a) (w 0x2a4c00181550ffa 0x10240378bfb11e2 0x1cc431813f0096 0x1fc40d480f0805b)) (q (w 0x4ba078c0030e5a 0x9c31a87e101fe 0x23c415480050cb2 0xc0aa89a50096) (w 0x2fec5498863027e 0x3c4039840900de 0xaa40618109005a 0xdcc56240278052))) (q (q (w 0x17d432882d107ea 0x348431a83d704ba 0x33414f81490cb2 0x38c2c4850f011e) (w 0x177c18f881d01ea 0x2a4c0618155000a 0x1bc12b8bfb11e2 0x1cdc431812b0096)) (q (w 0x2c1548029004e 0xb600180730812 0x1ff43f682f905ed 0x12c204800302aa) (w 0x934677408f80e6 0xf5c12e85f5011a 0x348432c86350d56 0x3c417c814909be)))) (q (q (q (w 0x12c013802d011e 0x1412b82a917f6 0x1bc061800302aa 0x1cc2048a930052) (w 0x114c44b40278556 0x307439a402988c6 0x454016c2a9004e 0x73419c404b8006)) (q (w 0x1c1425f83a3067e 0x444009841f091e 0x8140018175020a 0x1be013800b0bbe) (w 0x8140ba804b005a 0xc013800b0bbe 0x12e5ec806e805b 0x4a43728beb0671))) (q (q (w 0x177c10281750096 0x2eec5ec80270016 0xc585848f0616 0x1b72016c9ed005a) (w 0x14549835f04a2 0xc0168093004e 0x19b41168c36805b 0x2f6414f880d0fe2)) (q (w 0x79c0f6880f110a 0x23c417a8c1d13da 0x9c002802d1022 0x9c60e8246805b) (w 0xaa464c88288097 0x9c0018c1d0556 0xf74060404b8096 0x18f46058003019e))))) (q (q (q (q (w 0xc1ee85210bba 0x12e016804b13da 0x14025800d0665 0xd140a0400d805a) (w 0x60c15d83f3049a 0x8b40bc8c3707ae 0x19b43f886b30d46 0x7b414f83991a0a)) (q (w 0xbd460e82ab0552 0x14408825711e2 0x3600680270006 0x177c10289ed02e5) (w 0x340d4800b004e 0x352c013402d8006 0x12c31181a08097 0x1fc64684af0036))) (q (q (w 0x6a42ef820502ee 0x84155814d069e 0x414088800b004e 0x6e006802d0006) (w 0x1b6c0e28ccd02e5 0x14154825105b6 0x35644f680270006 0x9c54985df040a)) (q (w 0x3600d800d0016 0xe74004864505e1 0x137412c843f0e0a 0xc2c2ee800f029a) (w 0x6e0db874a8013 0x3402281cf02a1 0x70c3ba402d8016 0x55460e898900b6)))) (q (q (q (w 0x343f780270006 0x2622025c00d0ac6 0x1fbc0258513038e 0x2c013800302aa) (w 0x2e061800d0ac6 0x210c3ac838f1201 0x126460e8a270c36 0x9c17a802d0016)) (q (w 0x2e155800d02a2 0x1f4c00680430005 0x9c2b18c1d00b6 0x34061800b096e) (w 0x14dc4b540038556 0xc0ec8249050e 0x362478e448017 0x1cd4013c1ef05c5))) (q (q (w 0x6c250890a805b 0x46c1f480e703de 0x5b46ca401b8006 0xb400d824b1526) (w 0xc0448a8f000a 0x46c27381f70016 0xc04483c508e6 0x98411a82328017)) (q (w 0x77408d81d9050e 0x6e00182d507ba 0x2c016c027101d 0x6c239864103ee) (w 0xc04483c5042e 0xc444fd80208017 0x18ea025c5dd0a42 0x16b2037c0030c3e))))))) (q (q (q (q (q (q (w 0x94427e86f50776 0x17241ee800304f2 0x1bc1038c0b1c32 0x6c0ee811b0aea) (w 0xf7416a83c5042e 0xc044800b0006 0x162c03d827e8017 0x1ce24b858903de)) (q (w 0x18c021804503a9 0x116001800b0112 0x1fe001861f05c9 0x23607e81dd1ad2) (w 0x2340a88c410289 0x11400180fd0236 0x2e00180890016 0x8bc022c00306e1))) (q (q (w 0x10ec17680691b3a 0xc2ee84e306c6 0x226580875c80d3 0x23639e822b0fd9) (w 0x9e2047c00b0231 0x174c001861107fa 0xc84124896b0b96 0x24e00181d90aea)) (q (w 0x175413c40c1811e 0x30e00181210a7a 0x33600584e70311 0x33e2ba85e503ed) (w 0x1b45f287a10e55 0x1c00187e70bbe 0x304047800b019a 0x141af8072819b)))) (q (q (q (w 0x3c6005810081cf 0x2c07881f30e1d 0x7bc39a40f1811e 0x235407787a10092) (w 0x177c5498be5128a 0x83c2738003000a 0x334078808f0016 0x1e8439840ef8182)) (q (w 0x142ef822b17ca 0x2a4c00581f30006 0x30406680f101de 0x265c46a40cd811e) (w 0x3041f480070266 0x23c03180cd0e1a 0x36c10a40cd8016 0x176c39080ef8006))) (q (q (w 0x2c38d80531052 0x3ba07ac0cd1066 0x24c07a40fd8bb6 0x3c40f78b3c8127) (w 0x33407a80cf104e 0x24e07a80d50126 0x76431182490529 0x369440a847b0006)) (q (w 0x24c404800b0e32 0xa6a067c0cd1066 0x2b1a06ac0030242 0x1f54415849901ca) (w 0x1fac2ba80d50e76 0x20240058719000e 0x33c06688330126 0x33c0a38814819f))))) (q (q (q (q (w 0x2392066c0cd1066 0x33e001822701b6 0x1c4c15a890d02a1 0x2c0d280cf00a6) (w 0x2e049808f019a 0x4da067cda50fc1 0x1c06780e5914e 0x2c06082b500a6)) (q (w 0x23c0668093034a 0x23e38a80ba8017 0x5401084371735 0xf1416a823503ca) (w 0x6e08d82870036 0x76412482b7011e 0x1c32049c0050006 0x6a05dc00306ca))) (q (q (w 0x23aa00dc00303b2 0x6c060c70f07f6 0x7640058249056e 0x2ec04980030176) (w 0x24e4d7800a8037 0x76408d828704f5 0x6e00d87770006 0x3362b585310a05)) (q (w 0x1fe465988770041 0x20ec128848f0942 0x3c600182ad0236 0x23742d4863d1c7d) (w 0x15ac3fc84fd1966 0x3c424784a10b0e 0x20ec503888b04a2 0xb540ee811b055a)))) (q (q (q (w 0xc00583dd1c72 0x189c00d800500aa 0x3c60058601096e 0x391440783fb1415) (w 0xc300883b091e 0x9b40258d9c81eb 0x149c1ee85210042 0x2c07a800305aa)) (q (w 0x6a423e8be681eb 0x5441d848f02c6 0x3d43ff886917fe 0x3c408d801b0016) (w 0xa8c12040f18006 0x3fe5038cfd01eb 0x2ffc4348015070a 0x2c0498c9d0236))) (q (q (w 0x24e00d80f10006 0x1c34005892b0181 0x129c07f40c18006 0x30400580f19076) (w 0x5f200dc01b0126 0x2a4c00585ef000a 0x24e00585ef1a3e 0x24e04983690035)) (q (w 0x6c0348823052d 0x1a440740c18126 0x1ffa034c0930182 0x24c0348805052e) (w 0x2b640be40698036 0x203a049c5ef000a 0x92410f8a3b19c2 0x6c00583e9135e)))))) (q (q (q (q (q (w 0xfec506406980d2 0x2c30080070fbe 0xfec3a740c18006 0x14549838b01ff) (w 0x7c444b41018006 0xbcc281836d0ad6 0x1cbc4d5841f0b8a 0x123c02b812b0202)) (q (w 0x14549838b1076 0x2c06084b703b2 0x9e2060c0030492 0x91413f82550b42) (w 0x76406082a30eb2 0xe440028a930716 0x2c41d85ef0c2e 0x1a400582ad0006))) (q (q (w 0x1c1bc40698036 0x96c17d82d88183 0xa043e782850aba 0x4f42f78a3b0c2e) (w 0x6c034800b0182 0xa8c2b48e1a80d3 0x1f9c3f28a7f0496 0xa8c1c487588183)) (q (w 0x1240f781e9140e 0x30403c894502ba 0x306001800515b6 0x92c15182b91075) (w 0x41628581018bde 0x2c27380070182 0x1f841fd87de8183 0x3fa084c0030e56)))) (q (q (q (w 0x1a207fc71d0006 0x2bb2060c01b0182 0xf646378c63005e 0x4f400286910c5e) (w 0x19b400387e6805f 0x37ec3d78079005e 0x4f40ae8aa70546 0x1a400d80c10016)) (q (w 0xa14024815e8037 0xc03c800503de 0x113c1518a4a805f 0x1a62508b0908ba) (w 0x1c3c001883d1255 0x2c7168543107a 0x177c0b080030036 0x25ec3a540c18036))) (q (q (w 0x2222088c7e503de 0x282400183dd01f2 0x7bc02c4115805e 0x139c0888115101e) (w 0x6c07e800700a6 0x16600d8e2d0016 0x76406d86fd01dd 0x1f7a077c0030036)) (q (w 0x200c2738007005e 0x164077801b00a6 0x11f4444402f8182 0xb9464940598006) (w 0x10244d781510c4a 0x171c02c40c18006 0x1c00d80cf059a 0x3044d7805301ca))))) (q (q (q (q (w 0x2c00d80ef000e 0x159c5054059805e 0xbc30080c100b2 0x1c00580ef00a6) (w 0x1d8c15840078036 0x2e4b585cb0006 0xbf4445401b8aea 0x6c38381db005f)) (q (w 0x76400382870e16 0x25aa02cc0030492 0xc12481d90a62 0x20e041812c8183) (w 0xd54001824903b2 0xc12481d903ca 0x76c066888a819f 0x9240ec8007019e))) (q (q (w 0xc02c80c10e0e 0xbe001802e80b3 0x82006c00d1075 0x138c5dd87d10012) (w 0x1fd2004c0030a8a 0x1c1c06387f701ce 0x1c1c0828003000e 0x1d52063c0590006)) (q (w 0x24549835f004e 0x185a066c005096e 0x2d5c18085871402 0x39e54980e6819f) (w 0x33c549835f0eaa 0x3be00180070aea 0xc2ba8007019d 0x1406680ee819f)))) (q (q (q (w 0xcfa063c059018e 0x31c02a40cd8026 0x31e002808f000a 0x14bc67e8d731c91) (w 0x26bc2b1890d1c92 0x31c02c8409000e 0x3be4d7816a80b3 0x31c00380590579)) (q (w 0x31e00380d280b3 0x1842608def1879 0x79c2d883930746 0x2a145558ad90b0e) (w 0x24c31382230532 0x2a4c00d8a9d0da2 0x31c12481d9096e 0x6e02c80050006))) (q (q (w 0x1c063cb010e99 0x2b6466040fd80b2 0x9dc14c8a8503de 0xddc3678a9315d2) (w 0x6c07e8adb1576 0x1ac6f7401b80b2 0x2c5461e862f0cf2 0xa645138ad90ed6)) (q (w 0xc22c84570446 0x24dc33c825280b3 0x130424e832903fe 0x2a7409c8059097a) (w 0x29547028a4d0da2 0x14c44a140599526 0x2c8c10d406b8006 0x1c2c4c087cc81fb))))))))) (q (q (q (q (q (q (q (q (w 0x30d40b041058006 0x1c2a4810500ca 0x41600187070bbe 0x41438380071849) (w 0x1cb2082c0030036 0xba424c83591432 0x150c41e80ad000e 0x41403280030516)) (q (w 0xa2c2a1883d015a 0x216a056c0030036 0x1c056860103b6 0x36940d240ad820a) (w 0x3b6003898101da 0x20a40f7862b1215 0x6944e58e3101b6 0xc02980ed00ca))) (q (q (w 0x1ff2076c0ad0036 0x9ea082c007184a 0x1c153403f807e 0x20bc0cd80fc822b) (w 0x1c0298c251052 0x140768105022a 0x147a076c01b015a 0x2a1c03e40fd83de)) (q (w 0x1a43a6410588b2 0x1c2ef8891000e 0x36c2f7806a80d3 0x1a422c854303b2) (w 0x1403481050006 0x6e00d80ad01da 0xfe0018007007d 0x1fba034c0650349)))) (q (q (q (w 0xd643838cfd001a 0xc003870b0276 0x304490870680d7 0x1fc4035870b050e) (w 0x2b600180070036 0x1f7404b802706cd 0x161c156870703a2 0x1ac39680ad092e)) (q (w 0xc003801b0fe2 0x1c477837e80d7 0x36401840ad8006 0x28411785930602) (w 0xd8c00387070c46 0xe4407a40318006 0x1fd40188a071076 0x1fc405687fb00d6))) (q (q (w 0x1ae00d80070e16 0x2b600182870181 0x2b4387862305fd 0x9ca056c0030036) (w 0xc13c40c18006 0x3b6001812081b3 0x43a07ac003020d 0xc08b41058006)) (q (w 0x43e0018122820f 0x225208ac00304bd 0xc27641178006 0x48600188ee8233) (w 0x286a091c0030a4d 0xc29f41298006 0x4ce0018222825f 0xc3a09bc0030f65))))) (q (q (q (q (w 0xc2ce41418006 0x52600185fe828f 0xf120b1c0030ccd 0xc63941698006) (w 0x5de001867e82d7 0x1c0a0bcc0030d25 0xc3b9417d8006 0x62600183fa8307)) (q (w 0x214a0cdc003107d 0xc45141a58006 0x6de001886e836b 0x1b8a0e0c00310e1) (w 0xc38341c58006 0x72e0018876838f 0x19020e6c00306c5 0xc43441cf8006))) (q (q (w 0x42e001810a83a3 0x44a0eac0030515 0xc08d41138006 0x20600180808237) (w 0x233a08ec0030239 0xc05141db8006 0x64e00181928147 0x76206dc00301b5)) (q (w 0xc14341d98006 0x96001802483bb 0x75a05cc0030171 0xc17241d78006) (w 0x78600181e483bf 0x2fa0f2c00305cd 0xc0e940bf8006 0x126001804883a7)))) (q (q (q (w 0x71a001c00301b9 0xf3416f40dd815a 0x1be311806f035a 0x1ac03280270085) (w 0x260a0f4c0dd0036 0x37400381e9004e 0x784041835481bb 0x20e12481d903ba)) (q (w 0x195405480c9008d 0x10f43388cc704ce 0x114c23182a3049e 0x162421a802e808f) (w 0x1438a8a070b16 0x374041824903b2 0x331c48a408380d6 0x4fc151827f17ae))) (q (q (w 0x162400e8285094a 0x125c039883b0b16 0x201c1fa407383de 0x19b403b862f06de) (w 0x96c026816f198e 0x9fc142825d0b7e 0x29fc2c585890a1a 0x157c03285ef092e)) (q (w 0x374041800503de 0x96c0d9404d80d6 0x9fc18d85690b7e 0x20e2f781ef14fe) (w 0x8ba054c43d117d 0x1d64064c0450476 0x6dc2bb82a3002a 0x281c41d85870722)))))) (q (q (q (q (q (w 0x177400480cf038e 0x54427181cd0876 0x6c003880f0e1e 0xa4414e4009809a) (w 0x188c01882510de2 0x164c1174031838e 0x37600381cd036e 0x37441380310e25)) (q (w 0x188c0d180a11c5a 0x71c0328575015a 0x784052803e8063 0xfe0ec824903ba) (w 0x20ec50382a3055d 0xc4080803e8143 0xfe035804d0012 0x19401f81010175))) (q (q (w 0x1ac02680090062 0x118c0648650807f 0x222c68882a3002a 0x20ec2b585770722) (w 0x1c5038587036e 0x10ec0e684e3000a 0x19438680a58bba 0xc401f87150e26)) (q (w 0x26004804d00d6 0x2a018c1431c85 0x15d43f881d90492 0x22341f8400b800e) (w 0x16fc024803f914a 0x9fc4858285071a 0xe2c00581ef14fe 0x1fc4408800509ce)))) (q (q (q (w 0x1ad2005c0070036 0xe44017846308a6 0x20ec30b81d90492 0x14273838b0106) (w 0x205c2f787f11022 0x1c00484090016 0x6c3f887a90036 0xdec00a400b800e)) (q (w 0x3742fd80450c22 0x15d421d85dd0d96 0x1fc403288170ffe 0x11627180070036) (w 0x1143f888110149 0x6c003800b101e 0x11467087fe808b 0x24005880f0a5e))) (q (q (w 0x188c0c2400b8036 0x240ec8a9306c2 0xa401740458016 0x34c503855d0716) (w 0xa600d8005000e 0x4740858c0d0199 0x9240148044805f 0x116004840903b2)) (q (w 0x296415181f512f5 0x370c588875a809b 0x16fc01f874c80d7 0x3364142827f0092) (w 0x125c2ae85891216 0x6c002800709ce 0x20a201fc1ef0812 0x1d72056cd810d2e))))) (q (q (q (q (w 0x8ac3f240bb8276 0x2ec39e40c9814e 0x32406787ed0456 0x6c0028a930716) (w 0x1d5200dc03f015a 0x15741c580a50106 0x1c27380d3140e 0x2c022801b000a)) (q (w 0xa8c0f5401b8012 0x57455d80e90092 0x68a01fc07902be 0x762022c007099e) (w 0x1942a2802900fa 0x158c503855d0132 0xa2024c007008a 0x1f7c01f81d90492))) (q (q (w 0x281c032855d0092 0x139c02285630132 0x240058005000e 0xf5c01240078036) (w 0x31c41b7884102f6 0x281c2c480a908c6 0xb2464840098bde 0x2f2005c61b0c2e)) (q (w 0xa8c328401b81b6 0x1c240da87ea804b 0xfe3d388328053 0x5ca022c2dd1011) (w 0x44c0d480bf0116 0x894394404983ba 0x21402f81b10406 0x78c0e5405f82e2)))) (q (q (q (w 0x5a40a481870452 0xe7c02f4083800e 0x20c010814d0626 0xc08d8163076a) (w 0x21c2e480d88007 0x2bec0918041001e 0x5a423982170006 0xe003811b07ba)) (q (w 0x2bea007c02703b9 0xf7402fc1bd03ca 0x5a410b80838236 0x5340e24085800e) (w 0xe08d80850006 0x21600688470ea9 0x59c0ed818b032d 0x302c4fd86030076))) (q (q (w 0x1774290804b0622 0x29e410481c7010a 0x48c08d83dd0912 0x5a201dc16903ba) (w 0x264453a408781f2 0x112c04385dd0622 0x3e0078169042e 0x142c31e812b009d)) (q (w 0x71c06f8085086e 0x5a40ee803b001e 0x1404783dd0236 0x5a40418208801f) (w 0x22cc0b4403b800e 0x20c156871c8107 0x21e29081c48107 0x46c1ee803b010a))))))) (q (q (q (q (q (q (w 0xa01dc1c70106 0x46c01d823f010e 0x14007808f07ba 0x337a001c00500aa) (w 0x1dc104880f0622 0xa8c247856d0e62 0x112c41d888b055a 0x3e003880d02d2)) (q (w 0xc440780230095 0x17a011c811004e 0x2a74336802303ba 0x2a3c65c87310542) (w 0x46c0b4800f038e 0x1c3c3a8881107ba 0x1c00280030ffe 0x3e29c83748007))) (q (q (w 0x1400187f70659 0x8e54980928007 0x1b438e8489028d 0x8c0448b010eae) (w 0x2cb40638007026e 0xe00183690006 0x592011c16d04e1 0x4e45198675182e)) (q (w 0xa84702866d0c66 0x8201dca9d1526 0x1ffa025c105021e 0x4c58c4035806a) (w 0x2540ee81e50172 0x28da02ac0e1000e 0x28c22581c3160a 0x1c7402fc1290306)))) (q (q (q (w 0x1543a580230596 0x7741af875307d2 0x1fe40c64055800e 0x2b6438e874b016a) (w 0x71c2f782ad02fa 0x1d4c37d81dd00aa 0x2a1202ac00706be 0x2ccc1258133024e)) (q (w 0xd7c3a982cb1646 0x80449e406d800e 0x8c036852d08b2 0x1b743aa800f0e96) (w 0x28d402a825101ce 0x2a4c1af86fb0ea6 0x8e0018007000a 0x3d4083801315f9))) (q (q (w 0x1c070809502ea 0x75c0f380008027 0x4c0958e15050a 0xaa000c1dd012a) (w 0x5e42f782a3008e 0x64470e402b855a 0x18cc09486c108ca 0x17c3988a9d0542)) (q (w 0x1f84165802b038e 0x20341f481dd0002 0x1c3a8870f1022 0x3e007802c8003) (w 0x1072016c0730201 0xdac2e485d505e6 0x12ac0f1864f01b2 0x67430c809b091e))))) (q (q (q (q (w 0x112c48d833512ea 0x11e00381a70226 0xf5c0e4828f02d5 0xfbc1fb820b0b7e) (w 0x1c3c4088731008e 0x203416582510dda 0x2722023c007038e 0x19b401880fb0392)) (q (w 0xb40238a9d0542 0x944376800f0fc2 0x204440680050002 0x8c00387510e1e) (w 0x4dc02c40018006 0x35a007c007000a 0xc0c5558a850a22 0x1d40998b6502be))) (q (q (w 0x8ac5268993153a 0xda2011c2cb1526 0x60018001001e 0x43de88050069) (w 0xe0eb80208003 0x1082007c04103c5 0x1c62016c1ef129a 0x8201ac1dd01de)) (q (w 0x4640d280330612 0xce1cd8cc504d6 0x2020c05d0001 0x4540cd4047935e) (w 0x9d40fe81d3045e 0x53c04a823680ab 0x1264031882700aa 0x1c00080350082)))) (q (q (q (w 0x408f87f4806b 0x18c01a871880ab 0x1940e3804100aa 0x369400089af0002) (w 0x88447240358002 0x369401a81c701b6 0x12f201ac0470002 0x289c2c5858908a2)) (q (w 0x15f40074041892e 0x122406a80c3080e 0x18c0a2400f800e 0x46d281c70002) (w 0x11c000806500ce 0x3e076800e80ab 0x16630f81d51125 0x434307405d8df2))) (q (q (w 0x187c2a78e510b86 0x1c4a025c0070096 0x17402c87150082 0x140298499001e) (w 0x3c03f8d60801f 0x14c01a8001038e 0x11c0008da500aa 0x102403482e8801f)) (q (w 0x15401a8001008e 0x144c410400f801e 0x201ac007103e 0x1a82000c00f193a) (w 0x36c40de800f8656 0x10600380010c46 0xc9419380b70ddd 0x4fc288809117ae)))))) (q (q (q (q (q (w 0x17d442b892d0256 0x742c481dd1036 0x18d2023c0070002 0x7e40758d9501f6) (w 0x123c0cf844b13b2 0x1d4c00e80470c32 0x16242c580410fc6 0x73c013800b0fe6)) (q (w 0x440d87c5096e 0x14443d400b800e 0x63c31183c701c2 0x2c10e401d800e) (w 0x2e00388011036 0x188c0578db1001d 0x2c40c821d000e 0x1c400881b0002))) (q (q (w 0xb3a005c0071042 0x36c38888a7188a 0x13ec23d881903aa 0x102401a8de700a6) (w 0x12dc41086230016 0xa005c0070002 0x4c186812d0296 0xf1c13580e1012a)) (q (w 0x20c2001c1dd002e 0x22007c0070312 0x162c00787f3055a 0x3400187e3140e) (w 0x1c44005881b0f8a 0x2600380011002 0x5c08d81d112a5 0xd22007c00707ba)))) (q (q (q (w 0x44c05f817716e6 0x77415687330352 0x2408080070002 0x1c400800b0e22) (w 0x2440d81fa8013 0x26003851d000e 0x2e06d82210bd5 0x20ea009c13102fd)) (q (w 0xd6503855d0426 0xc1c01a82ad01fd 0x17bc002800113ee 0x1c340ee80368083) (w 0x3c39740478312 0x10447582ad0e6a 0x2400981c7008e 0xd403d400f8002))) (q (q (w 0x7bc4fb830704fe 0x281c1c8855d000a 0x40400485ef1076 0x400981c7001e) (w 0xd6021870c801f 0x2e400a834f0041 0x188c6d8832b03ca 0x106000802183ba)) (q (w 0x11a2021c0af0329 0x541768dc902ae 0x9946be85c30ad6 0x156404f8c590916) (w 0xcf2023c6230906 0x6bc028c6231b62 0x19a433b82530162 0x1be454e82a10656))))) (q (q (q (q (w 0x400481c7008e 0x3c54980410e16 0x6840284041838e 0x10c31186f1035a) (w 0x10e3118db104a2 0xa8412580310cd9 0x401380428063 0x13dc2da81be8087)) (q (w 0xc41698ac30392 0x1b6418c83cd0df2 0x4311800504a2 0x2a4c021870b0df6) (w 0x71c00780090082 0xc600084b7006a 0x2fc65981770691 0x1cb408b80358352))) (q (q (w 0x44c01a404183ba 0xac395403583ba 0x77400482ad0082 0x123c01a8a070aba) (w 0x1d2a015c0011076 0xac3a6871d0382 0x2441d848f006a 0x14001800103ba)) (q (w 0xe018800f0002 0x129405083070ca1 0x281c41d8a8d0722 0x3e00485ef0546) (w 0xc402802b8e9e 0x402001c031000a 0xac0018031001a 0xe01880051526)))) (q (q (q (w 0x1c54002800f0df5 0x34e2001c0310006 0x84000819300de 0x321a006c001038e) (w 0x7745da80010092 0x226a010c00d0002 0x64c1e6835d01e6 0x40c98d390226)) (q (w 0x181c2b680768063 0xc4410c40358bde 0xd3c01a88270b22 0x112c240834d01e6) (w 0x1cec00482a30062 0x1d6c0008193055a 0x3400080050326 0x2ee400a400d8042))) (q (q (w 0x395c06584831276 0x16bc2c3861c8043 0xf042bd8b5b0bda 0x67c5dc848f173e) (w 0x43128e570196 0xb42e688ba8063 0x176c018801f0962 0x1c2c02987130016)) (q (w 0x7e00086250262 0xf340d589d509b1 0x130c12886d911d6 0x1894014800b003e) (w 0x58400687191cae 0xe00480010006 0x1c1ee812f160d 0x7e5498342801b)))))))) (q (q (q (q (q (q (w 0x1d7200ec01d05c1 0x7425884af032a 0x7c0008a9302aa 0xec39e401d8006) (w 0xc00081890026 0x8c3a54013800a 0x4c002801d0e9a 0x4e0018009003e)) (q (w 0x14e4185832b163d 0x1c00083c7002e 0x55401382e10032 0x660098a930006) (w 0x1d2a00ec0050119 0x9c064801d02b6 0x1400084b70312 0xec448d8aa2803b))) (q (q (w 0x29ec165830310ba 0x1d34128874b00f2 0x2a4c00c8a25003a 0xc00084b70026) (w 0x1c2009c0050012 0x284452891b01ee 0x12dc54e8ab7004a 0x3c41d83910002)) (q (w 0x29340028a070aba 0x2782007c0030012 0x4ac2e0841f04fa 0x42401280570862) (w 0x137c156831b060e 0x20ec1c8848f096e 0x17bc0028a070aba 0x3c06980170012)))) (q (q (q (w 0x18f200cc0010006 0x640278a0b0256 0x123c00780d30312 0x180400180011076) (w 0xd0c463400f8026 0xc000880b02fe 0xaa009c00f100a 0x3c00988050f7a)) (q (w 0xbb46d18826801f 0x9946be85c30ad6 0x188c2418559013e 0xfc00d81030fd6) (w 0x4c43fd80b3096e 0xfc00d8155026a 0xfc00d875b096e 0x78c0604013896e))) (q (q (w 0x842e78be50282 0x6600383150ab2 0x29a00dccd91121 0x12dc39d805319b2) (w 0x4c400d8ba90002 0xfc0098019026a 0x6e0008155096e 0x57a00ece570eb5)) (q (w 0x1d2c3a68079018a 0x12dc01f81550262 0x4c00c801b003a 0xfc00181550012) (w 0x4e00084b7001e 0xfc009803d1011 0x4e0078001096e 0x303458f80d10021))))) (q (q (q (q (w 0x90c18581bb0792 0xf1c01780170bba 0x2cf2008c00701c2 0x2964415800503ea) (w 0x44413875b0546 0x400b87fb190e 0x964646832e8023 0x90c0dd8e3d1552)) (q (w 0x4d466c88271a6e 0x554000831f0eb6 0x1402640118022 0x6040cc40058006) (w 0x164c2c8822f002a 0x27411c809b0b5a 0x6ac1e682750372 0x16442d64015800e))) (q (q (w 0x6e400a8239069a 0x5640718b1100c2 0x209c13a806b079a 0x40c487fb000a) (w 0x4d4008882b0c02 0x4c001800f0eb6 0x4c0078c87000e 0x5603c8b10800b)) (q (w 0x1400780030eb6 0xc00980110fd6 0x4440014005801e 0x3f4448401180a6) (w 0x543ab807c802f 0x3c0018011002e 0x44613800c8023 0x176c009800302aa)))) (q (q (q (w 0x472b86250016 0x18940054005800a 0x3c00288090017 0x1140018cd90002) (w 0x143a7800f000a 0xc0ee828c8007 0x1401b8db6800b 0x16001800100ca)) (q (w 0x2eb4461876f0e39 0xc14680050006 0x2cec1e38032800b 0x4945af88610102) (w 0x1c08d81dd0c46 0x344e881c6801b 0x1c6420480010eb6 0x1fec24d8002801b))) (q (q (w 0x160028003001a 0x327c0278511111d 0x36001813d1922 0x2ef400688c30eb9) (w 0x1d6a006c0050006 0x14006800f977a 0x25c0e340058006 0x96c3ac400d8006)) (q (w 0xa04142838d048a 0x33f44478c9111b6 0x36001800d027a 0x1400680f10005) (w 0x4942058d38801b 0x4620480010c46 0x71c3ad89d10005 0x1400187190022)))))) (q (q (q (q (w 0x3c0014005801a 0x2002c005001a 0x54a005c0050016 0x387c2d8400d8096) (w 0x2c942e3800d0986 0x1431283c70a9e 0x346c389400d8002 0x24006802903be)) (q (w 0x18942ef80530006 0x3e0058001000a 0xc50a80650241 0x2242008c001000a) (w 0x2600480031a36 0x2443589170ea9 0x4401480530006 0x2c00285df0002))) (q (q (w 0x1c055400f801e 0x130c4e8874a8023 0x14c07280010022 0x2c0028003001a) (w 0x25cc48c400d801e 0x1024261805b03de 0x3400580530006 0x14000854f078e)) (q (w 0xe41be8b928023 0x44300821106a6 0xc20483c70a9e 0x4002862500a6) (w 0x22000c007001a 0x2c2ef837900ca 0x140068001001e 0x6)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h63 h64 h79 h91 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u22 := (R u30 (R u24 (R u21 Z1078 21) 24) 30)
  have u88 := (R u24 Z1182 24)
  have u94 := (R u30 Z1500 30)
  have good : Claims4 f s2676080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u91 91),(R (R Z2166 u108 108) u122 122),Z3158⟩,⟨Z174,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2370,Z3613⟩,⟨Z480,Z1788,(R Z2588 u122 122),Z3922⟩,⟨Z654,(R u101 Z1939 101),Z2797,Z4014⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4146,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1050 21),(R Z2219 u108 108),Z3302⟩,⟨(R Z296 u69 69),(R u32 (R u30 Z1503 30) 32),(R u63 Z2392 63),Z3670⟩,⟨Z504,Z1822,Z2639,Z3942⟩,⟨(R (R (R Z747 u16 16) u31 31) u143 143),Z2009,(R u120 Z2893 120),Z4038⟩⟩,⟨⟨(R u65 Z71 65),(R u24 (R u21 Z1133 21) 24),(R u101 Z2316 101),Z3384⟩,⟨(R Z405 u88 88),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨(R u27 Z528 27),(R Z1870 u108 108),Z2683,(R Z3962 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2051 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4085⟩⟩,⟨⟨Z141,(R u121 Z1271 121),Z2345,Z3500⟩,⟨Z455,Z1754,Z2511,Z3900⟩,⟨Z592,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37),Z3984⟩,⟨Z930,(R u121 Z2100 121),Z3096,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4130,(R u1 Z11 1),(R u1 Z11 1)⟩,Z992,Z2170,Z3198⟩,⟨Z178,Z1435,Z2374,Z3637⟩,⟨Z489,Z1798,(R Z2593 u122 122),Z3928⟩,⟨(R Z669 u69 69),(R u37 Z1960 37),(R u63 Z2823 63),Z4022⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),Z2276,Z3317⟩,⟨Z309,(R u32 (R u30 Z1512 30) 32),(R u63 Z2401 63),Z3696⟩,⟨Z510,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2644,Z3948⟩,⟨Z816,Z2022,(R u120 Z2906 120),Z4042⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),Z2325,Z3420⟩,⟨(R u1 Z417 1),Z1724,Z2471,Z3820⟩,⟨Z534,(R u37 Z1878 37),Z2687,(R Z3968 u79 79)⟩,⟨Z899,Z2055,(R u121 Z2938 121),Z4089⟩⟩,⟨⟨Z151,(R u30 Z1305 30),Z2353,Z3517⟩,⟨Z463,Z1759,Z2547,Z3907⟩,⟨Z599,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3994⟩,⟨(R u27 Z941 27),Z2117,(R (R Z3102 u108 108) u122 122),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122)⟩,⟨Z184,(R (R Z1442 u91 91) u96 96),Z2383,Z3645⟩,⟨Z496,Z1808,Z2613,Z3932⟩,⟨(R u30 Z690 30),(R u37 Z1972 37),(R u120 Z2838 120),Z4026⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4159,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u37 Z2287 37),Z3322⟩,⟨Z353,(R u30 (R Z1525 u22 22) 30),Z2413,Z3747⟩,⟨Z516,Z1850,Z2675,Z3952⟩,⟨(R (R Z827 u79 79) u96 96),(R Z2035 u56 56),(R u120 (R Z2910 u88 88) 120),Z4047⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u24 Z1199 24) 32),Z2333,Z3428⟩,⟨(R u65 Z434 65),Z1729,(R Z2482 u108 108),Z3825⟩,⟨(R (R Z561 u79 79) u91 91),(R u37 (R Z1888 u5 5) 37),(R u120 Z2691 120),(R Z3972 u79 79)⟩,⟨(R Z908 u22 22),Z2064,(R u121 Z2942 121),Z4093⟩⟩,⟨⟨Z157,Z1328,Z2359,Z3524⟩,⟨Z471,Z1763,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3911⟩,⟨(R Z613 u108 108),(R u37 Z1911 37),(R (R Z2777 u22 22) u56 56),Z3998⟩,⟨Z946,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1038 u88 88),Z2214,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z284,(R u30 (R u21 Z1456 21) 30),(R u63 Z2388 63),Z3663⟩,⟨Z500,Z1813,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3937⟩,⟨(R Z720 u94 94),(R u101 Z1995 101),(R Z2858 u127 127),Z4031⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),(R u101 Z2307 101),Z3327⟩,⟨Z384,(R u37 (R u1 Z1677 1) 37),Z2437,Z3756⟩,⟨(R u27 Z520 27),(R Z1866 u108 108),(R u120 Z2679 120),Z3956⟩,⟨(R u21 (R u1 Z849 1) 21),Z2046,(R u57 Z2925 57),Z4081⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2341,Z3489⟩,⟨(R u65 Z443 65),Z1749,(R Z2486 u108 108),Z3895⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u101 Z1892 101),Z2700,(R Z3976 u79 79)⟩,⟨Z924,(R u57 Z2080 57),(R u121 Z3027 121),Z4099⟩⟩,⟨⟨Z161,(R (R Z1339 u94 94) u122 122),Z2366,Z3550⟩,⟨Z475,Z1773,Z2573,Z3918⟩,⟨(R Z617 u108 108),(R u101 Z1934 101),(R u120 Z2792 120),Z4004⟩,⟨Z959,Z2148,(R u121 Z3137 121),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z984 u91 91),(R (R Z2167 u108 108) u122 122),Z3166⟩,⟨Z175,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2371,Z3632⟩,⟨Z484,Z1791,(R Z2589 u122 122),Z3923⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1941 101),Z2798,Z4017⟩⟩,⟨⟨⟨Z35,Z4148,Z35,Z35⟩,(R (R u21 (R Z1059 u5 5) 21) u22 22),(R Z2220 u108 108),(R u120 Z3304 120)⟩,⟨(R Z298 u69 69),(R u32 (R u30 Z1504 30) 32),(R u63 Z2394 63),Z3689⟩,⟨Z505,Z1831,Z2641,Z3943⟩,⟨(R (R (R Z748 u16 16) u31 31) u143 143),Z2011,(R u120 Z2896 120),Z4039⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R u101 Z2317 101),Z3412⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1704 65) 101),Z2463,Z3811⟩,⟨(R u27 Z529 27),(R u37 Z1873 37),(R u120 Z2684 120),(R Z3963 u79 79)⟩,⟨Z883,Z2052,(R u121 Z2935 121),Z4086⟩⟩,⟨⟨Z146,(R u121 Z1280 121),Z2346,Z3501⟩,⟨Z459,Z1755,(R u121 Z2516 121),Z3901⟩,⟨Z594,(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101),Z3989⟩,⟨Z932,(R u121 Z2102 121),(R (R Z3099 u108 108) u122 122),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4131,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u24 Z995 24),Z2188,(R Z3205 u122 122)⟩,⟨Z181,Z1436,Z2375,Z3639⟩,⟨Z491,Z1799,Z2594,Z3929⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1961 37),(R u63 Z2824 63),Z4023⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4156,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u37 Z2278 37),Z3318⟩,⟨(R Z323 u5 5),(R u32 (R u30 Z1513 30) 32),(R u63 Z2402 63),Z3701⟩,⟨Z512,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2645,Z3949⟩,⟨Z818,Z2026,(R u120 (R Z2907 u88 88) 120),Z4043⟩⟩,⟨⟨(R u1 Z102 1),(R u32 (R u24 Z1187 24) 32),Z2329,Z3424⟩,⟨(R u1 Z420 1),Z1726,Z2475,Z3821⟩,⟨Z542,(R u37 Z1879 37),Z2688,(R Z3969 u79 79)⟩,⟨Z903,(R u120 Z2056 120),(R u121 Z2939 121),Z4090⟩⟩,⟨⟨Z152,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2354,Z3519⟩,⟨Z466,Z1760,Z2548,Z3908⟩,⟨Z603,(R u37 Z1907 37),Z2753,Z3995⟩,⟨Z943,Z2124,(R (R Z3104 u108 108) u122 122),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1029,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3210 u94 94) u122 122)⟩,⟨Z185,(R (R Z1443 u91 91) u96 96),(R u63 Z2385 63),Z3649⟩,⟨Z497,Z1809,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3933⟩,⟨Z698,(R u101 Z1985 101),(R u120 Z2839 120),Z4027⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4165,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z2290 37),Z3323⟩,⟨(R u24 Z359 24),Z1659,(R (R Z2432 u79 79) u127 127),Z3749⟩,⟨Z517,Z1851,Z2676,Z3953⟩,⟨(R u21 (R u1 Z836 1) 21),Z2042,(R u120 (R Z2911 u88 88) 120),Z4048⟩⟩,⟨⟨(R u65 Z117 65),(R (R u24 (R Z1205 u22 22) 24) u56 56),Z2335,Z3430⟩,⟨(R u65 Z437 65),Z1732,(R Z2483 u108 108),Z3854⟩,⟨(R (R Z563 u79 79) u91 91),(R u101 Z1889 101),(R u120 Z2692 120),(R Z3973 u79 79)⟩,⟨Z920,(R u57 Z2067 57),(R u121 Z2943 121),Z4094⟩⟩,⟨⟨Z158,(R (R Z1336 u94 94) u122 122),Z2361,Z3525⟩,⟨Z472,Z1765,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3913⟩,⟨(R Z614 u108 108),(R u37 Z1913 37),(R Z2778 u22 22),Z4000⟩,⟨(R u27 Z953 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,Z2215,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z287,(R u85 Z1490 85),Z2389,Z3665⟩,⟨Z501,Z1814,Z2626,Z3938⟩,⟨(R Z722 u94 94),(R u101 Z1996 101),(R u120 Z2886 120),Z4032⟩⟩,⟨⟨(R u65 Z68 65),Z1129,(R u101 Z2310 101),Z3328⟩,⟨(R Z402 u88 88),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩,⟨Z521,Z1867,(R u120 Z2680 120),Z3958⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2047 120),(R u57 Z2926 57),Z4082⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1248 27) 57),Z2342,Z3491⟩,⟨(R u65 Z446 65),Z1750,(R Z2487 u108 108),Z3896⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),(R Z3978 u79 79)⟩,⟨Z925,Z2086,(R u121 Z3028 121),Z4100⟩⟩,⟨⟨Z162,(R (R Z1340 u94 94) u122 122),Z2367,Z3598⟩,⟨Z477,Z1774,Z2579,(R Z3919 u79 79)⟩,⟨Z618,(R u101 Z1936 101),(R u120 Z2793 120),Z4007⟩,⟨Z968,Z2150,(R u121 Z3138 121),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4127,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,(R Z2168 u122 122),(R u30 Z3178 30)⟩,⟨Z176,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2372,Z3633⟩,⟨Z486,Z1796,(R Z2591 u122 122),Z3926⟩,⟨(R (R Z666 u69 69) u79 79),Z1958,Z2804,Z4020⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R Z2221 u108 108),(R u120 Z3307 120)⟩,⟨Z300,(R u30 Z1506 30),(R u63 Z2398 63),Z3690⟩,⟨Z506,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2642,Z3944⟩,⟨(R (R (R Z749 u16 16) u31 31) u143 143),Z2016,(R u120 Z2899 120),Z4040⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R u101 Z2320 101),Z3417⟩,⟨(R u1 Z414 1),Z1712,Z2465,Z3816⟩,⟨(R u27 Z531 27),(R u37 Z1874 37),(R u120 Z2685 120),(R Z3964 u79 79)⟩,⟨Z897,(R u120 Z2053 120),(R u121 Z2936 121),Z4087⟩⟩,⟨⟨Z149,(R Z1282 u91 91),Z2347,Z3505⟩,⟨Z460,Z1757,Z2537,Z3904⟩,⟨Z596,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3991⟩,⟨Z934,(R u121 Z2106 121),(R Z3100 u122 122),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4133,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u24 Z1001 24),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3206 u94 94) u122 122)⟩,⟨Z182,Z1440,Z2379,Z3641⟩,⟨Z492,Z1800,Z2606,Z3930⟩,⟨Z671,(R u37 Z1969 37),(R u63 Z2826 63),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4157,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u37 Z2281 37),Z3319⟩,⟨Z333,(R u32 (R u30 Z1516 30) 32),Z2404,Z3742⟩,⟨Z513,Z1845,Z2646,Z3950⟩,⟨Z821,Z2029,(R u120 (R Z2908 u88 88) 120),Z4044⟩⟩,⟨⟨(R u1 Z103 1),(R u24 Z1188 24),Z2330,Z3425⟩,⟨(R u1 Z421 1),Z1727,Z2476,Z3823⟩,⟨Z547,(R u37 Z1880 37),Z2689,(R Z3970 u79 79)⟩,⟨(R Z904 u22 22),(R u120 Z2057 120),(R u121 Z2940 121),Z4091⟩⟩,⟨⟨Z155,Z1316,Z2356,Z3521⟩,⟨Z469,Z1761,Z2551,Z3909⟩,⟨Z608,(R u37 Z1908 37),Z2770,Z3996⟩,⟨(R u27 Z944 27),Z2135,Z3105,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1036 u88 88),Z2207,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z187,(R (R Z1445 u91 91) u96 96),Z2386,Z3651⟩,⟨Z498,Z1810,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3934⟩,⟨Z699,(R u101 Z1986 101),(R u120 Z2842 120),Z4028⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R u37 Z2291 37),Z3325⟩,⟨(R u24 Z363 24),(R u37 (R u1 Z1666 1) 37),(R (R Z2434 u79 79) u127 127),Z3752⟩,⟨(R u27 Z518 27),Z1860,Z2677,Z3954⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2043 120),(R u57 Z2923 57),Z4079⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2336,Z3447⟩,⟨(R u65 Z440 65),Z1734,(R Z2484 u108 108),Z3866⟩,⟨Z565,(R u101 Z1890 101),Z2693,(R Z3974 u79 79)⟩,⟨Z922,(R u57 Z2070 57),(R u121 Z2944 121),Z4097⟩⟩,⟨⟨Z159,(R (R Z1337 u94 94) u122 122),Z2362,Z3545⟩,⟨Z473,Z1770,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3915⟩,⟨(R Z615 u108 108),(R u101 Z1932 101),(R u120 Z2790 120),Z4001⟩,⟨(R u27 Z954 27),(R (R Z2142 u58 58) u170 170),(R u63 (R u57 Z3117 57) 63),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1040 u88 88),(R Z2217 u108 108),(R (R u63 (R (R Z3237 u31 31) u59 59) 63) u191 191)⟩,⟨Z288,(R u85 Z1493 85),(R u63 Z2390 63),Z3666⟩,⟨Z502,Z1817,Z2630,(R Z3940 u79 79)⟩,⟨(R Z723 u94 94),(R u101 Z1998 101),(R u120 Z2887 120),Z4036⟩⟩,⟨⟨(R u65 Z69 65),(R u24 (R u21 Z1130 21) 24),(R u101 Z2311 101),Z3351⟩,⟨(R Z403 u88 88),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3773⟩,⟨(R u27 Z522 27),(R Z1868 u108 108),Z2681,Z3959⟩,⟨(R u85 (R u65 Z868 65) 85),Z2048,(R u57 Z2927 57),Z4083⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1251 27) 57),Z2343,Z3495⟩,⟨(R u65 Z449 65),Z1752,Z2488,(R Z3897 u79 79)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),(R Z3979 u79 79)⟩,⟨Z927,(R u121 Z2093 121),(R u121 Z3039 121),Z4103⟩⟩,⟨⟨Z163,(R u27 Z1355 27),Z2368,Z3602⟩,⟨Z478,Z1775,Z2583,Z3920⟩,⟨(R Z643 u5 5),(R u101 Z1937 101),(R u120 Z2794 120),Z4008⟩,⟨Z969,Z2161,(R u121 Z3150 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u24 Z990 24),(R (R Z2169 u108 108) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z177,Z1434,Z2373,Z3635⟩,⟨Z488,Z1797,(R Z2592 u122 122),Z3927⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1959 37),Z2806,Z4021⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4151,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),Z2222,(R (R Z3313 u96 96) u127 127)⟩,⟨Z305,(R u30 Z1507 30),(R u63 Z2399 63),Z3694⟩,⟨Z507,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2643,Z3947⟩,⟨Z814,Z2020,(R u120 Z2902 120),Z4041⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),(R u101 Z2322 101),Z3418⟩,⟨(R u1 Z415 1),Z1723,Z2470,Z3817⟩,⟨(R u27 Z532 27),(R u37 Z1876 37),(R u120 Z2686 120),(R Z3967 u79 79)⟩,⟨Z898,(R u120 Z2054 120),(R u121 Z2937 121),Z4088⟩⟩,⟨⟨Z150,Z1288,Z2348,Z3506⟩,⟨Z462,Z1758,Z2541,Z3905⟩,⟨Z597,Z1905,(R u101 (R u85 Z2745 85) 101),Z3992⟩,⟨Z936,(R u121 Z2109 121),(R (R Z3101 u108 108) u122 122),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3207 u94 94) u122 122)⟩,⟨Z183,(R (R Z1441 u91 91) u96 96),Z2382,Z3644⟩,⟨Z495,Z1801,Z2607,Z3931⟩,⟨(R u30 Z681 30),(R u37 Z1970 37),(R Z2829 u56 56),Z4025⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4158,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u37 Z2284 37),Z3321⟩,⟨(R (R Z347 u69 69) u79 79),(R u30 Z1519 30),Z2409,Z3746⟩,⟨(R u27 Z515 27),Z1848,(R u120 Z2674 120),Z3951⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2034 u56 56),(R u120 (R Z2909 u88 88) 120),Z4045⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u24 Z1190 24) 32),Z2332,Z3427⟩,⟨(R Z429 u137 137),Z1728,Z2477,Z3824⟩,⟨(R (R Z559 u79 79) u91 91),(R u37 Z1882 37),(R u120 Z2690 120),(R Z3971 u79 79)⟩,⟨(R Z906 u22 22),Z2059,(R u121 Z2941 121),Z4092⟩⟩,⟨⟨Z156,Z1317,Z2358,Z3522⟩,⟨Z470,Z1762,Z2560,Z3910⟩,⟨Z612,(R u37 Z1910 37),(R (R Z2776 u22 22) u56 56),Z3997⟩,⟨(R u27 Z945 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u88 88),Z2213,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z188,(R u30 (R u21 Z1452 21) 30),Z2387,Z3661⟩,⟨Z499,Z1811,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3935⟩,⟨(R Z718 u94 94),(R u101 Z1987 101),Z2851,Z4029⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R u101 Z2304 101),Z3326⟩,⟨(R u24 Z372 24),(R u37 (R u1 Z1672 1) 37),Z2435,Z3753⟩,⟨Z519,(R Z1865 u108 108),(R u120 Z2678 120),Z3955⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 Z2045 120),(R u57 Z2924 57),Z4080⟩⟩,⟨⟨(R u65 Z125 65),(R u57 (R u27 Z1239 27) 57),Z2340,Z3488⟩,⟨(R u65 Z441 65),Z1735,Z2485,Z3868⟩,⟨Z567,(R u101 Z1891 101),Z2697,(R Z3975 u79 79)⟩,⟨Z923,(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122),Z4098⟩⟩,⟨⟨Z160,(R Z1338 u122 122),Z2365,Z3546⟩,⟨Z474,Z1771,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3916⟩,⟨(R Z616 u108 108),(R u101 Z1933 101),(R u120 Z2791 120),Z4002⟩,⟨(R u27 Z956 27),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3118 57) 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u88 88),(R Z2218 u108 108),(R u120 Z3301 120)⟩,⟨Z291,(R u32 (R u30 Z1501 30) 32),Z2391,Z3668⟩,⟨Z503,Z1818,Z2636,Z3941⟩,⟨(R (R (R Z745 u16 16) u31 31) u143 143),(R u101 Z1999 101),(R u120 Z2890 120),Z4037⟩⟩,⟨⟨(R u65 Z70 65),(R u24 (R u21 Z1132 21) 24),(R u101 Z2313 101),Z3359⟩,⟨(R Z404 u88 88),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3774⟩,⟨(R u27 Z524 27),(R Z1869 u108 108),Z2682,(R Z3961 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2049 120),(R u57 Z2928 57),Z4084⟩⟩,⟨⟨Z139,(R u121 Z1268 121),Z2344,Z3496⟩,⟨(R u65 Z450 65),Z1753,(R u57 Z2490 57),Z3899⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37),Z3982⟩,⟨Z929,(R u121 Z2096 121),Z3052,Z4104⟩⟩,⟨⟨Z172,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2369,Z3604⟩,⟨Z479,Z1787,Z2586,Z3921⟩,⟨Z651,(R u101 Z1938 101),Z2796,Z4012⟩,⟨Z972,(R (R Z2164 u108 108) u122 122),(R Z3155 u127 127),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
