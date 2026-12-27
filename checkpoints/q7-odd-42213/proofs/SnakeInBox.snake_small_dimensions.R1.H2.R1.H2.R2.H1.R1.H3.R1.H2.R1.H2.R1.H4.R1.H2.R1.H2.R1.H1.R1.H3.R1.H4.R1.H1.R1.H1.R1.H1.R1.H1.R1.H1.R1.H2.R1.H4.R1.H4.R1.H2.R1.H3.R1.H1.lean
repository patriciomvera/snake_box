import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925155) (lf 57349) (lf 57349)) (lf 2617548809) (lf 12175328519692063703106) (lf 17248919785)) (node (node (lf 9731907717) (lf 17046683715) (lf 9731907717) (lf 9731907717)) (lf 35737416622097) (lf 14027399313) (lf 8188166236)) (node (lf 117108525670547) (lf 4362559517) (lf 6510321741) (lf 3309863)) (node (lf 87971266216078) (lf 46734412161093) (lf 9003056068993060733092) (lf 3244399))) (node (node (node (lf 1335443) (lf 15436513332) (lf 1335443) (lf 1335443)) (lf 483363) (lf 7315497029) (lf 679987)) (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 8043744303020015894674) (lf 17249067233)) (node (lf 1252030384766599174) (lf 1564735) (lf 1008927827197329564) (lf 3244349)) (node (lf 15100813469) (lf 125908377247941) (lf 8121032805) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 136351656640566) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 7449731143) (lf 1728691)) (node (node (lf 114910844559501) (lf 15436906596) (lf 114910844559501) (lf 114910844559501)) (lf 12148170917) (lf 52232641470487) (lf 3350935)) (node (lf 118209782145159) (lf 140200686117047) (lf 53332690051153) (lf 3227975)) (node (lf 319523) (lf 127007083520135) (lf 876643) (lf 109961632350236))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 53331750395921) (lf 16577650871)) (node (lf 14161240211) (lf 1499317) (lf 4501428942933745877018) (lf 3293467)) (node (lf 2214830107) (lf 35738289045536) (lf 15504023779) (lf 3342685)) (node (lf 125906229502117) (lf 468418346611146760) (lf 69826438094895) (lf 548899)))) (node (node (node (node (lf 286727) (lf 16644333688) (lf 286727) (lf 286727)) (lf 3288637449) (lf 1925325) (lf 15638077617)) (node (node (lf 1155085) (lf 123158724870216) (lf 1155085) (lf 1155085)) (lf 11215908654132681342992) (lf 5839167571) (lf 69827176546366)) (node (lf 14295474325) (lf 483357) (lf 51132995575837) (lf 3244331)) (node (lf 104463940632718) (lf 55530236715013) (lf 135805324288199) (lf 3252619))) (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 15906513101) (lf 2007267)) (node (node (lf 11745239183) (lf 125358687682646) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 50583239802948) (lf 17249018049)) (node (lf 14429642899) (lf 69823350956087) (lf 53332690034775) (lf 3277119)) (node (lf 12953329809) (lf 7822338331541218279556) (lf 136904835916005) (lf 15436218384))) (node (node (node (lf 1105927) (lf 109964048269376) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 14027448519) (lf 16712114357)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307680295) (lf 47834259308566) (lf 3293453)) (node (lf 1220745) (lf 12819325111) (lf 53332622934096) (lf 3162443)) (node (lf 1368227) (lf 127008023044231) (lf 1925347) (lf 125354795368476))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 123709085573321) (lf 2056315)) (node (lf 46731190509587) (lf 2039989) (lf 14698569883) (lf 3244321)) (node (lf 121506572230797) (lf 17248559265) (lf 55531981545509) (lf 3318163)) (node (lf 1026915284114751620) (lf 128106595147913) (lf 16040911055) (lf 13422362659)))) (node (node (node (node (lf 9518817198302440767492) (lf 105565196386356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57177155076104) (lf 1794243) (lf 1153052362329948336)) (node (node (lf 112709673787525) (lf 15772221512) (lf 112709673787525) (lf 112709673787525)) (lf 106114751766673) (lf 5839151123) (lf 1153061709118619886)) (node (lf 99516339626117) (lf 4362444829) (lf 123709890978005) (lf 3178801)) (node (lf 53330676293661) (lf 97926681079912863791333380) (lf 9076870068535266394310) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 14832738445) (lf 2023651)) (node (node (lf 13892968591) (lf 136353804124246) (lf 13892968591) (lf 13892968591)) (lf 12550824083) (lf 1098999269653364932) (lf 3187075)) (node (lf 14429642887) (lf 11732417495893935570990) (lf 69825498701903) (lf 3178821)) (node (lf 15100813469) (lf 47834058006599) (lf 136904835915977) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 125357211287616) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 13893165199) (lf 17114800375)) (node (node (lf 3422724115) (lf 17047535742) (lf 3422724115) (lf 3422724115)) (lf 34088551858214) (lf 135254360342678) (lf 3277077)) (node (lf 10537361555) (lf 140200551833775) (lf 140752589652176) (lf 3342667)) (node (lf 3557138469) (lf 1646665) (lf 7315693613) (lf 136349911810076))) (node (node (node (lf 1140924421) (lf 1884227) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 123709085573265) (lf 8523833435)) (node (lf 46732801187861) (lf 8254906427) (lf 53332555817045) (lf 3195173)) (node (lf 990879889489084564) (lf 581699) (lf 486445941139456036) (lf 3228003)) (node (lf 3154436103) (lf 1044945627757707400) (lf 140203773452495) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (lf 368675) (lf 5436448837) (lf 1007699)) (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 864788446912544912) (lf 14295916691) (lf 1153061708850118846)) (node (lf 7822230220957683957892) (lf 434221) (lf 123709890928797) (lf 3277107)) (node (lf 1297089473536073756) (lf 112713432342661) (lf 9076870068535266164902) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 5436465223) (lf 2056403)) (node (node (lf 2951623176328392572936) (lf 15033262176) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3557187605) (lf 9003002017000365523092) (lf 3260675)) (node (lf 118209782145171) (lf 11732696719070832541742) (lf 12913288357932669026382) (lf 3293509)) (node (lf 15100813457) (lf 118211393167559) (lf 1117020816129425608) (lf 100066027552796))) (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 53331750412361) (lf 17114783959)) (node (node (lf 10134659219) (lf 17047576702) (lf 10134659219) (lf 10134659219)) (lf 12819292327) (lf 6376104027) (lf 3227927)) (node (lf 12550627475) (lf 1581121) (lf 140752589553824) (lf 3342673)) (node (lf 6778298373) (lf 468418346611163204) (lf 15906480301) (lf 12214255651))) (node (node (node (lf 9740205138888510980100) (lf 1597547) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715618958) (lf 15101206733) (lf 16846119099)) (node (lf 10537312403) (lf 12550824091) (lf 51133398294557) (lf 3326245)) (node (lf 12819062935) (lf 1630403) (lf 130307497435301) (lf 3244397)) (node (lf 127005338427527) (lf 745549) (lf 16040960209) (lf 15301640227))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 7046750245) (lf 1695949) (lf 17248919761)) (node (node (lf 110510650499205) (lf 17047249022) (lf 110510650499205) (lf 110510650499205)) (lf 4362477613) (lf 15101206673) (lf 2089087)) (node (lf 117110136283283) (lf 532539) (lf 53332555702301) (lf 3326247)) (node (lf 104464343318678) (lf 55530505183301) (lf 9003074083391570215076) (lf 3285391))) (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 7315628109) (lf 67076786634802)) (node (node (lf 1171471) (lf 136353669906516) (lf 1171471) (lf 1171471)) (lf 3959873587) (lf 1744981) (lf 17249067201)) (node (lf 1252047976952643590) (lf 35738356244535) (lf 1008927827197264028) (lf 3162431)) (node (lf 1319057) (lf 117111747289221) (lf 7047258185) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (lf 368653) (lf 5302181903) (lf 9224480056518695862450)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148056213) (lf 52232641372183) (lf 3178761)) (node (lf 1237141) (lf 12953575599) (lf 53332690051105) (lf 3260743)) (node (lf 417827) (lf 127008023109831) (lf 1007723) (lf 116558702215196))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 53331750363153) (lf 2039929)) (node (lf 7748434236364146507923) (lf 1581239) (lf 14832853203) (lf 3326235)) (node (lf 1946378261) (lf 12953575601) (lf 8634112179769926238370) (lf 3211615)) (node (lf 125905692565637) (lf 114912455614661) (lf 1648386740300103726) (lf 1597475)))) (node (node (node (node (lf 548871) (lf 17046683683) (lf 548871) (lf 548871)) (lf 7046733833) (lf 1695939) (lf 1153052362330144976)) (node (node (lf 9887797121271134789636) (lf 125357748158536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783057) (lf 6107603027) (lf 69827176415294)) (node (lf 12147925125) (lf 4362510381) (lf 6241820701) (lf 3260715)) (node (lf 1318945) (lf 55531042086981) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 14832738501) (lf 2007251)) (node (node (lf 13892722831) (lf 15436791894) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 50583239802900) (lf 17248821441)) (node (lf 1237127) (lf 69823350956079) (lf 69825498701915) (lf 3309887)) (node (lf 15101075617) (lf 8412634141899923931268) (lf 128108608659657) (lf 9664552976))) (node (node (node (lf 1543577607) (lf 116561118134336) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 16040730831) (lf 16443547861)) (node (node (lf 7674638256168252833928) (lf 1884267) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307680279) (lf 51682885550102) (lf 3211535)) (node (lf 87970997764232) (lf 140200551866551) (lf 53332622934048) (lf 3195211)) (node (lf 1466531) (lf 7896134315035445444742) (lf 2056427) (lf 15436316700))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 14027448521) (lf 1040507)) (node (lf 46732801122323) (lf 2040001) (lf 16846119067) (lf 3293473)) (node (lf 121506572181645) (lf 1153027620231053472) (lf 59930430971973) (lf 3342687)) (node (lf 1026919682161262724) (lf 1044949476249747652) (lf 16040911023) (lf 13423108168)))) (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (lf 57177826181128) (lf 1925339) (lf 1153052362061512880)) (node (node (lf 95118293082253) (lf 136352864600136) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 102157552558725185994768402) (lf 9445881521099734106302)) (node (lf 117108525670533) (lf 532525) (lf 123709890977949) (lf 3244337)) (node (lf 53330676293649) (lf 97926681115943859833552900) (lf 9076870068535266394278) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 15906480269) (lf 2023635)) (node (node (lf 927837190414786694) (lf 139652339056726) (lf 927837190414786694) (lf 927837190414786694)) (lf 6863008549520194945170) (lf 990909030104334484) (lf 3195139)) (node (lf 14429905047) (lf 11732696719620923932726) (lf 69825364451415) (lf 3195205)) (node (lf 106113677893777) (lf 47833655336967) (lf 16712016101) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 15436611648) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 16040714383) (lf 16712130791)) (node (node (lf 5570207763) (lf 16643981419) (lf 5570207763) (lf 5570207763)) (lf 34088551858198) (lf 1108003719927611542) (lf 3293461)) (node (lf 12550643867) (lf 17114325175) (lf 123709823778976) (lf 3178833)) (node (lf 6778363941) (lf 44535120453701) (lf 13429720636300764741676) (lf 139648446742556))) (node (node (node (lf 40133315338245) (lf 1884355) (lf 40133315338245) (lf 40133315338245)) (lf 12819226767) (lf 14027448465) (lf 8523833403)) (node (lf 46732801122309) (lf 12819325107) (lf 6510321755) (lf 3227941)) (node (lf 990879889489035404) (lf 680003) (lf 468429893160960036) (lf 3309923)) (node (lf 3691307015) (lf 1044949476249747592) (lf 140203773452463) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 483373) (lf 6241787981) (lf 1007667)) (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 1466419) (lf 14698602707) (lf 1148555360443678910)) (node (lf 1237015) (lf 434205) (lf 123709890863261) (lf 3309875)) (node (lf 1319069) (lf 125908377215173) (lf 9076870067985174806694) (lf 9664225296))) (node (node (node (lf 13221568645) (lf 15436529718) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 6376005711) (lf 2056371)) (node (node (lf 2951695242168969052172) (lf 15772418144) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 29140480991253) (lf 1098999269653250196) (lf 3293443)) (node (lf 12282159239) (lf 12953575611) (lf 12913288357932668993614) (lf 3342661)) (node (lf 15101075617) (lf 127007486189767) (lf 1925227) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 139650862661696) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 53331750412305) (lf 17114783927)) (node (node (lf 10403094675) (lf 139654620758136) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 8255152219) (lf 3277079)) (node (lf 14698111123) (lf 4362592305) (lf 1153045214430625952) (lf 3227987)) (node (lf 55528894275589) (lf 360328107062231048) (lf 130307497500845) (lf 12215148598))) (node (node (node (lf 9731907719) (lf 1925315) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 14027432081) (lf 1144052309766652090)) (node (lf 12147925139) (lf 16845856923) (lf 53332555767885) (lf 3211559)) (node (lf 12819062927) (lf 1728707) (lf 9003074085041039229124) (lf 3309933)) (node (lf 127005875298439) (lf 745551) (lf 16040960177) (lf 15302156388))))) (node (node (node (node (node (lf 286725) (lf 1925283) (lf 286725) (lf 286725)) (lf 3288653833) (lf 1679555) (lf 17248886993)) (node (node (lf 13490004101) (lf 116561655005256) (lf 13490004101) (lf 13490004101)) (lf 3288702993) (lf 8265082710607389065360) (lf 69827243532351)) (node (lf 10537312389) (lf 3959857181) (lf 6510321693) (lf 3162411)) (node (lf 104464343318670) (lf 55531042054213) (lf 9003074085041038983332) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 14027432133) (lf 2023669)) (node (node (lf 1215997189231337478) (lf 139652204838996) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3691405331) (lf 51132995625029) (lf 141304358772929)) (node (lf 1252047979033059334) (lf 69823350956091) (lf 995415378645057692) (lf 3211583)) (node (lf 1581217) (lf 125907840311429) (lf 8121032777) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 892973) (lf 7449862223) (lf 16712114405)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1098977826827436180) (lf 51682885648454) (lf 3293449)) (node (lf 1319063) (lf 140200686117039) (lf 53332689952801) (lf 3293511)) (node (lf 811043) (lf 118211393151111) (lf 1941739) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 12396576851988690042896) (lf 17249018101)) (node (lf 1220629) (lf 2039991) (lf 16846135515) (lf 3178785)) (node (lf 2214830101) (lf 17248559295) (lf 1876069) (lf 3277151)) (node (lf 125906229436549) (lf 110514274869385) (lf 1648378493627121710) (lf 1335363)))) (node (node (node (node (lf 286739) (lf 17046986878) (lf 286739) (lf 286739)) (lf 26390829498376) (lf 1794255) (lf 1153052362330144944)) (node (node (lf 86321394720901) (lf 15436677192) (lf 86321394720901) (lf 86321394720901)) (lf 12953460911) (lf 5704933395) (lf 69826371108926)) (node (lf 14295408773) (lf 4362510365) (lf 6241755165) (lf 3309867)) (node (lf 35736342732817) (lf 55531042021381) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 13758931085) (lf 2007219)) (node (node (lf 11745222791) (lf 14362173526) (lf 11745222791) (lf 11745222791)) (lf 12550856883) (lf 46734747664404) (lf 1157564758855778496)) (node (lf 1499287) (lf 69823216705591) (lf 53332690001999) (lf 3326271)) (node (lf 10805813393) (lf 8412670170696942895236) (lf 16712016103) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 117660629778496) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 14027448463) (lf 16443547829)) (node (node (lf 1543675923) (lf 1925350) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 135254360342726) (lf 3178773)) (node (lf 1270046982634954770) (lf 17114325179) (lf 53332622835744) (lf 3244363)) (node (lf 1859747) (lf 8486430125394151096454) (lf 1941613) (lf 10469859356))) (node (node (node (lf 1140924423) (lf 15301640259) (lf 1140924423) (lf 1140924423)) (lf 12819226791) (lf 114912858284177) (lf 1007707)) (node (lf 29139004465157) (lf 136352328237236) (lf 1126020867820241050) (lf 3326241)) (node (lf 720662262378037388) (lf 1597507) (lf 59930162274341) (lf 3162467)) (node (lf 1368103) (lf 936859236700815496) (lf 17114718415) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (lf 57177826164744) (lf 1053962173398220994) (lf 1153051262549885104)) (node (node (lf 112710479126669) (lf 139651399532616) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 14430150867) (lf 1153061709118619838)) (node (lf 117110136348821) (lf 532509) (lf 121510733455517) (lf 3260721)) (node (lf 1297071879269613584) (lf 117111747322053) (lf 8781695141208057757862) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 1098999269653364884) (lf 3227907)) (node (lf 12282159251) (lf 11732696719620923932718) (lf 69825364418639) (lf 3227973)) (node (lf 123705863938193) (lf 12027628456416746422278) (lf 15638241481) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 12885778496) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 1071971074416623758) (lf 16712130775)) (node (node (lf 3422740499) (lf 16644923512) (lf 3422740499) (lf 3422740499)) (lf 30239925518358) (lf 135254360244374) (lf 3326229)) (node (lf 14698127515) (lf 17114325167) (lf 140752589652128) (lf 3211601)) (node (lf 3557072901) (lf 40136939708425) (lf 15906676941) (lf 12080021539))) (node (node (node (lf 4899020805) (lf 876611) (lf 4899020805) (lf 4899020805)) (lf 16040583343) (lf 123709085556937) (lf 17114816731)) (node (lf 10182836931262867980292) (lf 12819325083) (lf 53332555816989) (lf 3260709)) (node (lf 12819112091) (lf 811075) (lf 486445941139210276) (lf 3342691)) (node (lf 10846928735012479320070) (lf 1044949476249731208) (lf 140203773255855) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (lf 385059) (lf 7315529805) (lf 811091)) (node (node (lf 112711552966797) (lf 15436775508) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 14430134419) (lf 17249067257)) (node (lf 47832446984211) (lf 368669) (lf 121510330736797) (lf 3178813)) (node (lf 10805813393) (lf 117111478853765) (lf 1908841) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 12214689846) (lf 11074117765) (lf 11074117765)) (lf 401453) (lf 7449747535) (lf 1859795)) (node (node (lf 114908697059469) (lf 136354475212896) (lf 114908697059469) (lf 114908697059469)) (lf 3557072917) (lf 1761367) (lf 3318163)) (node (lf 14429642887) (lf 140200686117051) (lf 12913288357382577635406) (lf 3162439)) (node (lf 1335331) (lf 127008023060679) (lf 893035) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 13422362691) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 53331750395977) (lf 16577781975)) (node (lf 12013723795) (lf 9076653868811560468630) (lf 6376087635) (lf 3293463)) (node (lf 981886983818403986) (lf 4362592289) (lf 1859683) (lf 3277139)) (node (lf 88255274414894044026257412) (lf 468414498119122952) (lf 1067481769849749676) (lf 12885426211))) (node (node (node (lf 110510650499207) (lf 16643981379) (lf 110510650499207) (lf 110510650499207)) (lf 4362477615) (lf 15101206729) (lf 1007709)) (node (lf 14295408787) (lf 1126004372998078618) (lf 6510321749) (lf 3227943)) (node (lf 12819030159) (lf 1859779) (lf 9003074085041039229092) (lf 3342701)) (node (lf 819750800901554310) (lf 876623) (lf 16040927441) (lf 1884195))))) (node (node (node (node (node (lf 155655) (lf 16643981347) (lf 155655) (lf 155655)) (lf 7046832167) (lf 1794253) (lf 17248886961)) (node (node (lf 13490069641) (lf 117661166649416) (lf 13490069641) (lf 13490069641)) (lf 4362477585) (lf 1728595) (lf 69827176546398)) (node (lf 12147990677) (lf 483381) (lf 6241820749) (lf 3195179)) (node (lf 104464343285902) (lf 46734143692805) (lf 135805726957799) (lf 3342703))) (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 1417379) (lf 14832771277) (lf 2056437)) (node (node (lf 9731956871) (lf 123159664394326) (lf 9731956871) (lf 9731956871)) (lf 92484965266054652776169490) (lf 51132995510293) (lf 17249018081)) (node (lf 1237139) (lf 35738356211759) (lf 1008927826794610844) (lf 3244351)) (node (lf 1843361) (lf 125908377182341) (lf 15638257893) (lf 125353990062096))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 6375989263) (lf 16712114389)) (node (node (lf 7674638256168252850316) (lf 136354743648356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 51682885648406) (lf 3244301)) (node (lf 1237129) (lf 17114341567) (lf 53332555735073) (lf 3342663)) (node (lf 1351843) (lf 127007486173319) (lf 1958123) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 12396644407632502292496) (lf 1153058410315284712)) (node (lf 29139004465171) (lf 1581237) (lf 14832853147) (lf 3211553)) (node (lf 1946329101) (lf 17248559281) (lf 59930162520133) (lf 3293535)) (node (lf 810742502000967812) (lf 114912455614601) (lf 17114718439) (lf 1597603)))) (node (node (node (node (lf 548883) (lf 100067638165556) (lf 548883) (lf 548883)) (lf 57177826181156) (lf 1925327) (lf 1071986469257216176)) (node (node (lf 95117487743109) (lf 13422649416) (lf 95117487743109) (lf 95117487743109)) (lf 11879702673) (lf 6107619411) (lf 572024230268092478)) (node (lf 14295670933) (lf 532533) (lf 105180088500219139439820828) (lf 3326251)) (node (lf 53328528777233) (lf 97926090784102505085681668) (lf 131407143297191) (lf 85771570872336))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 15906611405) (lf 2056439)) (node (node (lf 13892706439) (lf 15772336214) (lf 13892706439) (lf 13892706439)) (lf 12282388627) (lf 50583239688212) (lf 3162371)) (node (lf 1761431) (lf 69823216672815) (lf 69825498701911) (lf 3350935)) (node (lf 12953329821) (lf 1630279) (lf 15638257865) (lf 136349106503696))) (node (node (node (lf 4764803079) (lf 123158187999296) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 16040714439) (lf 16443416757)) (node (node (lf 1812111379) (lf 16644882552) (lf 1812111379) (lf 1812111379)) (lf 34638307581975) (lf 118211594469526) (lf 3227925)) (node (lf 1270064576834273307) (lf 12819292335) (lf 53332488618016) (lf 3293515)) (node (lf 1351717) (lf 8486466157489704943750) (lf 7315693645) (lf 15771861020))) (node (node (node (lf 4899020807) (lf 15302418532) (lf 4899020807) (lf 4899020807)) (lf 11745419407) (lf 15101206735) (lf 1007675)) (node (lf 46731190509573) (lf 516155) (lf 1810525) (lf 3178789)) (node (lf 8117288054694580748428) (lf 565315) (lf 486445941139456068) (lf 3195235)) (node (lf 3691372583) (lf 8560226109437932765320) (lf 17114718383) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (lf 385069) (lf 1679437) (lf 1007715)) (node (node (lf 112711552868493) (lf 117661971955796) (lf 112711552868493) (lf 112711552868493)) (lf 12953460881) (lf 14698586323) (lf 1153061709118554302)) (node (lf 117110136283269) (lf 3557138461) (lf 123709890928845) (lf 3227955)) (node (lf 1297089471455658000) (lf 125907840344261) (lf 9076843046387410583718) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 1695823) (lf 2056419)) (node (node (lf 1771031555610981269512) (lf 15436873824) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 3557187621) (lf 1098995421161226388) (lf 3252619)) (node (lf 14429642899) (lf 11732696719620923899950) (lf 12913153249393756520526) (lf 3260741)) (node (lf 12953329809) (lf 12027664488512300269574) (lf 16712016073) (lf 98966515908636))) (node (node (node (lf 9597689991) (lf 15772155968) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 1712209) (lf 17114783975)) (node (node (lf 3025491222364862709779) (lf 17046683755) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34088551759894) (lf 1108003719927611542) (lf 3211543)) (node (lf 120407060603027) (lf 9371810785588751548590) (lf 1153045214430625952) (lf 3293521)) (node (lf 6778429477) (lf 44535120437257) (lf 15906676909) (lf 12080930868))) (node (node (node (lf 4899086345) (lf 1925187) (lf 4899086345) (lf 4899086345)) (lf 16040452239) (lf 14027432137) (lf 17114816699)) (node (lf 10182981046450943836164) (lf 16845889723) (lf 6241869909) (lf 3309861)) (node (lf 12819112087) (lf 1614019) (lf 128108474179749) (lf 3178861)) (node (lf 127005875364007) (lf 647245) (lf 9372022478413690945710) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 483375) (lf 6241755205) (lf 811059)) (node (node (lf 918828891648401540) (lf 14227955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 14698569875) (lf 141304358969569)) (node (lf 47832446984199) (lf 11658630516849915559964) (lf 1008927827197329612) (lf 3195197)) (node (lf 12953329821) (lf 125907571875973) (lf 66527500738633) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 15772074038) (lf 13221601413) (lf 13221601413)) (lf 368677) (lf 6375989319) (lf 1859763)) (node (node (lf 114908697043081) (lf 139653010145376) (lf 114908697043081) (lf 114908697043081)) (lf 29140413874196) (lf 52232641470535) (lf 3326211)) (node (lf 14429905047) (lf 12953575607) (lf 1843297) (lf 3211591)) (node (lf 303139) (lf 118210990497927) (lf 909419) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 44535388905489) (lf 16577781943)) (node (lf 12013756563) (lf 12953510069) (lf 8255168603) (lf 3326231)) (node (lf 1286173) (lf 4362477601) (lf 13060772240729089523746) (lf 3178845)) (node (lf 99517413499013) (lf 468418346611163144) (lf 1957999) (lf 12886237248))) (node (node (node (lf 13490004103) (lf 16644595832) (lf 13490004103) (lf 13490004103)) (lf 3288719377) (lf 123709085524113) (lf 893021)) (node (lf 99516339626131) (lf 4362559541) (lf 53332555767837) (lf 3260711)) (node (lf 855771900466610318) (lf 1613893) (lf 8707908163813707907236) (lf 3211631)) (node (lf 3288653861) (lf 876635) (lf 16040927409) (lf 1884323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a46ec66b0d15 0x9340b648df8912 0x1a0430c84a891c3 0xcf41a2823691c7) (w 0x239630c868a867b 0x9ac0c3806508a9 0x10b404f426b84ce 0x23a632c84cc91cf)) (q (w 0x15fe2bf86290b09 0x88c19781ef05a1 0x4435a86b70e12 0x9de13b80b28b0b) (w 0x23ae31a863f0b25 0x23b631986390d21 0x92477c61b05a5 0x12c425a80430202))) (q (q (w 0x12ec31584b291e3 0x12ee31c84b48967 0x12aa479c29d05a5 0x196426848f58912) (w 0x5b247cc12f11ef 0x9247dc15101fe 0x135247ec1270256 0xee4267c4cf0c66)) (q (w 0x45c1ce84b689ab 0x240631c862711ff 0x8da37fc7830dfd 0x12d219dc33b0686) (w 0x12242624903821e 0x241e3c6874a920b 0x1552484c6470ccd 0x69c0a5490b8d4a)))) (q (q (q (w 0x243e1aa8236921b 0x134a488c61d0ae5 0x193c4814913877a 0x24561df84ce9207) (w 0x48248bc3290d15 0x66c0bf49198dae 0x1edc08787c29237 0x247e36b8122923b)) (q (w 0x156a1cac3950965 0xa7415f492188fa 0x203c08788329247 0x1af635e86dc924b) (w 0x1b76414810f1149 0x100438687690e9d 0x17bc11b49278446 0x1b0438749298b8e))) (q (q (w 0x125425a470f8446 0x24b61a381869257 0x1b62497c19b0295 0x42440c46d98f12) (w 0x105248ec91d020e 0xfca498c5150a3a 0x1b7a499c3f1084a 0x21fc01246df8d82)) (q (w 0xd2c11b487f9012 0x20740dd88108697 0x6c40d7884e926b 0x24e624484ac926f) (w 0x88a49dc6710d15 0x69c2ac470d8e1a 0x24fe2738554927b 0x92496c1ab1259))))) (q (q (q (q (w 0x23f24a0c1310252 0x23f609787f310ce 0x190a478c93111e1 0x14741ca493189ca) (w 0x2516043814a9287 0x23c41d184e50a45 0xacc32184b7096a 0x23c60a181291282)) (q (w 0x20624a0c49509a1 0xba4407494785d2 0xca4168494985ca 0x25361cd85809297) (w 0xfd24a7c6790c85 0x14bc262495188ee 0x1004483877e92a7 0x83a4abc5e512ab))) (q (q (w 0x1a743334959839e 0x257630d891692b7 0x15324afc52f1296 0x1e2435a49618326) (w 0x25961d783d892c7 0x100400889630e99 0x259e3c4874c92c7 0x254a4b4c3850951)) (q (w 0x64c2a7496b8912 0x25be14e82d092db 0x61c0c082f506ad 0x1afe36086be92e3) (w 0x12ba360c2ab01c5 0x1734340497381ca 0x25de03583da92eb 0x25e6254861d0add)))) (q (q (q (w 0x190a4bdc66b12e9 0xe1c07a42ad855a 0x188415284a90956 0x1c1435886cd05a2) (w 0x91418183150446 0xca433584fd0d02 0x25fe0eb820e92fb 0x5324c0c4e90c85)) (q (w 0x25ba067c4ab019e 0x1874256414d8652 0x13fc07884aa9307 0x261e0cf836a930b) (w 0x19ac34085cd0c15 0x262e30d82d09313 0x26360eb85a30ae5 0x263e42883851091))) (q (q (w 0x183422485d90829 0x182a4c8c3790c26 0x199a125c6130496 0x17724c9c6930c4e) (w 0x7f24cac60b0496 0x19dc11b499784ca 0x266e22486129333 0x1a024cec5a30421)) (q (w 0x25d42be499f8cd6 0x268e187882a9343 0x1ad635b86b50021 0x12aa35bc6451341) (w 0x19142bd49a18c42 0x269e1c284ae934b 0x17724d0c9a1057d 0x26a630686130852)))))) (q (q (q (q (q (w 0xf724d5c1530305 0x46c16b49ad870a 0x253e24d894e935f 0x26c640b8385103d) (w 0x20c24d9c70f0f0d 0x1a024dac839070a 0x1aa440849b78842 0x26e633486808d53)) (q (w 0x20a24ddc4630a9d 0x1c2411149bd8d3a 0x12ac30c86808e13 0x270630d8680937f) (w 0x10024e1c6170add 0x554276474d8e9a 0x37c15949c58cea 0x271e30d868a81bf))) (q (q (w 0x424e4c4fb0951 0x12aa357c6b10d5e 0x13fc2a546b189fe 0x273608d84ca9397) (w 0x26f24e7c3530d35 0x172c4cc49bd92be 0x274633a869a9333 0x265a4acc9590b01)) (q (w 0x122426449978392 0x275627f87b893a7 0x9842f283251365 0xb524d9c6870d16) (w 0x75c4ce49d7853a 0x132431082d4933b 0x276e29784ca93b3 0x13224eec3a70b01)))) (q (q (q (w 0x5440b849df8c42 0x278e14a80c693c3 0x12ca4b0c46312c1 0x54407149e5874e) (w 0xabc4f4c10113cf 0xd3434d49eb8932 0x26f64de881093db 0x190a4f7c0810189)) (q (w 0x5540b849f18942 0x574070864293e7 0x7f411289a893eb 0x27d633d89f493ef) (w 0x26064fa84eb1301 0x6240c380df0336 0x8bc118826f04da 0xad403381c903fa))) (q (q (w 0x19942c6865305ca 0x46c1d789da81bf 0x20d40a6884c93eb 0x23c20a6c1ed13ea) (w 0x8bc0a683c3092a 0x72417282eb03fa 0x163403383790ca6 0x37c33282b50a7e)) (q (w 0x55433d89f0829b 0x49c0c282b31302 0x8bc137826d025e 0x724172814503fa) (w 0xbe432142b3856a 0x53415942f985f6 0x163403383790ca6 0x7f20a6c0df0cca))))) (q (q (q (q (w 0x37c0a68231025a 0x216a06fc0670392 0xace175814d861e 0x241c3b140df81be) (w 0x199629e858d8802 0x27b233dc08d13dd 0x9bc05948f18cee 0x260608d84c8920f)) (q (w 0x37a4f6c31b0f75 0x94c4be40df8d3a 0x7b4172894903fa 0x208c3ea80670392) (w 0x1aa417488171052 0x2502354c2e90d3a 0x1aa440c897d825e 0x37c32983bd05d2))) (q (q (w 0xbac4de881a8d53 0x37c0f6894905d2 0x7240fe40df8d52 0x26a24dec0670d53) (w 0x8c413286670c8a 0x37c17289bd044a 0x37e329858b0b1e 0xb944cb864513ed)) (q (w 0x26a60e488d90cce 0x264c13682e503f9 0x194c03381c91352 0x154a2c5c58f0b16) (w 0x1a9c45f458f8892 0x12da4c9c58b01be 0x1a744c949a9892a 0x187c2b8458b8b16)))) (q (q (q (w 0x142c47a4993857e 0x18324f7c0f1137b 0x612214c6130852 0x2a406449f18162) (w 0x27de28584aa93eb 0x8da4fcc09302e5 0x126c26649fb8be6 0x1cce3c6873293fb)) (q (w 0x164a4ffc24d02e5 0x11bc2ac4a018ac2 0x281628d855a9407 0x166a503c5130aa9) (w 0x54c17e4a09875e 0x282e2ef859085fb 0x2232506c15302e1 0x18c0fe4a0f8b4a))) (q (q (w 0x165a0fec26d05b6 0x43c25b42db80ba 0x284e2f386909423 0x284250ac65d0b35) (w 0x4250bc64f092a 0x195c2c946bf8d7e 0x169c32e85969433 0x1dc1f04a1b8ac2)) (q (w 0x287e0548186943b 0xd2a510c0a70191 0x1734308434b86a2 0x288e1e083f286a3) (w 0x5ca512c4830195 0x26643494a27807a 0x11f42d783f29453 0x28b633486429457))))))) (q (q (q (q (q (q (w 0x27da505c3af1415 0x15842c84a2f81e2 0x28ce01d84b69463 0x28aa51ac66b0d11) (w 0xc543dc4a2b8782 0x1a542f78998946f 0x21cc20a4a398d32 0x172c31b86750b36)) (q (w 0xc543e54a3b8d22 0x28fe18a87c0947b 0x1cd2520c3210d29 0x259e1c8840112ce) (w 0x179c478890f1471 0x18dc2c14a438cae 0x1a5c3178698948b 0xf412681e88d2f))) (q (q (w 0x9de22982768d33 0x241a473c03f11cd 0x7240fe490780be 0x1a660e3869883fb) (w 0xf3a2fbc5c70bed 0xde41e643cf86f2 0x158e1be8562879b 0x12821e5c3790795)) (q (w 0xddc1d444a186f6 0xeae1bb83aa8753 0x17721d6c3770759 0x71c0f445dd8b8a) (w 0x79e0e381e683d3 0x174a0f5c1c703d5 0x7040fa45d38b7a 0xa9e0e182a683eb)))) (q (q (q (w 0xe4a249c3730925 0xdbc1c8439386de 0xede1b883b68723 0xe3a1dac3710769) (w 0x16fc2f1438f86de 0x17962df85e48bc7 0x7722afc5c10abd 0x192c4a641dd837e)) (q (w 0x19ee0d6867a929b 0x28424eec64b13b9 0x8ac4c84a118c9e 0x9a6134826a9323) (w 0x42135c1bf0b09 0x1acc00845858d76 0x4635c80108d67 0x88a35cc7050445))) (q (q (w 0x1c2c11146bb8e0e 0x1c1638b82a68447 0xa9a383c719054d 0x1d2420042a78e36) (w 0x1c5e3a584008e17 0x100238cc74f0801 0x1d6c24944018ea2 0x124e3ae84928e37)) (q (w 0x157a3a4c7710abd 0x1dbc2af474b8eea 0x1d463b9855e8e9f 0x1c8a2afc76d0abd) (w 0x1e2c39e47238f16 0x1ae63c586b88e7b 0x157a385c78b0e15 0x1e34378455f8f16))))) (q (q (q (q (w 0x1c7e3c6871e8de3 0x1aea359c78d0d65 0x1e3438b46bb8f1a 0x1d3e3c6874e8e2f) (w 0x1bca367c7890d9d 0x1e2437e46f38f12 0x1cd63c487348dfb 0x1c123a0c7890e81)) (q (w 0x1e2438d47058f12 0x1d263c487488e37 0x1cda37ac7830de9 0x1e0c38a47378f06) (w 0x1d0e3c187428e2b 0x88a008c7830021 0x1da436242238f06 0x1b263b486c88d8b))) (q (q (w 0x1b82369c7690da5 0x1da437546e18ed2 0x1ce63b487388dd7 0x1d5a3a2c7690e89) (w 0x1da43b347578ed2 0x16163b485848eb7 0x1cb238cc7690e31 0x1cbc37c472d8e5e)) (q (w 0x1b8e39786e28df3 0x1b52381c72f0e05 0x1cbc37646d58e5e 0x1cbe43d80248ddb) (w 0x92205c40b0049 0xddc012437b86f6 0x1d763f1802486ef 0x923b3c8790049)))) (q (q (q (w 0xde4012436d86da 0xdf61be802486f3 0x92202c4050049 0x21bc01244118822) (w 0x1db642f80248ed3 0x923b7c8630049 0x220c0124771908e 0x1dd643380248ee7)) (q (w 0x923c1c82f0049 0x21ac012478990e6 0x1e3640a80248f17 0x923cec79d0049) (w 0x8c20a40258f7e 0x1efe3f384148047 0x105200cc0190829 0x20143df401f803e))) (q (q (w 0x1cbe402872e882b 0x1d722b1c1cd0ac5 0x200c3b3475d837a 0xdb63f2836c8ecf) (w 0x1d2a1bec1cd06f9 0x7143a8474b838a 0x157e0e2855e8ea3 0x1d223a7c1c50e9d)) (q (w 0x1fec3b44749838a 0x1db63f5876c8ed3 0x1dc23b7c7ef0edd 0x20343b947718fbe) (w 0x1dd63f987748ee7 0x1e223c1c7db0f05 0x1fdc3c547898ffe 0x1e363eb878c8f17)))))) (q (q (q (q (q (w 0x923c9c7930f39 0x75c4c940258f6a 0x1efe0eb85748f3b 0x222a3edc07f1455) (w 0xfd23efc5a50b42 0x21fa3f1c5b50736 0x235400c801f0046 0x11f41cf83f48fcf)) (q (w 0x11e430548158b6a 0xe1444a482f8baa 0xc543db48479192 0x12641bb485f861e) (w 0x207a431c4b31206 0x12e2433c8170b3e 0x185c340486b86fe 0x122c4b1486f8ae2))) (q (q (w 0x7b41074873891a 0xa2c11b4879839e 0x14ac49d428b8522 0x21ee15482fc8523) (w 0x220e0e081bf041d 0x24ee24e813701c5 0x258e07f81510556 0xb4a4c9c421095d)) (q (w 0x159c3114a2b854a 0x292607284ac948f 0x152a525c4f10951 0x293e2788a4d8a56) (w 0xcda528c1f5041d 0x210a199c333043e 0x152a19bc33f068e 0x13d45264a5389de)))) (q (q (q (w 0x293608a84b489eb 0x1dc252ac3b911d1 0x295e00c801f0046 0x1dca52cc1f305a9) (w 0x296e46c8019003e 0x297604680830195 0x12aa03ec07d1441 0xd1c1b54a2189de)) (q (w 0x298609e891494bf 0x1ca238ec71d063d 0x298e17783350446 0x2996216803f0755) (w 0x193c08a81730972 0x29a62e1868094cf 0x23fa535c2a30c45 0x4f443f48ff8c9e))) (q (q (w 0x9643444a6d826e 0xdbc2544a6f84ae 0x9643464a7186e6 0x67c52f4a7384ae) (w 0x4fc2694a758d46 0x73c1084a778cc2 0x9544c58a6e94f3 0x1a8c52f498b84ae)) (q (w 0xa2435c871094bf 0x29ee01885748e23 0x13323a9c70b0ea5 0x15c253ec65d077a) (w 0x95c1684a7f8b82 0x29a62de8a689503 0x842541c7050c45 0x25e2542c1c1037e))))) (q (q (q (q (w 0x183a543c5cf0716 0x270c3404a898b5e 0x15ca4e1c5cf0832 0xbc419a4a8b8062) (w 0x2a362f3861285e3 0x15d253dc1d914f5 0xb72547c41f0846 0x16fc3434a91827e)) (q (w 0x19cc3454a938b86 0x179c34b4a95864a 0x16bc240860e952f 0x2a6e1de85909533) (w 0x15d254ec5e70b5e 0x10f43434a9f8ba2 0x29fa550c5310a9a 0x11641ef4a7f8b7a))) (q (q (w 0x2a9602283769547 0x842553c67f0ae9 0x7c3b44aa9805e 0x1a6a555c0190046) (w 0x12544894aad8bce 0x19642f38598955f 0x2a960e38aa49563 0x25e252bc85714ad)) (q (w 0x133a559c419083a 0x14c43454ab5875e 0x16f42e0856e956f 0x2aee33986889573) (w 0x2af625b842b0a45 0x2afe0558473018d 0x11cc2f483c308a9 0x4f43b44ac18156)))) (q (q (q (w 0x2b1601183789587 0x2b1e20c841d11c5 0x67c51c829306d5 0x174a564c6a3068e) (w 0x914565c7190ef6 0x2b3e3c385e4959b 0x120452e807d0ed1 0x7c354407d833a)) (q (w 0x9f4141870c94bb 0x2b4e195836095a3 0x2b562f581f70b25 0x8c00c801f0ee9) (w 0x1ca419c4ad7915e 0x135c31e85908673 0x2b662d783bd0bce 0xd8256dc45d0a9d))) (q (q (w 0x18dc34d4add864e 0x2b642c881fd15bf 0xef432e85e71562 0xefc0a084d29563) (w 0x125447441418cc2 0x121c25448e9877e 0x249a570c38509a2 0x58c2704ae3952a)) (q (w 0x2b9624584a882c7 0x28e24aec95d05a5 0x28a2573c6a3067a 0x1a8c149828d067a) (w 0x28a63c285e4867b 0x1a02558c5af1561 0x6a41b54ae9883a 0x179c21441a9852e)))))))) (q (q (q (q (q (q (q (w 0x179c19e8aeb8b5e 0x125453e4aed8d46 0x16bc1de83f295df 0x11ac23b87e695e3) (w 0x12dc21583aa95e7 0x540818af5896a 0x148c0ce80c495ef 0x2be620680ab08e6)) (q (w 0x2a7a57dc32911b9 0x14142a54a9f83a6 0x1a4431b859295fb 0x2bfe2d6869d0bce) (w 0x37c34886370b21 0x1a742d68aff0bce 0x14c4295871895ff 0x2c0e13e8adc9603))) (q (q (w 0x2c16298852b0e99 0x292a583c4590a99 0xa8c1684a4b8916 0x2b6e27d8ada9613) (w 0x296e46c802314b5 0x152a585c68911ad 0x113c34d4b0d89fa 0x1186230854e961f)) (q (w 0xa36149828d046d 0x171c2e5869111b1 0x2c4e1d784d69623 0x45e08a81170049) (w 0x2b161dc83bf1589 0x1a0258ac49511fd 0x5540b64b178cda 0x2c6e1de84ce9633)))) (q (q (q (w 0x257208bc103022d 0x9c4354495d8652 0x252a138c5970b22 0x158a58ec1c10386) (w 0xec1f545638b92 0x40c25b4b1f87e6 0x2c8e24e837a9643 0x1a4a592c66b0d0d)) (q (w 0xa3c4cc8237069a 0x2540b94b27852a 0x2c9e59386129653 0x12a24adc65112b5) (w 0x173c2b74b2b8ad6 0x29c44304b2d8706 0xe4439c877a965f 0x9140188b318ba6))) (q (q (w 0x15ac5724b338956 0x173c1c588e2966b 0xdbc1ec885c8717 0xd40634b3786e2) (w 0x4dc3b440358192 0x179c2d785909673 0x2a7632c8a9c9677 0x1a0c2c8858b0b25)) (q (w 0x113c1e6458b8ca2 0x149c2038520967b 0x149e0c889ca8a43 0x2ca59fc4690ab1) (w 0x9ce0c1818104e6 0x191c25b4b41881a 0x2d1635085549687 0xcf632b85e70679))))) (q (q (q (q (w 0x15fa5a3c12f09a1 0x16c16d4b498b9a 0x2d2e2ea857e85b7 0xdea5a6c5d50c29) (w 0x1cc41c84b4f80fe 0x24c0654b518d5e 0x2d5624b84b896a7 0x2d5e2eb81e10af9)) (q (w 0x37e2c880df0b25 0x10025acc5610af9 0x2d7622c8b5b8daa 0x26962d485611349) (w 0x194c2d4856101bd 0x2d861cd84b096bf 0x2d8e27985290a95 0x12aa5b2c47d0ab1))) (q (q (w 0xb425b3c4d909ba 0x22025b4c1c10386 0x15543528b6b8cd6 0x2dbe335862296db) (w 0xf6a5b8c4fd14e1 0x1a9c2a843db88ae 0x2dd606d836c96e7 0x1ef25bbc5ad10e1)) (q (w 0x2dee0aa8b798636 0x191c5becb7110c1 0x2e065b8886896ff 0x29c25c1c3150f79) (w 0x4345ba4b858a16 0x1a442f3887096eb 0xdcc311866b1102 0xb9c4094b8786ea)))) (q (q (q (w 0x11f42a84b7b96f6 0x2e2e1cd885c9713 0x155a5c6c30d0f79 0x21440a4b8f8906) (w 0x2e4623e8552902b 0x2e0a5c9cb8510c1 0x5545c14b958362 0x2ab25bdcb7b108a)) (q (w 0x22044388b978cae 0x188c33483290642 0xdcc1b884c90596 0xeec2c84b9986ea) (w 0x2e7632b85f11737 0x641aa80b1030d 0x5cc04c809b046e 0x54c0cd815106da))) (q (q (w 0x13fc440811b0f7a 0x2cbc4a984c909de 0xdc4430893901ca 0xdbc1b988770fca) (w 0x2e862d08572973f 0x254a509c6571425 0x2cda5d1c37306e2 0x52a5d2c85d0b4a)) (q (w 0x5441b68ba78102 0x6440c987bd0f36 0x625d4cb750316 0x30c06580ab08f6) (w 0xa1c3cd8081011a 0xdb40cd827b10ee 0xd8418a87bd02a2 0x2e7c264811b1752)))))) (q (q (q (q (q (w 0x2dec1b983711732 0x1c225ccc845105a 0x23cc17f81230db2 0x3c00588750fc2) (w 0xa6c55282c4801f 0x188c3278a1712c6 0x204c430891d0f7a 0x3c5b883150cd6)) (q (w 0x21941ba83731316 0x23e2007c361047a 0x2dc443086d9892a 0x219400787e19102) (w 0x21d60828ba6801f 0x1ef43cd815106da 0x4bc0c581910326 0x3c19487e0973f))) (q (q (w 0x21944228869173e 0x1f8614e8622801f 0x3a5cfc37506e6 0x3e41688691732) (w 0x2e6625a8625168d 0x154a5d4c49516ea 0x1ac1ed4bab88de 0x69c097814b0aa6)) (q (w 0x292442e836f06e2 0x2ea4430836f06e6 0x154c23a801887b7 0x154a26ac12f09aa) (w 0x13541b64ba988d2 0x197454d44d590ee 0x2eb623a85529537 0x21dc5d484d50046)))) (q (q (q (w 0x13221edc1a707b6 0x218226ac37306e2 0x52c072810d1272 0x52a5d7c36f010a) (w 0xdc449c80e512ee 0xec0a5497786de 0x25dc4308b750966 0x2ebc42e855308ae)) (q (w 0x2ebe2d283dc92ef 0x2ec61b7837100d6 0x69c26a811b12ed 0x2dec00783db10ca) (w 0x2e4c43182ec87b7 0xdb406d81510f7a 0xf6e33187e507b6 0xdb24bbc5ed0d2d))) (q (q (w 0x2e4e23780230032 0x2e0a5d9c6a11279 0x211400783db0a32 0x21842778a70801f) (w 0x3e1ed800f14e3 0x52c0428bb110b9 0x2eba1edc36d034a 0x134a5d7c36f06e2)) (q (w 0x1b645b54bb58cba 0x204c14e83750c46 0x75c5d04b6b86e6 0x2eba5d0c37506de) (w 0xb9c5b54bb780ee 0x2dae007882d14e2 0x2e2a5dcc24f03cd 0x38403584b7175e))))) (q (q (q (q (w 0x192c0d283db0296 0x2e84264886d0236 0x204c5ba837306e2 0x2dac4328b8b85ce) (w 0x21b2538c00f14e2 0x125425a864b1742 0x204c5ba8b8b10ca 0x13244324b6b85ce)) (q (w 0xdcc1b8811b025e 0x3c40a887bc9717 0xdbc1b984ad07b6 0x244e32e891287b7) (w 0xb9c4098b8b07b5 0x3c5388b6b10c2 0xdcc5b588611492 0x3e538800f06de))) (q (q (w 0x12da1edc4791725 0x11f458f4a718736 0x2df44344b6b877a 0x2e4e33486229717) (w 0x2e8606d811306d9 0xdcc1b889810295 0x2ebe17488129303 0x256a5ddc1a31289)) (q (w 0x2e7c5d74bbd8b6e 0x2efe3298666975f 0x2f0625a842b096d 0x1e6a55ecabd0969) (w 0x214040885d1376 0x220434e86949787 0xba44098b9f0cd6 0x18e4070815d05ea)))) (q (q (q (w 0x191c5ba8abd0c66 0x2f0c0c9879a96eb 0x5e434a4bc38102 0x2e7c33588810d3a) (w 0x66c0a582e91026 0x21f41b68ba11786 0x20b431c8633001e 0x12cc01d8980978b)) (q (w 0x21140cd8bc509de 0x2e8424a886505d6 0x2606007887d06da 0x2174174898d1025) (w 0x12dc1d3839d10da 0x191c1ba836f1302 0xdb45d0800f10fa 0x3c43e8b7510d2))) (q (q (w 0x2dd40a8882d16f6 0x3c43e8b7b105a 0xa1c1b049819716 0xef42d8893296eb) (w 0x2e861cc89509717 0x24f41edc87707b5 0xbec17a8694978b 0x2f1634f8bc485f7)) (q (w 0x2e7a5d7c66b175d 0x13544324bc78cd6 0x2f145d788809793 0x3c43e8b7b105a) (w 0x16b4333400f9302 0x16a45df49818ca6 0x2dee28b84b28b53 0x13425d7c5b30ccd))))))) (q (q (q (q (q (q (w 0x7a5dfc4cd00ca 0xf142674bc588de 0x1a9c4344bcb827a 0x2f3e1758844979b) (w 0x135a5e8c063099d 0x1a9c3334bd3827a 0x2efa5ebc65517ab 0x2f5a5ecc63d0caa)) (q (w 0x165c03184d30c56 0x2df25edc6550792 0x21a432a84d3092a 0x2f642cb806317b6) (w 0x3c5bb88710792 0x18c2694bd98caa 0x2f7623c855a97b7 0x2f125efc1b10aa9))) (q (q (w 0x6842aa85590a36 0xbec00d887702ba 0x155217dc6530d3e 0x13ac273869502ea) (w 0x3c34f865305f6 0xbee3298afe82eb 0x2f320bac17510d2 0x2f7a275c8811746)) (q (w 0x2e1425487bd09de 0x191c430896b10d2 0x220427585ad0cce 0xdbc1b9837102ea) (w 0x5d63298bd910ca 0x2632275c5e70b15 0x61a2c5c37506de 0x256a34fc1a70256)))) (q (q (q (w 0xe6c2bd4aff96fe 0x5d60ba887096ff 0x243a5c2c52f15f5 0x61c064824905ea) (w 0x1e6c0d180a7018a 0xf7422b846300d6 0x21dc3f28371166e 0x243e2d2885d06de)) (q (w 0x43c0848b8d1025 0x29c63258a709747 0xdbc1b98a490295 0xda61b4814a9493) (w 0xf145e084e7003d 0x133c087864f1206 0x21dc3358b9f1026 0x22025e2c4950262))) (q (q (w 0x3c5be8bc50db2 0x243c42e4b7d905a 0x204a487c12b00fe 0x52c087810916f2) (w 0x2e0c4224bc58256 0x2f145e6c1a50336 0x254c440890f10c2 0x21945b8837306e2)) (q (w 0x5d443e800f16fa 0x2df61e083f0921f 0x2f663178639177d 0x24e45d1cba310c1) (w 0x2984432836f01ca 0x2f84095814a97c3 0x243c43481a700fe 0x4c45e44be1801e))))) (q (q (q (q (w 0x29245d14bc98236 0x29265e48bb10296 0x21a45f0885d034e 0x3c0ba887d121e) (w 0x21840848b789747 0x39417384ad1026 0x2f241b783730296 0x2f125d8cbb10376)) (q (w 0x2ec442e807f0376 0x24f4234801e978b 0x1a9449f890b0a36 0x220249ec1bb10ee) (w 0x204c49e893f978e 0x24f65d8885d05ce 0x4ac0a582e70231 0x217403f8bc5127a))) (q (q (w 0x4c00d81bb1762 0x13bc28c8b2e8233 0x2e8c08c8844927b 0x5d443e890f10d2) (w 0xf6a007c82d001e 0x40c4314119803e 0x29240f28aa50752 0x180c42e857d0af6)) (q (w 0x1f942a9847d08f2 0x19342aa86ab108a 0x43c1cd84b282eb 0x5d60d3817487b7) (w 0x1aac4228b950aa5 0x2cda301c47d1712 0x243e0d3855308ae 0x5d60ba856110e1)))) (q (q (q (w 0x5d45cac5a710e1 0xaac24e80e282eb 0x12d25d1c12901f6 0x167c4874bb18932) (w 0x5d4436860310ba 0x11bc43b811882eb 0x2e0a301c4270233 0x180c2ac490f927a)) (q (w 0x21143558b2f0a22 0x5d427781a7121e 0x243e08d814a82eb 0x52a49ec49914e1) (w 0x2f1608d8b8380d6 0x2f2623c851b0aa5 0x154c22b847d1749 0x13bc07887bd0362))) (q (q (w 0xdbc1b98b2f095a 0x2cbe0ba88611026 0x3c5cf866909d9 0x14642a98119092e) (w 0x5d440981a11792 0x2db25d2cb2f105a 0xc344224b6d8376 0x2e943de8b9f16da)) (q (w 0x1ef641681751026 0x69c30186a10ab1 0x1ef4288866b1102 0x204c4168b2f173e) (w 0xef42cc417582ea 0x6ec2ac46038cba 0x2cbe0d085528f7b 0x2de25b6c32905a5)))))) (q (q (q (q (q (w 0x256c49f4b798a26 0x6c45c68844974b 0x204c0ba887d05d6 0x5d443e855905d2) (w 0x2e360ba887d0d4e 0x2f525dfc49b177d 0x5d443e8b370b3a 0x2e3423e8b8d08ae)) (q (w 0x2f263298870966f 0x204a5eac17510fa 0x18ac32484ed16f2 0x4645ea8b370c4e) (w 0x2e340ba887d001e 0x244a08ccb8d08f2 0x2f442cb4175893a 0x16c41de865504e2))) (q (q (w 0x2cde5d2882c8b63 0x220249fc69d127d 0x2cdc3158bc711f2 0x16dc41682e91026) (w 0x2bfc5c28880966f 0x21942db811910d2 0x2bfe5e7882d166e 0x2cde32381091255)) (q (w 0x20b4174893f1025 0x19142c5886c927f 0x24fc17488130cce 0x2f2457f885d16ee) (w 0x24fe04a80ca8b17 0x4645c04aff88f6 0x2de6235861296ef 0xfca5c0c6cf0e41)))) (q (q (q (w 0x4a41b64b8d8776 0xc3c4224ba58262 0x19a414e8b870d46 0x19ac44088710cae) (w 0x2112416c82d173e 0x21741b682e71492 0x162c43e8a71074e 0x3c5d18495021e)) (q (w 0x4bc0a54a49942e 0xeac03f836c970f 0x2e1e5248b870076 0x2e1a5cfc07f0295) (w 0x2f0450b800f1746 0x2e1e087864f092a 0x23fc5d2891506d9 0x68c3cd846310ba))) (q (q (w 0x2e8c5c3818b0a9e 0x464434800f092a 0xdb424c86c091ff 0xd1c02b88451786) (w 0x2f340c181810296 0x254c26a88810236 0xdcc1b888ff10ca 0x43c08c8869001e)) (q (w 0x29c5db879a91ff 0x204a48ac58b10fa 0x2e1e277882d11fe 0x13bc5c384a910c1) (w 0x21825c3c36f06e6 0x2dc442e886d07b6 0x46443485a50b42 0x162e5c3858b10fa))))) (q (q (q (q (w 0x24545d1c6a90b25 0x60432b85e70152 0x13544a9811b1102 0x21c4524856110ca) (w 0x2e5400783730346 0xdbc1ec84630f36 0x2e1c1ed885d06e2 0x12a2007c11910d2)) (q (w 0x23fc430411989fa 0xdbc2b7867f16ee 0x2184007886d06ea 0x204a007c58b16ee) (w 0x24aa007c00f105a 0x126c268456f821e 0x16045dc857a8b17 0x204a3cdc62b0c7a))) (q (q (w 0xb8c1708845061e 0x3f449e482d801e 0x217633082dc908b 0x183a436c6611281) (w 0x9340f34871884a 0x119c3ab870091ff 0x196c1a982dc922b 0x20e04183ec9257)) (q (w 0x7c00c80230edd 0xd3443d493d9142 0xa3c11b887b9332 0xf245914a49852a) (w 0x2c8e32e84cf09a2 0x2dde07c81050edd 0xf2a5c3c6570b21 0x2e562c985950cba)))) (q (q (q (w 0x108e21184d90801 0xab2557c65d155d 0x195c2cc42ad8cbe 0xcbc4934ba58bce) (w 0x1140f34bb7865a 0x2f0e0d58a5e9773 0x2f1e07580f30d7d 0x2f2624c81030d81)) (q (w 0x7a17ac2f502b9 0x27f2234c46908ea 0x4ac4974bcd8cb2 0xbd617a8180979f) (w 0xcb421e870f159d 0x2f463458687065e 0x29625eac133099d 0x1c342c28a59823e))) (q (q (w 0xb5402a84c897c3 0x10e41da4be3823e 0x2f9e29788de97cb 0x1eca5f4c30f0fa9) (w 0x12243114beb8636 0x2bf60c88afc97db 0x28025f7c47d0c1d 0xef450d4a0183ee)) (q (w 0x2fce2b08a9c97e3 0x135a5fac42107b1 0x2fb25fbc69b0c72 0x1a1a5f6c1c50386) (w 0x23d25fcc66b0a5e 0x2e4c34d4bfb89fa 0x2e4e0e281c30982 0x2da42d2835b1105))))))))) (q (q (q (q (q (q (q (q (w 0xb843ec82e9100e 0x1304529890297fb 0x2fb431187ed090e 0x70c0e082d5038a) (w 0x152a529c2e10fb2 0x1ff2529ca530cfa 0xb545298b930bce 0x2c7440581c30382)) (q (w 0xb843ec8b690642 0x1e440838bba94a7 0x294c0c881930f66 0xb5408d8bfd0fd2) (w 0xb843ec81c10386 0x294c32b87fc94a7 0xb843ec8b1d1016 0x1a8454b87fc94a7))) (q (q (w 0x2c745b4880b0642 0x1fd45c9c2e10fb2 0x10ec29e4a5394a6 0x122c1ae854b0a9e) (w 0x13f455686690c46 0x1b6436f87ed0ed6 0x2da440583210246 0x7043fa8b1d05aa)) (q (w 0x71400680090386 0x1ff432e82e10fb2 0x842004ca530fe2 0x2e4c00447f580d6) (w 0x125428c89028013 0x2417387dc94a7 0x16542248b948013 0xf4e1e98548955b)))) (q (q (q (w 0x243ea810917d5 0x15c42e7838e963b 0x7140df80050ae6 0x16841758806871f) (w 0x3dc3688737071e 0xc3c18d87dd057e 0x6fc00680050386 0x29c43fc80090faa)) (q (w 0xe3e3f68b1d0fd2 0x113e2c9844f0795 0x2a1444180770511 0x86417588070b4a) (w 0x1f6210cc7dd043a 0x1c5410c473785c6 0xafc18d80f70da2 0x34002838f061e))) (q (q (w 0x1f543118487037e 0x8660e181c50012 0x2de21c7c00917d1 0xc3c3ee47158bda) (w 0x1c8c19a8b688fdb 0x3dc17186cd0fb2 0x140e182bf0636 0x88410e81bf001a)) (q (w 0x1f7433580090faa 0x1ff2002c219071e 0xbac3f6400d867a 0x29d210cc0090faa) (w 0x1f743d9880b001a 0x2fb41c78a2f0cd6 0x243ea8801037a 0x1f72002c0050912))))) (q (q (q (q (w 0x12aa10ec38f05c6 0x18e425c422189fa 0x1fb632f8a008e47 0xfc2275c5ad09d5) (w 0x5d2500c39f010a 0x4c426741758252 0xef450081750eba 0x1f623aec0050fe2)) (q (w 0x70408d813305aa 0x280600287f10386 0x183430a844b0bed 0x1fe43ae87e8963b) (w 0x86440385a10b4a 0xd6c4c387dc8ebb 0x15621adc32104f6 0x1fa23fcc1b90906))) (q (q (w 0x220c2d287fd1226 0x8743ec8b6906b6 0x121c18d87b3025e 0x7140e1866b0c46) (w 0x86440380050fe2 0xdaa002c0090faa 0x6f45b48321001a 0x202c1c787dd1002)) (q (w 0xe3c3ee8737000a 0x140d78bea800b 0xe3c3ee80090faa 0x16743ae87fc800b) (w 0x1ecc0d68790801b 0x52c3ee830d050e 0x7041078a0106d2 0xafc0728a8500d6)))) (q (q (q (w 0x243ea81c3000a 0x1d42002c00d037e 0xdd43a4400986ea 0x6f61ba874a801b) (w 0x1d3a0dfc3750abd 0x193c2b741c186ea 0x37e32980de8387 0x108a0e2c64b16c1)) (q (w 0x196456c42198b7a 0xd6e3278af6843b 0x218a1b4c5070715 0x195c5764375821e) (w 0xe3e2018af88717 0x108e2ca86310b31 0xe2a1adc49906b5 0x141c543438b8812))) (q (q (w 0x15be20d8ab28abf 0x2b1a2cac41b1385 0x168446045998a0e 0x1d260eb89228e6f) (w 0x1d2e27884fb0801 0x188a3a7c13f1055 0xb2c35f8751837a 0x131c46e83b3023a)) (q (w 0x14163800f098a 0x12241c283870ebb 0xafa3c8c4890952 0x12244b447b383b6) (w 0x1f660028b508fab 0x2c223eec6a1171d 0x15dc1d547e985de 0x21aa2bbcbc1008a)))))) (q (q (q (q (q (w 0x1fc626283d9090e 0xfc23fec8c51555 0x4a43b948018b5e 0x1d8c29c48078262) (w 0x66c0ae480b8e2e 0x12a2431c1870312 0x1f64435c40109ee 0xb52441c0050d7e)) (q (w 0x12a24c3c11d054a 0x3d24e1c507136e 0x280600286af0d9a 0xec4482843b07bd) (w 0x8ee11d81dc920b 0x772542c28508cd 0x63c2a74a878dde 0x2ace28284631557))) (q (q (w 0x1e2a563c5f30d35 0x27ea56cc12b024e 0x27ee32b859b0b8e 0x7c00c80230f25) (w 0x47c5004aed8f5a 0x196426b4af7823a 0x2d4623c8a0495f3 0x27c2249c4dd0925)) (q (w 0x14409144dd86aa 0x133a091c2d305a2 0x27f24f8c05900ba 0x20a5b0c65d077a) (w 0x14cc3434083873a 0x23bc3444b698ce2 0x2e3e3a383b496f3 0x249a510ca210aa5)))) (q (q (q (w 0x2e4e00285330a6a 0x12e25f4c59f07b1 0x152a5f5c6290c7a 0x26ca5f6c54d0836) (w 0x1435749b3800a 0x4600280108d5f 0x21ca359c0050d65 0x1435f4873800a)) (q (w 0x1ad600286b48d7f 0x1c322c2c0050b09 0x14387470d800a 0x1c2600287088e1f) (w 0x1aea35cc0050d71 0x1411146bb800a 0x2b8e0028ae28447 0x2b42493c005124d))) (q (q (w 0x143884ad1800a 0x298e0028a628e23 0x2eda5e8c00517a1 0x145e34bb7800a) (w 0x160028be0978f 0x25325f0c459124d 0x16143864bfd8b6a 0x179435a878097ff)) (q (w 0x254c22083b31803 0x93c123860e9807 0x301e35786c2980b 0x8c00c801f0f15) (w 0x1afc2004c099176 0x1342606c4391817 0x4e624e86610272 0x156a607c1d7057d))))) (q (q (q (q (w 0x9440b9455b8376 0x4c44f8814a9823 0x21b6099886c93e3 0x1d7e385875f0a1d) (w 0x304e59183cd099d 0x249c51a825d12dd 0xc1c28384f7176e 0xec42624c158632)) (q (w 0x2f1c0de4c178a6a 0x1acc48c4c198766 0xce611183389233 0x1d3260dc0cd1401) (w 0x179260ec52d0a52 0xe046054c1f84b2 0x12a407780e91843 0xecc1d88489137a))) (q (q (w 0xe7408684b29847 0x309e0f68a08984b 0x17142e3847d0c15 0x192c2d58b7e9853) (w 0x23725bfc5c90b8a 0x1741e54c2b8a5e 0x30be2d38592985b 0x1642618c1d70429)) (q (w 0x171c619c59300ce 0x1d041da4c358b92 0xf245e94c378e9a 0x19ac297879097a7) (w 0x47408f8c0a8f23 0x30ee28f81729873 0x83c0eb82e71049 0x195c3494c3d84f6)))) (q (q (q (w 0x31061d78422987f 0x2b3a621c6bf171d 0x10c1d44acf8e1e 0x311e54d8890988b) (w 0x22443fe80771861 0x10242ce85af0b4e 0x15f2618c413081e 0x75c2c988c50c4a)) (q (w 0x84c10a81ed039e 0x9ec2d280771893 0x235414b8aed0b8a 0x104c2e488cd05d6) (w 0x312e2e38409081e 0x17242e285c71891 0x15f45dc857a9893 0x17242e2822b1773))) (q (q (w 0xf8c1b3860a989b 0x2282627c5c50b8e 0x30a460484b712d6 0x248c0728c4f06ce) (w 0x102420784130402 0x312c4488a9b115e 0xebc46685c70b92 0x236462687fd187a)) (q (w 0x18cc32f8657107e 0xad42c984230c4a 0x103c20985c91892 0x9ec46685c70812) (w 0x30d417186a886cf 0x23142be86251853 0x7b410781cf03ae 0x1714118827b06ce))))))) (q (q (q (q (q (q (w 0x164a1b3c5c9119a 0x231462686251852 0xad411883670b42 0x172446682eb11aa) (w 0x124431143678b8e 0x30f600686229853 0x9ec14b8c3115d9 0x2334209840f0812)) (q (w 0x474263436786ce 0x30c603b821295db 0x312607d810b0e5d 0x6c032806110c5) (w 0x18c02f88629897 0xd9c4124c4f8036 0x14942aa436785ce 0x314e1c288c498a3))) (q (q (w 0x22ec35384830c15 0x17242e285c701be 0x315e187882498ab 0xb841b38c5990ae) (w 0x8c461a86a918b7 0x31762e385c90b26 0x2884254803115ed 0x1464450848913a6)) (q (w 0xc3c2a987cf09de 0xca41b0818b062a 0x197c32e883f115e 0x9ec43b83af18ba) (w 0x182c35088d910ae 0xa642e385c50906 0x3176118822b06ce 0x317e1b0818b12e1)))) (q (q (q (w 0x1aa4194806300be 0x1644211865f107e 0x236442b827b0b92 0x1714241860b0d42) (w 0x8ac1b382990b8e 0x1844b84c618462 0x31746304c6380ca 0x171c2e589ce98bb)) (q (w 0x6240ce815c939f 0x18c02f81870313 0x197c1ab86a90036 0x171c2c88423170e) (w 0xa642e48413046a 0x31861b382310456 0x194030818918c5 0x8d41ab84130036))) (q (q (w 0x36c1bc41898462 0x60c5dd80438086 0x21c1fa89db0236 0x6245ca84810346) (w 0x20142e3895f03da 0x317445d85c9081e 0xebc42b822b0532 0xd5c41f88d918c2)) (q (w 0x36e1b38231046a 0x22bc32e83c91745 0x172411885c701b6 0x192c62240db98c2) (w 0x75c4628c4d0afe 0x68c0a582e1104a 0x83c03581cf0266 0xef444885a50426))))) (q (q (q (q (w 0x235413d85c50812 0x8c4115829918aa 0x164c0f68c6106ce 0x171c2e480db0cbe) (w 0x10c16c81828313 0x4b40d183f51776 0xa642408805010e 0xf2c11883670456)) (q (w 0x197c2c98c350312 0x172420785c701b6 0x195c4e7404398c2 0x41407c837881b7) (w 0x1f3a0c4c1ad0296 0x36c354495f862a 0x10c32b8593186a 0x10e11885c90b8e))) (q (q (w 0x36e1b3831510ad 0x302a4edc9190991 0x33420d84d90876 0x12a426284c907b2) (w 0x16ec2448385095a 0x14243a64ba390ee 0x16ec35a8a0109f2 0xca446c4c4590ee)) (q (w 0xa940f682d313f6 0x20141158987023a 0x3112626c5c9046a 0x12a41d88c4d061e) (w 0xe142448ba3095a 0x52a5d1c07500de 0x1f3c0d68c45820e 0xd9c115829901b6)))) (q (q (q (w 0x18c0eb88250462 0x166c0f686a9041e 0x1ac5d188af0cba 0x167413d85c90b8e) (w 0x20fc42b85af1122 0x10c2d388c518b6 0xb125d1c23106ce 0x189431a84ad01ca)) (q (w 0x15bc2cd882510e6 0x73c0ec81d70872 0xf741f081ed03e6 0x171c5d18213042a) (w 0x9ec43b85c90b76 0xe1462d883f0b3a 0x169c46285af1122 0x2db45884ba38086))) (q (q (w 0x36c5008c1b054a 0x215c3038877095a 0xf7403780750b12 0xebc62d883f070a) (w 0xd9c2d388c51746 0x10c2ce85af1122 0x11643fc88ba81b7 0x1bc43b85bb10e6)) (q (w 0xc3c06d458980ea 0xf741ec856f0b12 0xa641c28ba3075e 0x16bc44886070b3a) (w 0x10c2d388c510ae 0x36e11883670456 0x171c2e586570d21 0x22ba14cc0430c0e)))))) (q (q (q (q (q (w 0x155a2c4c52f12fa 0x19742c44b6d8a32 0x2db445d852f115e 0xca446e83610316) (w 0xc543e7829911b2 0x316c41f80db1142 0x9ec02186070c12 0xb42021c36710ae)) (q (w 0x195c34d40db938e 0x172c190832911b2 0x115c4b642998b8e 0xca434d88d886cf) (w 0x16262e385cb0642 0x182611f82450ae1 0x1624194865911b1 0xbfc185870e96db))) (q (q (w 0x313635388ba9747 0x15f262ac08707e5 0x19845a34c5b8c96 0x3186189892698bb) (w 0x1acc48f4c658606 0x2332633c2a5123f 0x1a8430540438086 0x301e603807898d3)) (q (w 0x1a02635c0f90e5d 0x133a636c66d09ee 0x62c1b04c6f825e 0x3ac48c4c7198c6) (w 0x22442da88c498e7 0x2f6e0338bda98eb 0x183263bc70f0f0d 0x31e602185c50b8e)))) (q (q (q (w 0x17242e380df1199 0x1522626cc79189a 0x12242544c798a5e 0x7641c4857298f7) (w 0x31342d688cc98fb 0x31fe2798548989b 0xe14640c4f715c9 0x321635c87769907)) (q (w 0x321e0e982830429 0x27a23a9c75308cd 0x27a624c82af026a 0x32260ec838d0ae5) (w 0x2312645c5070d01 0x7cc35a4b7f96fe 0x19cc4934c8d8e12 0x19b426c8680991f))) (q (q (w 0x273e32d89ce9923 0x2332649c52f11b2 0xc943864c958cba 0x2dfc4484c978656) (w 0x25564aa8c1e96ff 0x84c08f802b0d69 0xb5c64cc987041e 0x1dfc2f28c1f04ba)) (q (w 0x21dc2dd874d0e2e 0x327624489c29937 0x183c39785a706b5 0x2cc24180870102) (w 0x171c087814b00ae 0x10c2e2840f0462 0x327e0d3823112e2 0x7bc0f980271801))))) (q (q (q (q (w 0xb4c16b872f054a 0x327c08d81270256 0x233464d8c9d1142 0x1a24222868310ee) (w 0xca457d85330cd6 0x300642b82e1107e 0x23340a580811645 0x133c6318c490166)) (q (w 0x201409781a712e2 0xb84341840f0462 0xf72600cc01115e 0x3002624c5a718a6) (w 0x27c0b94c0185ce 0x318e32f82dc98a7 0x316645d8c0118b1 0x85264fc11313c9))) (q (q (w 0x1614035870d1316 0xaf407580f30296 0x328643b85bb01ca 0x9ac29a811d11bd) (w 0x23d449c8033182a 0xc6443b85bb1246 0xa742448be3060e 0xb4c12d82d4982b)) (q (w 0x32842c2811b0e1a 0x2f8c60a80eb01e6 0xa7443b85bb0912 0x2f3a60ac3070632) (w 0x239c3978ca380f6 0x5c40b98151007e 0x8ac28c81090966 0x239c60a88a091cf)))) (q (q (q (w 0x20940dd831b0f9e 0x239e171883f1802 0x32840a581f30fe9 0x23323fac0e5057a) (w 0x4bc40281051646 0xfa41f2857e982b 0x160c31584d09943 0x304c1e6803b0cba)) (q (w 0x73c0eb88c51942 0x17242e2840f100a 0x19744a04c13899e 0x328646688a11283) (w 0x52c60989230fea 0x20940978c1513e2 0xc1c18d87cf1802 0x20fc47388af0632))) (q (q (w 0x209462c81bb05c6 0x23323fac8bb1802 0x172c34888e78cae 0x164a600c6a10b8e) (w 0x8ac46689fb07d2 0x172411a88050b8e 0x30b42cd88cc87d3 0x172420785c707d2)) (q (w 0x300446c43e9897a 0x23523fac8bb0fea 0x2fba600cc4d0b4a 0x22ec02185c50b8e) (w 0x300444887f50b3a 0x64c3d647f58fea 0x1fd422b84810a9a 0x29c0a8872e9177)))))))) (q (q (q (q (q (q (q (w 0x60c3e787ad004e 0x6440c986b312e2 0x17945f6877f0316 0x7bc4a984411936) (w 0x36c472868d0522 0xca408d811f023a 0xb8441f835712ba 0x21dc11a823106b2)) (q (w 0x25763fa88d90a5e 0x25764ae82e710ad 0xc343e74bef98ae 0x312c2114c018336) (w 0x183c24080b3120e 0x8d411885c70b5e 0x10c2e28413081e 0x11044e68186920f))) (q (q (w 0x14bc46685e5120e 0x1c3c3c387f517f2 0x215c19081a50632 0x16ec4ae882517de) (w 0x241e46c832d065e 0x6544e6c07707bd 0x2f442f2854d0762 0x22443fa852f0b76)) (q (w 0x1c3c3758787120e 0x2fe418d83190e1a 0x16ec196832f0cd6 0x257441287f511b2) (w 0x2a3c2a4490797de 0x169c22e81d5118a 0x16bc4488c9b1806 0x4741d784410846)))) (q (q (q (w 0x7b40f78953119a 0x2394346829105a6 0x20fc14e890712de 0x14bc43b85c705c6) (w 0x257441287f511b2 0x273c483cbef10ae 0x239e473890692bb 0x17142e388bb1511)) (q (w 0x181406449cf8086 0xfa41e580611513 0x171c11589fb0b26 0x17242078235100a) (w 0x241c32b84bd0086 0x30d402f8a888457 0x8ae11586a900b6 0x10c1188657139e))) (q (q (w 0x16221f4c95d120e 0x16264ae883f11ce 0x241c34183e91621 0x1eb447388cd0336) (w 0xc543e787f50326 0x18441f488cc900b 0x153414384570f5a 0x17142e3880506c2)) (q (w 0x1f3c0cd87f50086 0x2a621f4c589062a 0x201602185c50b8e 0x257402182310456) (w 0x1eb44738691119a 0x241c2e385cb0326 0xc543e7819b0fea 0x165463a860e8457))))) (q (q (q (q (w 0x14042a7845708ba 0x8ac1b0827d124e 0x16241f4852d0a52 0x16ec2e383030626) (w 0x1fd402188770b8a 0xfa629489268457 0x2b72230c50108c1 0x8ac42b42818502)) (q (w 0x162629484008457 0xbb22ddc11f0d69 0x69452f45cb856a 0x8ac483804311cf) (w 0x48c00886da8457 0x164c1d78c48920f 0x7b4466865d0b36 0x8ac45785c90b8e))) (q (q (w 0xabe15789e692bb 0xe1c25749cf893a 0x2a2618d87ce93f7 0x22bc26783bd1199) (w 0x41c4af4a998456 0x8ac4b188ae95bb 0x25a41c289109623 0x2f461e488cc9223)) (q (w 0x2fbe11588af09ae 0xe1c5008c1b1455 0x1bc5004c038952 0x25a44d383dd091a) (w 0x135c46283af070a 0x21dc312862b0c9a 0x304e412822b115e 0x305611584d1115d)))) (q (q (q (w 0xb144b481e51189 0x1832462c641090e 0xb1435681e50b72 0x305431a86590cba) (w 0x171c0138c13118a 0x2a6444880430b8a 0x14fc11588af15ba 0x215c626882509fa)) (q (w 0x12aa2dcc15f0fea 0x2fba462c8771806 0x1244628487192a 0x57c58885b90e5e) (w 0x22bc5b68a991122 0xb8441f84fd0456 0x257c3fa8857104a 0x23461d45b990ae))) (q (q (w 0x1cbc0598105118b 0x104c20784090462 0x54425180b38a7e 0xc8460081870306) (w 0x190426b42318fea 0x8d46278c4b10ba 0x8ac45786610826 0x215c1908231081f)) (q (w 0x21760828c6a8463 0x1cba4afc19316e9 0x102442e89cf118a 0x22bc3fa853f0826) (w 0x1a2204c19b0456 0x29c20782d917a2 0x22bc251840900f6 0x8c44af87ad0456)))))) (q (q (q (q (q (w 0xbb43fa88570b72 0x16e415a830d0f9e 0xb9c118cc4d10ae 0x6bc05987f485b3) (w 0x2cc62584ce8167 0x8d40c1818702a2 0x128c11588af0826 0x241a059c231035e)) (q (w 0x1d410082bf01d6 0x25bc44881f312ba 0x8ac43b83211532 0xb6441280b3053a) (w 0x2a2411882e3107e 0x22bc65082d9104a 0x1840c040b38456 0x22bc09780b28463))) (q (q (w 0xa6441f40b38456 0xa1c1b088bb1926 0x2a6c3d688af0326 0x2334448860f100a) (w 0x17242e285c70b4a 0x2354059859d0086 0x1ad2115c7f5189a 0x13f463c423581e6)) (q (w 0x183422b86a311b2 0x10c2e285c70c1e 0x22bc3fa80b30b3a 0x2332021c22b10ae) (w 0x17242e385a5188e 0x2cc2ce8c4d11aa 0x16945bf40438086 0x10c45088cd0b42)))) (q (q (q (w 0x10e0598c4d11aa 0xed402780550425 0x8ae0298c1a8167 0x20b424488df098a) (w 0x2cc06689d28533 0x1d3436a874101ea 0x85216cc82d0802 0x30dc264440983b2)) (q (w 0x104e0198214881f 0x13222dcc16506c1 0x7cc35945c5887e 0xe4426c8ae48b8f) (w 0x21aa2e4c73b0802 0x188a397c73b0722 0x110459247ad89b6 0x1fd629a84c50f9f))) (q (q (w 0x325c29a8c1f1575 0x15bc2a748058e12 0x100464183b4904b 0x215e35f883f8e8e) (w 0x55423f846904ed 0x24b40c185570d2e 0x11a602181ab0d4a 0x84410a825503e9)) (q (w 0x144c28d8a5688ff 0x21ae21f870a90bb 0xcd243bc0550421 0x86c15348918e4a) (w 0x85c0fa42a783ba 0x11fc11d81dd0426 0x22be20c854e9143 0x228245dc3290d11))))) (q (q (q (q (w 0x1acc2c286fb0dee 0x10041c08c42918b 0x2de416b85bf03e6 0x10fc26a85330652) (w 0x84a26ac4890992 0x1f62466c2110476 0x215246ac02d07aa 0x110449348d9861e)) (q (w 0x24b61b88b251526 0x14d43358c9d0801 0x1bec23f495d8a66 0x8544e7c2550d76) (w 0x9844964a898422 0x28a2496cb2511ba 0x20aa514c3b50e8a 0x74c1074a9985c2))) (q (q (w 0x2b7617088369537 0x14c5928441186d 0x12ac20f882d09ee 0x12b41c288df098a) (w 0x11f41f54b118912 0xb843dc4b6d8b5e 0x2dfe0d38b9096f3 0x188a5e8c5af07d5)) (q (w 0x2db44684bef8cfa 0x30062b2837f108e 0x1f2a601c2e11061 0x1a844908b6d0362) (w 0xdfc2778c011806 0x28ea609c385075e 0x2d4433a835514ba 0x195c2f386910d2e)))) (q (q (q (w 0x2dfc3e0888d0362 0x300451dc0430d42 0x47435f8401086e 0x13bc4168c13058e) (w 0x131402983af083e 0xe141c688df0912 0x1edc0d88b4494bb 0x13dc2778a5d1052)) (q (w 0x302423b83ea94bb 0x179c2c8863d138a 0x22dc21b86570b5e 0x222445f87c7186e) (w 0x2c4427b89bd14ba 0x107c1bf84ef105a 0x131402983af0956 0x1224256838511be))) (q (q (w 0x2c46151870c94bb 0x310a234c34708d1 0xff42e0862301aa 0xe341c28a5d0b86) (w 0x131402984ad105a 0x22821fec8df0912 0x1c2c3a686ef0dfa 0xf543ae88a094bb)) (q (w 0x1c0c37c866b12ce 0xe1c61b475d8802 0x1d7659284410eba 0xb344664b4589ee) (w 0x1c0c4504b7f8c46 0x30060df81bd0dde 0x14c20f882d1689 0x2d1646f8489098a))))))) (q (q (q (q (q (q (w 0x300431184db14b9 0x2dfa52ec8c501aa 0x136e0de86f709b6 0x22525bfc6bd0241) (w 0x2e92609c8d116da 0x222445f88b70b56 0x2a644084c15916a 0x1cc40df8bee9533)) (q (w 0x107c3ec839101aa 0xc0c4934c2d80a6 0xc0c35d4c3589ee 0xa0c23f86fb1877) (w 0xcc10a821104aa 0xf5452e4c47805a 0x2a646238c2d0762 0x2976029841f0912))) (q (q (w 0x30b61c383b11815 0x7b460a8a3b1825 0x30dc01984370422 0x47446a8c2d0fb2) (w 0x26f427b8a5d058e 0xdfc277882d168a 0xebc25584ad083e 0x237c24484c500a6)) (q (w 0xb8c4074a3b87fa 0x136a5a2c2e714bb 0xe1c61686bf0b0a 0x14c08e88d50912) (w 0x14c3ae44db883e 0x1d7646f8489098a 0x20a43db8469102d 0x136c234c2e7103a)))) (q (q (q (w 0x46c416875d168a 0x1224262841f09de 0x28ec4de84f711be 0xff424484ab095a) (w 0x844166883c89b7 0x41c16281cf05c2 0x193446f89bd0f9a 0x12242e086230536)) (q (w 0x188c06a88d50b86 0x170c2e088231186 0x107c41683fd09b6 0x131402984ab095a) (w 0x1c221fec8df0912 0xb420944db9536 0x12ac27e83fc8827 0x7ec2cb43fd8912))) (q (q (w 0x13e42848c0a8ebb 0xa455444f981de 0x237414c82cf0a13 0x237c170882b0a16) (w 0x3bc48c48d587fa 0xa401782149477 0x24b414c82831537 0x2a54285850709ee)) (q (w 0x122426283fd11aa 0x2a6c5bf8ad091ab 0x2aa648c8053019a 0x69c3508555109d) (w 0x2dfe277884f10b6 0x304e1d8875307c1 0x6c435089211062 0x20f442188370f72))))) (q (q (q (q (w 0xa1c28384f705c2 0x20b414c80291536 0x122426284a709de 0x14c066882d1476) (w 0x312646f8489098a 0x1e3c625c1a70fb9 0x2eec44a4c4d8f8e 0x1ec428384f71826)) (q (w 0x1f743cf4c4f91ae 0x170c2e0862298af 0x1a844908c568b83 0x16bc5d24c578362) (w 0x315c45b8889174b 0x141c27b85c11826 0x7b41668c4f189a 0xbc54d8211050e))) (q (q (w 0x39441682990052 0x237c08d84a709de 0x312424484c5075e 0x23545bf850b1827) (w 0x235615a82e707fa 0x313626280531231 0xfec33885e50d1d 0xca456885b8989f)) (q (w 0x100262bca93152a 0x9843844c598702 0x2c9446e8309063a 0x237c2448c4c98d7) (w 0x21546354c4d905a 0x1ad460d8c4d18ae 0x235425480310b0a 0x20b415a83fd019a)))) (q (q (q (w 0x237c24484c500a6 0x313613f870891ab 0x313a46ac2e711a9 0x233461681ef059e) (w 0x1afc3c383850702 0x131402985850dee 0x31ca62bc8df0912 0x31ce4168c6b81e6)) (q (w 0x334029882d1551 0xb1c1764aa9952a 0x208c4088aa918eb 0x131446a866307fa) (w 0x1002554c8df0912 0x1a2c2208c938ce2 0x20b448c4c958d1a 0x87c1968c4e9937))) (q (q (w 0x1e1c3ec826b185a 0x248c35f81d703a2 0x1314029829d023a 0x12ac256841f11be) (w 0xe144624c4f8912 0x11042f248c58062 0x87c19686730d1e 0x13141ea8c568d1f)) (q (w 0x7546274c578912 0xf5423f4c4f9246 0x329605d8c069943 0x8f41218ca7842a) (w 0x7441354243905a 0x215c0de426b853a 0xb2c31185090d7e 0x270c2208a5d059e)))))) (q (q (q (q (q (w 0x2aa433588dd164a 0x20b41fe8823019a 0x1224262805311aa 0xc1c496485791be) (w 0x107c26281d109ee 0x235624484ab095a 0xa7c27b83191259 0x107c26288d5057e)) (q (w 0x31ac24484ab095a 0x12242628053105a 0xcbc38448d591be 0x1e1c34788dd0632) (w 0x313c0798bc70d6a 0x2a4c46a868f823a 0x237c262805310ae 0x28ea42bc82d0912))) (q (q (w 0x11fa46ac0cd105a 0x11fa496c6db0dfe 0x24b40904a3b8dfa 0x235414c8029005e) (w 0x33424484c500a6 0x106423248d591be 0x15240c78c570872 0x13fc4e587590952)) (q (w 0x2a4c4168c1b0d7e 0x33424484c500a6 0x25523acc8d511be 0xb3c27d868d0882) (w 0x2a6c10884a91496 0x1d640148031005e 0x237c41683fd11aa 0x215c5498489098a)))) (q (q (q (w 0x19cc177868a8eb3 0x20b46358bfa91ab 0x237c24484c500a6 0x2a4c41687590d1e) (w 0x237c24484c500a6 0x15845c3468f90ae 0x30b23acc5a70bce 0x7540eb87d909ee)) (q (w 0x1e7242bc41f105a 0x1bec65087d90cfe 0x12ac256841f0d66 0x237c24484c500a6) (w 0x85411e89ce92ab 0xa7c4aa802d0422 0x12b44168857057e 0x122426280530956))) (q (q (w 0x1c64004485791be 0x1cc24e7c3b112ab 0x273c52ec391037e 0x2aa620f867d0c46) (w 0x2aa2627c2e31085 0x75c416848909ee 0x215c00182a1057e 0x122426284ab095a)) (q (w 0x20f417188d890af 0x216a42bc3fd10ae 0x13dc3a64c57989e 0xa146264c6b8a0e) (w 0x20f41718854850b 0x9546038210989b 0x20b435a8709050a 0x23161ea88c4980f))))) (q (q (q (q (w 0x214a650cb451531 0x32a6427884916da 0x20744d88b6d1041 0x2e41444cab86fe) (w 0xa2665282128173 0x13140298c7310ad 0x2452652c8df0912 0xf8423f82870836)) (q (w 0xa64014802f1536 0x12a4624882309f2 0x20b424483b1118a 0x326e0668c9a922b) (w 0x237c24484c500a6 0x205c5dd8794995b 0x2a6c25482871892 0x1a3c48a8cad0062))) (q (q (w 0x215c066811b01ca 0x237c24484c500a6 0x20b41444857994a 0x100438181f48513) (w 0x329465049158762 0x243d6485790ae 0x12b40eb841f185a 0xa742e089230956)) (q (w 0x7bc38447ad8912 0x1f62652c20f1893 0x32b625584ad083e 0x32be07981d51245) (w 0x12243a487ad1959 0x32923d6ccaf0b0a 0x32c618582ff15a2 0x31ac3368c590951)))) (q (q (q (w 0xa742e08c190c46 0x25a262cc3b10912 0x17041d88c5918d6 0x1ad435f8489053a) (w 0x47408f87ad195e 0x329e4168ca698b3 0x1fa465382050171 0x312414440b9843e)) (q (w 0x110c311808b0cde 0x310c5f2800907ee 0x1afc3a385850b82 0x81641686b50d8e) (w 0x81210fc2570e11 0xaf41838319180e 0xa742e0830f0332 0x20b435a86e90912))) (w 0x20581e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269650723988750433665028),(4,27112800355),(6,26643038307),(7,1491011),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(26,7674638256168252850309),(33,235),(62,68916188101871350077071460),(65,7859249834636969386117),(89,12027745553305660088368),(92,1863592407040416548286090292146906100356448936728023056388),(103,85232664866591971570057243),(109,572008833883758630),(111,9187550532977523703905),(139,959366236432547868),(140,53332018872388),(145,10256777048639016419346),(156,14429905043),(160,968389382095954055),(166,139650862661685),(177,36875705900513246224556053),(186,127008023060627),(196,60150036978055297937506438),(212,140750441922705),(222,27381235811),(223,26106167395),(224,26374602851),(225,120960709206197),(226,1031445275242807497),(238,10773348927599370608644),(243,98967590576260),(244,125355869642884),(245,125356406513796),(250,1324087980348203014),(254,12819161239),(258,9500875810593681475758660265134909706622468145156),(268,15053034108739421585474),(270,1148544913002537110),(271,14610298722576975142956),(272,53332018872340),(273,1806001728584532012),(277,21460868502579972841578500),(280,896304297112944775),(282,119989023840511190087385094),(285,10773348927599706152964),(289,17281586716249165882258530119144488964),(293,1153052362061512877),(308,7674777877104563585159),(309,21103644531929143198848043130778861572),(312,74357498236005667501949062),(313,7600779218981177393286),(315,131401304367238),(320,292764215503224849),(322,1783483730447704081),(324,141570758379520595152160500824996038361092),(325,8633945523490613641361),(326,1053948428160475298),(328,69825498669118),(332,28412966877247168575610884),(339,8194816467083355486296141260275716),(342,75566866777478066511241399),(343,7748456756011550802067),(345,139654687866933),(364,9683608108583664595692737609795883693775868043268),(365,9076843046387410083975),(376,11732696752056584101934),(378,65893504545895159423975566),(380,9076897086833086128283),(381,140204444541025),(382,1126004372998078621),(409,1432213955031851062),(411,106115690905654),(412,38085074311363111413989420),(413,1053948428495978658),(414,9408893446911222489250),(421,9408893424920318804130),(424,1153052360450637933),(429,1026937826452086931),(435,941305654608928785),(436,6778691661),(438,80273342496835),(442,8117526758669507674244),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(453,9408879921819226218658),(455,8265136754348713410696),(456,11953940561512800755716),(457,11953940565911115702276),(458,990909029768831124),(468,954875284611965060),(469,1026932878649892996),(470,1026937276696404100),(474,1468216364308684806),(475,1468220762757849094),(485,963883583378350214),(486,1035941177416278150),(487,1035945575865442438),(489,3579091739247060246597),(493,1031445275242733749),(500,17614238573116594006839822205619388460),(510,3837346153531020050452),(512,15053020595190753755202),(514,923326993851793540),(516,468429889805025285),(517,932334193106534532),(519,17614096576440816659306255189077573638),(520,986377388634980484),(521,57179235549189),(522,119860593524899),(529,1071984270166769830),(532,1153052362061488304),(551,4990047236500344315685013342699654),(560,53331481591825),(564,544751953490954455260598796316),(575,10847153919391692816390),(585,14757823148216879308818),(592,981902380739747986),(601,120960574849172),(605,1130537661654278292),(615,14430027926),(618,555361926236448997517673663965804697370628),(621,980480551485618628176246063142),(622,1148531716178313370),(629,140204444541154),(634,572010485097168925),(636,2150165700526935801809428260470790),(644,57177154953221),(656,123160135106716),(659,436900846606229533),(685,1153045214430625985),(687,57181383336013),(689,15436906723),(695,468429892288651341),(699,604185166959516967586600624276),(703,1062977070777794724),(706,1823994134176776196),(708,1010191112170186332089059213378),(709,135254628819094),(710,12950091770787864870978),(711,1013430876330582176),(714,57181383303245),(716,5704917069),(724,1153058410180960485),(728,9187519004480523280566),(732,292768063861006357),(733,119989097627488584571437060),(736,7181320242),(738,427889798859579414),(739,14499438109750301179908),(740,67792777968065419576748815993490915332),(741,136352328237109),(745,1639370194458083372),(750,130307430383788),(753,201219084509230),(754,201218077605934),(763,1144045712428351662),(769,8781695141207319584934),(772,57181383442477),(818,311992929939422362203222278210),(829,936835043887792261),(839,4686017987458051530837),(843,140754603065534),(844,15302172813),(847,123707809972359),(852,100067236438150),(855,1751936540138848260),(856,436895898602283028),(857,1769950938648330244),(858,1787965337157812228),(859,75264192591709437846044764),(860,1751958533056086060),(861,1769972931565568044),(862,3318039),(863,1842008532686258180),(864,7748447747163028619411),(866,3318025),(868,3318029),(871,3252501),(873,3318037),(874,3350805),(876,17114521813),(878,1143996227424780340),(879,3350807),(880,3318043),(881,3350811),(885,3318049),(886,3350817),(888,3219749),(889,3252517),(890,3285285),(892,3350821),(894,3252519),(895,3285287),(897,3350823),(898,14646976032994075500562),(899,14757656497436332810258),(900,1783483730447679532),(901,14352044320389790793794),(902,1819512527466643500),(903,1842030525603495980),(904,32038895664264827462058000),(906,9445881511201511907504),(907,14499618272979467206722),(908,14942340130748496445506),(909,14647120165776485146642),(910,14314961663464090992668),(911,3219773),(913,9261364524271848161428),(918,3350847),(919,67792777968062397151519314978296840196),(921,3219781),(922,3252549),(923,126459139006569),(924,3318085),(926,3187015),(928,3252551),(929,3285319),(930,3318087),(932,55529028624404),(933,123314344747336099095494722),(934,14610298737421724516418),(935,968379483134885942),(936,1837535724888014898),(937,262472305868950137102397882384),(939,3318097),(940,140203236565190),(941,3318111),(942,74357498236005667501957255),(943,2150173130585465956269840052797468),(947,80273342496875),(948,1026900988382969956),(950,900800198816596040),(951,954843394345042004),(952,864771401797632064),(953,1143994578694602878),(954,963850593599782998),(961,819735405523927094),(964,126453636186244),(965,1008886589873487968),(966,810728206269186100),(968,38386973855493776128679991),(969,657604719426961424),(973,8560320690527531335812),(974,486445941139087380),(982,1764780106785242357634659130687494),(985,454892702778163205),(990,140752589553857),(991,486445941139210293),(999,69825297244231),(1002,454914145738465353),(1004,247610980104290664207699984388),(1005,127008694149255),(1006,1148541614802862225),(1007,125357748330601),(1008,549493036112338997),(1009,1031441426616492168),(1011,1117012568181407864),(1012,3959873574),(1014,8781695141208258961583),(1016,40545916528959928319303275651009159238),(1018,69824827506767),(1020,17181712529),(1022,1026940575633997924),(1024,1040442028130336904),(1026,549962109153704294039051458824322597371948),(1027,1144032512986611838),(1029,311992929976338370547801489474),(1034,125909182521477),(1042,31435797989182994966487072),(1046,67),(1047,9445804950009323200717),(1055,8275485592106723276673231566159878),(1058,125908377215123),(1059,9371972920119111884869),(1067,36573843398507111234838582),(1070,8302030241949530955840),(1071,12080873537),(1073,8043636202331213807758),(1075,8412616116501197168692),(1077,117571947095157761389420610),(1078,14430150839),(1079,486445941139406884),(1080,8781713156154913759408),(1081,262468981064678267941168398340),(1082,720662262109577349),(1083,468413396325302279),(1084,91820294733872),(1085,77075920897963378869551261),(1087,1116972980930379896),(1089,144296340648633082010574631419854062665732),(1096,14462814842529937571886),(1104,5963751411892294668739101136568324),(1111,436899746557763616),(1117,572024230267854903),(1122,141571589167357324940469506381867588403206),(1126,88255422205023813929861124),(1130,8523595835),(1132,12885778485),(1134,8523595838),(1135,51682885672982),(1136,6383316631413488566420),(1137,59379802611780),(1138,69825297276990),(1139,17114341552),(1140,1148536116775297159),(1141,1071984270166614182),(1142,140754603065555),(1143,67624126308374),(1144,140204243271867),(1145,34088551882774),(1146,50583374045204),(1147,140202162667670),(1148,17114521810),(1149,815239504021577868),(1150,10134519894),(1151,98967120617604),(1152,1130520617948717189),(1153,120960574963893),(1154,3837314627233714348040),(1155,212945636320753039272520499204),(1156,1153058410315186389),(1157,1148541614803132576),(1158,123705125666952),(1159,87970863448087),(1160,3837377681477190885412),(1161,1040449725517078678),(1162,144294679154188313281223648958407906746374),(1163,572024229194113079),(1164,2435213424755130548228),(1165,855770251199168654),(1166,81919253839900),(1167,3173137230899041058820),(1168,1153045214430568608),(1169,30240126828564),(1170,819737051435286580),(1171,262470492037476332793191841836),(1172,1148549309102653602),(1173,1148518522240155798),(1174,10293751597180406267910),(1175,86321730322568),(1176,74357940935342691024781490),(1177,1044947826982305928),(1178,810736450055700532),(1179,88521222914112),(1180,47834460618772),(1181,968371786755506323),(1182,981901280825409620),(1183,62871706577752443885592712),(1184,127008023158934),(1185,959379434061930644),(1186,905311496099233937),(1187,136903425425460),(1188,16710549556),(1189,571992890495352870),(1190,8560320698775009566884),(1191,74357940935341591244529842),(1192,1044947826982289544),(1193,572010484829143110),(1194,32040224014508261408079938),(1195,33551602609416438540681262),(1196,604184865318429929676785188902),(1197,140204444647656),(1198,123315119551120691188899906),(1199,53330676531217),(1200,436900845800923153),(1201,118209647976595),(1202,896273505820680260),(1203,2150183033198643116711202311913476),(1204,454914145604223049),(1205,572010484829167686),(1206,436899746759057425),(1207,34088551882790),(1208,76773873915004057493356686),(1209,81919790981188),(1210,15905800284),(1211,140754602811582),(1212,3984965149814021595204),(1213,15905841244),(1214,16510542037),(1215,468429890140897318),(1216,140754200461543),(1217,54431530385428),(1218,436895898602479645),(1219,47832447107091),(1220,9445804950007913111644),(1221,69822679752751),(1222,454917443333685301),(1223,8412616123095850721344),(1224,77380034150470326601253037),(1225,490942942623146004),(1226,77380034159485224383807692),(1227,100067437764742),(1228,1148555905367113890),(1229,9445804950007846592688),(1230,454903698095915016),(1231,8523710556),(1232,414377898519330836),(1233,105565330522165),(1234,1121526065091354820),(1235,454914145604149268),(1236,1098996520874180756),(1237,855786744276295830),(1238,3837377677628094857224),(1239,83017289097254),(1240,8412616116498780954676),(1241,38387896255751704210317356),(1242,8412616117598292582454),(1243,67076383940677),(1244,16845209692),(1245,436899746289025041),(1246,47834460299284),(1247,59379802611732),(1248,7248511027),(1249,67075914219597),(1250,1148538865957093533),(1251,69825297104947),(1252,436895898602676292),(1253,436900846605959197),(1254,468418346611163153),(1255,2150183035919168982243682177048642),(1256,1148553160883396798),(1257,47834460635158),(1258,6715317457704702353462),(1259,30240126844950),(1260,391851654179504150),(1261,215426352397799705313294729220),(1262,8560320698775009263749),(1263,47833453846550),(1264,990879889489035411),(1265,7674624745369370738828),(1266,1031445275242299525),(1267,7748434238013413949587),(1268,117110270566547),(1269,959367336481177747),(1270,105563585773621),(1271,47834460495901),(1272,118208238616711),(1273,990912325283455124),(1274,7674638264415596716168),(1275,46734747344916),(1276,8117346603139205333137),(1277,414377899861377029),(1278,135254628819142),(1279,8117346605888185802900),(1280,19949194611137382822494212),(1281,140752589545632),(1282,9445746390018416705693),(1283,1153045214363123869),(1284,9076870067985174544455),(1285,9076843046387409870919),(1286,990894733097410708),(1287,126457259958377),(1288,117112082825397),(1289,140754603163879),(1290,8781690634858913120422),(1291,118211795779765),(1292,9408911461862038323366),(1293,1040457422433992870),(1294,468418346611146769),(1295,855780147206471825),(1296,8301971669858426437652),(1297,8560329696077853819015),(1298,8301827554674377588872),(1299,8117310574342186369157),(1300,4095528504721639063558),(1301,34088551628819),(1302,9076897086833086054523),(1303,46734747541533),(1304,9076870068535266418886),(1305,9002970490149545255045),(1306,8523726910),(1307,100066027642934),(1308,9445881518896952213666),(1309,14647183198575860449286),(1310,15436316737),(1311,109961632350273),(1312,1153061709118619711),(1313,9445881512302633910434),(1314,9261364533069014925476),(1315,4501496501875354673202),(1316,77077654891907956163715217),(1317,53332421550148),(1318,9003002017000365400221),(1319,572010485097603104),(1320,88859884907663347172016134),(1321,1013428127954018461),(1322,1148536116574019785),(1323,981897982156210240),(1324,47832447205383),(1325,1144034165945630846),(1326,3689794712891294261252),(1327,140200685994144),(1328,14430052487),(1329,4649056923323908603948),(1330,125357748953229),(1331,564567156693471051243937071261),(1332,876636),(1333,549493036112371767),(1334,1117010915222388856),(1335,69827176046639),(1336,1031441426750709908),(1337,69825296998447),(1338,140200685994141),(1339,118211594469559),(1340,90716688924680),(1341,486445941138825221),(1342,127008023134409),(1343,58830852235300),(1344,247725470584791078),(1345,982961267046021349965711179794),(1346,101553310987325458780397613),(1347,14315123789751604518916),(1348,262474722539876129759014486022),(1349,3837377684772437008389),(1350,9445881511203122577584),(1351,468429892825489444),(1352,9076766462650871070886),(1353,8523702366),(1354,69825297129531),(1355,140754603008190),(1356,105557411676212),(1357,57177826041861),(1358,1148544913740849353),(1359,57181383196717),(1360,572024229395554336),(1361,3837359659931050491912),(1362,108312969494662),(1363,468429892825415716),(1364,144296340810912168600721011455683478306820),(1365,436899746758762513),(1366,589329584920792349826102902918),(1367,1040449725718405270),(1368,140203236450505),(1369,53331213131793),(1370,14429634631),(1371,572024229395554366),(1372,58830852235332),(1373,69826370846779),(1374,73752740119739232385466516),(1375,932341890627543180),(1376,127008023109777),(1377,8412683654554367066212),(1378,579421832775745762476176982148),(1379,9408965512754147868847),(1380,1148553157863030941),(1381,269902968788186869195566759980),(1382,32947139744651717431099458),(1383,4095654608808867905580),(1384,1819512527936503857),(1385,571992890025566240),(1386,9076843046387410460847),(1387,981902380337037398),(1388,123155436830816),(1389,436895898267099168),(1390,123157449801782),(1391,1148553160883462334),(1392,74356870681846864969113673),(1393,21103644601263457654040081686669410348),(1394,50583642480708),(1395,9408947491756018335906),(1396,67076383973453),(1397,9445881510651621875888),(1398,423386199232012307),(1399,127008023158985),(1400,1040449725382860936),(1401,1117012568382709880),(1402,73752887671172173986431108),(1403,215421516141055859897210675204),(1404,1148536116573946006),(1405,69825297129527),(1406,53332622712861),(1407,7563957791726800871560),(1408,122408425186410819356295234),(1409,35737819275296),(1410,119688342092277903713206338),(1411,436900846203641888),(1412,34088820334630),(1413,1143981382944251966),(1414,53332622876704),(1415,9408965512752537329854),(1416,14905446623357811671084),(1417,1108003719927218247),(1418,968391031363379333),(1419,7248511067),(1420,986376289861664908),(1421,127008023060630),(1422,77380624464302782478155950),(1423,1044949476249747589),(1424,9002970490152766840979),(1425,1040449722295435396),(1426,8523726942),(1427,5192928282312582782919344987062417),(1428,8117490718327281189009),(1429,4021863141561068068946),(1430,468429893161033801),(1431,123709823778973),(1432,32946918275626545650696196),(1433,269901155104287026273338327109),(1434,4021863141561068118101),(1435,1121517267924459677),(1436,8412683654553561759844),(1437,9408947490108965724358),(1438,1076486768202145926),(1439,1153045213558153376),(1440,8080394564897625735302),(1441,1121513419298078868),(1442,12952453172),(1443,16510542034),(1444,1044961020786016365),(1445,1044961021390258340),(1446,9445777926760882086064),(1447,7785431311700773118084),(1448,1153045213423599773),(1449,62870636653085369849487496),(1450,9003002020299101733012),(1451,9003056068993060610221),(1452,9003074085041173471396),(1453,10219973647878851231810),(1454,685850821877394178768682688578),(1455,1121527164602982497),(1456,127008291610825),(1457,53332421566496),(1458,140752589496480),(1459,52232909922324),(1460,69826371084375),(1461,8560329705424642711685),(1462,1040455222471213252),(1463,69825565704242),(1464,6510256195),(1465,136904298954960),(1466,35738288914449),(1467,954849442665644116),(1468,99516271738908),(1469,1013427027905642644),(1470,8560329692229227577479),(1471,864760404130897984),(1472,2597141),(1473,87970997764105),(1474,572010484829003831),(1475,9408911461862038323398),(1476,140752589652169),(1477,9187518998432538239112),(1478,8560329696078257004680),(1479,1837511533753065478),(1480,123709823721632),(1481,2576128491667288936085707345477676),(1482,589329584920792348176835461254),(1483,140204511649982),(1484,990910129817403540),(1485,74357719601440902302261449),(1486,9408884439714182586569),(1487,905311496099233927),(1488,1044947826981798021),(1489,1842030526073315374),(1490,1148544912062988454),(1491,720658413684662405),(1492,1013430876330598560),(1493,123709823770784),(1494,1013430876196380832),(1495,1153058410315284709),(1496,1098999269652856979),(1497,17114603728),(1498,1040449725517054102),(1499,2576128490155799620174094440783916),(1500,73753182904656193364852908),(1501,110510986133649),(1502,140204444647625),(1503,135254628819079),(1504,1098995421161300116),(1505,140202833617072),(1506,87970862522377),(1507,15089819494550180372486),(1508,959366236768223379),(1509,14430101639),(1510,140202431144134),(1511,86321596006535),(1512,1040445876622377156),(1513,1108012516356276359),(1514,14430027959),(1515,1121530463204942039),(1516,16846086279),(1517,1108003719927357575),(1518,1153045214430601376),(1519,140752589652125),(1520,17614238560735380151456110419145769004),(1521,391858251249369095),(1522,1468218013576126470),(1523,572010484829167638),(1524,4464566973385440542788),(1525,1022438075987951764),(1526,53332622811168),(1527,53882311557170),(1528,1040457422434017446),(1529,1148544913942175945),(1530,4021858626415561875526),(1531,77078097870491797090189462),(1532,69826371133527),(1533,53332153114644),(1534,1031448573777617060),(1535,262463237744553761983627837444),(1536,257521754969548012470593961988),(1537,109963310071862),(1538,1071984268623061157),(1539,17614380493029811979157803170913107972),(1540,1008926177124515936),(1541,262470492037476332790507159556),(1542,2150158271677700505475193753354244),(1543,55528894382100),(1544,8744747577974843482260),(1545,2018388960061860836581263073660855387991277589),(1546,67707151556739236853710920),(1547,572004986935435337),(1548,2028486098790218399601680219283477),(1549,19949194611138482535448580),(1550,119687567288493311217205314),(1551,201218077605937),(1552,17614096571487847391846150224063021060),(1553,2150163226158346632553077234221085),(1554,120960574890117),(1555,9076870067985173766183),(1556,549493036447842323),(1557,69825498636350),(1558,144294679154210597108698960016868626284550),(1559,9076870067985376362662),(1560,468414496642482193),(1561,9076870068535266394247),(1562,2150165700526935846865768452309036),(1563,262470492037476336092599304198),(1564,2150158273491163044391432973639684),(1565,1769972932035330092),(1566,1787996128986939442),(1567,9445881521099197178046),(1568,1071984270166507591),(1569,23576710133423741717233668),(1570,815239504021602440),(1571,32040371453339116756844549),(1573,140202833838225),(1574,7181172790),(1575,139650929770550),(1576,77379554472070717170253980),(1577,544755278848768290661585780868),(1578,1044949476249747601),(1579,139646432968758),(1580,215427259202867405325123100695),(1581,8707908163813708046500),(1582,14430126263),(1583,5152207463315154808729455257174064),(1584,262470492037476332793661702190),(1585,8523251546600273920150),(1586,32039854985043497655476270),(1587,25994340339658275512434692),(1588,9408911464061128679632),(1589,14610298739071461736514),(1590,7248502869),(1591,1761478),(1592,5152224797498314609077598900699184),(1593,3136189716049103593478),(1594,136352328220727),(1595,1652879341253935148),(1596,572010485164728400),(1597,50583374045252),(1598,468429893161000965),(1599,53332622925904),(1600,6107603012),(1601,55531444805705),(1602,1643872141999194156),(1603,468429890946179080),(1604,468429893161099269),(1605,67077457748045),(1606,2150098843603716468584701136879620),(1607,2576170584953281332432423753203756),(1608,7248535643),(1609,123315119627687931564097602),(1610,1010197459362776192571587182654),(1611,14905541226988472623148),(1612,982955826473932655269106728983),(1613,243207025671061508),(1614,67076048461901),(1615,1031445275242373253),(1616,4295409716),(1617,86321596080263),(1618,980480551485424971743001673764),(1619,141570758379520594547697591017681451008004),(1620,7305793464275506364480),(1621,68916077439387767130333236),(1622,2028451434957481487536541967368196),(1623,46732935602181),(1624,1000375239309907264132279083044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6642218c07194d 0x310c5f2808b060e 0x75c1b48cb10632 0x1eb40788c59040a) (w 0x16143a386c70dd2 0x170465786bf0d6a 0x4744168489053a 0xb9c42a4205823e)) (q (w 0x2ae427c44439046 0x1c2227cc38512d2 0xa8c16582cd04c6 0x58e33681628597) (w 0xebc65482e71955 0x12a41bf8565098a 0x1eb624482990a16 0x20b43ec83f71885))) (q (q (w 0x142c24481629893 0x58c6118c4882c7 0xa6428584a914d2 0x1224262820507fa) (w 0x237c08f882d023a 0xec427c4c2390ae 0xc8c26d44f98912 0x1eb42dc82cf064e)) (q (w 0x142c53484f90d6a 0x237c08e882d023e 0x136e24484c50532 0x15b43d6c9c105a1) (w 0x1c4460381ef04ae 0x136c11e828515a2 0x142c2548a690612 0x1ad42c28c2309f2)))) (q (q (q (w 0x47c08e882d0532 0x1224262820507fa 0x1c3a142c85711be 0x188c3aa866f150a) (w 0x13dc00684010e2e 0xec41f0841b18d6 0xc42548a9b105a 0x84416685c103de)) (q (w 0xff4142802f0052 0x215c46f84c5040a 0x312c41442998912 0xa1c6098795182a) (w 0x13bc24484c5075e 0x136c2348b7e89b7 0x2a6c077811b0532 0xbc014821103da))) (q (q (w 0xa1401884a909de 0x237c262820507fa 0xa6624488570d1e 0x29ec244867f0951) (w 0xff414280310532 0x215c46f84c5040a 0xf4c25442058912 0xa1624484c509fa)) (q (w 0x2f1c21c84190e5d 0x12a4534854901e6 0x14c14284fd0956 0x20b424488df098a) (w 0x13f41024285840a 0x14c1e98c488533 0x33425484c50062 0xff4102848911be))))) (q (q (q (q (w 0x8aa142c299050a 0x237c25484c50062 0x1522115c82d0912 0x1d1c27e896917ca) (w 0x13140298221178e 0x814416848911be 0x58c6064299850a 0x12a41158549071a)) (q (w 0x14c27e836914d2 0x122446f80cd098a 0xff41428205105a 0xecc61641638532) (w 0x13c43b42058702 0x14402582108457 0x23fa115c22b0992 0xa8435f4285807a))) (q (q (w 0x1e7415f838d0432 0x8660eb84ab095a 0xa8414cc43f13b5 0x12b415f8219071a) (w 0x8660eb882d0912 0xf4e16986850ea1 0x276a1fec5e7187d 0xa843ec8c4d185a)) (q (w 0x98a234c82d0912 0x297226dc2090402 0xccc26d84f987be 0x14d40de872d0e1e) (w 0x255421d8447088a 0xc1c33e8aa90c46 0x11a42e082bf03a2 0x2d9c2558507061e)))) (q (q (q (w 0x11a6244882d095a 0xf7c109827f08cd 0xecc037875503e2 0x119e4b38717124e) (w 0x13e215bc2b70455 0x188c264843b0096 0xc1c33e8aa908ce 0x8ac0e882b70b82)) (q (w 0x12ac28384fd08d2 0x122441684ad16ce 0xc646268a88856f 0x75401682bf053e) (w 0x12b418782b70002 0xa64635429f8912 0x3cc244822b0d6a 0xa7a14cc82d01d6))) (q (q (w 0x10842e942b78572 0x11a626f862288cf 0x246426482051832 0x170407580f3105a) (w 0x179c61742058912 0x132226dc6570ac2 0xfdc48c84f99886 0x2f1c39d82050722)) (q (w 0xadc07580f3105a 0x8aa102c29f0912 0x58c14f8205057a 0x48426442058912) (w 0x100436d868f887e 0x20b42448bc70022 0xa62008c0eb01e6 0x170410284a9057a)))))) (q (q (q (q (q (w 0x12240b1829f056e 0x25a41fd84f8840b 0x3ac14c80111232 0x29fc115821901e6) (w 0x122410281d70abe 0x6f2008c163105a 0x188c264811d0d7e 0x12b45b3867d1552)) (q (w 0x2f8c2e08caf0956 0x83a102c489053a 0x1c340f7896f04ae 0x188c33782bd0632) (w 0x3ac5e38585037a 0x32bc0b1882d040a 0x122414e8be30b82 0x95c4b742058022))) (q (q (w 0x161438681ef12fe 0x248c07583070632 0x17045f1820503ae 0x1224008829d195e) (w 0xf544504011905a 0x1afc06a82058992 0x1bdc15342198722 0x208c170883c8533)) (q (w 0xe4439c86f6853f 0x12c02883df119a 0x421f843b0992 0x233402884c8854f) (w 0x259c37b83b300de 0xade00082a70e32 0x81227cc2e31021 0x81606686f70e02)))) (q (q (q (w 0x122448c88c50991 0x81436dc031105a 0xc41c082b70e32 0x259c102c82d0912) (w 0x188a397c031105a 0x136c46b46858d0a 0x15ea39dc8cb1186 0x47451547518b4e)) (q (w 0x1a1615286850eab 0x8441da82cd0991 0x1afc0198387005a 0x122400486850c46) (w 0xb410848578a6a 0x21de4c386bf0066 0x207c41484db1041 0x2316173885a9143))) (q (q (w 0x7cc47fc04f1199 0x7cc47f84c893b7 0x23fe37886b3023e 0xed2515c66305d9) (w 0x1be439889db0e7a 0xfe41ff85c90722 0x1e940d1814a8b93 0xb5c0f986be93b7)) (q (w 0x1356194875509aa 0x307c40285c30d11 0x16142dc827d0506 0x135408f8af70d6a) (w 0x122401888ff0efe 0xca43aa8535105a 0x201646288288b73 0x8da3a8c5610ea1))))) (q (q (q (q (w 0x10c19d42378086 0x231602189948677 0xd2a4cac0431485 0x10c00c434b8086) (w 0xa2e021828a8033 0x8a00fc043003d 0x10c57340238086 0xa36021828c9487)) (q (w 0xcf252ec043164d 0x10c562433d8086 0x10e0218a48950b 0x3d2178c2f10c45) (w 0x1002524c9870a12 0x280435f8191115e 0x1d52457c031105a 0x1afc0f780d105e2))) (q (q (w 0xbc6396803110ee 0x100460e800d056e 0x21de294852f0a5a 0x2bdc1788b8f0991) (w 0x186c30b816517c6 0x10641c08c9d0a9e 0x14b441680110912 0xc425381630a5e)) (q (w 0x440b1848910ee 0x185e2538a69105a 0x85c11e823f14a1 0x1d1c38f8703063e) (w 0x306c26483b50e7e 0x1bd40ee471f905a 0x3d411f88778da2 0x59438f80070456)))) (q (q (q (w 0x106464e854f0cde 0x29a430b82050e5e 0x14a429680110912 0x46401884a702c6) (w 0xc2438346178912 0x6fc369862301ea 0x233437786f70dea 0xecc03784c900a2)) (q (w 0xa643114707800e 0xe443988739037e 0x8ac00380310e0e 0x170c26f872e8533) (w 0x58c24482a70532 0xf5460042998022 0x33406884c90c46 0xc400884890db6))) (q (q (w 0x1cc40df86228db7 0x1b6c441839101a2 0x58c244872f09be 0xa64018882d0022) (w 0x6fc64d85c4837f 0xc414f81630532 0x23320dfc4890022 0xa6626480510096)) (q (w 0x8ee115823b0166 0x8ec64d83b50991 0x1d8c3b286f10e86 0xe04210899f0a72) (w 0x12240df83f707f2 0xc4253801102c6 0x203426d87fe837f 0x6fa2e2c1c90ff6))))))) (q (q (q (q (q (q (w 0x10fc14c46db8c2e 0x1b34368870b0dea 0x1c00080f5053e 0x2dbc4054299905a) (w 0x34421f8c37139e 0x20b464d8a010992 0x1c5c35e868e8da3 0xbc23f86fb0e02)) (q (w 0x20b436880030052 0x141c221868f8532 0x1b6c254850b09b2 0x185c0b180110912) (w 0x13241d985c88da3 0x58c244811f056e 0x29722e4c82d0022 0x179c2d384830d42))) (q (q (w 0x216c42987990cae 0x174a36dc5c510a2 0x58c26f8681048a 0x172435f877d0802) (w 0x1a9454b46f5905a 0xb9c4148821068e 0x1ac03b89db0db6 0x1f6408d86db920a)) (q (w 0x10fc29a82a70992 0x4424480e90dea 0x185c0728163105a 0xa9e01884a70da2) (w 0x1bd639682ef0669 0x202c26f8623037a 0x267c1228bb68df7 0x1d540f786fb0a66)))) (q (q (q (w 0x172450080d1130e 0xa9c57b84c9087e 0x20b400881630912 0xc425386d10c2e) (w 0xbc2153c4a714d2 0x1bc40e087430476 0x14e43b187650ed6 0xe04210899f0062)) (q (w 0x122415383f707f2 0x185c416801102c6 0x22da0e0c4a70da2 0x141c405423b89b6) (w 0x1a22153c4d9105a 0x28041648a9b183e 0x7cc3c286850c46 0x1b545248719001a))) (q (q (w 0x19ac285850718d6 0x20b4008848912ba 0xa9c164c16309b2 0x704254861702c6) (w 0x165a153c4890da2 0x16ac2a9814b07ce 0x21240d385610cae 0x2144427885b10a6)) (q (w 0xbc417388a085e3 0x142c57b850903da 0x185c072882d0022 0xf6429a84a909de) (w 0x132408d843b0382 0x1b440b182a7087e 0x19bc53541c18912 0x4422181c0854f))))) (q (q (q (q (w 0xbc60088ca08383 0x1b6a1f3c0111531 0x20444de87bb020e 0x10fc264811b0022) (w 0x141c5b388551016 0x20b40e084ab09fa 0x28822e4c48902c6 0x295c2e4884908ea)) (q (w 0x202c21b817102aa 0x58c5b38855105a 0x41c427850709de 0x1eec49b80111022) (w 0x122425584fd137a 0x1d0442b44758382 0x257463587190b93 0xadc23a85350cd6))) (q (q (w 0x12ac2568b670a0e 0x58c244885507ce 0xf9e0e0882d0022 0xf9a23acadd1039) (w 0x643c6461785ce 0x24d448588288cdf 0x12ac2778617103a 0x704008848917f6)) (q (w 0xadc2e4461787ce 0x12244ae8c6b0e32 0x14d4299882d0022 0x1726283866b02c6) (w 0x2d142e482e71045 0x4424488f5095a 0x70630b83e70382 0x1324361873d0165)))) (q (q (q (w 0x8ac10a8c9b00f2 0x33405984c887cf 0x1bdc39e86d301ea 0xd7c1f381dd0dde) (w 0x153c0c881930626 0x4439782050832 0x29a40b185290a5a 0x46401881c109fa)) (q (w 0xc540e040b38912 0xb5c0f988ae840b 0x14b463043e78eaa 0x153a30bc3030a52) (w 0xc9c30b841906ba 0x2cc1028af707ce 0x13f408c8a690062 0x58c244852d0a52))) (q (q (w 0x2ce0e0882d0022 0x1c115887701e9 0x12a405981be87cf 0x10fc40541bf8912) (w 0x122460d86178992 0x1364059882d0022 0x1b5a342c50702c6 0x10fc26481211876)) (q (w 0x2a6c13e8283186a 0x141c14c86850006 0x58c24481bf09b2 0x8140e0882d0022) (w 0x14e20dfc011053e 0x1c243b2800d08d2 0x3444c381ef0446 0x132421f83e71402)))))) (q (q (q (q (q (w 0x2cc189882d15ee 0x4425480310606 0x12240e081bf040a 0x2bdc30b429982c6) (w 0x2cc41680110912 0x58c26c8205037e 0x1c221f3c2990a0e 0x11a6181867d187a)) (q (w 0x10fc2648539859a 0x142413e8283186a 0xa6428383e71536 0x70441681630912) (w 0x1f7462941bf837e 0x7840f281b116a2 0x142c16286a10f9a 0x29a414d864d09de))) (q (q (w 0x170446188b911ae 0x4424481bf1046 0x1a3a0dfc0b301ca 0x2cc102866b193a) (w 0x6fc24480110a66 0x2ce008829f02c6 0x1a2425485bf0591 0x19ac05983290b72)) (q (w 0x58c24481bf0a6a 0xd82059c1c10022 0x83c03b825b032e 0x1bb439c81dd0722) (w 0x6f4004827d0df2 0x188c1898c0108d2 0x132448c80d50cfa 0x20b415b880b087e)))) (q (q (q (w 0x58c5b384ad0022 0x12ac28389bd17f6 0x6fe0e084890166 0x141c25682b7188d) (w 0x7040598b670956 0x122441681630022 0xa6603b8196840b 0x864164c9550c45)) (q (w 0x1d3437c87030e6a 0x6fc29a866b12ba 0x20b400882b7040a 0x141c0b18b67095a) (w 0xa7c24480b30956 0xc9c38641bf8022 0x2b441b08313040b 0x2403b82a7032e))) (q (q (w 0x23fc2c289050dce 0x4415b89bd195a 0x202c21f84c9023a 0x2fec5b384ad0b92) (w 0x20b405984ab0a0e 0x6fc24481c102c6 0x9f414185388013 0xcc01682150422)) (q (w 0x202c21f84c90012 0x2fec5b384ad0b92 0x6fc24484ab0a0e 0x20b40b180b30382) (w 0xc841aa8b0a8013 0x8dc3b380ad0d3e 0x54416281e103ca 0x41c0d8817102a6))))) (q (q (q (q (w 0x22e43e6829b0c9a 0x16fc41185c11186 0x13bc00488030b86 0x2cc2558bfb137a) (w 0x1322004c0110912 0x2d92059c2130096 0x182418f41bf926a 0x866416880a8383)) (q (w 0x8ac31180d11401 0x137c648856d0ace 0x136410c42b7905a 0xf9e06686168433) (w 0x11a612e825b1469 0x137e3358a6f041e 0x4014802f08fd 0x1ae438e453981ea))) (q (q (w 0xe3456882d88b73 0x2fec38c89690606 0x14b429484fd0232 0x20b400881630912) (w 0xf9a08cc0090abe 0x7c405942d9905a 0x1c2c35c8ad1087e 0x3d450086cd0da6)) (q (w 0x291c4cf40b3905a 0x2cc06882d90cd6 0xc0c1c68313056e 0x58c24488f50952) (w 0x464004855f0022 0xade6228b7881a3 0x24ac2f385af11d5 0x203c4d888291042)))) (q (q (q (w 0xd8415bc18b056e 0x83c03581ed04b6 0x1c04568870d08fe 0x1e415b80ba85b3) (w 0x83c10a81ed00d6 0x1c2403c8a3a8177 0x22c05d827d050e 0xc4c16c86c50d92)) (q (w 0xe141c685650606 0x1e42b48bee80f3 0x111c264811b01aa 0x1c10c843f0876) (w 0x157c0b180110912 0x2417880d10232 0x19f4541870880f3 0x84c2b4827d0606))) (q (q (w 0x144025822b190e 0x202c21f84c91232 0x44244838d00f2 0x464004855f105a) (w 0x58c17880d109b2 0x2ee26c83e680f3 0x86636786fd0a71 0x280409080291259)) (q (w 0x2ca090c82d0456 0x48401781d30606 0x864635843f0992 0x122403c84ad0176) (w 0x242af882d0022 0xbc406884d90232 0x137c632407982c6 0x188c06a840e8177)))))))) (q (q (q (q (q (q (q (w 0x12241c280bb0ad2 0x242af85350cd6 0x1c416816309b2 0x84c14c83608177) (w 0xc0c4938ad104ba 0x2a9c0e98c970d12 0x12b406684c9186e 0x46424480070176)) (q (w 0x157c29a87190cd6 0x1bb406884d90012 0x58c416807912ba 0xc0c38240bb85e2) (w 0x1ad411585690c46 0x2ec10c84ad071a 0x1e429a866b0e9a 0x58c24480d109b2))) (q (q (w 0x242af882d0022 0xa7c178831505e2 0x14cc37a40798022 0x1d540f78c37107e) (w 0x157c4168007130e 0x1224004807912d2 0x84a05dc163087e 0xa8c16b81d3043e)) (q (w 0x2f8c0f9822b009e 0x2ec07a8a010d9e 0x12a41c68af70992 0x20b400884890956) (w 0x202a05dc00900f2 0xe1454f8119976e 0x1d54264843f186e 0x20b42448007023a)))) (q (q (q (w 0x13f400480790abe 0x2e2090c16309b2 0x1b1c121831f0116 0x20b435a87210e26) (w 0x31ac21d84470332 0x122411586b50dd2 0x1e42af8163105a 0x2ec090801109fa)) (q (w 0x22e0048385071a 0x20b435a87210381 0xe3405d81210022 0x240458569054e) (w 0x46205cc48900f2 0x7cc26482d7087e 0x22c0e980b9023e 0x1e42af882d0912))) (q (q (w 0x2ec26c84fd0012 0x2a9c05d408b82c6 0x1b3205cc0090116 0x2bdc07a84c910d6) (w 0x22c25680b9005e 0x122405d84d90242 0x157c416801102c6 0x3292045c00900f2)) (q (w 0x2e641686b5180e 0x2ee1158309063a 0x157c2b68c910e99 0x2ec41686b502c6) (w 0x12a44fb80e901de 0x1224045850b12d2 0x1eb208cc0790012 0x5940b3828904ae))))) (q (q (q (q (w 0x7bc08c843b088e 0x58c41686b50e12 0x15b42b482a703a6 0x27dc07480ef0176) (w 0x142c24484a912d2 0x46600480790116 0x15b408c89c117c5 0x12a407480ef0176)) (q (w 0x22c28589f712d2 0x110c00480790912 0xc54068408b8022 0xc4c05c40bb8116) (w 0x98a05cc22b0606 0x111c22281ef064e 0x1614635870915a2 0x135430b40d18d6a))) (q (q (w 0x15a415380d1023e 0xe341c280b903a6 0x1e42af882d0912 0x136427e808b0012) (w 0x1e605d812102c6 0x2ca05cc67f0175 0x2e453d83030626 0x142c0908079095a)) (q (w 0x58c24480bb09b2 0x22c004855f0022 0x11f40d88a208023 0x142c44788b90f9a) (w 0x29a41c284a709fa 0x2424480111572 0x8c00f87888013 0xa745f140118032)))) (q (q (q (w 0x8c00f866e80f3 0x2ce02583de8117 0x61a05cc355046d 0x2ee09580af05ea) (w 0x18ec15489290d35 0x466046804681a3 0x1c32090c70f0379 0x13220b1c2ff0616)) (q (w 0xd5456341c18766 0x47c0e042198cae 0x66c0d387c68383 0x66c0d1878e843f) (w 0x3e4082878a8457 0x98e0a982368487 0xa260dd81b10f75 0xa661a78349046d))) (q (q (w 0x31ca14fc0a91235 0x19b427042a780a6 0x6c40dc878e856f 0xb6627f87d28373) (w 0x1792178c3871841 0x11bc2ab42f584c2 0xa644d5823685ff 0x3ac0798bfe8693)) (q (w 0xe3620d83d8869f 0x165a1f3c3150fa1 0x9142dc440f889e 0x5b2221c2610837) (w 0x4ac43f44478132 0x17ac2c9444f824e 0x135628987e688ff 0x26ea26cc87b046d)))))) (q (q (q (q (q (w 0x56c5a044df8326 0x15a609387828a73 0x1da22e4c4fd0f21 0x49c3c64617824e) (w 0x19f627e87d48cdf 0x1a16289851b0045 0x25a2118c0650461 0x115c4b2468f89de)) (q (w 0x135628d84d48d3f 0x1b0e2ea83970afd 0x2bea23fc26d08fd 0x177c21146c58a6a) (w 0x1b261d98c0a8d8f 0x1b3e31286310b01 0x1dca2b4c12b0ad1 0x249a368c12b024e))) (q (q (w 0x298a369c50709ee 0x1ba616a86db84b6 0x26aa378cc850ba5 0x11bc3f346f5869a) (w 0x1bf60aa816e8df7 0x1b1a380c62909d5 0xc8c10246c7875e 0x1c0e23183de840b)) (q (w 0x1c16093812b0ee1 0x9aa383c0f10fa5 0x1841e5426b83aa 0x1c4e2318a1c80c3) (w 0x1c7617582e91021 0x298a178c36f05e1 0x17a4211471f83de 0x1cbe1d783dc8e5b)))) (q (q (q (w 0x131a056c0ad046d 0x7942c0473d823e 0x16844644763873e 0x1dae2d0881e8ecb) (w 0x1db23c8c3bb0845 0x1f760118019003e 0x296a396c3bb0e59 0x27d2405c5e70bd2)) (q (w 0x2743f3483f851e 0x215e0b8817302aa 0x22a435c5e91735 0x91c2be487788d6) (w 0x7b436342479772 0x2e61a680b890f7 0x15321a6c5a716b1 0x16140b148af88b6))) (q (q (w 0x17ce2f987ec82c7 0xe7c0a580410b01 0x13a4250439f810a 0x1bc10940e181c2) (w 0x13a603d887e8943 0x15a23f6c10916ed 0x16d43614569825a 0x1cb62d7872c8d87)) (q (w 0x1fe22d4c6450b51 0x19343b147f98d42 0x233632f8ad48ec7 0x21ca435c5af10d5) (w 0x20b4500487386e6 0x1f661b787d891d7 0x14e247ac82d1835 0x168410745398036))))) (q (q (q (q (w 0x24161b7896691ff 0x342485c371186d 0x6c05d40d18c6a 0x2ee1968aba8037) (w 0x32521d9c3b31229 0x2a4c4d9491586e2 0x220e43988829233 0x6a068c1cb01a1)) (q (w 0x3e44f0401b881a 0xdc61b883b29237 0x2cfa1d9ca931229 0x18ec16e4915834e) (w 0x1fc1f949298c5e 0xa6450f834887e7 0x24ae0aa81828693 0x20a2496c26d09b5))) (q (q (w 0x21ec34649558e0e 0x36e297895301b6 0xf8e1f184250751 0x73440685e71431) (w 0x1d141da487b8392 0x19be095866e8e8b 0x7d24a9c49913cd 0x10425941f5809a)) (q (w 0x259613e8ad292bb 0x61a4b3cad106c1 0x16ac4a649b38156 0xc44386494d8ac2) (w 0x19c427049bb8602 0x1c32338c533091e 0x35a4e7c305062e 0x10941d549db8542)))) (q (q (q (w 0x278608089e0884b 0x112c13c82630309 0x14bc47280da84c7 0x112e143821481b7) (w 0x105400f802306ed 0x2faa4fac3a70742 0xe0c36449f786fe 0x12364c3e107be)) (q (w 0xb1c007829d03a2 0x280624784c6800b 0x20b435786cd01ed 0x28662488aec81ef) (w 0x3dc64d8491098d 0xcbc0f7896e9443 0x291e05380c49477 0x28641e9825b0e1d))) (q (q (w 0x124408e89870eaa 0x8fc14e874904d6 0xf4e14e8a591246 0x1612114c229013d) (w 0x273e4e780e701da 0x852076c0ed0f65 0x20a2524c1d70b46 0x118c4e64a5185ce)) (q (w 0x95612a871094bb 0x31f2535c37f0f7d 0xd1c4bb4a838b46 0x2a7e31984b89513) (w 0xd2a554c41506f5 0xb8c4244ab98496 0x153a562c8311577 0x26ea281c45d0a06))))))) (q (q (q (q (q (q (w 0x1dc22549bb9606 0x52c24c8b4e8897 0xdda563cc25096a 0x2b1c259812b024e) (w 0x15a416e4ac7984a 0xa3e147823695a7 0xfd256aca1901ed 0xbd43434add810e)) (q (w 0x2b9e30c88e505eb 0x131426380531215 0x2c2e08484b295db 0x205a593c6af0e61) (w 0x4742dd4b3f9806 0xf6401683928b77 0x18dc2cd4b4187be 0x11b62368b8c968b))) (q (q (w 0x2d66015802d0ae9 0x27125b7c10d0f35 0x4ec16e49c5892e 0x164c03383ca85bb) (w 0x21c2364b778b22 0xb760fd82dc88db 0x2de63fd859f0fd5 0x2102504ca0907b9)) (q (w 0xcb43454b7f85c6 0x139c28f46738ce6 0x2e6e0998912971f 0x23342c88991046d) (w 0x30fc31b86750cee 0xd0435185e7067a 0x230c0eb8a7e8683 0x1c042d6895a8cef)))) (q (q (q (w 0xb8c46c88228e03 0x28c2466c83d05c2 0x2c7c1bb495b8bd2 0x11dc2fb8c049323) (w 0x20422fbc2250806 0x1edc17482eb062a 0x323253fc2e91463 0x2dbc2584b1f83de)) (q (w 0x18d417e44b18966 0x18942684b6f8c5e 0x2fbe17188329773 0x84a5ffc27506ad) (w 0x2db20f8c1f114de 0x640088377150a 0x166a600c01f0046 0x19742668c038c7a))) (q (q (w 0x302e23c808a980f 0x2d922adc4790ab5 0x14544e24c0d8356 0x17c41e18b86938b) (w 0x2c9436384c4970f 0x21409387928d8f 0x19c26d4c13810e 0x2b545104c158eb2)) (q (w 0x2b5627984009443 0x30661bc837b0999 0x2fe260dc0091099 0x165a610c0df0bbe) (w 0x19741de81c9039a 0x2f6c4c845978fe6 0xef432e817507d6 0x260635389809323))))) (q (q (q (q (w 0x28560e681c91429 0x5c00e830f0f19 0x7417487710042 0x2f6e4048021002e) (w 0x2a443c1832910f5 0x5c0e580210642 0x308e0e4865d003a 0x164c2ef8a3510f5)) (q (w 0x308c0e481cd0cba 0x30b651a85c49847 0x103a611cc230ffd 0x103e0e681c9003a) (w 0x574617c5190aa5 0x108c2068451030a 0x1fdc0d38b95155a 0x72451a80db0bbe))) (q (q (w 0x8400e8233039a 0xea43678b7881b7 0x2e543f784030012 0xca451a85df01b6) (w 0x197c406878306ae 0x308c3f9840f0cae 0x8b40e681c9038e 0x5c3ff87710466)) (q (w 0xb1206dc021003a 0xc543eb891d0c9e 0x1dbc0e381cb061e 0x57600e8021002e) (w 0x318a116c41f0719 0xc8419487830ad2 0x576004815c8467 0x7400b87710fe6)))) (q (q (q (w 0xe3606d859d0042 0x125425e88fd09a1 0x7401080170ede 0x1a6c31c8b46881f) (w 0x2a443c183290ee6 0x1dc40e481cb0642 0x5c1c687ff0cba 0x21ca2b4c021003a)) (q (w 0xf6403a806f08b2 0xe142af89ad12d2 0xebc40184fd0b8a 0x1ffc32e8a15081e) (w 0x7400b876d071a 0x2a4606d859d0042 0x1fdc5a386a111d9 0x1ffc32e87731522))) (q (q (w 0x8400e8017071a 0x14de2c685369523 0x270c2d387691906 0x740108b47090e) (w 0x5c32e88030fca 0x1bc439458d897a 0x157c4d6896900ea 0x41c162864d0ed2)) (q (w 0xc543da830f0fae 0x2374222858d09fa 0x72c548866b146a 0xebc3b88803038e) (w 0x1ffc32e8a15081e 0x1db406d859d071a 0x15a4010801d002e 0xca45698782871b)))))) (q (q (q (q (q (w 0x179c4068a350642 0x36c1c685df0b0e 0x843b881c90396 0x36e3ff801d002e) (w 0xe362d7815d0b2d 0x5c0e580210465 0x30b20e5c1c9003a 0x8ce3ff838d0b42)) (q (w 0x167411981cb10f5 0x5c0108771071a 0x72e06d87ff003a 0x72a119c5af0b2d) (w 0xef450a41cb8bbe 0x46c072890c871b 0x25ac4e989390fee 0x1b3c3f7837f07ca))) (q (q (w 0x5742d087fb129a 0x7240e385af0b26 0x1ffc1c687f3039a 0x16740ae43e5875e) (w 0x5741f2842282bb 0x1ffc1c687f30392 0x195c2d7859282bb 0x36c0e5815d0ee6)) (q (w 0x1dc40e681c90ffe 0x36e00e80170042 0x1fba0aec51902e5 0x71c62d41cb8012) (w 0x36c5ed438d839a 0xf96187877081b7 0x2eb2207c2b51455 0x3cc48345698a36)))) (q (q (q (w 0x2fda2c3c29d01d6 0x61c32c845108a6 0x8d6075823488a7 0x1636075848d0955) (w 0x133c13984510301 0x7340e38bfc8d9f 0x1ed618d8024839b 0x20243f2c2eb01b5)) (q (w 0x200e22483cc8fdf 0x1562404c2e30f05 0x72c2cb49078d4a 0x72e0e385ab129a) (w 0x12ca2cbc4f3162d 0x109c2aa490d8a32 0x28562888554929b 0x12e2515c09302d9))) (q (q (w 0x193c2778505022e 0x30444ff8582822f 0x123c64884c493ff 0x6e0d3801a9523) (w 0x2d52569c6190991 0x18644b44b178c9e 0x2eb608684b696ab 0x1dd25aacb550d01)) (q (w 0x1dd25edc0fb0216 0x20a25fbc08100f6 0x14042a74bfd85d2 0xf0c4ad4c1188ba) (w 0x15de2bb84b69847 0x25725fecbfd11b5 0x11cc062495d808a 0xe3c3d84c2d8156))))) (q (q (q (q (w 0x32c22680c2871f 0x30d615988da8187 0x2ff25a1c4951685 0xb8c42d4bfd986a) (w 0x210a186c30d186b 0x4243e9830d1246 0x73c45280e50dba 0x201c59188d0861b)) (q (w 0x125440684b7008a 0xc3618688a50c96 0x1522403cab507b1 0x145400c453d8a7a) (w 0xf0c2664ab58a3a 0x244c4684c378cba 0xad432786dd15ea 0xc34097849503d6))) (q (q (w 0x2ee425b430d914a 0xc340208045092a 0x2c82022c8a5025e 0x145c5ee430d8c9e) (w 0x16262c4854a9643 0xce25dcc307163d 0xe6c3a8433984b6 0x192c46885a5112a)) (q (w 0x10ec2324bdd8eca 0x1dca232c54f0a96 0x192c0f54c3b80fe 0x296a61ec375096a) (w 0x310e28e8515157e 0x424621815102dd 0xe403d8773035a 0x22542d2821504f6)))) (q (q (q (w 0x5be03581cf010e 0x15e435680bf0c29 0x30f418685770a32 0x5bc34c82850c96) (w 0x169424c821504f6 0x21c03d88950ee6 0xd6433181cf101a 0x5be01c806b0212)) (q (w 0x1d9444a88451875 0x1ac14382150b4a 0xe40b787b1061b 0x66c48d416f839e) (w 0x1a66368814a8c2b 0x11843d8491b8212 0x94c0588927018a 0x20a2058c88111ae))) (q (q (w 0x5b261dc1df061e 0x2c461d823702a6 0x296c294852d08ae 0x152c18983030a9e) (w 0x5cc277851d0a2a 0x2572058c03d101a 0x246c05888bf0a32 0x1f4c084816f0336)) (q (w 0x229402288b3062a 0x64c1c740b197fa 0x147428a88bf14b6 0xe401e895d0a32) (w 0x4240c5869882df 0xd7c10a438f82de 0x22542d280b1039e 0x1ac18687b1010e))))))))) (q (q (q (q (q (q (q (q (w 0x22940e7816f071e 0x1f4a058c0b117fa 0x2c6058816f862a 0x2342186c6e905a5) (w 0x1ec4389837f0ea2 0x1dcc03f807b112a 0x93c4708bdd02a2 0x7ac0f387d30c96)) (q (w 0x52c52882b50636 0x2294058885b117e 0x1c7c3aa41eb97fa 0xc6452c80f7130e) (w 0x210c18d8923053a 0x9c17382e31052 0x216c0e788d703d6 0x11602288b30162))) (q (q (w 0x4240f5c31b0fa5 0x1a6645286dd071f 0x46c14e83190619 0x2c442d88d7189e) (w 0x114058885b14a2 0x2c442d81a50d32 0x1b760588804808b 0x6ec18d815d0fa5)) (q (w 0x1b741c782b5050a 0x2294058885b008a 0x2c620c8392808b 0x2db20aec46f16e5) (w 0xe745d6438f877a 0x1ba628a84b48dbb 0x243208cc3a70231 0x1a84546471f8212)))) (q (q (q (w 0x13f42cc854e900b 0x2594580870c901b 0x243603f878c91c3 0x148a094c12909a5) (w 0x6248dc403081a 0x12d24aeca850772 0x128c2778505123a 0xe861d08b7a94a3)) (q (w 0x11bc04585131461 0x15640d3855508f2 0x200c2674a31834e 0x28c63538a30950b) (w 0x205a546c1050295 0x28c440e47d58faa 0x2dce239808a96db 0x2c8c09e81371831))) (q (q (w 0x2eb64b4881e96f7 0x302a5eec06f076d 0x19145d74bfd88de 0x38607082f8975f) (w 0x209a17cc2a3163d 0xcbc2dc4c0b85d6 0x19c4cb4c19865a 0x1312033c5910b26)) (q (w 0x2072505cb251416 0x28a20dfc52f037e 0x237408f8441065e 0x6fc46f84c5164a) (w 0x6fe40b848906b2 0x22c1a286750d25 0x2e7457585e70d52 0x228432b833d182a))))) (q (q (q (q (w 0xb8c40781bf1052 0x169440b88210ac2 0x242ce85a10ed6 0x241a0dfcc0b0fae) (w 0xd161ac881d126a 0x206c4148ab11041 0xcf441048a1837e 0x25c52149078fae)) (q (w 0x1e540db847b0196 0x19643eb806b00ee 0x25e2514c1bf1036 0x115c30885cd09fa) (w 0x169c40f89b107c2 0x28a441085e70852 0x205c60585a5120e 0x207423c83448853))) (q (q (w 0x10a641488a10852 0x13f4239835116a9 0x179c50986750116 0xe1438987951042) (w 0x18321a8c8170b4a 0x175c41085e70b4e 0xd1433a8bfc9453 0x20841a88a13103a)) (q (w 0x10a45218a29103e 0x302c3eb88a1120e 0x6fc40d88290cb2 0xd4623b8b4c868b) (w 0x205a214c4fd09bd 0x36426848a18b4a 0x2c8c06e864281b3 0x125406c84b509ca)))) (q (q (q (w 0x3662b0865d0c96 0x1d4206ec65d1845 0x2bbc41046438baa 0x5406c4a299142) (w 0x13bc02084b8802b 0x17342eb899f03ce 0x158432587510b02 0x2efc1e640d98b4e)) (q (w 0x2042575cbcd079b 0x12542664aef8326 0x12045558794969b 0x23d2555c4ef08ae) (w 0x12043674b5580a6 0x4bc0cd88a114c2 0x13bc22b8c791036 0x109c28f84e7103a))) (q (q (w 0xef44104c238a42 0x147c4508bcd1877 0x30f66118829084e 0x310e3ac8c150795) (w 0x6fa433c82110ce 0x1e544b688110d46 0x206c43384570902 0x10346118829187a)) (q (w 0x109c277881d0a3e 0x219e450847d1032 0x308e433851117f9 0x207261ecc791051) (w 0x1edc4508c231556 0x228443b88670a2a 0x2c7c16a4867884e 0x273243bc621091a)))))) (q (q (q (q (q (w 0x206c32e84cd075e 0x144427188190012 0x120c5fe88170f2a 0x2286433845708fa) (w 0x162a4e6c6a31425 0x4142084aab825e 0xf2405e816d01f2 0x1f5c09784d70302)) (q (w 0x138c0d684e70cba 0x109c28f840d090a 0x31ba05ec8a10a42 0x2aaa05ec0bd077a) (w 0x11245a644858cba 0x22a05ec0bd0cba 0x2f621380bd090a 0x1edc4e681911021))) (q (q (w 0x1e52242c51509ca 0x148c2398ac915de 0x20a432b84850116 0x20642a785490a5e) (w 0x1f5c05e881b0012 0x219c21384ef08ae 0x2f641088a1103a 0x209a242c3291831)) (q (w 0x1e52271c0bd16da 0x13bc22b848112da 0x2f4605881109c6 0x219c17d880290cf) (w 0x19442718bbf179a 0x1f52401c0bd104e 0x115c4b687950902 0x138c605881109de)))) (q (q (q (w 0x1f56401881b017a 0x206432385fd0ccd 0x209c32886910faa 0x2eba272c4e5017a) (w 0x139440f45fd8ca2 0x139605e88270bfa 0x206a2fec6551555 0x139441485fd18f2)) (q (w 0x209c27184ef08ae 0x13962138b73017a 0x302c40884ef06cd 0x1e521b3c0bd09c6) (w 0x2d321b3c36709ca 0x175c3a844e58caa 0x115c34e8c3c8ca3 0x2f441384e309de))) (q (q (w 0x139428f436786ce 0x1396213840d0892 0x206c27285fd0115 0x209c271853f06ce) (w 0x15f205ec427017a 0xc4482436790f2 0x139625484ab09c7 0x2d3a333c12f1775)) (q (w 0x26c21a47d5810a 0xe044e443998732 0x3762d380dc9007 0xf6217ac2f50d15) (w 0x14c422c86870882 0x21e603d8a4690cf 0xf641f0804f076d 0x14c422c8548876f))))) (q (q (q (q (w 0x1a042218b249143 0x110e33588dd05de 0x1552302c6050195 0x290a4b6c559017a) (w 0xf245da49c98cb2 0x122429484e49487 0x28ce0868a3289cb 0x1254268865d1041)) (q (w 0x24744974a47825e 0x4f45214aab8f6e 0x24ee0ac893a95df 0x235449383130661) (w 0x19ac3458b2504c2 0x1bf25a6c7190e56 0x29cc1b046fd8a2a 0x19645644a73992e))) (q (q (w 0x2a5e3518a96969f 0xea25b6c32912bd 0x1f025b9c03f085a 0x31da5d7c817020e) (w 0x237417a88d504c2 0x2356335853316d2 0x1d72587cb0f0795 0x24c21e0c65f0782)) (q (w 0xc543e14931893e 0x7841624b699096 0x169444a4bb58c9a 0x2d5e3268b56977f) (w 0x1d7632f83c90eb9 0x1f1216ec65f05b9 0x2440d4bfd8636 0x10d260cc819104e)))) (q (q (q (w 0x10b44d24c23850a 0xe144bc49a58866 0x28d4222868a92f3 0x30f62e987770e16) (w 0x311618a830f1555 0xe6c3284c4780fe 0x2143c646518c96 0xc3c42f8c4513d6)) (q (w 0xde41bb880093d7 0xb8462389ea9003 0x106a4f5c12d0946 0x1344ec441b85de) (w 0x1a9c2d4404d809e 0xe245ac83e093b3 0x70631081c096b3 0x1712622c5af10f5))) (q (q (w 0x13cc5f04c478b3e 0x2f865f6854b0a9a 0x2fb660f898b18ed 0x10f42e9838907b1) (w 0x2b3a60fc5bf0e32 0x1df43868c1f07ee 0x2d02624c5bf0e1e 0x8b438c843d16b2)) (q (w 0x1ce42c28c49133e 0x130446e832f0e1a 0xb1c00785bf023e 0x2fd2260c4910012) (w 0x8b6116899f083a 0x307c21e80b30d69 0x13142478491124e 0x2e4c3be8b250996))))))) (q (q (q (q (q (q (w 0x2ce386870f0e12 0x237439cc2611649 0x17c13786a896b3 0x164421184550cbe) (w 0x307e0a9818497eb 0x24ea544c6a31511 0x164609493b8562 0x256e2d3895a9827)) (q (w 0x4a21a8c5b506a1 0x167c4d64129893a 0xd0632d8340935b 0x2dea08cc1130231) (w 0x16f420d4b7b8cba 0x2b3e2df8ace8837 0x30021a4c19d0691 0x7244c84c01882a))) (q (q (w 0x12c632584b09323 0x161a131c44d04c5 0xdcc43b4587905a 0x21de5498b4c86e7) (w 0x5ca549c47d1009 0x308c3614285850a 0x1aac6064b4d8baa 0x12ac53484e2981b)) (q (w 0x14fc10f44e38952 0x13bc2858c238aa6 0x31362e687509893 0x11f42f483bb17e9) (w 0x313e1cb864297eb 0x11f41e88c4909c5 0x12243fa866b193a 0x31b412288d498a7)))) (q (q (q (w 0x12243fa8c5307fe 0x2ccc57243ff8aca 0x12241fc84f718da 0x641bc875887f3) (w 0x296e52d8023003e 0x1584004859d17ea 0x183a572c3ff188a 0x28bc3e94b3380ce)) (q (w 0x146c59985e71052 0x313c312864d169a 0x122457283970baa 0x158423e80090b3a) (w 0x25542554ae587fe 0x25542f38c6892ab 0x17545a684ef0a36 0x197c4358a5b072e))) (q (q (w 0x16742448ae505c2 0x31142b0847d0012 0x19d4509495587fe 0x2eec29c4ae58d42) (w 0x20a407d86d1034e 0x20543ed8773145e 0x255457284890fa6 0x11f459740fb87fe)) (q (w 0x3ee4aa80fb0a26 0xffe64e87f509c5 0x14e65b281b11479 0xd2e1a380db0695) (w 0xffa368c47d1891 0x14e435088d10cd6 0xfe407d84890da2 0x214a29cc3d10aca))))) (q (q (q (q (w 0x3ee07d8539181a 0x13dc6368b3507f1 0x1cdc00445398012 0x2cac4cf46d181f6) (w 0x154c277895589c6 0x19ac3fa8c9d034e 0xf4424480090a72 0x10bc2a84a2f88fa)) (q (w 0x179c35088c50c16 0x242ce8a2f0eca 0x3ee36880fb08fa 0x18dc4cc82650b25) (w 0x167c3fe46d18cae 0x11bc23c87dd14b6 0x16742f38ae50496 0x283c11386a10d06))) (q (q (w 0x1d9662387ea844f 0x1a5c3ef892d1331 0x1a0c3b285e71426 0x11bc22a47658d42) (w 0x89c3b28a0e925b 0xb22113c0fb0012 0x94c63842c98b82 0x16fc5678bed0846)) (q (w 0xca445d83130bbe 0x21222e0c66b058e 0xa8c2e047658b4a 0x1fd464e85330592) (w 0x1674244866b0d8e 0x1d94163800f0012 0xb9c0df45c18012 0xa742e081bf8d56)))) (q (q (q (w 0x167436385330592 0x19ac64e8565044e 0x3ec41684890fea 0x3cc0df45c18012) (w 0x1242d2888f1106 0x12243fa866b193a 0x1b1e00480fb105a 0x16fc1518bed18bd)) (q (w 0xca445d83131296 0x7e44c386c70eca 0x17040f6806300be 0x1fd43358565044e) (w 0x2407d82c70912 0x2b44166820c80bf 0x1c644e98033005a 0x223c48588830eca))) (q (q (w 0xa8c15285a5037e 0x12ac27b82c9053a 0x124416805f1272 0x1fd43358c9d0aca) (w 0x17e244800901f6 0xb720dfc5a5167d 0x1d942d28831067e 0x13dc164829b061e)) (q (w 0x159449c84ab06de 0x12243fa866b193a 0x188a166c009037e 0x20b45e381bd0572) (w 0x19ac02f81bf059a 0x3ec2b280490912 0x3ec0048bbf0012 0x3ec00487df044e)))))) (q (q (q (q (q (w 0x1ad406a89d280bf 0xbd206ac74d1216 0xb363c384010a66 0xb7607d87df0011) (w 0x3d219fc5a50011 0x1b5428589390572 0xb3427189050592 0xfe433587f5193a)) (q (w 0x122419f888f112a 0xb742b280fb044e 0x600080070016 0x1f0401386150ed9) (w 0xb24277850b01aa 0x19ac3fa8c9d12aa 0xcfc447889507f2 0x12240048001105a))) (q (q (w 0x159402f80fb044e 0x324c166400185ba 0x3ec0008a0e800f 0xe5c60040018012) (w 0x2e1c780dd16c2 0xde41bd8a770f05 0x2742ec843480bf 0x212c000884c81ab)) (q (w 0x2a0410740fb90b2 0x98421e8ace844f 0xae646e8b250a92 0x2ec2166c51317bd) (w 0xf8c59941018202 0x158432e859103ca 0x19342d38751069a 0xcfe2d98bd685bb)))) (q (q (q (w 0x1d420c6c18d16e9 0x25342ac436f874a 0x10d621f87ce87f3 0x170621e843b1649) (w 0x2c61ef80b107b9 0x2602363c19b1255 0xb6c5e746d58c8e 0x1f3e0428a8c8ecb)) (q (w 0x2572441c37f1319 0x144c27645698ad2 0x1064482490b82aa 0x1cf45e38c0e8833) (w 0x9c2482c29d0912 0x16bc1e742718796 0x136025804c9273 0x31524a6c9cf1245))) (q (q (w 0x14444814955877a 0x1234178498d892e 0x273e25784ab0916 0x18745968c8910e5) (w 0x18744b448738b46 0x48a4e9cb2d0a0e 0x12342008bb70dbe 0xf82517c6210916)) (q (w 0x118c1c280770b46 0x29de23e8bb294b7 0x2f41fa893907d9 0x19bc1ce8085184a) (w 0x177205eca470256 0x110a128c2510866 0x13cc338854b02c2 0x14bc5ac43ed8a5e))))) (q (q (q (q (w 0x110e1a38a968867 0x19be27e8a471031 0xf82338c5cf1915 0x2a8a2cac3830b2a) (w 0x277c1694a818762 0x2a361d184b293bf 0x2812147c295051d 0x191419f4a058342)) (q (w 0x28c4337881c867f 0xefc04381888cdf 0x2e843c64189899e 0x12743ea83bf12ba) (w 0x1f5c26884cf0b16 0x16de32a85b7025e 0x291c40c812f15c1 0x19bc32a85b3103e))) (q (q (w 0x23822d9c5b7102e 0x19bc5d648e18a8a 0x12a22dbc5b7102e 0x195426884870cde) (w 0x24ba337ca471032 0x16043cd80390082 0x29fc2db866f06fe 0x134431584870c7a)) (q (w 0x291c40c85b30caa 0x2e144144041825e 0x16de27e8c7a8b67 0x207441087010b65) (w 0x252460588111462 0x10633180411036 0x31b22d9c52d160d 0x19be3be84010ba6)))) (q (q (q (w 0x1e6e38c878505e9 0xd3220dc41b133d 0x24c4f1492f8c96 0x25761e18bd49293) (w 0x3174591862b06dd 0x22c3eb85d50266 0x4cc2c5836f92ba 0xb6c3c649e38cbe)) (q (w 0x2aac28c8615193e 0xc5440c85610f6e 0x432f812d0b4e 0x206c27c8041104e) (w 0x217a4f1c81d13c6 0x52c01d8a318e3e 0x11e42a94a7f821a 0x29fc51883ab0a2e))) (q (q (w 0x69c171881113d6 0x28c640e89e3025a 0x320c03b85c10ea5 0x205c4d889ad17d2) (w 0x22c1d783bd082e 0x4cc4ae858b099e 0x1dac51888191832 0x204c41189e3103e)) (q (w 0x10441388290cbe 0x201c47089188ea7 0x208c40b89b110ce 0x1d743c648079026) (w 0x16bc0ba87cf0c7a 0x207c1b488071736 0x19ac42f819b025a 0x162c1b788290ea6)))))))) (q (q (q (q (q (q (q (w 0xc4c181865f1832 0xdbe0208819025a 0x206c29784891415 0x1f3c1e0878d02ea) (w 0x16743b581bf0ac2 0x217c096819b06de 0x20a440c865f058e 0xdbe02088270ea6)) (q (w 0x13e21e0c48d01e9 0xd745f0436f86de 0x14bc54a88dd0866 0x20444f588170626) (w 0xdbc523881b05c6 0x20a440988230ea6 0x16844f58c1886df 0x1a6a3a9c041104e))) (q (q (w 0x204555475d8c72 0x1edc4f4878d025a 0x1e541438c308f1b 0x7ee0f681fb0f1a) (w 0xc540fd89290d35 0x197c3a98817025a 0x30642f3881b0012 0xdbc02088270b42)) (q (w 0x20bc04541fb89f2 0x22e2f38ae50d42 0x194411b89990559 0x16ac2f985610c96) (w 0x13943348c9c855b 0x13f4262852d0d36 0x1d7415688190912 0x1d6404583af103a)))) (q (q (q (w 0xf442d58b9d0bce 0xdbc32f88230fae 0x7ec40f85611036 0x175c602857c8117) (w 0x7dc58784491332 0x30542d387591886 0x1f5c2b0865f09b6 0x6fc60c864b06de)) (q (w 0x10416388270116 0xdbc2f381fb103e 0x22c31c88f68117 0xdbc32f85e70d36) (w 0xd12045c08b027e 0x22a09fc6830d46 0x22e410836f06a6 0x24320dfc1a1185d))) (q (q (w 0x1edc0cd8aab0f9e 0x1404574854883ef 0x2b2c517896883f7 0x1d447584ae855b) (w 0x8b424683e1009e 0xab4401845d0702 0x2adc14888130b4a 0x1a041228823090a)) (q (w 0x203c335881909fa 0xd1602088270116 0xdbe40b8c3b18dd 0xab45178161056d) (w 0x1a0412281fb1396 0x58627e88a10cd6 0x20341c08165095d 0x58429582ad09fa))))) (q (q (q (q (w 0x208c1b788a1068a 0x91440784bd1026 0x4fc414866b0d02 0x206440e84fd0116) (w 0x270c29c8aec82c3 0x14bc2d2866b0fea 0x58440d8c190912 0x2074411813f1052)) (q (w 0x4fe02088271032 0xbb20b0c3270d71 0x4fc156c08b0082 0x1d450c8b26827f) (w 0x2a042968b41009a 0x2a24621404d8762 0x20a448388e6856f 0xbb6045804105da))) (q (q (w 0x24740fb862d13cd 0x31e42828a510f6e 0x1fd421e80bd090e 0x204c4118957086e) (w 0x7ec5fc84330946 0x19ac523881b0a5e 0x291c40d8b8507da 0x2f6411808b101e)) (q (w 0x132c26086090099 0x305c1d884590c3a 0x7ec05e881712ae 0x10cc5fc83ed0ce6) (w 0x19ac40d8b850a5e 0x204c41182ed148e 0x104413881d101e 0x13609f84a30116)))) (q (q (q (w 0x282a045c675172d 0x3642978633090e 0xe6c2b0881b05da 0x1dac5148821102e) (w 0x4fc026859d0b4a 0x1060208827103a 0x2622026c5d50c1d 0x1aac4b640bd8bbe)) (q (w 0x14fc1568359126a 0x7bc11340418082 0x4fe173804081b3 0x2d5a0fbc41f136d) (w 0x2962113c5610b4e 0x198c63a41c18382 0x185a156c2b506b2 0x2e1446442e78256))) (q (q (w 0x4ec3b442ed9072 0x191c25a413b93d2 0xdbe09e8b38868b 0x11521f6c2e70301) (w 0x9d403480bf817e 0x7c0c383c504da 0x5c43b48155027a 0x2a4046819d13c2)) (q (w 0xdbc0c043c5812a 0x2340ce83c502d2 0x4ec176436f8152 0x1ff445a818109ba) (w 0x4ee28a851902d2 0x5a623882690191 0x17d413c80c108a9 0x23417340c19192)))))) (q (q (q (q (q (w 0x2fe02e80be84d3 0x2fc03484490191 0x61c136827504ce 0x1da40aa801f04d2) (w 0x67409d89e102e2 0x22a4054808d012a 0x14544f9413b86de 0x9d605c818484d3)) (q (w 0x2e14454893b1585 0x307c0c082991072 0x9d446481530ff6 0x54c0b88519116a) (w 0x24c3fd813b046e 0x9a43fe80ab011a 0x32209dc095033a 0x1da402c806304c6))) (q (q (w 0x61c145815104c7 0x214419d8c1f030a 0x9a43fe80ab0276 0x254049819d0ff6) (w 0x1ff209dc109011a 0x5540a8828b04c6 0x6740c28c1f030e 0x24c19d808d012a)) (q (w 0xac417e42638ff6 0x1ff411b87690cf2 0x9d605580a9014e 0x24c3fd833b04c6) (w 0x9d2131c08d012a 0x23404a80930ff6 0x22d45f380c084eb 0x19403188a902d2)))) (q (q (q (w 0x1ff43b4813d00b2 0x5540a882370236 0x9d40c28c1f030e 0x254049819d0ff6) (w 0x16609d889b011a 0x32422482e700d1 0x2ffc1368267017e 0x1fec05c8299046e)) (q (w 0x8bc173897080cb 0x1fec05c829900ca 0x1ff40aa83ec80cb 0x23404a819d00ca) (w 0x196049805904c6 0x1943b4815107d9 0x13b2032c08d033a 0xbdc17980e302d6))) (q (q (w 0x1ff411b8769093e 0x2ac05480a702f6 0x23402c806502fa 0x1663fd8093012a) (w 0x1640ce80f902d9 0xb84020405982a2 0x1a628b8a8c80cb 0x2bb205fc2a505f1)) (q (w 0x12ba060c52f0fea 0x175c58e413b88ce 0x4f61b1833b0686 0x2fea0b4c5fb048d) (w 0x5ae244873d046a 0x1de43408c9d0ba5 0x19ac297831902d6 0x31e20bec4fd105a))))) (q (q (q (q (w 0x1cf43a3896b17ca 0x13f4244882d120a 0x7ec5db422f8a5e 0x91e335831911ba) (w 0x12ca131c4211661 0x99e277867f14d6 0x2cc213acb450d35 0x26fc25780330ada)) (q (w 0x19642c542799246 0xac628b83948517 0x203423242e1821e 0xb7e16f804085cf) (w 0x2292150c2a11851 0x1f0a176c8b30002 0x24f2179c7c50002 0x177217bcad70002))) (q (q (w 0x444e42f9844a 0x122c56542fd9156 0x75c25584af03ee 0x19ac4df89a1048a) (w 0xcc639283308687 0xd8e0cf8a0d0519 0x141418e83090571 0xdbe2ef8a348573)) (q (w 0x62198c6bb0661 0x3941334395874a 0x99e0eb886f0f3a 0x30fa1e2c3130e1d) (w 0xfb627585e70c6e 0xba417589a30081 0x1bc43942e585ca 0x107e1c285a307c2)))) (q (q (q (w 0x10f6174830f0081 0x183a238c45718f1 0xbe64cb86a905f2 0x102242cb8f02d9) (w 0xace15984b385d2 0x40e15581030589 0x52c43a807b06f5 0x137620b87188983)) (q (w 0x2a32272c5291401 0x161a276c019156a 0x1c0415944f980a2 0xb4c27c82d08a2f) (w 0x2fc16b44f9853a 0x2fe163800f05a6 0x69c424868f0aa9 0x161e24485a910a2))) (q (q (w 0x1c742aa885d13d9 0x161e0d38587122a 0x1a9c2c386d51095 0x18ac4c04587909a) (w 0xca44278587168e 0x161e17286530566 0xfb22d4c5f10d2d 0x1a7417585870642)) (q (w 0x213a1f6c2eb0b0e 0xd3a2c3c2eb087a 0x19244c041f383e6 0xd3e2c3830f0082) (w 0x303c18c830703e5 0xb1c0078a3b12de 0x2424159884b053a 0x194c2d686a70e02))))))) (q (q (w 0xd3c172885507da 0x21420f9c2eb0b0e 0x161c1a781f313b2 0x7ce1a7871d05d6) (w 0xb1c00783191771 0x32c0a48284869f 0x5a418d87bb035a 0x15f421582e90082)) (w 0x2d7c2ea8643134a 0x16b40f986450ac2 0x14988f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(2,2150150837085366486082543669100548),(3,123315119551116292538335298),(4,66527433515093),(5,1040457423105220809),(6,26643038307),(7,1491011),(8,126458468614348),(10,69823915677937124003561619),(12,119860593524869),(13,123708950937735),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(26,7674638256168252850309),(32,1474612),(33,9408654726442077364369),(34,139649050722388),(38,8781695140107338227888),(44,1026907036569444452),(47,7932829615108083712054),(48,963883583378350223),(50,1499188),(51,74357719601440902302056625),(52,1013427027905249413),(60,391858251249393671),(62,68916188101871350077071460),(65,7859249834636969386117),(69,140203236483262),(86,837764099563708551),(88,802216581217963555740656402436),(89,1416245700833052628831042351110314079472173100),(92,140200551743650),(93,69826370822199),(94,9445777915210573406300),(95,3910988997042844647428),(96,314468810091780099597882982472),(97,7637744768020833730696),(103,85232664866591971570057243),(104,1148522370732286124),(106,8117504253867792375965),(108,468404601172123684),(109,1573027),(110,127008962699471),(111,9187550532977523703905),(112,74357940935338842264133787),(118,454892702778236933),(123,3099179116718851145732),(125,9150598488138068787264),(128,1098999269652930707),(129,1098995419214807187),(139,64383048409795003325096029),(140,69218862224589580804358277),(144,3911160158018880258092),(145,10256777048639016419346),(148,135254360244371),(156,14429905043),(157,110016271425549869557055508),(158,633902075463985433723507564706),(159,1581108),(160,968389382095954055),(164,75264155698209747434086464),(166,139650862661685),(174,136904298954959),(176,117571946960034927953240108),(177,262463238002839705312464781316),(181,982953711112097338786042011701),(183,139648446742593),(186,127008023060627),(190,38387084558476216522694709),(196,7933005264291187835025),(198,35738288889873),(212,140750441922705),(220,123705862881296),(222,27381235811),(223,123709354016925),(224,47833655205895),(225,120960709206197),(226,1031445275242807497),(229,8523427196880339017832),(230,125908377215139),(238,10773348927599370608644),(243,98967590576260),(244,125355869642884),(245,139648446742581),(248,4686022491054524137479),(249,16711999584),(250,1324087980348203017),(251,8187912261),(253,67076719624269),(254,12819161239),(258,14905446628856175190060),(268,140204511649967),(270,1148544913002537110),(271,10805313564),(272,53332018872340),(273,1806001728584532012),(275,127008962420909),(276,918837137985609860),(277,10804756496),(278,572014332448677958),(279,314467298934492069412349599797),(280,109412145643655),(281,127007083225174),(282,14647097636781151133702),(283,102266259734690),(285,1148543814094602336),(289,1008892638194090080),(291,2576128492272010163367046256451637),(293,1153052362061512877),(296,15906668685),(298,32038895664264827327799312),(305,4021840607618468773892),(307,959326101237964853),(308,986405427121201300),(309,2576128482901506738140630264987654),(312,4990047236500344315688311944822918),(313,7600779218981177393286),(314,77078097870500593183211686),(315,131401304367238),(316,227806659706406170068550778900),(320,292764215503224849),(324,123705863176220),(325,140202431144086),(326,106115355779234),(327,102266460979345),(328,69825498669118),(332,105015642783906),(335,7010550964266418225297),(336,549493036447866899),(339,3136266277794537988117),(342,66524816007221),(343,7748456756011550802067),(344,1013427027905683604),(345,17047691390),(347,9408879935014238224577),(348,69825498693661),(356,302087596051906424127971934258),(357,8032106581893267862889342724923406),(358,140752589643933),(364,9371648620262064889941),(365,9076843046387410083975),(366,589330793846625478553500041397),(367,12953509940),(368,1013427027905683637),(370,2039862),(371,101553347930357050122698768),(374,9371959417022582866041),(376,262470492295739760873408970758),(377,8301998720048258031644),(378,1648387290794016846),(379,68010121097625910757654649),(380,589329584810030817840565903494),(381,140204444541025),(382,1035951623716372601),(383,1153045214430617760),(390,38085074315865061505466390),(408,32038895686787773938122796),(409,1432213955031851062),(411,106115690905654),(412,38085074311363111413973031),(413,106115691282594),(414,1148544911525945506),(415,136904567431383),(416,9408884439711967797410),(417,314468809907290135913774358548),(418,1121517267790217364),(420,6752283039184582787217),(421,140200551833772),(422,1099008066954502308),(423,3910957470745605849092),(424,1153047412447191216),(429,1026937826452086931),(433,8117436684477937197204),(435,604186074354943536044002050096),(436,6778691661),(438,80273342496835),(439,16040058942),(440,2150158273491089243907087965470759),(441,262468981064588184402272632836),(442,8117526758669507674244),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(453,9408879921819226218658),(454,1062977070777933987),(455,1040455223410761924),(456,11953940561512800755716),(457,11953940565911115702276),(458,1031444175261311109),(460,71334740861516989435453573),(463,604184865318429932429323190405),(464,1031448024021835924),(468,954875284611965060),(469,1026932878649892996),(470,1026937276696404100),(473,15053115172981817532478),(474,1468216364308684806),(475,98531291608713162979352644),(480,83419017873729301931794436),(482,1842030526073356334),(485,963883583378350214),(486,74357424394980130358362311),(487,1035945575865442438),(489,314468809722737115787904327700),(493,1031445275242733749),(497,954878033323925636),(498,864771401797632053),(499,136349911810113),(500,17614238573116594006839822205619388460),(505,1044949476249747591),(508,140752589529248),(510,1153061709118496958),(511,2576168107259887873275469148864584),(512,15053020595190753755202),(514,923326993851793540),(516,468429889805025285),(517,932334193106534532),(519,105565331071029),(520,986377388634980484),(521,57179235549189),(522,119860593524899),(524,262473514794769751731304177668),(525,38386789261939053112442908),(527,32040260844942165887533129),(529,1071984270166769830),(530,1026935627428962436),(532,436895897998598161),(537,69825498636335),(538,8523472967),(542,2039873),(545,17114652865),(547,6383294111765882896517),(549,468414497783316497),(551,136349576364152),(553,9408807865323961450646),(560,53331481591825),(562,101553347930352102320373776),(563,1639370194458026028),(564,8523210791),(566,1044962121036144785),(568,941322147619110999),(570,123151745204276),(575,9076843046387410526383),(578,554663938573722380965011161228),(585,14757823148216879308818),(592,468414496642482183),(600,8560320695476474642612),(601,2039860),(605,1130537661654278292),(608,522459663977790119690865098897),(615,14430027926),(618,9150598491985956544632),(620,9408654724793481052317),(621,140203236565158),(622,14942785995908504469570),(623,436899746289295377),(625,247615816471723975772100722760),(626,53332421566486),(628,9150242665829321703544),(629,140204444541154),(630,8043739796118229385349),(634,572010485097168925),(636,3173222820734921252885),(641,436891499951816733),(644,57177154953221),(651,16711999614),(656,123160135106716),(659,436900846606229533),(667,262472306053458114634320543810),(668,544985588530061384),(670,866596112242166784197556568142),(685,1153045214430601409),(687,57181383336013),(689,15436906723),(692,557138912068595405627115962525),(695,468429892288651341),(699,73753072138612911082086548),(703,1062977070777794724),(706,1823994134176776196),(707,16711942240),(708,8275485590898055752009130818682912),(709,135254628819094),(710,50583239565331),(711,1013430876330582176),(714,468429891751714824),(715,7248552027),(716,5704917069),(724,1153061707843231934),(728,9187519004480523280566),(729,436896997912944672),(731,53332153114692),(732,32038895664266476729499676),(733,14647106643980540108804),(736,8523489359),(738,10939777124),(739,14499438109750301179908),(740,4685909891720541708343),(741,136352328237109),(745,1639370194458083372),(753,201219084509230),(754,201218077605934),(761,9408884439714383716527),(763,76775349870719781553152165),(766,16711901399),(769,8781695141207319584934),(770,77682080885699778205286536),(772,57181383442477),(778,14765236371),(801,1099005318041018564),(818,311992929939422362203222278210),(819,118210990080145),(823,1010191112280821755587106193452),(824,67076987985997),(825,69825297080375),(827,125351507066933),(829,936835043887792261),(830,454916894517534793),(834,1013431426018943123),(839,995351048691007561),(843,140754603065534),(844,139647976980564),(847,941361730507317316),(852,100067236438150),(855,1751936540138848260),(856,436895898602283028),(857,1769950938648330244),(858,1787965337157812228),(859,75264192591709437846044764),(860,1751958533056086060),(861,1769972931565568044),(862,3318039),(863,1842008532686258180),(864,7748447747163028619411),(865,125907840344228),(866,572004986733994039),(867,120409275211926),(868,1182081069770091215976833608105109136569597956),(871,7932820612307949322374),(872,631425288912419899384035377314),(873,262471398990104467996261335084),(876,17114521813),(877,4649056923323908587559),(878,1098995421161267333),(879,3350807),(880,3318043),(881,3350811),(884,9002997513400737833108),(885,3318049),(886,3350817),(888,32947139744644019507281964),(889,3252517),(890,1148520720055378070),(892,3350821),(893,9150598490336890814584),(894,8080633258976881049740),(895,3285287),(896,17114800359),(897,3837359656632313847816),(898,105563250786368),(899,9371648620261259255829),(900,1783483730447679532),(901,14352044320389790793794),(902,1819512527466643500),(903,1842030525603495980),(904,32038895664264827462058000),(905,468427692459982865),(906,9445881511201511907504),(907,14499618272979467206722),(908,14942340130748496445506),(909,14647120165776485146642),(910,16710631476),(911,123709353918621),(913,9261364524271848161428),(918,127007486189734),(919,896273505350877192),(921,3219781),(922,3252549),(923,126459139006569),(924,69825297113135),(925,91267921698916),(928,3252551),(929,3285319),(930,1824000734870953990),(932,55529028624404),(933,123314344747336099095494722),(934,14610298737421724516418),(935,968379483134885942),(936,1099008066954502340),(938,47832917008403),(939,3318097),(940,140203236565190),(941,3318111),(942,1148553160883331262),(943,2150173130585465956269840052797468),(945,8560320698774204096645),(946,74357498236005664750207111),(947,80273342496875),(948,1026900988382969956),(950,900800198816596040),(951,954843394345042004),(952,864771401797632064),(953,1143994578694602878),(954,963850593599782998),(961,819735405523927094),(964,126453636186244),(965,1008886589873487968),(968,8781695141206782714022),(969,657604719426961424),(973,314473646127117967488862224450),(982,486439341452091430),(985,454892702778163205),(986,702641815212294197),(990,140752589553857),(991,486445941139210293),(999,905311496569012357),(1002,950370033166598281),(1004,30225949719762040749342724),(1005,127008694149255),(1006,981897982156275784),(1007,125357748330601),(1008,549493036112338997),(1009,1031441426616492168),(1010,2039971),(1011,1117012568181407864),(1012,3959873574),(1014,86321663098964),(1015,1335416),(1016,40545916528959928319303275651009159238),(1018,69824827506767),(1020,17114603665),(1022,1026940575633997924),(1024,69822882403525879189782660),(1025,436895898602676297),(1026,9408884439714115485872),(1028,869275001425002550),(1029,1076487319165960318),(1030,53332018831392),(1034,125909182521477),(1042,31435797989182994966487072),(1046,67),(1047,9445804950009323200717),(1055,936844940499099784),(1058,125908377215123),(1059,9371972920119111884869),(1067,614084758006465190029912342648),(1073,8043636202331213807758),(1075,38387896246746154290192452),(1077,1108012517094449353),(1078,14430150839),(1079,486445941139406884),(1080,8781713156154913759408),(1082,720662262109577349),(1083,38386863166017186210267190),(1084,936836693155217543),(1085,127558852305022),(1087,1116972980930379896),(1089,887264658506457141),(1096,14462814842529937571886),(1104,572010485164662857),(1111,436900846203306001),(1117,572024230267854903),(1122,9445804950009255952588),(1126,876598),(1130,4685950426316345557036),(1132,12885778485),(1134,8523595838),(1135,51682885672982),(1137,59379802611780),(1138,69825297276990),(1140,1148536116775297159),(1141,1918587496001439842308),(1142,140754603065555),(1143,67624126308374),(1144,140204243271867),(1145,34088551882774),(1146,1918587497101152796676),(1147,140202162667670),(1148,17114521810),(1149,815239504021577868),(1150,10134519894),(1151,544991083470569508),(1152,1130520617948717189),(1153,120960574963893),(1157,1126023616599310493),(1159,87970863448087),(1160,3837377681477190885412),(1161,1040449725517078678),(1163,572024229194113079),(1165,123160135065756),(1166,81919253839900),(1167,3173137230899041058820),(1168,1153045214430568608),(1169,30240126828564),(1170,819737051435286580),(1171,262470492037476332793191841836),(1173,986392782737481878),(1174,1071980420265459854),(1175,1062976521022120100),(1176,74357940935342691024519315),(1177,1044947826982305928),(1179,88521222914112),(1180,8597146621932096512134),(1183,62871706577752443885592712),(1184,127008023158934),(1185,959379434061930644),(1186,905311496099233937),(1187,136903425425460),(1188,7674624745370176069774),(1189,571992890495352870),(1190,262463237633904823839481896966),(1191,74357940935341591244529842),(1192,1044947826982289544),(1193,7859114702455671259283),(1194,8560329699926614810769),(1195,33551602609416438540681262),(1196,604184865318429929676785188902),(1197,1108012517295775942),(1199,53330676531217),(1200,436900845800923153),(1201,118209647976595),(1202,69823350824992),(1203,14905446628856108105760),(1204,454914145604223049),(1205,572010484829167686),(1207,34088551882790),(1208,76773873915004057493356686),(1209,81919790981188),(1210,15905800284),(1211,140754602811582),(1212,3984965149814021595209),(1213,15905841244),(1214,16510542037),(1215,468429890140897318),(1217,54431530385428),(1218,436895898602479645),(1219,47832447107091),(1221,69822679752751),(1222,123709756711093),(1223,8412616123095850721344),(1224,70126220901799928511668391),(1225,490942942623146004),(1226,1153061707842945186),(1227,100067437764742),(1228,1148555905367113890),(1229,9445804950007846592688),(1230,454903698095915016),(1231,8523710556),(1232,414377898519330836),(1235,454914145604149268),(1236,1098996520874180756),(1237,855786744276295830),(1238,4464566976134219612168),(1239,83017289097254),(1241,932349587208978577),(1242,8412616117598292582454),(1244,16845209692),(1245,14905446628855638130717),(1246,47834460299284),(1247,59379802611732),(1248,7248511027),(1249,67075914219597),(1250,140202431127709),(1251,69825297104947),(1252,1148536115432882338),(1253,436900846605959197),(1254,140204511649985),(1255,32039928803546089866297350),(1256,1148553160883396798),(1257,468429892288618569),(1258,6715317457704702353462),(1259,30240126844950),(1261,3025504733163744821267),(1262,8560320698775009263749),(1263,391851654649405462),(1264,990909026748571795),(1266,1031445275242299525),(1267,7748434238013413949587),(1268,117110270566547),(1270,105563585773621),(1271,47834460495901),(1272,118208238616711),(1274,1031444175731146949),(1275,1022438075987558469),(1276,8117346603139205333137),(1277,414377899861377029),(1278,135254628819142),(1279,4949474988141426546028659145416852),(1281,140752589545632),(1282,1153045213625295005),(1283,1153045214363123869),(1284,4990062091780815524022745003753480),(1286,990894733097410708),(1287,126457259958377),(1288,117112082825397),(1289,140754603163879),(1290,1153045214363558048),(1291,118211795779765),(1292,51682885427219),(1293,1040457422433992870),(1294,468418346611146769),(1295,855780147206471825),(1296,28412966872730374338822148),(1297,8560329696077853819015),(1298,8301827554674377588872),(1299,8117310574342186369157),(1301,6383294111765882896529),(1302,9076897086833086054523),(1303,21103644581454906052675932435790618668),(1305,1098995421160743045),(1306,8523726910),(1307,100066027642934),(1308,9445881518896952213666),(1309,69822679785519),(1310,15436316737),(1311,109961632350273),(1312,1153061709118619711),(1313,1040449725516660871),(1314,9261364533069014925476),(1316,454903698095996936),(1317,53332421550148),(1318,9003002017000365400221),(1319,572010485097603104),(1320,9002970490146122342452),(1321,1013428127954018461),(1322,1148536116574019785),(1323,981897982156210240),(1324,47832447205383),(1325,454916894383218705),(1326,468427692459999249),(1327,140200685994144),(1328,14430052487),(1329,4649056923323908603948),(1330,125357748953229),(1331,564567156693471051243937071261),(1332,876636),(1334,1117010915222388856),(1335,69827176046639),(1336,1031441426750709908),(1337,1000293939048493144323469443104),(1338,140200685994141),(1339,17114603721),(1340,90716688924680),(1341,486445941138825221),(1342,127008023134409),(1344,3837359664329499680776),(1345,55531914469381),(1346,8486470662738666504326),(1347,14315123789751604518916),(1348,17114456257),(1349,3837377684772437008389),(1351,468429892825489444),(1352,59379735519302),(1353,9408884439714115428528),(1354,69825297129531),(1355,140203236270270),(1356,105557411676212),(1357,57177826041861),(1358,1148544913740849353),(1359,9113790571682171748500),(1360,572024229395554336),(1362,108312969494662),(1363,468429892825415716),(1364,65894242622850078675615876),(1366,589329584920792349826102902918),(1367,1040449725718405270),(1368,140203236450505),(1369,53331213131793),(1371,572024229395554366),(1372,633902377916810261919564226722),(1373,109963444289600),(1374,73752740119739232385466516),(1375,932341890627543180),(1376,127008023109777),(1378,109955995140150),(1379,73752592523262044281241748),(1380,1148553157863030941),(1381,269902968788186869195566759980),(1382,32947139744651717431099458),(1383,499942443484299308),(1384,1819512527936503857),(1385,67625804152854),(1386,123314344747336098625716290),(1387,981902380337037398),(1388,123155436830816),(1389,436895898267099168),(1390,1044949476249731217),(1391,1148553160883462334),(1393,21103644601263457654040081686669410348),(1394,140203236532443),(1395,1648387288914878542),(1397,77078097834465200235462856),(1399,127008023134343),(1400,1040449725382860936),(1401,1117012568382709880),(1402,73752887671172173986431108),(1403,215421516141055859897210675204),(1404,1148536116573946006),(1405,69825297129527),(1406,53332622712861),(1407,7563957791726800871560),(1408,122408425186410819356295234),(1409,35737819275296),(1410,119688342092277903713206338),(1411,436900846203641888),(1412,34088820334630),(1413,120960574849181),(1414,53332622876704),(1415,631424986976031819071848169606),(1416,14905446623357811671084),(1417,1108003719927218247),(1418,968391031363379333),(1419,8117553797861740028052),(1420,986376289861664908),(1421,127008023060630),(1423,262463237744594294381683556356),(1424,1153045213960839328),(1425,1040449722295435396),(1426,8523726942),(1428,8117490718327281189009),(1435,1121517267924459677),(1437,9408947490108965724358),(1438,1076486768202145926),(1439,109955995058228),(1441,1121514519011033236),(1444,1044961020786016365),(1445,1044961021390258340),(1447,1148536115432800413),(1448,1153045213423599773),(1449,62870636653085369849487496),(1450,2619671861042086060036),(1451,1044961022799421613),(1452,8523595823),(1453,10219973647878851231810),(1454,685850821877394178768682688578),(1457,53332421566496),(1458,140752589496480),(1459,52232909922324),(1460,116561118724180),(1461,8560329705424642711685),(1462,572010483352526865),(1463,135802438246557),(1464,6510256195),(1465,116561655931021),(1467,609138438975003871660595593416),(1468,1026930677142986857),(1469,127008022741124),(1470,8560329692229227577479),(1471,136352394838070),(1472,2597141),(1473,87970997764105),(1474,572010484829003831),(1475,9408884439714182652111),(1476,140752589652169),(1477,9187518998432538239112),(1478,8560329696078257004680),(1480,123709823721632),(1481,2576128491667288936085707345477676),(1482,589329584920792348176835461254),(1483,140204511649982),(1484,990910129817403540),(1485,1040449725517078711),(1486,9408884439714182586569),(1487,905311496099233927),(1489,1842030526073315374),(1490,1148544912062988454),(1491,720658413684662405),(1492,1013430876330598560),(1493,123709823770784),(1495,900801843922632732),(1497,17114603728),(1498,1031423832416952468),(1499,2576128490155799620174094440783916),(1501,110510986133649),(1502,140204444647625),(1504,1098995421161300116),(1505,140202833617072),(1506,87970862522377),(1508,959366236768223379),(1509,14430101639),(1510,140202431144134),(1512,1040445876622377156),(1513,1108012516356276359),(1516,16846086279),(1517,963869836059918422),(1518,12027664488512434528265),(1520,2150175606767148711559750597574688),(1521,391858251249369095),(1524,4464566973385440542788),(1525,1022438075987951764),(1527,116561185243190),(1528,1040457422434017446),(1529,1148544913942175945),(1531,963850594338021462),(1532,69826371133527),(1533,53332153114644),(1534,117658213859381),(1537,9076870067984168173734),(1539,1071983719337214118),(1540,1008926177124515936),(1542,15101141185),(1543,55528894382100),(1544,53331481927712),(1545,110511053152272),(1546,140203236565127),(1547,572004986935435337),(1549,7896071221203576725568),(1550,119687567288493311217205314),(1551,855786744276295822),(1552,75264192600716634617552983),(1553,123709823778844),(1554,120960574890117),(1555,9076870067985173766183),(1557,69825498636350),(1558,932333093527847048),(1561,9076870068535266394247),(1562,139650258681920),(1563,127008023134415),(1564,2150158273491163044391432973639684),(1566,21103969156960153774326526741991374892),(1568,1071984270166507591),(1569,9408879935014238273736),(1570,127007083225214),(1573,140202833838225),(1574,1099005318040944749),(1575,1099005318041018569),(1576,77379554472070717170253980),(1579,139646432968758),(1582,14430126263),(1586,32039854985043497655476270),(1587,25994340339658275512434692),(1590,7248502869),(1591,1761478),(1596,572010485164728400),(1599,53332622925904),(1600,6107603012),(1601,55531444805705),(1603,468429890946179080),(1604,468429893161099269),(1607,2576170584953281332432423753203756),(1612,982955826473932655269106728983),(1614,67076048461901),(1615,1031445275242373253),(1616,4295409716),(1617,86321596080263),(1623,46732935602181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21242d184fd1221 0x5a60eb85ad12aa 0x213433e822f0a2d 0x5a617281f302d2) (w 0x25408088790809 0xc6c3dd81ad0a3a 0x36c0b4884b0c8e 0xa160a4885108f6)) (q (w 0x2d0c56e863d04e1 0x4341d18647096e 0x5a4142884b0026 0x11ec0a488510e3a) (w 0x16b417282c70ca6 0x18f43b241498806 0x40425a84ed080a 0xc6c3dd851d0212))) (q (q (w 0x16b432986470e3a 0xaca0b4c4070806 0x19f4424822f177a 0x134a142c2e503e6) (w 0xef45c5863d028e 0xb9416386530b62 0x263c2d1871287db 0x21341f684d39092)) (q (w 0x212c0a48799050a 0x15940f980db02d2 0xfb62b284d2850b 0xf442d8822f1099) (w 0x18a427582b307da 0x1e6417282c7050a 0x36c0b4884b0292 0x2dec426414983e6)))) (q (q (q (w 0x13ac42482b30b92 0x15846278643072a 0xb940a488510c8a 0x5a442584070806) (w 0x52638e81f301b6 0xb942e482fb0565 0x42444184b682d3 0x1584428831b0f76)) (q (w 0x3084424863d0aba 0x191c380871d0566 0x7cc42481691096 0x7ca0b4c84d0b5a) (w 0x1c04159884d1842 0xfcc17c42858b5a 0xbee1dd872d05f3 0x145452b85e908d6))) (q (q (w 0xc6c3dd8109068a 0xb1c142863d0ac2 0x5a417480410292 0x5f2142c2e50b5a) (w 0x104142884b045e 0xf4438082e90566 0x7cc172884d02d2 0x5f62fe8a5682d3)) (q (w 0x194c31e84cd0786 0x5f2117c1690292 0x5a411780df0bd2 0x37e0f985ad0292) (w 0x37a02dc05b1805 0x3cc1a740df85d6 0x75c488414981d6 0x5f624b86e882d3))))) (q (q (q (q (w 0x288a0f9c1a310f1 0x2c7c168422f85b6 0xace310848d050b 0x1e8206fc43d01bd) (w 0xc0449342db96da 0x2a41aa818485cb 0x61451584d8830b 0xba607f8151030b)) (q (w 0x1f12180c0191551 0x2821a2c84d062a 0x28606480c50492 0x1002062c4450a6d) (w 0x7bc567424988be 0xc0600f830087db 0x9c62b0801304e1 0xb52203c1ab07f1))) (q (q (w 0x2c6222fc29d069e 0x6c429244d3833e 0x103420185510ab2 0x40628c810089d7) (w 0x27f20b0c32302c1 0xa3c01a45178caa 0x8c611883ce806b 0x1a44308866912e9)) (q (w 0x15460848942879f 0x6ce0d98297127d 0x138a08bc1170081 0x122464e86810ad6) (w 0x15ae1468a7489c7 0x31ba2d6c6270e45 0x16bc30143b98772 0x17762b684ae8b63)))) (q (q (q (w 0x17d62e085310a91 0x267a2fdc19f04d1 0x14ac27e822d159a 0x15043cd45fd8a62) (w 0xe6c258454188b2 0x180e2d78a928963 0x10230bca530081 0x41c0204115822a)) (q (w 0x18a60d18ba6820f 0x102316c40d15d5 0x13cc2a542ab8556 0x191e1bf85b68c8b) (w 0x1a2324c6271489 0xc6c09f4069821a 0x77e0ef80408ca3 0x102087c10f0081))) (q (q (w 0x23ec02042c5858a 0x44608880408ca7 0x10207fc0ff0081 0xb0c020410b8216) (w 0x193e32780408587 0x102326c64d0081 0xaa402042c18582 0x7860f080408553)) (q (w 0x1020f2c1e50081 0xad40f346799202 0x19f6481804083cf 0x10234eca110081) (w 0x258c02046d5942e 0xdd61ba80408dd3 0x102380ca670081 0xf6c020435b86b6)))))) (q (q (q (q (q (w 0x1b06360804087b7 0x10238ecbc90081 0x70c0204723962a 0x10e02180408387) (w 0x102068c0d10081 0x1d8c02044d989b2 0x1d4e58b80408e7b 0x1023b1cbb50081)) (q (w 0x2634020476596ae 0xb7616e80408ed7 0x1023bccbdb0081 0xb8402041038206) (w 0x89e113804085c3 0x102174c2e90081 0x29340204185830a 0xad615a84b08083))) (q (q (w 0x19ac34480c511b9 0x1dc0d487a2818b 0x248444385a507be 0x10d427781ab0d56) (w 0x4fc18c86d30b82 0x22b4190832f065a 0x31444b883510ca 0x22b429f84f70a0e)) (q (w 0xd0a0d4c89710ca 0x111409f896f0292 0x2194456868911ba 0x225c33581a9106a) (w 0x5b404480b68687 0x28c443814300ee 0x9ec60f8c0d0306 0xa340a982970f46)))) (q (q (q (w 0x2263f986ab06d6 0x222051c4791409 0x14fc18d8bfd0332 0x1ae4372813f06b2) (w 0xd0c190832f065a 0x91441a81ab115a 0xf7a044c1a9133e 0x8420a1c5c1086a)) (q (w 0xdaa0ccc9230292 0x1fcc4558347067a 0x22417686a50356 0x6a637a856a8113) (w 0xf7a146cb670a6d 0x22214bc213184e 0xcb4135408985c6 0xd0e4fc84d884d7))) (q (q (w 0xf12258c2a90589 0x7f434d43c58606 0x18e426785f1180e 0x7f61de865d099a) (w 0x133e58f84a10b09 0x2792283c49514a9 0x2edc51a4537821a 0x196433a86908d4b)) (q (w 0x12bc0fb82788d23 0x9e237ac66b09fa 0x118213cc9bf1326 0xbcc3e8478d831e) (w 0x1e6e2d189108f2b 0x10223cecaa71221 0x1e72204c5a300ea 0x4bc26b479d870a))))) (q (q (q (q (w 0x17542da857a8f6f 0x4c40a547d7872e 0x3e420247fb80fe 0x108451740f9820a) (w 0x2f82082c4ab095e 0xbac42648079602 0x204624c8af4901f 0x22c4407843d1161)) (q (w 0x974130896e901f 0x205e0848bfc9027 0x46240cc2ab12a5 0x297a08cc1e50102) (w 0x69445587f3067a 0x42453847f3909a 0x207618d87b89037 0x21140e687d50fc5))) (q (q (w 0xad62da82b48fc7 0x207e213846b0601 0xad442284970fc6 0xad440f83da856b) (w 0xad642284970fc6 0xde21edc5ab16f9 0xfae1fa83eb00fe 0x8c62a7818b0461)) (q (w 0x8c43f1c31b0f8d 0xf6c1f884e7077e 0x13bc40d807f003e 0x11f40e2842708ae) (w 0x1b742da83eb08d6 0x1a740e688450c96 0x148a118c39b056a 0x109c23e82310822)))) (q (q (q (w 0x71436e85b507d6 0x73442282b51036 0xc020e2c39b0c96 0x2b7a118c499092e) (w 0x14bc15c42b58c62 0xc0635089768573 0xb121cdc04f0d7d 0x23455f43bf83be)) (q (w 0x14ac32243db8086 0x2c0439c829087e3 0x1ddc3bd8acb0d72 0x125e33f85d31142) (w 0x2ca2291c8130d11 0x91424b46458a3a 0x13f44cf81fb05de 0x19224bc66b11ba))) (q (q (w 0x10ec3374689861e 0x1ce62e682dc8dbb 0xf3632a83cd0a2d 0x145e1c0845d07b1) (w 0xf320c4c12f0311 0x23ca1e6c0df081a 0x3132028c96f00a2 0x10ac242465586fe)) (q (w 0xb12242c52116e6 0xebc4d6452192e6 0xf8421c89ac8ef7 0x12862d284a08873) (w 0x463f380df0021 0x1c321d4c1e50751 0xc8c163800f099e 0xcbc2914813864e))))))) (q (q (q (q (q (q (w 0xde01b89a88a47 0xf841ec80290735 0xa402788ea8737 0x26fa027c3e107b2) (w 0x13f4419481b89fa 0x20864ea8832903f 0x5ca411c99f1085 0x441a4485890a)) (q (w 0x2d2a413c8371066 0x28b21cac019072a 0x19441a48298936 0x21763f988b2908b) (w 0x28ba400c2331001 0x8322fac82d0bea 0x2d4c26c402f805e 0x2242fc83f0086))) (q (q (w 0x1da43b788738b42 0x220e62287fe90f3 0x1fc243dc87b0ffd 0x156a3f8c5350b82) (w 0x714418455b8a36 0x5d440048e19072 0xaf41e94801897a 0x22dc3ac88bf060e)) (q (w 0x22e4163800f075e 0x22da1e9c1d7116a 0x9ac42788bf152e 0x8244b788130642) (w 0x1abc39880b10402 0x75c1e984c9023a 0x22e4163800f03aa 0xa7418c8a590b4a)))) (q (q (q (w 0x310c19e899a91cf 0x169c35187590bce 0x267c548850e91d7 0x2445f822d0166) (w 0x2ce45c870f0ec2 0xcf63fb833d14e9 0x6f4287c5cf0f7d 0x1c25f81f70c46)) (q (w 0x2cc33583b105ea 0x1e1c45b833d117e 0x213c4a6870f0f8e 0x3c18780d9060e) (w 0x29642d288b9058e 0x22fa003c29d0632 0x204c135884f11d6 0x22dc100820912de))) (q (q (w 0x1abc1e987310162 0x75c47388b50922 0x296418c800703aa 0xb1c00784bd0012) (w 0xf4414e87f71172 0x18dc4e640078b4a 0x25945d140b1970e 0x6f62228ace8167)) (q (w 0x186c4e3826b9176 0x1ebc00087a0867b 0x3fc0b843d38f46 0x29c0bf40ff82a2) (w 0xec61d887f082ff 0x1ffa25fc37918dd 0x12f4398c3770466 0xf8c2fc892e8ec3))))) (q (q (q (q (w 0x197450d85930ab2 0x36c3ff86ab0376 0xddc0e48aa506fa 0x1fc62d387fe87c7) (w 0x101a1f1c37707c6 0x239e1bb80db0d56 0xf8e3b083e30756 0x1ffa3b0c7e506ed)) (q (w 0xdf41c685f9155a 0x11f41d583770392 0x11f41d587f111ce 0x1ef21c6c8e706ee) (w 0xddc06d838d0d56 0x1dbc00087ee871b 0xddc1f18775071a 0xeb639883ac871b))) (q (q (w 0x1dbc1c686470f15 0x194401243ad875a 0x3943c981b702e6 0x10ac2168c0f0e26) (w 0x21fc3b683ab16f2 0x20241758233053a 0xdfc06d87ff027e 0x1da41c6878b06ee)) (q (w 0x1c4c3228792836f 0x128c3f6876d0756 0x1e2c18d8025035e 0xdfc3b485a1071a) (w 0xeb4175887f027e 0x23521d6c37701b6 0xf4444180c10fea 0x9142e7861d075a)))) (q (q (q (w 0x16840eb87bf0ae6 0x36c09f82eb10fe 0x1e2c1bb837f0ece 0x6de0db8769071a) (w 0xeb655083f115c5 0xddc0e685a50ed9 0xf8e1bb87ef036e 0x1dbc27e866b0d6d)) (q (w 0x2a940db838d0f16 0x16dc11943f186fa 0x21fc2d287ff0fd6 0xdfc1f1876f07e2) (w 0x16741c6878b06ee 0x8ce1bb859d10f6 0x1ffa1f1c4fd0a41 0x13f447185cd069a))) (q (q (w 0x72c5b9848487e3 0x1dc401287ff035e 0x12bc187831b01ca 0x1dbc27e83f10c9a) (w 0xe343c58aa506fe 0x6dc3b0887f0466 0x1d045ee41cb86ee 0x1d341f083d90866)) (q (w 0x14042798541124e 0x219c2e6899f060e 0x1714497866b0632 0x1d9c06d87ff027e) (w 0x8cc552837f06da 0x72c0e6876d0aca 0xe343c581b706ee 0x40e3278102836f)))))) (q (q (q (q (q (w 0xbfa0e5c1ad10e9 0x4d415741cd8d42 0x44e08984ec826b 0x18b2020c64f0081) (w 0x11ec0d942338cb2 0xd600b80348367 0x1f2157c5bd0de1 0x193c528405980b2)) (q (w 0xbfe2cf897880fb 0x2b2a1bbc5bf12ad 0x84174438d8b7a 0xfc6319875c85d3) (w 0x612215c1ad0981 0x5c1ed4185833a 0xd0e0ce834287b7 0x1221cc59f0871))) (q (q (w 0x167c2ca400583aa 0x13b6416891e8983 0x30f22a0c3fb11a9 0x267c3b945958b7a) (w 0x16f62e689c08b3f 0x16042bd824f03cd 0x21240e2884a849f 0x195c59d462d90a2)) (q (w 0xde41be87890c8f 0x1ade36c87748ca3 0x2284378cb0105e9 0x943c3871f0f16) (w 0x19fc2e7870d0e1e 0x36413383070636 0x1adc3b9866b0632 0x6dc3b3836d03ae)))) (q (q (q (w 0x93a35bc809053a 0x1da432584bf0fe2 0x1dd41be81b70d6e 0x1db453e87888d6f) (w 0x1ade3ba84950d6e 0x16943b481c50ed9 0x1adc1f247318b42 0x169c3c446b78e62)) (q (w 0xdf40db864b049e 0x6dc38f87b48e83 0x72439684148ebb 0xfac2388772882b) (w 0x14542d784150ca2 0x6dc585894309de 0x9b435443eb8212 0x173c4508376882b))) (q (q (w 0x18742b8447190de 0x11c4567867f182e 0x11c62198bf90a82 0x1db423884430ee5) (w 0xc64012878907d6 0x1d743c583070636 0x1adc398876706da 0x1d043b481d707ca)) (q (w 0x36c1bd84b6804b 0x94087864f027e 0x36c25f4025836e 0x159443c8775027e) (w 0x2d74027437b804a 0x764069831501ea 0x244464189a712d2 0x34e1b484fd070a))))) (q (q (q (q (w 0x1e242e687590b3d 0x2427e859d0af6 0x12fc17b87750f16 0x102c1bd87690c9a) (w 0x36c1bc84050822 0x1dbc1be81b7027e 0xdee1f28379804a 0xf963b985c50ca1)) (q (w 0x117c38485bb0ee9 0x28ec07980eb097e 0x15fc3c186f5038e 0xc6418385cd05c6) (w 0x1db41bd83e5133e 0x1d9c1b6859d0b4a 0x13f43b48379036e 0x267a1b6c0250ede))) (q (q (w 0x1ffc2e285a71692 0x243ba84bf038e 0x1dbc0db84fd06da 0x15621b6c769004a) (w 0x1aac2bf8b950bf2 0x2fc42d380dd0376 0x71c0e487ff01b6 0x1e2c0008775097e)) (q (w 0xdf40db876906da 0x1db206dc0250ede 0x6dc3ff838f0f3a 0xde40eb85a10ede) (w 0x36c2b288790eea 0x21e43ba84bf004a 0x6de01280db0aca 0x117c0e3c04b09d9)))) (q (q (q (w 0xc3c3b888090332 0x13f44d080f301d6 0x75c43c81b70f16 0x1d9c06d85650b42) (w 0x961bc80250ede 0x1dc206dc4fd02d1 0x9443f82eb087a 0x84411e8254804b)) (q (w 0x97419e41b7842a 0x72616982d70546 0x9562cb899f0cc9 0xca445d83130391) (w 0x6d451241c98cd6 0xcf632782c4836b 0x179c31b86a90b35 0x4441df436d9426))) (q (q (w 0x111a1bcc63b0c4e 0x4440bb80b902f2 0x37c175885282ef 0x7c00c802482f3) (w 0x271460440198046 0x9200fc1091286 0x4d2011c12b024e 0x18f454e4127893a)) (q (w 0x18f43eb41359736 0xdf61d389a886f7 0x25421c7c5f703cd 0x1b521dfc3970b6a) (w 0x172c08543e5874e 0xec01b410b8296 0xfae18a87c6806f 0x2b40124405820e)))))))) (q (q (q (q (q (q (q (w 0x60c0c3815102a6 0x10463448836815b 0xb8c21ec30f109d 0x1c41b444780ca) (w 0x22242c388bd088e 0x84a003c899038a 0x169403b828707da 0x19ec56c897087db)) (q (w 0x2ac567847304a6 0xfb43d286451812 0xc0c3e3821f04d2 0x22ec1898535062a) (w 0x4fc087884f122e 0x22640e28889000e 0x111c41b866b0d06 0x2832003c587117a))) (q (q (w 0xc5427787c7043e 0x16541298681046e 0xa6c151870f0ec6 0x101429982c90802) (w 0x213c19489170626 0x22e43fb8869027e 0x1fd43358c9d0aca 0x111c41b80070912)) (q (w 0x1f84183812087db 0x12241f683190a46 0x19ac45c8565000e 0x2882003c447106e) (w 0x75c53d8a8f1726 0x1684340831b0e92 0xc6445c866b0a46 0x20dc00388b510d2)))) (q (q (q (w 0x4862c388bd088e 0x19ac2e78b9305e9 0x4821f6c70f0f0e 0xfb434086d314b2) (w 0xc6400388b51172 0x21a43358523053a 0x2a2a090c447106e 0x16ec2d087b303b6)) (q (w 0x14d421a861d0996 0x22e438481210fea 0xa7418c8007116a 0x20dc434866b0a46) (w 0xc1c2c388bd088e 0x14d41898ace8243 0x940578c0883b7 0x54c11b8099013a))) (q (q (w 0x3fc0b9817102aa 0x15c0a540ff8fee 0x15e4b88151004a 0x5b41ab84310451) (w 0x9c05a80570306 0x100437686bf032e 0x3fc277899f0b9e 0xd8408d811f12e2)) (q (w 0x76c129898b0392 0xc543e3821f020e 0x1d5429985350606 0x213c19489171176) (w 0x1c45a8121027e 0x1a0c3358447106e 0x22d2003c8b910d2 0xcf4326889910e6))))) (q (q (q (q (w 0x7bc168829b058a 0x22d2013c587117a 0x78413e81ef11fe 0xc9c01384d9039e) (w 0x94c00388bf0fee 0x20dc1f58587117a 0x26f43e3402780ca 0x39408781071132)) (q (w 0x3022013c02700af 0x179c3618b9d13a2 0x22d445b88890ac2 0x16742d085a5039e) (w 0x25fa090c213041a 0xc3c013416d8b42 0x110c45b4027909e 0x76e00388bf032f))) (q (q (w 0xc44914027804e 0x1aec44841e18066 0x248c18380048453 0x132421f84c6800b) (w 0x17fc303869286af 0x302413689d087db 0x30543eb86a910d6 0x179c26d80650ac2)) (q (w 0x22dc444864d0cae 0x22fc2d085a5116a 0x10162c388bd000e 0x7642b9837f0d39) (w 0xb4c1898323163e 0x121c30e849105aa 0x213c45c88690c42 0x22f4004889903b6)))) (q (q (q (w 0x2a0c2c244478b0e 0xb5416b861f040a 0x22240f681c1130e 0x18dc323859b0626) (w 0x76c42788b910d2 0x1c45f85e70cae 0x2e94541888888e3 0xa8c0f68313163e)) (q (w 0x1d5416982d70c3e 0xebc2388b970642 0x22e443484470992 0x76c4278007117e) (w 0xfaa223c475080a 0x2264444872d003e 0x1d42ae8a08803f 0x195c00f8a830712))) (q (q (w 0x2eec444401f8bce 0x84414380750f4a 0x76400f81ed11fe 0xfae5c18212803f) (w 0x1e9418a8287043e 0xb42238c8891776 0x83c0e988130596 0x2b441028b088597)) (q (w 0x1dc05244918506 0x11c424882130596 0x1ad42c2811b1172 0x29643486b30d96) (w 0xb2e1818313163d 0x1afc3c385e3014a 0x46c08e811f003e 0x22e443488b7088e)))))) (q (q (q (q (q (w 0x15c0138007117e 0x101400481db109e 0x7e23a8587117a 0x1244107831303b9) (w 0x21a435785850dde 0x71444481c11172 0x261c0048899116a 0x76c4278587117a)) (q (w 0xebc3ac88b6804f 0x7b453c858080af 0x29626d85610b4e 0x193c1ee837f116e) (w 0x22640e2888900ae 0x161c45e84050012 0x1c45f801f116a 0x47e0f6823a80af))) (q (q (w 0x222402b8075004e 0x11d400f88b5038a 0x22f420280091132 0xc3c00388bf0b0e) (w 0x213a00fc1db109e 0x15e45f8027832e 0x65e108806d0e21 0x25340738b1f12fe)) (q (w 0x303c06c8317060a 0x39e14e80ed03ae 0x4fc3f187f7169d 0x3c427f89a081db) (w 0x11bc27541db83ae 0x205453080248477 0x111e2d3882e880b 0x2014238c24b0da1)))) (q (q (q (w 0xe9432444b78bce 0x620f1c5db03c6 0xc041d2c6950cea 0x131e5018018897f) (w 0x2be2275c46f0031 0x195c1b6859b00c6 0x284c31b85e711da 0x11e42ec861080c7)) (q (w 0x18c1e1801906db 0x5c00e802480c7 0x144400c40178042 0x1ef4590855508de) (w 0x2854263401d8376 0x156c00c402187f2 0x13b60dd8a03140e 0x212a288c62b1625))) (q (q (w 0x7c453455b9836 0x20cc00488348abb 0x3ac253839a8ae3 0x2f6459e84cc81d7) (w 0x196434a86970c72 0x15ce57f8018899b 0x114e229892b0031 0x2dcc25780e50909)) (q (w 0x62242c4fd06fe 0x8ec2bdc1b107f2 0x12fa119c6a10466 0x126c48544bf8d42) (w 0xc6413c45878cea 0x4bc145801884f3 0x26cc00c428b8772 0xb122cac1a30d8e))))) (q (q (q (q (w 0x120442f45978c6a 0xdfc31f85208b3f 0x1734326857f0afa 0x212406d88508a43) (w 0x171623c80188afb 0x284c31b84b7170e 0x622eccae50d42 0x179c35186910162)) (q (w 0x1ad418387088163 0xb122edc82d0b1a 0x62088c111144e 0x178e31c8675186e) (w 0x18a2154c2a9129d 0x2a6c4fd45f7825e 0xa9424686228bf3 0x181e2fc88128bff))) (q (q (w 0xa7452c80f70009 0x187e0aa818481ef 0x22d2314c2cf1931 0x168445b888917e6) (w 0x2fcc41c46498b4a 0x26640f180248ca3 0x2e5c60a85a70be6 0x20c4328883a83c7)) (q (w 0xa2c1bd88f88ca3 0x1a0439c88388517 0x2e5c59f866901a6 0x4bc41d85e7043a) (w 0x13f45b888cd0642 0x19421bdc30f00ca 0xdec2d285a100ca 0x1f5c00c437b861e)))) (q (q (q (w 0x19344e883bb0cff 0x195c2f387590ac2 0x168441d88311072 0x194348c5710b4a) (w 0xc3c1bd83210d27 0x214a1bdc30f08ea 0x2fcc424447585c6 0x20aa34ec34110a2)) (q (w 0x4fc42846b7827e 0x20ac56487b88d97 0x5440f146ed8cb2 0x1eec0cd84530306) (w 0x2a5c37688510e9e 0x85412d81f483c7 0x11d20fac1d712fe 0x5c0fa86ed03c6))) (q (q (w 0xccc39486ff0642 0x78e18d868306f6 0x214c0facb4f0f95 0x16742d285a10d3a) (w 0x5c18d86ed03c6 0x78e1bd8ca106f6 0x1b415e86db0419 0xe4440681950632)) (q (w 0x16dc53480f3046a 0x13f418d882d17f6 0x1a4c00485a10b4a 0x1cac39387330dd6) (w 0x78c3f983330e4a 0x9c1bd83210d06 0x584543402786f6 0x152c36e854e83c7))))))) (q (q (q (q (q (q (w 0x3c387835d101a 0x29a41938323058e 0x2bfc2ca425b89fa 0x1ea43e5812f0086) (w 0xdee189825a8667 0x159c20985ff01e9 0x954525866d16ce 0x152c2a7843b124e)) (q (w 0x584366831506ba 0x13f453483270646 0x5862af82c7001e 0x22343d481890f95) (w 0xdee2d0837a8313 0x24187816104b5 0x9c1bd80270626 0x163465781c682c3))) (q (q (w 0x169415e827884b7 0x275c12d8213041a 0xc1c2c68319163e 0x29a4163800f195e) (w 0x4ec40d425b89fa 0x1b4232413b89fa 0x59435784cf101a 0x1c8418f813b01d2)) (q (w 0x1be437987570efa 0x84c0ee86ef0dee 0xb1c00786db041e 0x1b617784fd14d2) (w 0xdee2098a9b095d 0x114e27e85dd1035 0x133e15280cd05a9 0x3d618f8b8101e9)))) (q (q (q (w 0x954332856d1495 0x5944e5854f0876 0x83c22984cf01ea 0x1b42af82ef0db6) (w 0x96c53482c7001e 0x153a036c4fd06f6 0x3d61eb8077032a 0xe441fb85990a79)) (q (w 0x1bac3ad80f504ab 0xcd4392872b0e66 0x91410a8c6d11c6 0x13f41bd823f063a) (w 0x21ba07ac2170436 0x1b407a81d30ba2 0x2dc173406d89fa 0x4ec18f816702ca))) (q (q (w 0x1bcc3ab877d0e42 0x82c0ee86f70df2 0x2de2d085a509fa 0x13f440d8263095d) (w 0x12a413189c081eb 0x133c0e3837305aa 0x97c05b820d01ea 0x13f453486db0452)) (q (w 0x16942d082ef04b6 0x3bc09d40b780da 0x3d635c85b90eee 0xb6019802d0419) (w 0xb42578029005d 0xbbc05b80f503de 0x168412d84fd14d2 0x1d6c12a402980da))))) (q (q (q (q (w 0xcd4392872b0e66 0x1a0c1228c6d11c6 0x16842d284bd09fa 0x238a016c2170436) (w 0xb4122881b0062 0x1a0c25e806d0052 0xb627e8161004e 0x2e5c42981a90f95)) (q (w 0x46c406818b02ca 0x19a452c82d50fb2 0x98c4c386811382 0xc8400b86830db6) (w 0x16842d284fd14d2 0x2fec2db80310012 0xed430d8a58805f 0xe441ab84c9193a))) (q (q (w 0x1c9c39987430b76 0x85c19a87250e52 0x1684018802f0436 0x12245fd85b70b4a) (w 0x58401687f30012 0x9c163800f0d06 0x19a45cb88b6805b 0x83c01581e28067)) (q (w 0x22d4187811f0242 0x133a036c8b90642 0x123425684390402 0x222440983850f3a) (w 0x22dc2f382b5153a 0xc8432c806d1172 0x138205bc027005a 0x1b4c493848b019e)))) (q (q (q (w 0x1a0c18a80b70a76 0xc9c19182c7001e 0x22e4102875b0dc2 0x1964019806d0abe) (w 0x9c190802d114e 0x322454d89828067 0x196403680330826 0x19240168027114e)) (q (w 0xb400f802d114e 0x22d45f9855c804f 0x168445b80339112 0xc4c013406d8b4a) (w 0x2445380ed109e 0x12ba013c02d00da 0xb61c289690782 0x179c00c80a31479))) (q (q (w 0x196434a86970cea 0x11c205bc3010d42 0x179c1fe86030b5e 0xbf2067c47d0d42) (w 0x2dc34b80f58bce 0x2f0a05bc6a10642 0x5c51c88530526 0x1fcc32c86970bce)) (q (w 0x2dc090c6a10002 0x19fa013c321004e 0x283c31386370cea 0x19642ec86950e6e) (w 0x167418086a1002e 0xbf40678886816f 0x2de00b85a5016e 0x2bfc05380810049)))))) (q (q (q (q (q (w 0x10c17481870b2a 0x20dc4af8797025e 0xc3c18a80650f72 0x9c00b83610316) (w 0x136c2e68366819f 0x13f42be86810b4e 0x189c3348a9d1532 0x214c2f38b97056a)) (q (w 0x1f2a09dc0cf109e 0x58654b831b14ea 0xa4c0b082df0d6d 0x33c00b813b1392) (w 0x4ee03d8024819f 0x1ea419986e90102 0x18e42684161947a 0x2fc08d8161172e))) (q (q (w 0x257c27e8a6906f6 0xd840c58659002e 0x33c0138315061e 0x1e7408f88b482c3) (w 0x41c162411f841e 0x2a74444811f039e 0x2e5c15a86270c76 0x5843e388b70bce)) (q (w 0x2c7a08fc315061e 0x3c4b783070b1a 0x58627e8a69058e 0xf8a0b3c13f10a5) (w 0x21444c7879d039e 0x212434085cd05ba 0x874313863b0cd2 0x59c2f38a97172e)))) (q (q (q (w 0xdec05f811b02c2 0x1a0c02b84fd14d2 0x9c067811f058e 0x32bc0b08056819f) (w 0x3b6076884e823f 0x147c0bd84271291 0x61411283430353 0x71e05c81070c3e)) (q (w 0x1ee441b895f0f2e 0x62c187831500ca 0x20aa0eec01706c2 0x1bc178420186a6) (w 0x1a0c19b82008417 0x776067802703ba 0x1f2a0d4c61f0351 0x71e00b87a9038e))) (q (q (w 0x80626d8c150829 0x6a60c281a90685 0xd543e487a7020e 0x1e7a10bc0170172) (w 0xd5451f8baf0352 0x85a0d4c0170172 0x87410081a901a6 0x62c163800f038e)) (q (w 0x29a4187819112be 0x46c013836109fa 0x13f4534837b017e 0x6a60ee8027019e) (w 0x6422b83c908a9 0x2640aa8a1d004a 0x5c407f87a5013a 0x276374834302e6))))) (q (q (q (q (w 0x27427782b30951 0x87444483850812 0x62c007812f020e 0x2e41aa83031172) (w 0x80445a85e7002e 0xc3c18a87c7116e 0x774163802706c2 0x214a04ec1a9019e)) (q (w 0x171c36b40ff868e 0x334310812305a2 0x4fc4c784af0952 0x2407f8201043a) (w 0x13f41bd82c7001e 0xdec05f811b004e 0x1a0c27e811f14d2 0x2740ee80cf004e))) (q (q (w 0x20d204ec09d01da 0x2fda066c7f30d12 0x25657f80950ca6 0x147c2ca83550685) (w 0x2fc30f811b012a 0xc3c1bd8043020e 0x1e8c3e280cd09fa 0xd844af818b0322)) (q (w 0x2743f988a7115a 0x2560048027002e 0x914340409d8626 0x33e5cb8166819b) (w 0xc6406686690172 0x25411c801709fa 0x2743f980ed013a 0x161c26340958012)))) (q (q (q (w 0x62c0328a3716a2 0x25418786a106c2 0x194413409d804e 0x25429f830f013a) (w 0x2d9411987ca813b 0x178a076c3150d42 0x1a84509811f87f2 0x2541b0818b01da)) (q (w 0x320c5ad40ed804e 0x13bc443837b005a 0x10dc0e6836910d6 0x284c17b88a90c6e) (w 0xbf432b8ae50402 0x3c3508b510d2e 0xc3c456818b058e 0x241b08345062a))) (q (q (w 0x27407680f506b2 0x47a016c027012a 0x284c32c84d1028a 0x2762f386a111da) (w 0xb43f9812101fe 0x1942016c0950012 0xb42d285a10d12 0x3b6344883a812b)) (q (w 0x19441c82010d21 0x25407680f5861e 0x7d204ac02d0b42 0x1a7442982df0636) (w 0x16942ce80170ca2 0x11d441d40ed8b42 0x48654b882a823f 0x14b45cb866909c5))))))))) (q (q (q (q (q (q (q (q (w 0x16dc3ac83af098a 0xd04427885109fa 0x486244859d0242 0xd4c0a2c2011071) (w 0x169400b85390242 0x47c07687f30b42 0x25601680950243 0x1f2c18780870b3d)) (q (w 0x6a600b8a0f0f52 0xaba0e3c1070ccd 0x186c31089c11386 0x7b435482d104a6) (w 0x73616384db182a 0x1f243d3804300b1 0x1662d080170fbe 0x1fa427e83130399))) (q (q (w 0xc3c02c84db03da 0x257c0c581910352 0x1b42d0802706c2 0x248a02cc095005a) (w 0x25bc10181a98292 0x214c09f81cd9196 0x16404a802d004e 0x80c39d81a883bb)) (q (w 0x9c341896f03da 0x6a604a802d0b42 0x2124058c5d50161 0x1b2c2f38bf305ba) (w 0x7d62d085a50b3a 0x7b43a885bd05a1 0xe92101c4db0c9a 0x1a8c10bc3471512)))) (q (q (q (w 0x80c3ef88510716 0x1fcc2db84fd06fe 0x77432b81a903ea 0x254163806d00b2) (w 0xb42d08027002e 0x2dc1a9883a80b3 0x25602c802d0002 0x514443847d1571)) (q (w 0x5c04a85e70bb2 0x1a842d085a50b3a 0x1640168001016e 0x62c1b080fe812b) (w 0x1a840138a0f16ca 0x1640168001016e 0x176410088a8804f 0x2dc04a82c7004e))) (q (q (w 0x16742d080590002 0x19ba013c017005a 0x20342a7846508b2 0x1c34387875706be) (w 0xb65b884fd0606 0x11d402cc0170dd9 0x71c41840958636 0x64403287b90f2e)) (q (w 0x34c568875708ca 0xb4181830f06d2 0xa1c46684fd16e2 0x104405bc28304fa) (w 0x2546504145804e 0x1a242b84095828a 0x25600480950fe6 0xa1c13e82830059))))) (q (q (q (q (w 0x47c45b88cb028b 0x25601380950b42 0x58412b830f0451 0x8f45348caf060e) (w 0x624455411f89fa 0xda406984650322 0xc0c568802d0eae 0x3c00b828704fa)) (q (w 0x8f45348009058e 0x1a0c013811f09fa 0x9c341811f02ce 0x732016c095116e) (w 0x19d432c81671482 0x1a8c38a83510032 0x232c39b814510a6 0x1674013827b0b42))) (q (q (w 0x98c3d64167941e 0x2fec2db802f0062 0x5140b3802f8fe6 0x1b446584fd047a) (w 0xb42d285a1040e 0x15c2016c027012a 0x1b618780b700ca 0x189c33a86430031)) (q (w 0x642eb8870812b 0x2e5c33a8999012a 0x37400b80590be6 0x9ec01685e70b4e) (w 0xd4c1004059804e 0x1b43f9831b00b2 0x1660168009004e 0x19416e80b11055)))) (q (q (q (w 0xb42f385a700b2 0x24013806d0fe6 0x21445a787c880b3 0x20ac09a8848812b) (w 0x16bc17188308163 0x173405886a30c1a 0x25406d81d710de 0x179c13d80170636)) (q (w 0x1b43f984fd005a 0x328402c8009004e 0x119202cc02700da 0xda43ab80d306be) (w 0x9f40a283030e1a 0x29a4163800f050e 0x33a036c4fd047a 0x80416e85cd1372))) (q (q (w 0xb1c27e802d0bce 0x1a0c08f806d0fe6 0x256004802700b2 0x1fa416882570e21) (w 0x25a438981ff0c42 0x2c627e83851222 0x2f344c884770031 0x2a741de863d03fa)) (q (w 0x179c42485af0b62 0x25436580b1027e 0x29a411e806d0fe6 0x1a0c27e8059023e) (w 0x166004802d004e 0x164341868900ad 0x31941048438812b 0x9f41c289111906)))))) (q (q (q (q (q (w 0xc3c02b40b186d2 0x6205bc0590d06 0x80416e85d50116 0x1c62045c5e701ba) (w 0x7fc10484910872 0x22e4434879d070a 0x2552067c4f706d2 0x2224069c5af0902)) (q (w 0xa1c3d280cf026b 0x20dc3418057004e 0x25405b808b116a 0x1640168009114e) (w 0x33c0588134819f 0x25405b808b116a 0x229c02b82870f4a 0x2402c88691172))) (q (q (w 0x15e01680270d06 0x168407688cd0289 0xb202cc02700ae 0x16402b85a101ea) (w 0x298a02cc0570242 0xba045c96f04ae 0x8f40a2808b03ea 0x13f402c82c714d2)) (q (w 0x16842d2802d0d06 0xcc0138057040e 0xb402b85a50b42 0x179c5728062805b) (w 0x1e5a017c2250d42 0xa1c18780650ff2 0x1ea2019c02d004e 0xb401382870ff2)))) (q (q (q (w 0x142c0dc855680af 0x11e430883cf085e 0x9b42cd83c30032 0xbc34b86371332) (w 0x15c2f38ae51426 0xa1c350827b002e 0xb1c0168659004e 0x1ac21c402f8066)) (q (w 0x6d41b48385124e 0x22a41a28c6d0606 0x221c2d385cd04a2 0x179c30188050c22) (w 0xd64350827b00ae 0x2194456828304fa 0xbc1e984830002 0xb401382870cc6))) (q (q (w 0x1a8407f84cc804f 0xb400080270fe6 0x2d940d58852805f 0xb401386a1005e) (w 0x9c04e87f2805f 0x9e017802d0002 0xb601386891065 0x1652017c0271139)) (q (w 0x2042b94033825a 0x29743d0405787b6 0x941bc89990152 0x18e43db83af0792) (w 0x22644e88b9710c6 0x9c5588885002e 0x195c478812f0dd2 0x10c06340598bce))))) (q (q (q (q (w 0x24c00c817b084e 0x187c56081850686 0xd5405c895f0f42 0x41c0cd80590642) (w 0xc3c017889716d2 0xd640138899002e 0x1c6429688ae80b3 0x814384862909ca)) (q (w 0x257c2308303064e 0x92031c313050e 0xba402b80959946 0x41c00b861f0086) (w 0x64c03140a98336 0x18c05487a080c7 0x227c187805916d2 0x9c44c835910c2))) (q (q (w 0x28c5b4402d805a 0x1a841ac8353097e 0x20cc013802d0cb6 0xb2c1094059804e) (w 0xa1c225807703b2 0xa3c1b685248147 0x28c3d080a91896 0x227c00b8a77110a)) (q (w 0x225c3aa86a110c2 0x80444d830f013a 0x1a5c47889950642 0x227432b85e715ca) (w 0x9c00b8059058e 0x132016c02d0d42 0x9944e8801908ee 0x167434482010d52)))) (q (q (q (w 0x305426d85e70cae 0x168444d87590776 0xb444e85a5110a 0x111c00c402d804e) (w 0x1362f386a115ca 0x212a02cc39903cd 0x9c017802d0886 0xdf2016c6d9004f)) (q (w 0x434012402f8c96 0x28e0d68afe813b 0x193c24a810f1781 0x2c618789ec8153) (w 0xe3205bc3bd17a1 0x2292063c99f0632 0x29cc57140cf85b2 0x153422c830b0e32))) (q (q (w 0x31a076cadb149e 0x31e295853101b6 0x233207ac4730031 0x3fe2e185bf1176) (w 0x1b5c25781e10d65 0x20b4028812309f2 0x1a32090c58d053a 0xc3c62b412386ba)) (q (w 0x14443a84135805a 0x20e42e685fd025e 0x36c4cf8497090a 0x6bc41d865d09fa) (w 0x20b429f830f1056 0x1d2a06dc135119a 0x2ce29885430166 0x5161ec820b07bd))))))) (q (q (q (q (q (q (w 0x1284178812501ad 0xedc493825d0c36 0xc2c09182f515ce 0x1e14568873f029e) (w 0x1c5c37186df01d6 0x13ec278874b0e32 0x2cc0768547152a 0x53c4ed40d7919a)) (q (w 0x1af437086b5024a 0x1c241c384a500de 0x17841ec83df0e1a 0x233418581230882) (w 0xf641ae83b28247 0x35c09184a701d6 0x2cc0768a950a8e 0x2ce46684f109f6))) (q (q (w 0xb2206bc2e30f31 0x74415d827f191e 0x1540ca82110426 0x1c2c17883d50dca) (w 0x121c40184a90956 0x153c0a283af09ae 0x15629581691142 0x20b402a845d018d)) (q (w 0x198409a815f119a 0x163418780db0266 0x13f40b4849709fa 0x15609a88cd105a) (w 0x154418830f1575 0x2ce27f80b280ab 0x2cc063c2e30f75 0xb406784ff1042)))) (q (q (q (w 0x2ce02a84bd105a 0xc1403781f1124d 0x12bc4e786190702 0x31c0788317130a) (w 0x984198406f8a56 0x186447283050d0e 0xb8c3dd8317130a 0x207446688a100de)) (q (w 0x7ac41680b3061e 0x1f02037c02d00aa 0x15602a806f0636 0x582037c3590b95) (w 0x12f418c811f0052 0x14c4eb4029995e 0x125c2fe85db069e 0x1b1c00c40b38632))) (q (q (w 0x163465780b2819f 0x29a40148a3b02d2 0x15441684fd055a 0xca402881628053) (w 0x10842fa40519476 0x12bc25583191036 0xaf40cb85da8167 0x2cc18c825b0292)) (q (w 0x14451d84bd065a 0x225427e858d111e 0x1464168caf005a 0x13f402884f904f1) (w 0xa602a84bd0052 0xa41878bef1095 0x24c05c80ac80a3 0x2b3a02ac017011a))))) (q (q (q (q (w 0x4245cc40b384b2 0x19744be40db892a 0x16606a805881d7 0x1b0a06ac1090f95) (w 0x9202cc39700b2 0x2512076c7fb0f9e 0x2e241e6411f835a 0x574353857b0d4e)) (q (w 0x162c317890a8247 0x163c2e281258936 0x6c4637812f0aa6 0x51627e884e826b) (w 0x13f444e414f9096 0x58627e88a482bb 0x2d3a0b1c19f13c1 0x3ac4674167802e))) (q (q (w 0x22f427e81699146 0x616355802082f7 0x21640dd850b1146 0x13b20c4c17b061e) (w 0x6243e881978d56 0x5ee187885902f6 0xc3c42785050f75 0x53a0c4c17b05d6)) (q (w 0xbac2778189166e 0x2c20c4c30f02f6 0x5ec0c4812305d6 0x145400c412389de) (w 0xc64384417b8a3a 0xe041c64189860e 0x12ac25786810916 0x6a62c58018833f)))) (q (q (q (w 0xcea0dac017046d 0x5c4cc41b9802e 0x73600b840a838f 0x2c8a0e8c0170715) (w 0x5c02141dd802e 0x79e00b8ac88087 0x13620f5c0170531 0x5c1a441f1802e)) (q (w 0x7f600b8ac683eb 0x2dea0ffc0170681 0x5c00a4203802e 0x2e600b80b8802b) (w 0x17a103c0170fa9 0x5c368405f802e 0x82e00b828e8413 0x4f2108c0170ad1))) (q (q (w 0x5c1b1413d802e 0x87600b842a8437 0x15aa112c01706e9 0x5c07c4229802e) (w 0x8ce00b885e81f3 0x12da056c0170159 0x5c0bb4237802e 0x5e00b861e82ef)) (q (w 0xba00ec6ab0039 0xc6c3e8402f821a 0x8fe1e18c6e821b 0x4bc203858b18a1) (w 0x2141c742458376 0x9462da83bf0d86 0x244c579820715e1 0x5d432e812f0b16)))))) (q (q (q (q (q (w 0x18f4579899084ab 0x9663238ba5179a 0x87212dc6c70fcd 0x216210ec4d1093a) (w 0x13e415f425f861e 0x1a042e6857f039e 0x169c335829d090a 0x96e097825a84cb)) (q (w 0x96c20b8b010a91 0xc84197832d0e1a 0x296c46380dd04ca 0x234c43e84bd08c6) (w 0x66c45e8893119e 0x48c18c88a3021a 0x4bc0e581dc8247 0x77409187ae83bb))) (q (q (w 0x236c171884101d6 0x97c467810d02ce 0x31bc1e184d48247 0x48c467810d026a) (w 0x43412a88ce821b 0x16bc1de8258821b 0x4d65e581cc8247 0x436086830f02f1)) (q (w 0x12ea0b3c3bb07dd 0x114403041cd8c4e 0x2ac0504061830e 0xe9c54f82708143) (w 0x17ec4fa41dd8c96 0x158432581dd049e 0x2b622780ac83bb 0x10dc42b87e70136)))) (q (q (q (w 0x234c43e8321176e 0x140446e817311b6 0xc6429784ef09e6 0xc6c3e8810904d2) (w 0x236c44985c91146 0x31e204dc10d1162 0x6542a5425588c6 0xcbc38686eb04aa)) (q (w 0x14bc44988d311ba 0xc1c18c809b11b6 0xb8c42081a50636 0x26e08688b110b2) (w 0x249c34d8253038d 0x95632b84370be2 0xd1c1148b6f03cd 0x26c18d87d103cf))) (q (q (w 0x10dc17a409b90b2 0x154413487e70453 0x96646d81af0212 0x21f412c816b1145) (w 0xc6c3e8809b10b2 0x1e1c384866b0a5e 0x22c446d84330e1e 0xc1c4698319021a)) (q (w 0x86a04dc85916fe 0x42452f8a8902f6 0x21620d7c1af02d7 0xc6c3e8809b03ce) (w 0x27607e809c8137 0x26a07ec08109d1 0x25c065409b861e 0x246c49c8adc812f))))) (q (q (q (q (w 0x1204612839d0106 0x79e2f887908107 0x2ecc5908a150df5 0x154a12cc1a70d42) (w 0x1a401f86fd0df6 0x42438f85190362 0x26c00e88bc807f 0x8ec26a40698b96)) (q (w 0x216435581b10aaa 0x22f44f787d1061e 0x22c403488a30136 0xb8c12f4069821a) (w 0x714460406980d2 0x22540e288c88137 0x17b4125834a821b 0x5e4034423b8602))) (q (q (w 0x20440124069861e 0x860d3802082f3 0x92e03480291149 0x97e1db839b0e8d) (w 0x28d2132ca910ebd 0x9c619888dd037a 0x22aa141c06b0ef5 0x210a147c8d1005a)) (q (w 0x2272149c835005a 0x1a9214cc0690052 0x2a8417a85e50a56 0x2b9a156c66b1822) (w 0xace38d849307f6 0xaee3c08b0505e9 0x22e215fc0291065 0x2132164c5bf17f2)))) (q (q (q (w 0x22fa165c85b005a 0x13aa168c8a7005a 0xb446b42d588f2 0x2c1c38c42d9915a) (w 0xb7e28184f51602 0xf8421a83830de1 0xb9e231866b0e06 0xb9a16fc19105bd)) (q (w 0x1dfc156819500ee 0x28ec35d870d0dce 0x1694183831b105a 0x11a40b642e780d2) (w 0x5b6335806914de 0x2a0437380770329 0xc1c5f08acf0d76 0x10cc18d852f17f2))) (q (q (w 0xba603485a5105a 0x11bc2d4823b0401 0x8ee3508c430b4e 0xbae464802d1151) (w 0xbbe5ce85f10569 0xbc603480291109 0x225217bc0a70049 0x1f1217ec887005a)) (q (w 0x2292180c7d3005a 0x271400c4305804e 0x140456a430b85de 0x6218fc589062f) (w 0x2ea40e682311216 0x6860d085190562 0x9c2044c0891099 0x5b60b68319060e)))))))) (q (q (q (q (q (q (w 0x2c940ca845b159d 0x20b4580854b0a92 0x73635c86e50e1a 0x4de0a881370d9d) (w 0x284a138c52918fd 0x17045f44237846e 0x11bc11b4323886a 0xcc65328172846f)) (q (w 0x13635082370099 0x1ce231807307c1 0x53603480270299 0x122429c8c9d0181) (w 0x19ac187884b109a 0x53603488d9029a 0x14bc5fd82a711bd 0x6a211bc83312d6))) (q (q (w 0x1f720d4c12f0772 0x69c50a8b211406 0x1a8401042a78d42 0x20cc16d884a8043) (w 0xcce207806885b7 0x49c02f433590da 0xb1c0cd87cf0ff6 0x121c62e405f8266)) (q (w 0x17c3dd80f10d62 0x504243822080bf 0x39433081a901f2 0x2144489825081e3) (w 0x1eec35881db090e 0x6a402f80e501e2 0x1984016830f1096 0xcd403483330266)))) (q (q (q (w 0x1a4163805080bf 0x10f4199833500be 0x17e2e2855280a3 0x1562078cc6f0b1e) (w 0x115c2c085830c02 0xf7c01c803b131e 0x27c4035802507ba 0x84442483af0296)) (q (w 0x14fc49b812f024a 0xee31e862b18de 0x39425584ef01e1 0x317442584870076) (w 0x4942e5886d0272 0x14fc3318937025e 0x2c4034830f00a2 0x290c04d8a0e8077))) (q (q (w 0x4c403485a1092a 0x2140ba802480a3 0x2145b58800810b 0x244c31587d6810b) (w 0x158432e812f0352 0x2144058c8530137 0x16942d0830f1092 0x21201dc0690076)) (q (w 0x17ec00c40858fb6 0x1f2a078c5510212 0xec07880f98636 0xd9409e41278772) (w 0x2984012815b0306 0x643128631073e 0xb412885b50352 0xec0d2812f00d2))))) (q (q (q (q (w 0x303c44d41318772 0x92099c29d0dea 0x1fec5dd87cf026e 0x1f2c097803b034a) (w 0xc6418d813301ca 0x49e09883d1024e 0xd64093816d1071 0x22dc09886770076)) (q (w 0x49e034802d11a2 0x1d2445a82211135 0x52c0728487155e 0x24cc2d5803b034a) (w 0x5d40978913040e 0x4ce32e81a9077a 0x20dc419881f0955 0x81c0a580e50266))) (q (q (w 0x5d44898aaf090e 0xec0d2812f024e 0x1cda093c03b181a 0x24ca098c0690262) (w 0xef448981a9040e 0x1674098865d02ea 0xb8c0934131825e 0x652093c03b0262)) (q (w 0x26a4156837f0e26 0x1aec31286eb0efe 0x35418384d10e1a 0x20b418d888d1196) (w 0x28ec18c812706b2 0x35624a803b025e 0xec06a801d116d 0x4c6093829881ab)))) (q (q (q (w 0x4c445b819701f1 0xb4468803b01aa 0xafc03440d580d2 0x65c3dc40f9824e) (w 0xec07c831b106e 0xdfc3978c6e8263 0x134403586251352 0xc6c3dc81090296)) (q (w 0x4bc09380d51062 0x4c424a803b034a 0x58c01240d581aa 0x352099c11302f6) (w 0x7dc1c9413781d6 0xacc0ca80030e26 0x1bac3bf8623055a 0x1aec1118735001a))) (q (q (w 0xc1c17387090e1a 0xbc414e84bd105a 0xd64014889f1476 0xc6c33583190076) (w 0xb409381370496 0x1aac122400380d2 0xa32014c899032e 0x237451a84f9088a)) (q (w 0x6cc3d24139905a 0x1e7209ec06b00ee 0x50c337814183ae 0x4e4196870f027a) (w 0xec25e882d082e 0x49c44488b90632 0x22fc51d831b0f8e 0x6209cc069005a)))))) (q (q (q (q (q (w 0x4bc32e858b047e 0x9cc04984d2827b 0x1b1c5e981b90486 0x197400c849b02aa) (w 0x22d20adc1a5025e 0x4e40ad80dd0282 0xc6c09388890f8e 0x197409b80030052)) (q (w 0xfe2001c03b01aa 0x354001813d0d56 0x4c2001c03b034a 0xec0dd8003030a) (w 0x2bbc0994029906e 0x12543dc858b047e 0x35432e80f90636 0xa401d812f0006))) (q (q (w 0xe01d82e30006 0x94127801513e9 0x1674028802f0c96 0x283c3ef80dd0ac2) (w 0xa609380690006 0xabc1908417019d 0x4bc0a4852312de 0xc1c18c899f04f2)) (q (w 0x1f040cb888909fa 0x37444785a10636 0xec50787df0cd6 0xa444284bd05fa) (w 0x1a400185a5024e 0x49c00185a5158a 0xe034803b06b2 0xf82014c01d0ab9)))) (q (q (q (w 0x267c2e98467083a 0xbe4168143062e 0x1dc0ca8c11100d 0x1c3c3758777005e) (w 0x20b4183870d0d72 0x8a456b402f8636 0x99c2e782691602 0x20b40e285511152)) (q (w 0x1c343e2866b102e 0xc6c18386bb0efe 0xc6400188ad1476 0xc64173802e8077) (w 0x22b401d88871476 0xc0d2885d0006 0x10d4123402f86b2 0x142416784e50996))) (q (q (w 0x286438480050d6a 0x30ac29782c9060e 0x14fc18c882d1476 0x1f0201dc29d14b2) (w 0x1460d281c502d6 0x2a244e285510031 0x43402887c91116 0x234439680f080a3)) (q (w 0x9ec52f88950fa6 0x16ec4b78a9b03da 0x3640c4830d14c6 0x69402881d70e92) (w 0xec18c829d105a 0x14618d8359005e 0x78454d80730e21 0xc3408e85bb000a))))) (q (q (w 0xa7441683070312 0xc7a039c03b0632 0x1dc0ca8c110b66 0x1abc12b86e50426) (w 0x261c4b781d50d7e 0x20b403981ef01b2 0x14418d829d14b2 0x232a028c359005e)) (w 0x235c33b81c5056e 0xc017803b00a2 0x298052 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,1761333),(2,32039744200983618242379794),(3,123153825923159),(4,66527433515093),(5,1040457423105220809),(6,26643038307),(7,1491011),(8,119860593524856),(10,8523427206779434082451),(11,9408825852231861542964),(12,14631420108),(13,123708950937735),(14,15101239489),(15,15033172055),(16,17114603733),(17,1237124),(18,9798992004),(19,17114497145),(20,7896165836378169860149),(22,17114521721),(25,918838789870428305),(26,7674683292164526555269),(27,1098996520873697413),(29,4685941422415625510965),(31,9150598487584621502584),(32,990909030104014900),(33,1148515222295814196),(34,139649050722388),(38,1148545463832322273),(39,257515709381282297887949234194),(42,9408560139853980901517),(43,631415312986687513696110944308),(44,584376917663376681140766351413),(45,74357719596926305678991495),(47,1013430877068837024),(48,7896107292887321149590),(49,262474723978870798392637186065),(50,1499188),(51,74357719601440902302056625),(52,983093),(54,31435650361172364341182513),(55,136351656190005),(60,391858251249393671),(62,959382175861153844),(65,554661822990418030512663740549),(66,1044962122244219081),(68,8301998720045908934720),(69,311992928795566585502383833126),(74,707146515156705412),(75,62871706577759590912499848),(77,127008962699465),(78,14295408774),(80,515045625780875495203341926532),(81,923334691171475592),(82,77078024051998001306861576),(84,118211795853364),(86,74960411353562125836517496),(88,1031442525658284096),(89,499942443484323884),(91,1040449725382860996),(92,17114325164),(93,69826370822199),(94,9445777915210573406300),(95,3910988997042844647428),(96,314468810091780099597882982472),(97,7637744768020833730696),(98,314468810054886610900305330238),(99,100615783448604),(102,8188035117),(104,1148522370598010932),(105,127008023060625),(107,100614978142224),(109,120960709206173),(110,127008962699471),(111,2040039),(112,74357940935338842264133787),(115,262474724126350174289956085789),(117,15503909077),(118,64987179116066211489808530),(120,959379983818039453),(122,119860794851473),(123,2150150844943384313577632700710916),(125,9150598488138068787264),(126,1116972981668618360),(127,8523702337),(128,1099002018432000147),(129,117108995416116),(130,172881555277442533867509609379641036210196),(131,10537312308),(133,74960485185574416478699653),(134,1144031411797000264),(135,14295408692),(136,73752592365613516999139380),(137,981901830580838533),(138,117108525670452),(139,64383048409769162318782516),(140,8449568138800999211060),(143,905309846831792273),(144,3394588265863916740661),(145,9408956497307482267768),(146,1013430327111295126),(148,135254360244371),(154,118211392716932),(157,80274080735364),(159,1581108),(161,572014332582895624),(162,1008911875889078336),(164,3911092579834878287893),(166,7896161332228317052981),(167,1008922877649199168),(174,126458065068125),(176,1144030862041161821),(179,70126220870273081382830216),(180,136353871233108),(182,4685950431812359995445),(183,139648446742593),(187,9408699751442496397364),(188,73752887671166672938516612),(189,121510330744989),(190,1098998719897116820),(191,7010483408622471749767),(198,35738288889873),(204,32040371525391213169770504),(207,2474701587461791016726453662613524),(208,1013427027636887700),(212,135254360293577),(215,140202028310685),(218,12483674284),(219,32040371430817269121417224),(220,12953575596),(222,499951789333135404),(223,123709354016925),(224,47833655205895),(225,120960709206068),(226,15369674953),(227,140204578291884),(228,69823350890518),(229,86321730297989),(230,21103644608691702278821146760963260444),(232,1148544912331448513),(238,21194349789103728811353075074054909571921651859509),(239,95118829854772),(240,37936842579973),(241,2150183025642303247210969714434052),(242,125905155432500),(243,9408884439712907468966),(244,125355869642884),(245,12819292332),(248,1148513574035103796),(249,114358941220999),(250,824253300346110097),(253,67076719624269),(254,9003002016999761248404),(255,1148545463832027319),(256,1148544913941979318),(257,15503908996),(258,14905446628856175190060),(260,77078282337941882249027756),(261,12483698833),(267,1153061708849840321),(268,140204511649967),(269,990898032773144724),(270,9076766444506714374289),(271,10805313564),(274,990909025003536436),(275,127008962355252),(277,10804756496),(278,572014332448677958),(279,74357498236005668173193351),(280,117112150016204),(281,77076695566629534834950196),(282,14647097636781151133702),(283,64079783626428661365129269),(285,9408879935014976536776),(287,15503909071),(292,1010191111911868859714204352529),(298,347126399916664779337017777809245126213676),(300,1148554259522560120),(301,74961333843912390115303544),(303,2109583548647925222666039590035474),(305,4021840607618468773892),(306,147019596728131171446597228229264771923996),(308,986405427121201300),(309,314473645721158975884328550444),(312,53332421566544),(314,77078097870500593183211686),(315,131401304367238),(316,3394583755116994011156),(320,292764215503224849),(321,7342421201012583473225),(322,2150098844812753009199468085657604),(324,123705863176220),(325,1148552060767756489),(327,126452293902422),(328,69825498669118),(329,819724409534857270),(331,4990062091780815244786373967085576),(335,7010550964266418225297),(336,549493036447866899),(339,1148541614333427784),(340,74357940935341591244529716),(341,12013690932),(343,4021840609816753848364),(344,1013427027905683604),(346,140203706310846),(347,9408879935014238224577),(348,69825498636317),(349,980486899010276931073584234562),(352,12013838388),(353,11074183220),(354,1098976176620339252),(356,123153826013271),(357,864760405808562240),(358,140752589643933),(360,1008875593884500054),(362,15101280465),(364,69277353599062),(365,64080152809033956269498452),(366,589330793846625478553500041268),(367,1002769819127077420071471554589),(368,1013427027905683508),(370,2150158270771006118245675859017757),(372,314468810091766581101211328556),(373,1026889992394014806),(374,9371959417022582866041),(375,9408884439712907468990),(377,8301998720048258031644),(378,1648387290794016846),(379,80274080784516),(380,4827787958763772459760363322654887),(381,4827787959671204712251981032923318),(382,900789202827526216),(383,4464598510128979419209),(384,702630819223224348),(386,116556689252436),(389,631419546256436729628805546141),(390,38085074315865061505466390),(395,15053020599040051101762),(401,4686017985807777341508),(408,68916889186254533269102740),(409,12886392885),(412,38085074311363111413973031),(414,959364588171853876),(415,136904567431383),(418,117660630351958),(422,1099008066954502308),(423,3910957470745605849092),(427,47834259382294),(429,1026937826451808308),(436,6778691661),(439,16040058942),(440,2150158273491089243907087965470759),(443,4095582551216038101038),(454,32946918338680239438708780),(458,8560320694376492990597),(464,1031448024021835924),(468,69218825511269061469970484),(469,1026932878649892996),(470,172883715272948066173715475661048672256032),(472,4949452701289053853503239628644425),(482,224857241952302),(485,963883583378350214),(498,1031442526463107124),(499,136349911810113),(500,17614238573116594006839822205619388460),(501,5903633724902002262054),(502,9408965512754282086577),(504,140203706179774),(505,1044949476249747591),(511,2576168107259887873275469148864584),(512,15053020595190753755202),(514,1031448024156020882),(521,57179235549189),(524,262473514794769751731304177668),(525,38386789261939053112442908),(527,32040260844942165887533129),(529,1071984270166769830),(530,1026935627428962436),(532,436895897998598161),(537,69825498636335),(549,468414497783316497),(551,136349576364152),(559,3910957470744464998404),(560,53331481591825),(566,1044962121036144785),(570,15436537920),(575,9076843046387410526383),(578,554661218047874865082946822229),(587,314468810202492093086023884866),(592,544975690307780615),(600,1098981124422664244),(601,2039860),(608,544991085417013256),(618,9150598491985956544632),(621,140203236565158),(622,14942785995908504469570),(623,436899746289295377),(634,572010485097168925),(643,1148536116775346377),(647,468429891751673909),(651,3837359663229853835334),(656,70126146885084519554785332),(659,436900846606229533),(667,125908847075461),(668,544985588530061384),(672,572015432899944492),(680,117111747322013),(685,7896161332229927927872),(686,15034138720),(689,15436906723),(695,468429892288651341),(696,7896161326732369788982),(697,65894058020277164241461384),(699,73753072138612911082086548),(706,1823994134176776196),(709,135254628819094),(710,50583239565331),(715,1112523259386167348),(716,5704917069),(726,1130524467044843668),(729,436896997912944672),(731,53332153114692),(732,32038895664266476729499676),(733,14647106643980540108804),(749,262471096758536963352227266564),(762,21103644608691702647850617573237776428),(763,118207433285765),(764,3837337145231448342533),(766,21103644626025281455358577397369192514),(770,77682080885699778205286536),(771,144297005404615267822745345146314331357202),(772,57181383442477),(778,14765236371),(779,1013428127953821748),(790,864746109674258496),(801,1099005318041018564),(802,7859236301295347466385),(806,16443547700),(807,16443416628),(809,720662261908209716),(810,1099005318040232005),(824,67076987985997),(825,69825297080375),(827,125351507066933),(828,1130520617948323892),(829,936835043887792261),(830,120960574963764),(834,1013431426018943123),(839,995351048691007561),(844,139647976980564),(847,941361730507317316),(852,100067236438150),(858,1787965337157812228),(859,100059853537332),(861,1769972931565568044),(864,7748326147773932134452),(865,125907840344228),(866,572004986733994039),(867,120409275211926),(868,1182081069770091215976833608105109136569597956),(869,125351036977204),(874,118211795779636),(884,118208037281844),(890,314466089565883026525785522196),(894,8080633258976881049740),(896,564567156693471051242527760436),(897,3837359656632313847816),(898,105563250786368),(899,9371648620261259255829),(900,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(904,32038895664264827462058000),(905,468427692459982865),(908,14942340130748496445506),(910,959351393092788276),(911,123709353918621),(913,968391031362986036),(918,127007486189734),(920,7858970574622003503209),(923,126459139006569),(926,8560320698774203703348),(930,1824000734870953990),(932,55529028624404),(934,14610298737421724516418),(936,1099008066954502340),(937,8117553797861739757620),(940,140203236565190),(945,1031422182813761588),(946,1044961022799355956),(949,123709756710964),(956,963852242866847796),(966,53331481567249),(970,9150598488138068492316),(973,454914145604149284),(999,905311496569012357),(1003,1099004218328064201),(1004,30225949719762040749342724),(1005,127008694149255),(1007,125357748330601),(1021,968384431541878919),(1022,1026940575633997924),(1029,1076487319165960318),(1030,53332018831392),(1031,14362280022),(1034,125909182521477),(1036,7859020123015071555636),(1038,100066027552821),(1039,954863183070994486),(1041,1144014368158744630),(1042,31435797989182994966487072),(1043,7896161326732369723446),(1044,74357940935341591244456059),(1046,67),(1055,936844940499099784),(1058,117653515976756),(1059,9371972920119111884869),(1067,614084758006465190029912342648),(1070,117656200593472),(1077,1108012517094449353),(1083,38386863166017186210267190),(1087,1116972980930379896),(1104,572010485164662857),(1117,572024230267854903),(1122,9445804950009255952588),(1134,8523595838),(1136,959366782899519542),(1137,59379802611780),(1140,1148536116775297159),(1143,67624126308374),(1144,140204243271867),(1146,1918587497101152796676),(1147,140202162667670),(1150,10134519894),(1151,544991083470569508),(1157,1126023616599310493),(1159,87970863448087),(1161,1040449725517078678),(1166,81919253839900),(1170,819737051435286580),(1174,1071980420265459854),(1176,74357940935342691024519315),(1184,127008023158934),(1185,959379434061930644),(1187,136903425425460),(1188,7674624745370176069774),(1189,571992890495352870),(1196,604184865318429929676785188902),(1197,1108012517295775942),(1199,53330676531217),(1200,436900845800923153),(1202,69823350824992),(1203,14905446628856108105760),(1204,454914145604223049),(1207,34088551882790),(1208,76773873915004057493356686),(1213,15905841244),(1219,47832447107091),(1223,8412616123095850721344),(1227,100067437764742),(1230,454903698095915016),(1231,8523710556),(1237,855786744276295830),(1238,4464566976134219612168),(1239,83017289097254),(1242,8412616117598292582454),(1245,14905446628855638130717),(1248,7248511027),(1249,67075914219597),(1250,140202431127709),(1256,1148553160883396798),(1257,468429892288618569),(1259,30240126844950),(1262,8560320698775009263749),(1263,391851654649405462),(1267,7748434238013413949587),(1268,117110270566547),(1272,118208238616711),(1274,1031444175731146949),(1275,1022438075987558469),(1279,4949474988141426546028659145416852),(1287,126457259958377),(1289,140754603163879),(1292,51682885427219),(1295,855780147206471825),(1296,28412966872730374338822148),(1303,21103644581454906052675932435790618668),(1305,1098995421160743045),(1306,8523726910),(1307,100066027642934),(1309,69822679785519),(1310,15436316737),(1311,109961632350273),(1316,454903698095996936),(1317,53332421550148),(1324,47832447205383),(1326,468427692459999249),(1332,876636),(1334,1117010915222388856),(1335,69827176046639),(1339,17114603721),(1344,3837359664329499680776),(1346,8486470662738666504326),(1351,468429892825489444),(1352,59379735519302),(1356,105557411676212),(1357,57177826041861),(1369,53331213131793),(1371,572024229395554366),(1373,109963444289600),(1374,73752740119739232385466516),(1375,932341890627543180),(1383,499942443484299308),(1385,67625804152854),(1399,127008023134343),(1401,1117012568382709880),(1402,73752887671172173986431108),(1403,215421516141055859897210675204),(1405,69825297129527),(1406,53332622712861),(1407,7563957791726800871560),(1409,35737819275296),(1414,53332622876704),(1415,631424986976031819071848169606),(1416,14905446623357811671084),(1421,127008023060630),(1423,262463237744594294381683556356),(1426,8523726942),(1450,2619671861042086060036),(1452,8523595823),(1457,53332421566496),(1460,116561118724180),(1462,572010483352526865),(1465,116561655931021),(1467,609138438975003871660595593416),(1474,572010484829003831),(1478,8560329696078257004680),(1480,123709823721632),(1481,2576128491667288936085707345477676),(1483,140204511649982),(1487,905311496099233927),(1493,123709823770784),(1501,110510986133649),(1506,87970862522377),(1520,2150175606767148711559750597574688),(1521,391858251249369095),(1525,1022438075987951764),(1531,963850594338021462),(1532,69826371133527),(1533,53332153114644),(1542,15101141185),(1544,53331481927712),(1545,110511053152272),(1546,140203236565127),(1547,572004986935435337),(1550,119687567288493311217205314),(1553,123709823778844),(1555,9076870067985173766183),(1557,69825498636350),(1558,932333093527847048),(1561,9076870068535266394247),(1562,139650258681920),(1564,2150158273491163044391432973639684),(1568,1071984270166507591),(1569,9408879935014238273736),(1574,1099005318040944749),(1575,1099005318041018569),(1586,32039854985043497655476270),(1587,25994340339658275512434692),(1591,1761478),(1600,6107603012),(1601,55531444805705),(1603,468429890946179080),(1615,1031445275242373253),(1617,86321596080263),(1623,46732935602181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c1f082490e21 0x123c0f080751536 0xa84311800501ee 0xc1c384870f001a) (w 0xc643358a3b053a 0xa4199400d905a 0xc6417440298006 0xbc0b688e0805f)) (q (w 0x20f419983590aba 0x740018029106a 0x6bc40e40518666 0xa402888430666) (w 0xaf428b86f48053 0x12c0298199039a 0x163458f85db13ae 0x13f41838caf1476))) (q (q (w 0x225c459830f0636 0xc64013882d115a 0xc01485710aba 0xec452405180d2) (w 0x9c2ae80510012 0x1a400180290ae2 0xec18780888077 0x14600180690052)) (q (w 0x32029cc0d1109 0x3ec44f80530636 0x15c40288009061e 0xc01d802705da) (w 0x3603486630052 0xbd4039c0750285 0x1a4004866b1442 0x2e4c1c1850e819f)))) (q (q (q (w 0x1aec3bf8053019e 0x343a480e7060e 0x2964187889f01f6 0x28ec18c80510012) (w 0x198c416803b05da 0xa42b8829d004e 0x2132006c0690006 0x34014c30f05c6)) (q (w 0x2eac118403b8006 0x6c432583a1096a 0x6d2028c5190212 0x11cc4a481eb1356) (w 0x191400c40cf8156 0x5fc01240d584d2 0x1bf4049808d03d6 0x27fa06cc9e902aa))) (q (q (w 0x39e4fa81f517d6 0x27d207bc1090341 0x39a07cc64b02fa 0x36606c864b02f6) (w 0x2ac41f867b0275 0x27a406c8473019e 0x33e0d68109025a 0x3660e28abb0019)) (q (w 0x32017c02f0075 0x29423a40e7986a 0x34389807706fe 0x35e00680e701ae) (w 0x36406b82c9005d 0x1574325830f0076 0xbe00680cf0006 0x1f3c0a5807f0049))))) (q (q (q (q (w 0x424424812d13d2 0x33e00682e30336 0x2674381827f06e1 0x1dc1c182711492) (w 0x1e64428871308c6 0xec33b800d058e 0x35e171800c8077 0xee18780cf0076)) (q (w 0xa540b980c302f5 0x7ac01940938126 0x6dc322806b0126 0x3442881d7060e) (w 0x6b405a86770212 0xc2ae802f0076 0x3406380d7061e 0x684424402f861e))) (q (q (w 0xbc00682e30212 0x2eac07c4033861e 0x146438f81090512 0xcc201dc30f005e) (w 0x1464019803b07a2 0xbc14481090e3e 0x743dd4033861e 0xc6c019830f005e)) (q (w 0x34171855a805f 0x1a4017830f0006 0x221c0e288a8801b 0x342d085a50006) (w 0x13bc0ee402f80d2 0xabc567899f086e 0xc3c18c83070c5a 0x283c251859d0006)))) (q (q (q (w 0x14bc0fd843317f2 0xc6c3e081090cd6 0x16940e285a1005e 0x1642019c069001a) (w 0xcc32f812d00c2 0x177c3e083210336 0x14bc5fc831b11ba 0x1694017859d0006)) (q (w 0x1a40e28a0f0ac2 0xc3c3164033801a 0xcc08682b70077 0x128c00181c5141e) (w 0x1a400685a10b4a 0x2b3c21b80f08067 0xc3c18c83070c5a 0x10cc5fc87df0946))) (q (q (w 0x1694017831b0f92 0x1a400685a10066 0x1a4331806e805f 0x1a8c0e8821680c3) (w 0x1f7c25180610c5a 0x1684017810d0cae 0x1a401987370b4a 0x7fc01d4061801a)) (q (w 0x1cdc017810d00c2 0x1694251859d0066 0xbe034800d0b42 0x128c187801d0c59) (w 0x1a400685a10b4a 0x76001802f0aba 0x32bc2198a590bb5 0x232c0ae829d0632)))))) (q (q (q (q (q (w 0x20ec44e88ab11a2 0xc034801d004e 0x9dc226860e805f 0x61c05a827b0032) (w 0x12c0ca820d0d8e 0x1b9c20b880d0236 0x1734157845f0092 0x1aec1908149057a)) (q (w 0x9e44cf858d0bb6 0x5343e281a50242 0x13f418383191476 0x20d418d830f195e) (w 0x167445688971166 0x9c00685a10b4a 0xce0018069003a 0x642ea847700b1))) (q (q (w 0x1f0c277817102aa 0x10dc0728235133e 0x2b3c0028709055e 0x69450c867303f6) (w 0x2fe414e814d14b2 0xc6451d831b0a5e 0x20b416482370cd6 0x14fc00685a10b4a)) (q (w 0xcc0018069003a 0x642268166800b 0x83403586c7030e 0x25bc04584170642) (w 0xdfc3ec82bd0236 0x29640d2830d069e 0xc642c6829d029a 0x32bc2db8bfb0e0e)))) (q (q (q (w 0x58442188d7061e 0xbc0198005114a 0x342d085a50b3a 0xc034801d004e) (w 0x3ec0008052800b 0x142ae830f0112 0x342d280030cc6 0x1572002c069003a)) (q (w 0x14e433589c30182 0x223c44a84890002 0x342d28887110a 0xc034801d004e) (w 0x10cc27e85da805f 0x32bc18c80790aba 0x232441c84890002 0x1444d88c31152))) (q (q (w 0x74013800d0b42 0x16017800300d2 0xea014c0030052 0x342d085a505c6) (w 0x30d2017c069000a 0xc640798263133e 0xc3c27e8bfb0b6e 0x16842d28029005e)) (q (w 0x1a400e8027001a 0xc3c07d400d800a 0x198c006855d05c6 0x140018069003a) (w 0xf0c09480248007 0x12ca002c65d15de 0xc032400d8006 0xa600182a8803b))))) (q (q (q (q (w 0xbe28c821b06d5 0x8ac4f881030049 0xc18a810f12be 0x182c4a08a848067) (w 0x8ac2bb89f1025e 0x257c01985df0b9a 0x193418a8a35133e 0x1f41f281c5021e)) (q (w 0xce1948003092a 0x94c33d88fd12e1 0x35456780ab08e6 0x43c34182c70606) (w 0xc4c18a895f0456 0x1e8c01dc0030652 0xc544af85310f8a 0xca40198a3511ba))) (q (q (w 0xce341853f0d5a 0x21341f2820310a5 0x28f2019c0030066 0x12600188b70c2e) (w 0x9400a800513e9 0xf9436a849515de 0x5602480058006 0xd140d885191755)) (q (w 0x229c3b583a10032 0xc019810f002a 0x21340028852802b 0xc40c4015802a) (w 0x12634f84228067 0x13bc27983b106ed 0x2c9419781fb0836 0x18b42d282b91856)))) (q (q (q (w 0x15942978b8510b2 0xb1c00784a30c9a 0x14e001810f0cd6 0x83c14d81cf0679) (w 0x2cc56781ef1296 0xca451a83130606 0x18cc61940598006 0x327c398867d00c3)) (q (w 0x167432681010a32 0xc0e28a0f0ac2 0x169450785e9147e 0x6421b81c500b2) (w 0xc08783a10ed6 0xf9a032c053000e 0x1dac00c846f037e 0x18411240698006))) (q (q (w 0x158428c8c9f0cfa 0x19403440618006 0x14c003810f0742 0x265c62040658006) (w 0x169c1c6860f045a 0x173442985410bd2 0x14644cf80cd0036 0x3c237855309de)) (q (w 0x215421b866b058e 0x159431681a70b4a 0xe843b580190946 0x19442c8003021e) (w 0x1e00a8053000e 0xc3558115005d 0xc09f8006802b 0x1ba404a87b0800f))))))) (q (q (q (q (q (q (w 0xc087802d07ca 0x8cc05180f48037 0x23f40198bf7005f 0x1e8c4e2804300ae) (w 0x66c087801b1166 0x104c0f1401b8006 0x1c4c143844b0626 0xc54180801b12be)) (q (w 0x4fc16582d90aca 0xc0e282fd0b4a 0x1401088b28037 0x1600d82d1051e) (w 0xcc012807b005d 0x43c02180570046 0x6e00189c50336 0xabc12a83af1521))) (q (q (w 0x118462182270eb2 0xc4c1818321064e 0x18c4af8193141e 0x223c25e801b0f3e) (w 0xb1c00783150f82 0x159409f81c51092 0x142b2810d0006 0x6c3d4402f800e)) (q (w 0x232c3e588d100c6 0x292029c2c7001e 0x1dc38988d706fe 0xb1c007864d00c6) (w 0x122032c0030b4a 0x17ac012861303f2 0x82c0da837f0066 0x277425885810046)))) (q (q (q (w 0x193402286ad0f62 0x158409f810f0946 0x12600185a7044e 0x1a04034c3c5062d) (w 0x824129860f0b9a 0x112458786a90cd2 0x80432b85e7086e 0x310c3ac84db182a)) (q (w 0xc2d38227001e 0x12602487d280df 0x1bc3e6801b0f55 0xc5402980650092) (w 0x14fc25e81c5058e 0xcf2024c5a5000a 0x173434081170af2 0x34433482090c1e))) (q (q (w 0x179c2248b0f07e2 0x1d6460a82010cae 0x214c11385a71886 0x43c163804910b6) (w 0x1425e81c5027e 0xbe003802f0006 0x169c2f4806102dd 0x43c1d0801911a2)) (q (w 0x12601080030ed6 0x12442d823b10a5 0xc25e81c5027e 0x277c61382d68093) (w 0xbc024801e80c3 0x23da002c007000a 0x203c24a83e514da 0x7944ee402f8006))))) (q (q (q (q (w 0xcc55e40498006 0x18e4024844f10fe 0x310c2d38b0f081a 0x1d6460a82010cae) (w 0xb1c32688cf0ac2 0x71425e88db021e 0x236c01782590006 0x2c42002c007000a)) (q (w 0x1e16b82d303de 0x2594181826b15f5 0x14344cf402f8cd6 0x1e11c80068093) (w 0x1960018a370d6d 0x4d203cc0031089 0xf9403280f90dd2 0xc03c810f0daa))) (q (q (w 0x25c203dc005003a 0x66c09f80a7143e 0xc08c407d8006 0x22403e80248113) (w 0xc844b080330f2e 0x43c3418c2b0a5e 0x12f42ae83150f72 0x1ec2b288e10d6e)) (q (w 0x297203ec003000a 0x1bc41d408b8b4a 0x157441e807d1086 0x1ec0e286b7097a) (w 0x1e5a037c003000a 0x14dc04484ef09be 0xc543dc806f0046 0x238435b84bd0aba)))) (q (q (q (w 0xc002807b0aca 0x1bc0288a3680df 0x7400180050d6e 0x4d40bd4005801a) (w 0xc24a80410dd2 0xc28c804080a3 0xc290899e8083 0x1ee2cb81a880df)) (q (w 0x1b0c0378301020e 0x1be00185b50c9a 0x1f2c5b6811f0f51 0x79416188fd051e) (w 0x20ec00184fd00de 0x26c0028315113a 0x1934361807a80df 0x1fec012407b8006))) (q (q (w 0x1ec0f286e90336 0xc18a87d1020e 0x2d5405f406f80de 0x17e418985fd020a) (w 0xca457d899f1142 0x1b4534828f111a 0x1594507889d09fa 0x1ee0018005062a)) (q (w 0xbc16e854312f5 0x2bec45d83130bbe 0x1f600180050cd6 0x6416088290d01) (w 0x1d4432185810b9a 0xc0426f822b090a 0x1f445282fd02c2 0x158432e80dd0b4e)))))) (q (q (q (q (q (w 0xc5429f864d00f6 0x1ee0018005001e 0xe04027c48d009d 0x67c1c685991386) (w 0x169424b83130a56 0x20c441188a10cd6 0x20cc40f883d0526 0x142b2831500f6)) (q (w 0x96a03dc003001e 0x12c42ea81b508fe 0x1584083864d069a 0x169c11380dd0cba) (w 0xdbc619407d8006 0x169c03e81e5004a 0x1ba446785610cba 0x236c19483150fa2))) (q (q (w 0xc037807b1082 0x66c37480ec80df 0x1ee001812f020e 0x1f60c882df1375) (w 0x226001864d0515 0x15407e8abf0ae5 0x82c09786e9002e 0x193408384b1035a)) (q (w 0xf9c0018005004e 0xf9a02ac005004e 0x7941618a6d043a 0x224c26f87af00aa) (w 0x196445184fd0112 0xc002806f004e 0x13f405e8a3480ab 0x16d4240853f0d5a)))) (q (q (q (w 0x20d45b687a30652 0x225c1ac80271166 0x1be02a88b1000a 0x121427e8c4d133d) (w 0xc29f80050c9a 0x221c03e88ab0f8a 0x2db43d181a300de 0x225c45680271166)) (q (w 0x1402a88b1106a 0x4fc1654055801e 0x4fc058406f8006 0x59402740898006) (w 0x20341c0845d1386 0x334295819f071a 0x169424b88a1133e 0x212c4248855029e))) (q (q (w 0x14335853f0aca 0x224001813f0006 0x2132027c00f00de 0x97a037c003027e) (w 0x1ba044c4af01d2 0x2162027c055009e 0x1540278093827e 0x14e41ff404f8006)) (q (w 0x207c244866b0b4a 0x15945c288330ae2 0x81202ac4bd000a 0x2f8c47783570e8a) (w 0x270457b8ad30626 0x2fec2e680310d02 0x16941bf88d10ea2 0x122400483150952))))) (q (q (q (q (w 0x229442188d709fa 0x9c007864d00aa 0xc6001804f000a 0xc3b2863f0ec5) (w 0xad439e80ac80ab 0x25600180b90336 0x2fec25480ef0831 0x13f42a784fd0912)) (q (w 0x2bf4296819116c6 0x7c42f780948137 0x26c3e8810700aa 0x234c2b283d10b6a) (w 0x25600180051146 0x1d8c0f880b9053d 0x9422782ab02a2 0x10c00b8ca300ae))) (q (q (w 0x15e001819b020e 0x224c00284291145 0x1ebc02b83e68137 0x2e1446d80950136) (w 0xc6018804f1082 0x12a44cf865510a5 0x1224013885b0c9a 0x4fc29f884b028a)) (q (w 0xc40278003000a 0xc600180310126 0x13e001819d0465 0x15e0018005128d) (w 0x2212018c00d0061 0x1444c81b11722 0x7bc5b989588127 0xc4c0598acf02e6)))) (q (q (q (w 0x28d446e84450606 0x193404983d10b4a 0x4fc42583050652 0x6c444e85a70ac2) (w 0x41c00280311132 0x9bc49640938006 0x1f6c1dd872d0d52 0xea43a840958bd2)) (q (w 0x2544cf85cd069a 0x13bc28d85130032 0xc444c864d0126 0xc002889d060a) (w 0x4fc02b88a316d2 0x77a02bc003000a 0xc16240938006 0x28e00186528137))) (q (q (w 0xaaa052c0030229 0xc32740ad8006 0x2d6001864c8163 0x19e205ec00303c9) (w 0xc48e40bf8006 0x31e00189248183 0x1b52067c003128d 0xc37440d18006)) (q (w 0x35e001870081ab 0x1b0206cc00306b5 0xc38e40e58006 0x3a6001872281cf) (w 0x10a077c0030385 0xc47a40438006 0x3ce0018a9881e3 0x185a07cc0030b71)))))))) (q (q (q (q (q (q (q (w 0xc3a941018006 0x42600182dc8207 0x1de2086c0030835 0xc17041158006) (w 0x4660018226822f 0x19f208ec0030ed5 0xc083411f8006 0x43e001810e820f)) (q (w 0x4fa090c0030961 0xc19e41278006 0x4b600181768253 0x1ada098c0030d95) (w 0xc08841338006 0x5e00180168223 0x1b2054c0030151 0x72c09d40038006))) (q (q (w 0x354036c1070296 0x27c0514135825e 0x544071863d0fae 0x2e7c5dd8025015a) (w 0x2d40d8810700aa 0x15640a80230b6a 0x6d204fc3150f29 0x64567802904a6)) (q (w 0x111408485d50606 0x28d457d83130bbe 0x22f442782d10652 0x46409380dd0cba) (w 0x157400f80df0ac2 0xc400280b5116e 0xc0c18981bc8053 0x28f2051c8dd146a)))) (q (q (q (w 0x2e005840501aa 0x41c1098bc505ad 0x28f413e81ef0362 0x37e1948a0f0146) (w 0x30cc05182530d51 0x38e51a85df0b26 0x162c10180bd0729 0x197406e85a7025e)) (q (w 0xa400580df01bb 0x2c06e828e8017 0x2e01480570002 0x49c00580dd10a5) (w 0x83c0e7809a8017 0xca4051827d03de 0x55c47e80e481bf 0xc5400c82f3093e))) (q (q (w 0x49c07d81ed0e5a 0x9400081150cc6 0x26bc0a541098fb6 0x39209bc1b10652) (w 0x18cc09b814702a2 0x49c07d802705da 0x1f6c01281150cc6 0x21ac342855281cb)) (q (w 0x158400281b101ca 0x1f6c40a802508fa 0x313c40a8109068a 0x22ac0028127016a) (w 0xa402b80010016 0xd1408380de81cb 0x221c2d280e30c6a 0x15842d3832901ca))))) (q (q (q (q (w 0x2c45582ed01f6 0x2d433180270002 0x49c02b8029000a 0xcfc06e88ce8017) (w 0x113c4f3802480af 0x37e31a8633020e 0x17a405783c71259 0x190c2168172815f)) (q (w 0x233c05a84d50022 0x242c08381b1001a 0x26a008c62f0c66 0x4405780df017a) (w 0x3446780b50c6a 0x3840b84011820e 0x13545bb85eb036a 0x4642b08005016a))) (q (q (w 0x26bc0c340b58b4e 0x11440f686a904da 0x17a44ad80af0b26 0x41c02a8011016a) (w 0x236c19485610362 0x3446785a7009a 0x15c002809f00ae 0x21640058029001a)) (q (w 0x2e093800b001a 0x4600580dd1075 0x44413800d1081 0x16018800b000a) (w 0x22f2005c3051145 0x9c459401185a2 0x7c00840299162 0x1600e80048063)))) (q (q (q (w 0x1f2a026c1271095 0x1254074891300a2 0x8ac0854055825e 0x1541d5895f006e) (w 0xc5406880a9025e 0x15600283290162 0x66c02880370295 0x154087812f00ca)) (q (w 0x1ad415d40378162 0x267c03a82a50b9e 0x150c10984a11296 0x2adc017827d04ba) (w 0x2bec51a83130146 0xb6c06988850cd6 0x226c00785a1113a 0x144198329113e))) (q (q (w 0x8a01bc169006e 0x12045dd83f5073a 0x14608780870b5e 0x19ac51a8ab70075) (w 0x221c03e87c50652 0x22ac5b687a300a2 0xdc41a8897115a 0x25044294037801e)) (q (w 0xdc425884d025e 0x4bc4a088b6806f 0x7401b8899114e 0x84c02580f0806f) (w 0x4140f78a9b05ae 0x1a0400180a3156e 0x19ac27e83150626 0x3b201dc32901fe)))))) (q (q (q (q (q (w 0x14609780d5020e 0x15601b800f0075 0x21dc4b28545083d 0xda41918c6512d2) (w 0x26d44188a4b103e 0x128c3dc819b00a2 0x15e0028839001e 0x153c298856f05c9)) (q (w 0x13d4188852712ca 0x20e402b84ff0322 0xdc07f800f00aa 0x34c3d34055800a) (w 0x16843ef873716da 0x20e202bc00500aa 0x1402a80570b42 0x15e06988b680ab))) (q (q (w 0x14203ac3690189 0x1e940c687c7043e 0x1d2028c32900ae 0x22e419480579906) (w 0x1444448005116a 0xdc0078055106e 0x15627d882480a3 0x14c438c830312cd)) (q (w 0x234c00788dd06d2 0x210446383290522 0x4d43e84075800a 0x1ebc03a818b0322) (w 0x22f401b884116da 0x3342fa405180a2 0x53c33583690952 0x214442788550946)))) (q (q (q (w 0x20ac03d898f000a 0x1d60028051006e 0x1f60978b1b10a5 0x904517856f0111) (w 0xbfc3cd89691142 0x168403e8849131e 0x3c03a87bb09fe 0x213c42a882b10a2)) (q (w 0x1401b805110b2 0x168401d4051803a 0xdc42688a910ca 0x1402888a71162) (w 0x2b3a01bc05100f2 0xee46e8b25065e 0x14618e83090e1d 0xde0068127006d))) (q (q (w 0x210203ac1cf0251 0xc4c1d64079803a 0x14bc33581fb0866 0x14bc16488dd06ba) (w 0x1e203ec82d006e 0xec44244079970a 0x2c41bb819b03fa 0x19ac0fd87bb021e)) (q (w 0x98408684f309de 0xae42978b2511ba 0x1f442c88510b42 0x1f60028037105a) (w 0x7441c85a10ae1 0x1401b84bd170a 0x156a03cc03700f2 0x1442888590b42))))) (q (q (q (q (w 0x12f403e80790113 0x4a203cc00d006e 0x49c03c407d849a 0x1e400f803680f3) (w 0xde00688c6803f 0x21203cc01d1071 0x41c48740858b5e 0x1f240c5806b05ae)) (q (w 0x7bc18a83610426 0x2143ef80a304fa 0xca400688c71182 0x14454801f0262) (w 0x1ff204fc00500f2 0x1408e8117012a 0x16429a88dc8153 0xca446080a90fbe))) (q (q (w 0x226c0878131058e 0x1404f801f0002 0x1401b800500f2 0x1f2c07587c4806f) (w 0x29414d812880f3 0x83c03c894b039e 0x28c1af831503de 0xca42d08313005e)) (q (w 0x404032402f806e 0x7c017801d106a 0xac0258c66805f 0x7bc109820f1296) (w 0xca405181c904fa 0xae01b85a1105a 0x20c2025c07b146d 0x7c29f804b00ae)))) (q (q (q (w 0x3204200405781fe 0x20c44da89d30646 0xcac192870f0096 0x3fc189883300ae) (w 0x20b4015801d000a 0x12e01b85a1005e 0xac02bc01d104d 0xbc00f853f0096)) (q (w 0x8fc26a805e8057 0x69c0068125119e 0x7c00683e7025e 0x26b2015c02b101e) (w 0x212c424810b00d6 0x214c07580850406 0x69c0978c6f075e 0x1bc01b8663058e))) (q (q (w 0x3cc0158127003e 0x2162017c02b024e 0xbc025c127001a 0x190403e402b8056) (w 0x540b980d70372 0x140d58519014a 0xbe2e78048802b 0x168457d853500b1)) (q (w 0x28da024c02b006e 0x16600f810f0342 0x19042a981110849 0x2c438f85190082) (w 0x16451b8005003e 0x7c0878049034e 0x3041f54041803a 0xc0c059811b03de))))))) (q (q (q (q (q (q (w 0x7240518535062a 0x41948afb1176 0x16843358313003e 0x69c02b80370056) (w 0x7c25e853f0082 0x5442440418056 0x8b41bb401581ee 0x2ec16985330986)) (q (w 0x3e419682a30ce6 0x1d447f40498056 0x190402481ef14de 0x29400a83b1023e) (w 0x19ac00f815f0a32 0xac01b85a10162 0x49c3dd4015905a 0xac404a80188093))) (q (q (w 0x43c08e884910a6 0x1cc2c24057824e 0x1c345c98a190076 0xc2401580370b42) (w 0x30e201dc037005e 0x23fc29a853303b2 0x7bc5378b5905ae 0x19ac0e0803b065e)) (q (w 0x12401b802b005e 0x215200ac82d002a 0x305c132402f824e 0x85430e831d07aa) (w 0x8f43048575151e 0x542e881d3019a 0x429f813300ae 0xac01b85a1003e)))) (q (q (q (w 0x104017882d0cd6 0x49c0444001803a 0x10401584bd0002 0x4a412681e88003) (w 0x29405881730222 0x3dc1f34015800a 0xee00f812710b2 0x146438f84250aa5)) (q (w 0x1400f81a7007e 0x49c42c803b07ce 0x254467403b8002 0x11f43e88c2309aa) (w 0xfe00f80011126 0x26442b80af0049 0x5c40b98153036a 0x1a3c08381a70c2a))) (q (q (w 0x22ec299837704a6 0x1f44194801f0d16 0x122433586710d8a 0x216401f88cf006e) (w 0x210401d88a3024e 0xc54000887d0056 0x74000812710b2 0x35c32080148003)) (q (w 0x60068000802b 0x26a00fc12710b1 0x1ec180402b8072 0xee0bd80da806f) (w 0x12d455e80ad1261 0xfe058809d004a 0xea020c28100d1 0x49c42d403b8a0e))))) (q (q (q (q (w 0x16bc40588c480af 0x5f400c846b11a2 0x1ab418a87d30aa2 0x49c058800d10b6) (w 0x1444a88a50d32 0x33c00540598002 0x14a438c400b8002 0x11842a58313040a)) (q (w 0x13bc21b895f0326 0x66c0fe80190f4e 0x1f244a1817d0036 0x231c08782eb062a) (w 0x20b446188511116 0x17e00080050162 0xee016803b1125 0xbea032c3bb05f1))) (q (q (w 0x11ac2f6828f0b5e 0x221c0be85510032 0xec05280b11162 0x9201dc001000a) (w 0x1f3c0a5807f0066 0xce0af822b014a 0x7f2034c01b0f3d 0x18c53484ef0336)) (q (w 0xc2a035c0a50162 0xeec1f986a904da 0x1ac42985af0e5a 0x5f42a8801908d6) (w 0x18a035c0a50162 0x1ae0358849111e 0x14c60985af1719 0x64235815f0066)))) (q (q (q (w 0x154405280b102fa 0x16bc23640338002 0x6401988530f32 0x294058817d0aa2) (w 0xce2d0806b00d2 0x2bcc00c806503cd 0x5f42a885e70b5e 0xec0198893119e)) (q (w 0x29402f80b1105a 0xd12019c0050016 0x158c01f403b805a 0x125432c88e901d2) (w 0xec44988b10246 0xee00280590016 0x8c032c12b0105 0x1f34031878f1776))) (q (q (w 0x1a608784bd062a 0x1c410a827f00a1 0x2e2028c5bb03b2 0xfa003c321000e) (w 0xad431c80bf045e 0x16bc0288007172e 0x1c6442986570bce 0x14a429684570802)) (q (w 0x1e342a5854f183a 0x1eec28285a1031e 0x2eec0328704807f 0x1a4017803f0f32) (w 0x168408784bd105a 0xfc51f8848807f 0xfc1f3801e807f 0x164005803100be)))))) (q (q (q (q (q (w 0x16401980010076 0x7e09380010062 0xad441d865710d5 0xce2f6895f0642) (w 0x64019801b0f2d 0xc543dc817d0aa2 0x7c0998831018e 0x16400580b10062)) (q (w 0x7e00e800d0002 0x49c42d81a102dd 0x400f88950d32 0xcc53b801e8067) (w 0x2c019801f054e 0x13c57f80f4803f 0x1ec2019c19d0086 0x2bd427784df0bee))) (q (q (w 0x2c41e8849501de 0x44a01dc0050002 0x5e40a3808d0186 0x3640be8ca300da) (w 0x2f8201fc0050162 0xc4c6088b0307d2 0xfa021c5b30606 0x8ac3d881210416)) (q (w 0x22cc18a80630fa6 0x235c05883d10076 0x23242d188bf1102 0x1a6400280011086) (w 0x402b8001008a 0x10201dc01f003a 0x137c4b08193087e 0x1f1400d87a30116)))) (q (q (q (w 0x20b414988ad062a 0xa5a01fc001005a 0xa1c38984ef13ee 0x10603b84df08c6) (w 0x4b415a835d00c1 0x11632b811b0046 0x5e457a805d00b5 0xaa028c0050162)) (q (w 0x52c0288a330c82 0x66c05280b1008a 0x1043d580430cae 0x1f7c02986570bce) (w 0x198c018831507a2 0x400280a5105a 0xfb4033402b8036 0x10b406485ad17d6))) (q (q (w 0x195c08781f3014e 0x32a020c47b0bce 0x56425c820b085a 0x104012849901ce) (w 0x11ec08780230162 0x82c0ac80e68083 0x10c40f980cb004a 0x274400c847b0082)) (q (w 0x9601185e70cae 0x10614a847b012d 0x139c07382f70301 0x1041d580190206) (w 0x8c08780250172 0x11cc0504023800a 0x43c02880230806 0x11a011c5e70cae))))) (q (q (q (q (w 0x108a012c3a30122 0x82c354808f0c0a 0x23c410c8a130172 0xf2c00c867513a2) (w 0x10600985e70cae 0x11cc05588f10069 0x8c04080250082 0x962f38657021e)) (q (w 0x1aa40e383ed0845 0x10423d883f0196 0x4c2f386570796 0xf40498c2d0172) (w 0x4e01280230072 0x1f2c031878f0456 0x1f7c016802b0f9a 0xc401f831507a2))) (q (q (w 0x7c01d882d0cc6 0xce2011c0050002 0x257c64382130606 0x6c3cb8077050e) (w 0x8c41e88390f72 0x198c3ef8031062a 0x401d801f07a2 0x1400a4023800a)) (q (w 0xc426f84ef002b 0x6c0cd800d0f5e 0x4a012c00107a2 0x341f340138346) (w 0xec00f8023004a 0x7b413a4023803a 0x1b242dd8007130e 0xe241d7874d0e32)))) (q (q (q (w 0x22c2608a8104e2 0x1e6403b84630e26 0x214c00d86570bce 0x4c401785a3035e) (w 0x4c3cc4007800a 0x124559812710a6 0xb4018885d000e 0x4cc00783d10cc6)) (q (w 0xec00f804b0002 0x49c07940078046 0x2c0118007058e 0x69c28c8014800f) (w 0x229400083d102de 0x3e0008007003e 0x1c00780210015 0x8400080568017))) (q (q (w 0x1e003800b009a 0x2401b400b8946 0x1c00088c90b42 0x2dc147400f800a) (w 0x10ec38c8a4b06fe 0x26ec2a7805508ae 0x2427f85270322 0x3c00380010b42)) (q (w 0x24149888111ae 0x1c00088c90b42 0xa12007c01d000a 0x1744310848d0c0e) (w 0x238c4b485f90606 0x1c2d084fd0006 0x211c2d080090526 0x232442d800f112a))))))))) (q (q (q (q (w 0x1400088d71102 0xa4008801d000e 0x236c46485a10012 0x14000800b000e) (w 0x404288d08007 0x1684004802905fa 0x1400088c911b6 0x52a007c00b000e)) (q (w 0x6c40978c6f0506 0x400388c9020e 0xc541804011800a 0x23242d080090022) (w 0x3c0028001000e 0x23242d080090052 0x2c003800111b6 0x4001885b000a))) (q (q (w 0x224c09188ce8003 0x22c40058001004e 0xe0058001004e 0x260438481009d) (w 0x62007cb0d000d 0x8144e882ef09ba 0x14b41b086570642 0x179c2d7800f0a52)) (q (w 0xa1c0c98313119e 0x21f446980090f5e 0x9c1f3800b004e 0xc42c88930016) (w 0x40138841117a 0x3f401940038016 0x2c0838027002e 0x2438987ae8013)))) (q (q (w 0x231c2d1838501aa 0x2c0038001004e 0x9c42c83e7000a 0x9c458800b0002) (w 0x9c45e800b0002 0x16dc00580030002 0x22f44638003070a 0x2c0038001004e)) (q (w 0x1562001c01d000a 0x1a840d882cd05aa 0x21641f380010006 0x340058001004e) (w 0x24e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h30 h44 h51 h58 h59 h62 h64 h76 h79 h92 h108 h111 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u20 Z992 20),(R u37 (R Z1888 u5 5) 37),(R u120 Z2896 120)⟩,⟨⟨(R u76 Z178 76),Z4101,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1190,(R u120 Z2056 120),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z492,(R u30 Z1503 30),(R u62 Z2343 62),Z3505⟩,⟨(R (R u79 Z772 79) u111 111),Z1723,Z2591,Z3821⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4043 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1053 21),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2112,(R u120 Z3298 120)⟩,⟨(R (R Z533 u12 12) u15 15),Z1553,(R Z2378 u126 126),Z3601⟩,⟨(R u79 Z807 79),Z1755,(R u20 Z2662 20),Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨Z395,(R Z4141 u51 51),Z395,Z395⟩,(R u92 Z1316 92),Z2183,Z3328⟩,⟨Z558,Z1586,Z2437,Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R u37 (R u21 Z2719 21) 37),Z3949⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2026,(R u121 Z3041 121)⟩,⟨(R u65 Z450 65),(R u92 (R u76 Z1423 76) 92),(R Z2299 u173 173),Z3447⟩,⟨(R u30 Z674 30),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3749⟩,⟨Z927,(R (R Z1844 u44 44) u164 164),Z2826,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4012,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u20 Z1001 20),(R u101 Z1892 101),(R u120 Z2904 120)⟩,⟨⟨Z247,Z4105,Z247,Z247⟩,(R Z1206 u56 56),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z498 76),(R u62 (R u30 Z1510 30) 62),Z2347,Z3521⟩,⟨(R (R u79 Z776 79) u111 111),Z1728,Z2628,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z2932 121)⟩,⟨⟨(R u79 Z334 79),Z4125,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3308 120)⟩,⟨(R u76 Z542 76),Z1560,Z2383,Z3610⟩,⟨(R u79 Z811 79),Z1760,Z2675,(R Z3911 u51 51)⟩⟩,⟨⟨⟨Z88,Z4067,Z88,Z88⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R u121 Z2976 121)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,Z1352,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3378⟩,⟨(R u92 (R u76 Z605 76) 92),(R u79 Z1591 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u101 (R u85 Z2745 85) 101),Z3953⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,(R u85 Z1158 85),Z2042,Z3105⟩,⟨Z466,(R u92 (R u76 Z1436 76) 92),(R u101 Z2320 101),Z3471⟩,⟨Z706,(R u92 Z1651 92),Z2551,Z3756⟩,⟨(R Z932 u84 84),Z1854,(R u120 Z2838 120),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4035,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u20 Z1013 20) u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2909 120)⟩,⟨⟨Z286,Z4109,Z286,Z286⟩,Z1222,(R u57 Z2080 57),(R Z3258 u111 111)⟩,⟨Z502,(R u30 Z1514 30),Z2356,Z3545⟩,⟨Z793,Z1735,Z2641,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z346 79),Z4130,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1280 121),(R Z2164 u108 108),Z3318⟩,⟨(R u76 Z547 76),(R Z1574 u15 15),Z2390,Z3632⟩,⟨(R u76 Z816 76),Z1770,Z2681,Z3917⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z414 1),(R Z4153 u51 51),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2219 u108 108) u111 111),Z3417⟩,⟨(R u79 Z645 79),Z1597,(R (R Z2482 u108 108) u111 111),Z3670⟩,⟨(R u20 Z894 20),Z1818,(R u62 Z2771 62),Z3958⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4089 u51 51),(R u20 Z153 20),(R u20 Z153 20)⟩,(R u85 Z1168 85),Z2046,(R u57 Z3117 57)⟩,⟨Z478,(R u21 Z1462 21),Z2330,Z3489⟩,⟨(R Z720 u94 94),(R u37 (R u1 Z1672 1) 37),(R (R Z2563 u58 58) u178 178),Z3769⟩,⟨(R u20 Z942 20),(R Z1868 u108 108),Z2849,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1045 21),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z290,Z4115,Z290,Z290⟩,(R Z1229 u84 84),(R u121 Z2100 121),(R Z3262 u111 111)⟩,⟨Z510,(R u62 (R u30 Z1518 30) 62),Z2368,Z3559⟩,⟨(R (R Z800 u12 12) u15 15),Z1751,Z2645,Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨(R Z375 u136 136),Z4135,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u30 Z1294 30),Z2168,Z3323⟩,⟨Z554,(R Z1579 u15 15),(R Z2406 u15 15),Z3639⟩,⟨(R u76 Z821 76),Z1796,(R Z2697 u84 84),Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2016,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1372 92),(R u37 Z2278 37),Z3425⟩,⟨(R u79 Z656 79),Z1606,(R (R Z2486 u108 108) u111 111),Z3696⟩,⟨(R u20 Z899 20),(R (R Z1839 u44 44) u164 164),(R u120 Z2795 120),Z3985⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4093,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1180,(R u120 Z2051 120),(R u121 Z3150 121)⟩,⟨(R u76 Z486 76),(R u85 Z1490 85),Z2336,Z3496⟩,⟨(R u79 Z762 79),(R u101 (R u65 Z1698 65) 101),Z2586,Z3813⟩,⟨Z981,(R u37 Z1875 37),(R u120 Z2888 120),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z993 20),(R u101 Z1889 101),(R u120 Z2899 120)⟩,⟨⟨Z180,Z4102,Z180,Z180⟩,(R u20 Z1193 20),(R u120 Z2057 120),Z3211⟩,⟨Z495,(R u62 (R u30 Z1504 30) 62),Z2344,Z3506⟩,⟨(R (R u79 Z773 79) u111 111),Z1724,Z2592,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z300,Z4121,Z300,Z300⟩,(R u57 Z1248 57),Z2117,(R u120 Z3299 120)⟩,⟨(R (R Z534 u12 12) u15 15),Z1554,(R Z2379 u126 126),Z3606⟩,⟨(R u79 (R u76 Z808 76) 79),Z1756,(R u20 Z2663 20),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u30 (R u21 Z1084 21) 30),(R u37 Z1971 37),(R u121 Z2945 121)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R u92 Z1328 92),Z2188,Z3351⟩,⟨(R u92 (R u76 Z594 76) 92),(R u79 Z1587 79),Z2439,Z3647⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u37 (R u21 Z2720 21) 37),Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),Z2029,Z3052⟩,⟨Z455,(R u92 (R u76 Z1426 76) 92),(R u101 Z2307 101),Z3449⟩,⟨(R u30 Z677 30),(R u92 Z1637 92),Z2537,Z3752⟩,⟨Z928,Z1845,(R (R Z2828 u51 51) u56 56),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4015,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u20 Z1005 20),(R u101 Z1894 101),(R u120 Z2906 120)⟩,⟨⟨(R Z272 u5 5),Z4106,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1216,(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z499 76),(R u30 Z1511 30),(R u62 Z2348 62),Z3522⟩,⟨Z777,Z1729,Z2630,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z335 79),(R Z4126 u51 51),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3310 120)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1562,Z2385,Z3611⟩,⟨(R u79 Z813 79),Z1761,Z2676,Z3912⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4068,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2980 121)⟩,⟨⟨Z405,(R Z4148 u51 51),Z405,Z405⟩,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3384⟩,⟨(R (R u76 Z613 76) u108 108),Z1592,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,(R u101 (R u85 Z2746 85) 101),(R Z3954 u51 51)⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u85 Z1159 85),(R u120 Z2043 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z469,(R u92 (R u76 Z1439 76) 92),(R u101 Z2322 101),Z3473⟩,⟨Z715,(R Z1656 u94 94),Z2553,Z3757⟩,⟨(R Z933 u84 84),(R Z1865 u108 108),(R u120 Z2839 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4036,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),(R u101 Z1901 101),(R u120 Z2910 120)⟩,⟨⟨Z287,Z4111,Z287,Z287⟩,(R u120 Z1223 120),Z2086,Z3259⟩,⟨Z503,(R u62 (R u30 Z1515 30) 62),Z2359,Z3547⟩,⟨Z797,Z1737,Z2642,Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4132,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1282,(R Z2165 u108 108),Z3319⟩,⟨(R u76 Z548 76),(R Z1576 u15 15),Z2394,Z3633⟩,⟨Z817,Z1774,(R u120 Z2684 120),Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4072 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z415 1),Z4156,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3418⟩,⟨(R u79 Z647 79),(R u79 Z1598 79),(R (R Z2483 u108 108) u111 111),Z3689⟩,⟨(R u20 Z896 20),Z1819,(R Z2776 u56 56),Z3960⟩⟩,⟨⟨⟨Z154,(R Z4090 u51 51),Z154,Z154⟩,(R u85 Z1169 85),(R u120 Z2047 120),(R u57 Z3118 57)⟩,⟨Z479,(R u85 Z1484 85),(R u62 Z2332 62),Z3491⟩,⟨(R Z723 u94 94),(R u37 (R u1 Z1677 1) 37),(R (R Z2565 u58 58) u178 178),Z3773⟩,⟨(R u20 Z944 20),(R Z1869 u108 108),Z2850,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,Z1235,(R u121 Z2102 121),(R Z3263 u111 111)⟩,⟨Z512,(R u62 (R u30 Z1519 30) 62),Z2370,Z3560⟩,⟨(R u79 (R u76 Z804 76) 79),Z1752,Z2646,Z3904⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4058 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨(R Z377 u136 136),Z4136,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1296,(R Z2169 u108 108),Z3325⟩,⟨(R u79 Z555 79),(R u79 Z1582 79),(R Z2407 u15 15),Z3641⟩,⟨(R u76 Z822 76),Z1797,Z2700,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),Z2020,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1384,(R u37 Z2284 37),Z3427⟩,⟨(R u79 Z657 79),(R u30 Z1608 30),(R Z2487 u108 108),Z3701⟩,⟨Z903,(R (R Z1840 u44 44) u164 164),Z2798,Z3986⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4094,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1182,(R u120 Z2053 120),(R Z3155 u126 126)⟩,⟨(R u76 Z488 76),(R u85 Z1493 85),Z2340,Z3500⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1703 65) 101),Z2588,Z3816⟩,⟨Z982,(R u37 Z1879 37),(R u120 Z2889 120),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z995 20),(R u101 Z1890 101),(R u120 Z2902 120)⟩,⟨⟨(R u76 Z182 76),Z4103,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u20 Z1194 20),Z2059,Z3227⟩,⟨(R u76 Z496 76),(R u30 Z1506 30),(R u62 Z2345 62),Z3517⟩,⟨(R (R u79 Z774 79) u111 111),Z1726,Z2593,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u121 Z2930 121)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4123,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u57 Z1251 57),Z2122,Z3300⟩,⟨(R (R Z537 u12 12) u15 15),Z1557,(R Z2380 u126 126),Z3608⟩,⟨(R u79 (R u76 Z809 76) 79),Z1757,(R u20 Z2667 20),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u30 (R u21 Z1085 21) 30),(R u37 Z1972 37),(R u121 Z2974 121)⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R Z1339 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3357⟩,⟨(R u92 (R u76 Z597 76) 92),Z1588,Z2444,Z3649⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u101 (R u85 Z2736 85) 101),Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),(R Z2034 u56 56),(R u92 Z3091 92)⟩,⟨Z459,(R u92 (R u76 Z1430 76) 92),(R u101 Z2310 101),Z3469⟩,⟨(R u30 Z683 30),(R u92 Z1639 92),Z2541,Z3754⟩,⟨Z929,Z1848,(R (R Z2829 u51 51) u56 56),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2907 120)⟩,⟨⟨Z284,(R Z4107 u51 51),Z284,Z284⟩,(R u120 Z1217 120),(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z500 76),(R u30 Z1512 30),(R u62 Z2349 62),Z3524⟩,⟨Z791,Z1732,Z2636,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R u101 Z1938 101),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z343 79),Z4127,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1274 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3313 u126 126)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1566,Z2387,Z3612⟩,⟨(R u76 Z814 76),Z1762,(R u120 Z2678 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4069,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z408 1),(R Z4149 u51 51),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1355,(R (R Z2217 u108 108) u111 111),Z3412⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1595 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,Z2753,Z3955⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4087,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1166 85),Z2044,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z476,(R u92 (R Z1442 u84 84) 92),(R Z2325 u111 111),Z3475⟩,⟨(R Z718 u94 94),Z1659,Z2560,Z3765⟩,⟨Z936,(R Z1866 u108 108),(R u120 Z2840 120),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4037,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u120 Z2911 120)⟩,⟨⟨Z288,Z4113,Z288,Z288⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R Z3260 u111 111)⟩,⟨Z504,(R u62 (R u30 Z1516 30) 62),Z2362,Z3548⟩,⟨(R (R Z798 u12 12) u15 15),Z1749,Z2643,Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),Z1957,(R u121 Z2938 121)⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,Z1288,(R Z2166 u108 108),Z3321⟩,⟨(R u79 Z550 79),(R Z1577 u15 15),Z2399,Z3635⟩,⟨Z818,(R Z1788 u51 51),(R u120 Z2685 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R Z2009 u111 111),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2221 u108 108) u111 111),Z3420⟩,⟨(R u79 Z648 79),(R u79 Z1599 79),(R (R Z2484 u108 108) u111 111),Z3690⟩,⟨(R u20 Z897 20),Z1822,(R u120 Z2791 120),Z3983⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4091,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u85 Z1170 85),Z2048,(R u121 Z3143 121)⟩,⟨(R Z480 u12 12),(R u85 Z1487 85),Z2333,Z3493⟩,⟨(R u79 Z753 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u58 58) u178 178),Z3774⟩,⟨(R Z962 u51 51),(R Z1870 u108 108),Z2852,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1049 21),(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z293,(R Z4117 u51 51),Z293,Z293⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R u120 Z3295 120)⟩,⟨Z528,(R u62 (R u30 Z1520 30) 62),Z2373,Z3598⟩,⟨(R u79 Z805 79),Z1753,Z2647,Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4059,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 (R u21 Z1078 21) 30),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z383,Z4138,Z383,Z383⟩,(R u30 Z1305 30),Z2170,Z3326⟩,⟨(R u79 Z556 79),Z1583,(R Z2408 u15 15),Z3642⟩,⟨Z830,Z1799,(R u37 (R u21 Z2710 21) 37),Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2022,(R u121 Z3039 121)⟩,⟨(R u65 Z446 65),Z1393,(R u37 Z2287 37),Z3428⟩,⟨(R Z669 u69 69),(R u30 Z1609 30),Z2488,Z3703⟩,⟨Z908,(R (R Z1842 u44 44) u164 164),(R Z2804 u126 126),Z3987⟩⟩,⟨⟨⟨Z174,Z4097,Z174,Z174⟩,(R u20 Z1187 20),(R u120 Z2054 120),(R u62 (R u30 Z3168 30) 62)⟩,⟨(R u76 Z489 76),(R Z1496 u94 94),(R u62 Z2341 62),Z3501⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1704 65) 101),Z2589,Z3817⟩,⟨(R Z983 u84 84),(R u37 Z1880 37),(R u120 Z2891 120),(R Z4003 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4011,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u20 Z996 20),(R u101 Z1891 101),(R u120 Z2903 120)⟩,⟨⟨(R u76 Z185 76),Z4104,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u20 Z1199 20),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z497 76),(R u62 (R u30 Z1507 30) 62),(R u62 Z2346 62),Z3519⟩,⟨(R (R u79 Z775 79) u111 111),Z1727,Z2625,Z3825⟩⟩,⟨⟨⟨Z35,Z4047,Z35,Z35⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R u121 Z2931 121)⟩,⟨⟨(R u79 Z331 79),Z4124,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1256,Z2135,(R u120 Z3307 120)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1558,(R Z2381 u126 126),Z3609⟩,⟨(R u79 (R u76 Z810 76) 79),Z1758,(R u120 Z2674 120),Z3910⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,(R u85 Z1103 85),(R u37 Z1973 37),(R u121 Z2975 121)⟩,⟨⟨Z403,Z4145,Z403,Z403⟩,Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u92 (R u76 Z599 76) 92),(R u79 Z1589 79),Z2450,Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R u101 (R u85 Z2742 85) 101),Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),(R Z2035 u56 56),(R Z3099 u108 108)⟩,⟨Z465,(R u92 (R u76 Z1432 76) 92),(R u101 Z2311 101),Z3470⟩,⟨(R u30 Z688 30),(R u92 Z1650 92),Z2547,Z3755⟩,⟨(R Z930 u84 84),Z1851,(R u120 Z2837 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4034,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2908 120)⟩,⟨⟨Z285,Z4108,Z285,Z285⟩,(R u120 Z1218 120),(R u57 Z2076 57),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u76 Z501 76),(R u62 (R u30 Z1513 30) 62),Z2351,Z3525⟩,⟨Z792,Z1734,Z2639,Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z344 79),Z4128,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1277 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u79 (R u76 Z545 76) 79),Z1571,Z2388,Z3613⟩,⟨(R u76 Z815 76),Z1765,(R u120 Z2679 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z411 1),(R Z4151 u51 51),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1358,(R (R Z2218 u108 108) u111 111),Z3415⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1596 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z883,Z1817,(R u62 Z2770 62),Z3956⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4088,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1167 85),(R u120 Z2045 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z477,(R u30 (R u21 Z1449 21) 30),Z2329,Z3488⟩,⟨Z719,(R u37 (R u1 Z1666 1) 37),(R (R Z2562 u58 58) u178 178),Z3767⟩,⟨(R u20 Z941 20),Z1867,(R u120 Z2841 120),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),Z1905,(R u57 Z2923 57)⟩,⟨⟨Z289,Z4114,Z289,Z289⟩,(R u120 Z1228 120),(R u121 Z2096 121),(R Z3261 u111 111)⟩,⟨Z505,(R u30 Z1517 30),Z2366,Z3557⟩,⟨(R (R Z799 u12 12) u15 15),Z1750,Z2644,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u121 Z2939 121)⟩,⟨⟨(R Z374 u136 136),(R Z4134 u51 51),(R Z374 u136 136),(R Z374 u136 136)⟩,(R u30 Z1293 30),(R Z2167 u108 108),Z3322⟩,⟨(R u79 Z551 79),(R Z1578 u15 15),(R Z2404 u15 15),Z3637⟩,⟨(R u76 Z820 76),(R Z1791 u51 51),(R u120 Z2690 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),Z2011,(R u121 Z3036 121)⟩,⟨⟨(R Z429 u137 137),Z4160,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2222 u111 111),Z3424⟩,⟨Z651,Z1601,(R Z2485 u111 111),Z3694⟩,⟨(R u20 Z898 20),Z1831,(R u120 Z2792 120),Z3984⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4092,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1171 85),(R u120 Z2049 120),(R u121 Z3144 121)⟩,⟨(R Z481 u12 12),(R u85 Z1488 85),(R u62 Z2335 62),Z3495⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1692 65) 101),Z2583,Z3810⟩,⟨Z980,(R u37 Z1873 37),Z2858,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1050 21),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨(R Z296 u69 69),Z4118,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),(R u121 Z2109 121),Z3296⟩,⟨Z532,(R u30 Z1521 30),(R Z2376 u126 126),Z3599⟩,⟨(R u79 Z806 79),Z1754,Z2661,Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 (R u21 Z1081 21) 30),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z392,Z4140,Z392,Z392⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2181,Z3327⟩,⟨(R u79 Z557 79),(R u79 Z1585 79),Z2435,Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),Z1800,(R u37 (R u21 Z2716 21) 37),Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),Z2024,(R u121 Z3040 121)⟩,⟨(R u65 Z449 65),(R u92 Z1421 92),(R u37 Z2290 37),Z3430⟩,⟨Z671,(R u30 Z1620 30),(R Z2511 u51 51),Z3742⟩,⟨Z926,(R (R Z1843 u44 44) u164 164),Z2806,Z3988⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4098,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u20 Z1188 20),Z2055,(R u62 (R u30 Z3178 30) 62)⟩,⟨Z491,(R u30 Z1501 30),Z2342,Z3503⟩,⟨(R u79 Z771 79),Z1712,Z2590,Z3820⟩,⟨(R u20 Z990 20),(R u37 Z1885 37),(R u120 Z2892 120),(R Z4004 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
