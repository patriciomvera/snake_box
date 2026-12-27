import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2751182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 97318121808009) (lf 7315628109) (lf 16040911023)) (node (node (lf 86321394720901) (lf 126458870415456) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 6241820755) (lf 69826438225983)) (node (lf 12282159239) (lf 4501284810151336230938) (lf 123709890977949) (lf 3326259)) (node (lf 1368227) (lf 15369609413) (lf 1876069) (lf 10939924496))) (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 5302181903) (lf 140753327751344)) (node (node (lf 44533509398537) (lf 17046683755) (lf 44533509398537) (lf 44533509398537)) (lf 12282405043) (lf 47834259308566) (lf 2105593)) (node (lf 14698373275) (lf 12685107381) (lf 53332690034775) (lf 3293511)) (node (lf 125906229469349) (lf 13893165191) (lf 61029808365607) (lf 92369446043676))) (node (node (node (lf 1543577607) (lf 14362001475) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 1513254010252525584) (lf 141303956054201)) (node (lf 3422740499) (lf 101167217918116) (lf 15101272277) (lf 3178765)) (node (lf 14966595727) (lf 12819325111) (lf 140202833862863) (lf 3277139)) (node (lf 56628540137479) (lf 118761216065732) (lf 57731273498665) (lf 12080021539))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 15101206673) (lf 17249034429)) (node (lf 5704491013) (lf 855785096552431766) (lf 16846151899) (lf 3227943)) (node (lf 6509830173) (lf 4026925088) (lf 53332622934048) (lf 3195245)) (node (lf 1384489) (lf 1695949) (lf 15906676941) (lf 15435874339)))) (node (node (node (node (lf 155655) (lf 15771959336) (lf 155655) (lf 155655)) (lf 828759099802173604) (lf 15906513101) (lf 140203773452495)) (node (node (lf 112710479093893) (lf 139653010145376) (lf 112710479093893) (lf 112710479093893)) (lf 11879702673) (lf 121510599237829) (lf 69826371108926)) (node (lf 963870385950048390) (lf 16845873339) (lf 123709890928845) (lf 3326269)) (node (lf 55528357437477) (lf 15369543813) (lf 468429893160960036) (lf 9664225296))) (node (node (node (lf 106501) (lf 13087719478) (lf 106501) (lf 106501)) (lf 1925295) (lf 14966989007) (lf 811091)) (node (lf 2951695242168969035784) (lf 12282388627) (lf 122610110881991) (lf 3162371)) (node (lf 6241624093) (lf 12685058205) (lf 69825498701903) (lf 3244363)) (node (lf 125906229436549) (lf 127008023109831) (lf 495453140528414758) (lf 13087506460))) (node (node (node (lf 2617368583) (lf 15301640259) (lf 2617368583) (lf 2617368583)) (lf 15906218149) (lf 15101206735) (lf 16711876792)) (node (lf 14161240211) (lf 34638307581975) (lf 1117015867454570708) (lf 3277077)) (node (lf 855771900466610318) (lf 140200551833775) (lf 14967070935) (lf 3277149)) (node (lf 100617059377319) (lf 118761216065672) (lf 893035) (lf 548899))) (node (node (node (lf 2751537157) (lf 14227955796) (lf 2751537157) (lf 2751537157)) (lf 16040468655) (lf 5704933395) (lf 17248919741)) (node (lf 1237015) (lf 136901614297257) (lf 9224371956933029675162) (lf 3162411)) (node (lf 6509830161) (lf 680003) (lf 123710025113761) (lf 3211631)) (node (lf 57727649128485) (lf 1695939) (lf 15906480301) (lf 1335403)))) (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (lf 828759099802157192) (lf 15906611405) (lf 17248936145)) (node (node (lf 9731956871) (lf 136354743648356) (lf 9731956871) (lf 9731956871)) (lf 797232803100295312) (lf 120960574963908) (lf 1153061708313116862)) (node (lf 2147663880) (lf 1548349) (lf 123709890863261) (lf 3350935)) (node (lf 55528357404677) (lf 8412670172895966150788) (lf 129757741859012) (lf 123154966773776))) (node (node (node (lf 9463472261) (lf 125356540198966) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 13893165199) (lf 2056419)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 999917878962077846) (lf 3252619)) (node (lf 8117414157133615939724) (lf 4228341815) (lf 12913288357932669026382) (lf 3178833)) (node (lf 8412526040113556504708) (lf 14027382981) (lf 127008828350631) (lf 125354795368476))) (node (node (node (lf 10134560903) (lf 876611) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 1712333) (lf 13946306040904549089338)) (node (lf 696339) (lf 34088551759894) (lf 8255152219) (lf 3326235)) (node (lf 999903581619536014) (lf 4228358177) (lf 17114587351) (lf 3211615)) (node (lf 127005875314855) (lf 745549) (lf 1941739) (lf 14227767331))) (node (node (node (lf 9731907719) (lf 123159664394326) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 14430150867) (lf 140754267504828)) (node (lf 5838659591) (lf 136351858475176) (lf 53332555767885) (lf 3309867)) (node (lf 123705863938193) (lf 1728707) (lf 9445746397716005126304) (lf 3342703)) (node (lf 468400752277372936) (lf 1925339) (lf 1957999) (lf 17046683683)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (lf 876591) (lf 6376005711) (lf 140753462198448)) (node (node (lf 13892706439) (lf 136354877866086) (lf 13892706439) (lf 13892706439)) (lf 3557187603) (lf 47834326425623) (lf 17249067233)) (node (lf 12550643867) (lf 4094074909) (lf 14832803997) (lf 3293509)) (node (lf 99517413531813) (lf 12027664488512300269574) (lf 129757741613220) (lf 136349106503696))) (node (node (node (lf 13221601413) (lf 136351656640566) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 8781650092566125265038) (lf 1859763)) (node (lf 1204243) (lf 101716973740197) (lf 136903762043093) (lf 3350935)) (node (lf 10805797007) (lf 8523341871) (lf 15101321435) (lf 3293521)) (node (lf 30239321546759) (lf 14564253833) (lf 127008761233574) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 14027432081) (lf 17114816731)) (node (lf 696349) (lf 105015642742935) (lf 14967087323) (lf 3309861)) (node (lf 270365) (lf 4161241136) (lf 53332690051153) (lf 3162467)) (node (lf 127005875298439) (lf 876623) (lf 1941613) (lf 15033172003))) (node (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 3288719401) (lf 14430134419) (lf 2089087)) (node (lf 10256777044238822162438) (lf 4094124083) (lf 12839366271999406604316) (lf 3195187)) (node (lf 319523) (lf 55531042021381) (lf 6913040483) (lf 3277179)) (node (lf 92919941079177) (lf 6241787981) (lf 13503516619794991923246) (lf 11274838056))))) (node (node (node (node (node (lf 155653) (lf 125355600674856) (lf 155653) (lf 155653)) (lf 101716168319113) (lf 6241755149) (lf 17114718415)) (node (node (lf 95118293082253) (lf 15033262176) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 5704933445) (lf 69827176546398)) (node (lf 14429642887) (lf 12819341499) (lf 14832853205) (lf 3178813)) (node (lf 1466531) (lf 13758931077) (lf 59930162274341) (lf 92368640737296))) (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 7449862223) (lf 1007715)) (node (node (lf 1771031555610981269512) (lf 17047576702) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12550840499) (lf 51682885550102) (lf 17249018081)) (node (lf 981886983818403986) (lf 12685107357) (lf 69825498701915) (lf 3342663)) (node (lf 125905424130181) (lf 15503909063) (lf 56631493189671) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 14362894422) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 15101206735) (lf 17181909208)) (node (lf 10403111059) (lf 103366241173668) (lf 136904298930389) (lf 3211535)) (node (lf 14966841505) (lf 140200551866551) (lf 15101321423) (lf 3342675)) (node (lf 88858040197222780681601030) (lf 972891882010476680) (lf 66527500754985) (lf 12080930868))) (node (node (node (lf 1140924423) (lf 123159530176596) (lf 1140924423) (lf 1140924423)) (lf 4058562945784431820814) (lf 1728595) (lf 16846266589)) (node (lf 5704687645) (lf 855784546461073558) (lf 14967070875) (lf 3260711)) (node (lf 270353) (lf 1597507) (lf 53332622835744) (lf 3244397)) (node (lf 26940786663461) (lf 1679555) (lf 15906676909) (lf 15436374118)))) (node (node (node (node (lf 548871) (lf 136350717116456) (lf 548871) (lf 548871)) (lf 792726454291169416) (lf 14832738501) (lf 140203773452463)) (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 990910679573217476) (lf 1153061709118554334)) (node (lf 270359) (lf 12550824091) (lf 15101305045) (lf 3211583)) (node (lf 55528894308389) (lf 125908377247941) (lf 486444291670442020) (lf 13087408144))) (node (node (node (lf 303109) (lf 116560447045686) (lf 303109) (lf 303109)) (lf 1925307) (lf 16040730831) (lf 811059)) (node (lf 97317584773261) (lf 6863008549520194945170) (lf 999917878962176198) (lf 3187075)) (node (lf 121508719730829) (lf 12684992669) (lf 69825364451415) (lf 3260747)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 468430992672604198) (lf 116558702215196))) (node (node (node (lf 2617434119) (lf 15302418532) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 123709085573265) (lf 2056315)) (node (lf 945853788618670227) (lf 34088551858214) (lf 1794139) (lf 3162391)) (node (lf 999887088542466190) (lf 17114325175) (lf 17114587355) (lf 3293533)) (node (lf 96218610196615) (lf 118761216049288) (lf 909419) (lf 1597475))) (node (node (node (lf 2751602697) (lf 15772319828) (lf 2751602697) (lf 2751602697)) (lf 12819226791) (lf 6107619411) (lf 17248788669)) (node (lf 3691175955) (lf 136901614280873) (lf 1810525) (lf 3195179)) (node (lf 10805813393) (lf 811075) (lf 9445746397716005191888) (lf 3244399)) (node (lf 216195324652584968) (lf 1794255) (lf 15906676941) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (lf 385069) (lf 8707854109071898083468) (lf 17248936113)) (node (node (lf 11745239183) (lf 139653278580836) (lf 11745239183) (lf 11745239183)) (lf 1466419) (lf 120960776315076) (lf 1148555359906676926)) (node (lf 1270046982634954770) (lf 4094124085) (lf 15101304989) (lf 3178821)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 129757741858980) (lf 125353990062096))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 16040845519) (lf 2056403)) (node (lf 7674638256168252850316) (lf 3557187621) (lf 999917328870719638) (lf 3260675)) (node (lf 990895282651873420) (lf 8523341883) (lf 12913288357382577635406) (lf 3211601)) (node (lf 1368103) (lf 14564253893) (lf 131407143297191) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 14027432081) (lf 2089211)) (node (lf 5704687635) (lf 101717107957927) (lf 6376087635) (lf 3178789)) (node (lf 999903581216882830) (lf 4228259873) (lf 17114587343) (lf 3244383)) (node (lf 127004935774343) (lf 876621) (lf 1958123) (lf 14228414548))) (node (node (node (lf 11342520455) (lf 125358687682646) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 14698586323) (lf 140754267373756)) (node (lf 5838921751) (lf 136351858458792) (lf 53332555767837) (lf 3326251)) (node (lf 123156108116112) (lf 1859779) (lf 9445746397715736690848) (lf 3252619)) (node (lf 468400752277356552) (lf 1053962173398220994) (lf 69826438291535) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 876603) (lf 7449747535) (lf 130857723101360)) (node (node (lf 13892968591) (lf 139653412798566) (lf 13892968591) (lf 13892968591)) (lf 3959873587) (lf 52232641372183) (lf 17249067257)) (node (lf 14698127515) (lf 4094009373) (lf 14832738461) (lf 3342661)) (node (lf 95119098552453) (lf 12027736546106338197510) (lf 1892455) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 4094009357) (lf 1712209) (lf 1728691)) (node (lf 188435) (lf 103916265447589) (lf 15101272279) (lf 3178761)) (node (lf 12819112091) (lf 69823216705591) (lf 123710025162959) (lf 3342673)) (node (lf 56628540153895) (lf 14564335813) (lf 130857387475110) (lf 139648446742556))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (lf 3154436111) (lf 1843409) (lf 17114816699)) (node (lf 434181) (lf 855785096552530086) (lf 14832853203) (lf 3326245)) (node (lf 6509830173) (lf 4161241120) (lf 53332690051105) (lf 3309923)) (node (lf 6715398561535624495238) (lf 745539) (lf 59930162339885) (lf 15033720928))) (node (node (node (lf 756683911430455428) (lf 136353804124246) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719377) (lf 14698569875) (lf 69827243663455)) (node (lf 12282159251) (lf 8254890043) (lf 12839352759550854397980) (lf 3227955)) (node (lf 417827) (lf 11953868503918561476612) (lf 106993846205060452603936802) (lf 3309947)) (node (lf 101716705222823) (lf 7315529805) (lf 13503584176538449985582) (lf 13087604776))))) (node (node (node (node (node (lf 286725) (lf 126455112319016) (lf 286725) (lf 286725)) (lf 101716705222793) (lf 14027432133) (lf 17114718383)) (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 6241820741) (lf 69827176546366)) (node (lf 14429905047) (lf 12685107379) (lf 121510733455517) (lf 3277117)) (node (lf 1859747) (lf 15369674949) (lf 486445941139456068) (lf 98965710602256))) (node (node (node (lf 73733) (lf 139650057355316) (lf 73733) (lf 73733)) (lf 1433763) (lf 7449731087) (lf 1007699)) (node (node (lf 2951623176328392572936) (lf 139654620758136) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12148170899) (lf 122610110882003) (lf 2105569)) (node (lf 1286173) (lf 103915996946589) (lf 53332690001999) (lf 3162443)) (node (lf 99517413499013) (lf 14430036103) (lf 61029808136231) (lf 100066027552796))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 1712335) (lf 17181909176)) (node (lf 14161207443) (lf 103366442524836) (lf 16711885013) (lf 3326223)) (node (lf 10403111055) (lf 17114325179) (lf 17114603743) (lf 3178845)) (node (lf 88859811084653856798556166) (lf 114362498449544) (lf 66527500738601) (lf 12214255651))) (node (node (node (lf 2751537159) (lf 125358553464916) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 5839167571) (lf 16846266557)) (node (lf 5704687621) (lf 101717107974313) (lf 14698569883) (lf 3309863)) (node (lf 6509830161) (lf 565315) (lf 53332488618016) (lf 3309933)) (node (lf 26940786663433) (lf 1794253) (lf 1941709) (lf 876579)))) (node (node (node (node (lf 548883) (lf 139649252048936) (lf 548883) (lf 548883)) (lf 828755251310133384) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 120960776315090) (lf 1153061709118554302)) (node (lf 188425) (lf 16845856923) (lf 123709890928797) (lf 3277119)) (node (lf 55528088969221) (lf 125907840311429) (lf 486445941139210276) (lf 116557896908816))) (node (node (node (lf 565253) (lf 117659958689846) (lf 565253) (lf 565253)) (lf 1053944579064430754) (lf 14966972615) (lf 679987)) (node (lf 6493974569610265067656) (lf 1482805) (lf 999917878962176150) (lf 3195139)) (node (lf 846764701413228684) (lf 851282596235411612) (lf 69825364418639) (lf 3293515)) (node (lf 8412526040113757855906) (lf 127008023044231) (lf 495453140528185382) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 14027448465) (lf 8523833435)) (node (lf 237587) (lf 34088551858198) (lf 6376104027) (lf 3277079)) (node (lf 999903581619568790) (lf 17114325167) (lf 140202699579599) (lf 3342685)) (node (lf 127005338443943) (lf 647245) (lf 876643) (lf 1335363))) (node (node (node (lf 9740061023700435124228) (lf 136353669906516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11745419407) (lf 5839151123) (lf 15906611389)) (node (lf 5838659603) (lf 101717040857256) (lf 53332555817045) (lf 3244331)) (node (lf 15100813469) (lf 1614019) (lf 8302034753247350751392) (lf 3285391)) (node (lf 468400752277372964) (lf 1925327) (lf 15906676909) (lf 16643981347)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (lf 483373) (lf 1695823) (lf 17248690353)) (node (node (lf 13892722831) (lf 15435915366) (lf 13892722831) (lf 13892722831)) (lf 3691421747) (lf 1761367) (lf 17249067257)) (node (lf 1270064574820999186) (lf 4094124061) (lf 14832804045) (lf 3195205)) (node (lf 88255274378863047984037892) (lf 56630687948871) (lf 125909249589412) (lf 126453501706256))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 14966972559) (lf 2056371)) (node (lf 7674638256168252850312) (lf 4094074917) (lf 123709622509781) (lf 3293443)) (node (lf 990895282853224588) (lf 4228309039) (lf 123710025195735) (lf 3244369)) (node (lf 30239724216359) (lf 13356277897) (lf 130857387704518) (lf 10469859356))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 15101206733) (lf 2056411)) (node (lf 237573) (lf 105015777091751) (lf 8255168603) (lf 3227941)) (node (lf 1318945) (lf 4094042145) (lf 9371954918371161194702) (lf 3318163)) (node (lf 100617059360903) (lf 647235) (lf 1925347) (lf 14362001443))) (node (node (node (lf 9731907717) (lf 126458199326806) (lf 9731907717) (lf 9731907717)) (lf 8781505959783715618958) (lf 14295916691) (lf 137454792966332)) (node (lf 47832446984211) (lf 1531963) (lf 53332555702301) (lf 3178801)) (node (lf 1335331) (lf 1613893) (lf 9445746396616225063072) (lf 3187075)) (node (lf 97318121824421) (lf 1679437) (lf 69826438291503) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 6375989319) (lf 1153052362329948336)) (node (node (lf 927837190414786694) (lf 16643981419) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691405331) (lf 51682885648454) (lf 141304358969569)) (node (lf 102814874558611) (lf 11658617006051033448476) (lf 8265136760400524181660) (lf 3211591)) (node (lf 125905692598437) (lf 14430101703) (lf 61029942616135) (lf 10469269532))) (node (node (node (lf 882795696314450053) (lf 14227767363) (lf 882795696314450053) (lf 882795696314450053)) (lf 7315365933) (lf 53331750412305) (lf 137454121795762)) (node (lf 417811) (lf 846777897163571364) (lf 136904298930391) (lf 3211529)) (node (lf 14966595739) (lf 69823216672815) (lf 140202833862871) (lf 3162451)) (node (lf 56627600613383) (lf 14027366537) (lf 1071983720075411622) (lf 11274616867))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 15101206673) (lf 16846119099)) (node (lf 696325) (lf 855785096552530070) (lf 14832853147) (lf 3162407)) (node (lf 2214830097) (lf 34088887386144) (lf 53332689952801) (lf 3342691)) (node (lf 8486322024707362447522) (lf 876635) (lf 1639370194860736556) (lf 15301640227))) (node (node (node (lf 1155085) (lf 139652339056726) (lf 1155085) (lf 1155085)) (lf 3288703017) (lf 8043744303020015894674) (lf 69827243663423)) (node (lf 14429642899) (lf 4228341811) (lf 123709890978005) (lf 3277107)) (node (lf 811043) (lf 11953940561512599404548) (lf 15504023779) (lf 85771570872336)) (node (lf 97318121824393) (lf 6241755205) (lf 17114718439) (lf 116559507521576))))) (node (node (node (node (node (lf 548869) (lf 11275165736) (lf 548869) (lf 548869)) (lf 6789194545579406164104) (lf 14832771277) (lf 16040714415)) (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (lf 11879702697) (lf 50583239802948) (lf 69827176415294)) (node (lf 118209782145159) (lf 12685107355) (lf 14832853149) (lf 3309885)) (node (lf 1351717) (lf 14295801989) (lf 486445941139456036) (lf 100065222246416))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14027448519) (lf 1007667)) (node (lf 2951695242168969052168) (lf 12550856883) (lf 119311441748167) (lf 17249018081)) (node (lf 6241394717) (lf 12685058221) (lf 69825498701911) (lf 3195211)) (node (lf 125906229502117) (lf 15503777927) (lf 495453140528414790) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (lf 11611185293) (lf 14027448465) (lf 140754200232120)) (node (lf 12013756563) (lf 1499191) (lf 16711950553) (lf 3195157)) (node (lf 14966841495) (lf 12819292335) (lf 140202699612375) (lf 3244381)) (node (lf 88859811120685952352403462) (lf 118760544960648) (lf 1925227) (lf 12215148598))) (node (node (node (lf 1140924421) (lf 126458065109076) (lf 1140924421) (lf 1140924421)) (lf 12819243183) (lf 6107603027) (lf 17248919773)) (node (lf 10182981059645553131524) (lf 136901614297269) (lf 16846119067) (lf 3326247)) (node (lf 794657) (lf 581699) (lf 123710025212065) (lf 3342701)) (node (lf 26940786647049) (lf 1925325) (lf 1941677) (lf 1925155)))) (node (node (node (node (lf 9518817198302440767492) (lf 100067638165556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 13758931085) (lf 17248936173)) (node (node (lf 1216014783430647814) (lf 15772450916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879653521) (lf 118761551708356) (lf 1153061709118423230)) (node (lf 270345) (lf 9224227824150620029082) (lf 15101305037) (lf 3326271)) (node (lf 55528894341157) (lf 125908377182341) (lf 130307497435301) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 16040714439) (lf 67076786634802)) (node (lf 7674566190327676371080) (lf 33538661834789) (lf 972895731106496662) (lf 3227907)) (node (lf 990895282853224602) (lf 1564735) (lf 12913153249393756520526) (lf 3342667)) (node (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 495452590436827174) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 15101206733) (lf 8523833403)) (node (lf 434195) (lf 30239925518358) (lf 6241869907) (lf 3244315)) (node (lf 999903581619568782) (lf 4228358193) (lf 14967038159) (lf 3162463)) (node (lf 100616656707719) (lf 630851) (lf 1007723) (lf 1597603))) (node (node (node (lf 92918464454791) (lf 139652204838996) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 102157552558725185994768402) (lf 140754267504860)) (node (lf 3691175943) (lf 136351858475188) (lf 53332555816989) (lf 3260715)) (node (lf 15100813457) (lf 1630403) (lf 9445746397716005191840) (lf 3309935)) (node (lf 468396903785332744) (lf 1794243) (lf 15906480301) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 876589) (lf 5436465223) (lf 140753462198480)) (node (node (lf 11745222791) (lf 15772467302) (lf 11745222791) (lf 11745222791)) (lf 3959857203) (lf 52232641470535) (lf 2105599)) (node (lf 10537361555) (lf 4094074925) (lf 121510330736797) (lf 3227973)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 1062975421309026468) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 15772074038) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 16040714383) (lf 1859795)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 14564384981) (lf 3326211)) (node (lf 10805797015) (lf 8523341879) (lf 140202833862875) (lf 3260753)) (node (lf 56628003282983) (lf 14564335815) (lf 130857387704486) (lf 15771861020))) (node (node (node (lf 11208351879) (lf 1925315) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 123709085556881) (lf 2056379)) (node (lf 434205) (lf 101717107859607) (lf 4501428942933745877018) (lf 3260709)) (node (lf 2214830097) (lf 34088887386144) (lf 1843297) (lf 3342687)) (node (lf 127005875364007) (lf 745551) (lf 2056427) (lf 14362632278))) (node (node (node (lf 11342520453) (lf 14362173526) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 14698602707) (lf 140753327849660)) (node (lf 47832446984199) (lf 4228358203) (lf 51132995575837) (lf 3309873)) (node (lf 303139) (lf 55531042086981) (lf 1859683) (lf 3219847)) (node (lf 101716168335525) (lf 5436448837) (lf 69826438094895) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 7449731143) (lf 140753461969072)) (node (node (lf 1187857) (lf 16644923512) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 51682885648406) (lf 17249067233)) (node (lf 12550627475) (lf 103916399665309) (lf 1826911) (lf 3227975)) (node (lf 99517145063557) (lf 15503843527) (lf 61029808365639) (lf 10940022812))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 53331750395921) (lf 2039929)) (node (lf 679955) (lf 103366442524850) (lf 16711885015) (lf 3260681)) (node (lf 14966595735) (lf 11732696719070832541742) (lf 15101321431) (lf 3195219)) (node (lf 56628540203047) (lf 14564237449) (lf 66527500755045) (lf 11275624488))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243471) (lf 1712273) (lf 17249034477)) (node (lf 696373) (lf 828762948696850582) (lf 14967070931) (lf 3211559)) (node (lf 53328528777233) (lf 4161142816) (lf 53332622934096) (lf 3178861)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 1941733) (lf 15302156388))) (node (node (node (lf 9887797121271134789636) (lf 125359358771296) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288702993) (lf 1744981) (lf 69827243532351)) (node (lf 118209782145171) (lf 8254906427) (lf 15101305051) (lf 3309875)) (node (lf 1351843) (lf 14295867589) (lf 8634112179769926238370) (lf 9663963152)) (node (lf 101716705222821) (lf 7315497029) (lf 16040911055) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb12328c5cf0ca1 0xb72453c1a5064a 0x67c16248a98542 0x22b6232849e9157) (w 0x12aa457c6250d0d 0x1a400748b18a9a 0x18e42db48b380ca 0x22de319868a916b)) (q (w 0xfca45cc6270599 0x127a45dc5430a72 0x18cc24648bd8c5a 0xb32460c66f117f) (w 0x194c33748c3852a 0xb0c10182be918b 0x232608b812c918f 0x232e29d839d0961))) (q (q (w 0x1b8a466c387091d 0x1a5446246e38eda 0x23462ef881a919f 0x169a469c5df10c9) (w 0x131440a48d58af2 0x1ddc39348d79046 0x23c1ef86c311b3 0x19ca46dc0070002)) (q (w 0xd3411648dd8ca6 0x238634a864291bf 0xb82471c3a500bd 0xd2c16e48e58696) (w 0x23a62ef859091cf 0x7442dc48eb870a 0x12ba477c3a311db 0x14fc25648f18746)))) (q (q (q (w 0x23d6312868291e7 0xdfc24548f7893a 0x23ee329867091f3 0x12c247ec2a111cd) (w 0x223c11648ff874a 0x24060bf81990342 0x2372481c3370d0d 0x16fc43f48dd8d32)) (q (w 0x97c12d82ca920b 0xa5c341833e84b7 0x177c33b425f8c4e 0x2426124822c920f) (w 0xf7c37887550e59 0x1814116490b843a 0x243e0e782de921b 0x23da488c2a5057d))) (q (q (w 0x82210c421084a 0x1ae43794425874a 0x18ac2c446f3843a 0x244e194867291ef) (w 0xd7a48ac6570459 0x14642464917865e 0xf1c20283c89233 0x1fbc42d80209237)) (q (w 0x24762f2867690b7 0x145c249491f8a36 0x149c2b1492186fe 0x249619482be9247) (w 0x8b2493c1c905c1 0x18ec24843438686 0x6841c289298586 0x24b634a86449257))))) (q (q (q (q (w 0x1092497c2eb0c89 0x604106442586de 0x1934343493182fe 0x24d62ef86169267) (w 0x13a249bc63b05bd 0x143c2b549398caa 0x24f628383f29277 0x244a378c6f10439)) (q (w 0xa2c310493f8a26 0x22bc24f49418bce 0x249615089249287 0x240a4a2c33705a1) (w 0xcdc16549478a3e 0x252e27185549293 0x18f24a6c3850b29 0x11441e5494f8cba))) (q (q (w 0xf7c46c876892a3 0x61c0f649538bf2 0x2524313890292ab 0x1a2a4acc52712af) (w 0x1dcc357495b8ca6 0x257e00786ed12bb 0x12424b0c3270459 0xc844b0496389d6)) (q (w 0x1ca24b2c2bf12c3 0x25761ef800f12ba 0x1ca24b3c295056d 0xa8416049698ee6) (w 0x25b6293849c92d7 0xd7a4b7c1690ac9 0x141c2744971866e 0x18ac16549738236)))) (q (q (q (w 0x25de14a82ca92eb 0x25e6191832b0459 0x162249ec51b1279 0x1ae435b497b8316) (w 0x1ae615280ca8d6f 0x25f624386290b09 0xafc1a082450459 0x25fe15088a90582)) (q (w 0x16424c0c2a70c79 0x1a1a4c1c48706ea 0x62c0f649858c96 0x2626153822c930f) (w 0x18f24c5c33712ed 0x155426f898d8caa 0xfcc2f7822c931f 0x19dc33986550cae))) (q (q (w 0x187a49ec93d12f2 0x59c2b04991876e 0x109c2f483f29327 0x109e1b7861f0c32) (w 0x8b41db85e90c2d 0x196432d83f30c86 0x1a44346842d0bae 0x185a216c36f05aa)) (q (w 0x190a2f4c61f0486 0x7ec0ed4995898a 0x196c116499784ca 0x266e26288609333) (w 0x20aa4cec0f30945 0x149c4ce499f898a 0x6cc4ac899e9343 0x268e13b8360933f)))))) (q (q (q (q (q (w 0x1e8a4d2c0e90221 0x10ec2b249a781b2 0x1ac4357800e9353 0x26b608c814c9357) (w 0x4424d7c46512d9 0x11dc4a749b180d6 0x26ce3798770929f 0x6040eb898905b9)) (q (w 0x26d615082bc9313 0x1a124dbc1cd0459 0x46411649b9865e 0x257e4af821c9377) (w 0x8724dec2e712d5 0x1ca41ef46ed8dda 0xc9418f822c8e53 0x76c32b8980937f))) (q (q (w 0x17a413281fb045a 0x13a24e0c1810c3e 0x5ac05b49c38236 0x271e12282be938b) (w 0xaaa4d3c0df134d 0x59c2b142ab818e 0x272e08c830e9393 0x1abe35886af1165)) (q (w 0x164a358c2e71151 0x189c34348b38bda 0x121a4e7c949139b 0x1aa400749d189e2) (w 0x59c08846a98d56 0x274e07984a08d57 0x15824eac4f30ac1 0x3a425149d782b6)))) (q (q (q (w 0x276e1a5869293b3 0x11944e949dd8a3e 0x26662eb899893bf 0x278632c854b0d25) (w 0x121a4f1c51f0ac1 0x3bc08849e586ea 0x27a6329868c93cf 0x187c4cbc181132d)) (q (w 0xedc32285b300ba 0x5324f5c6a10c86 0x11ec010803d0156 0x27041f981ad09ca) (w 0xa442e885e50bbe 0x263c30f85e90c2e 0xb9c16a82d313d2 0x3a44f581d103ae))) (q (q (w 0x16cc02e818106de 0xee41db86450b62 0x1a84321839f0766 0x269a055c5570746) (w 0x6040eb82e7127a 0x20b20d6c8790c8a 0xdbc4d781ad128a 0xb4249ec1b30726)) (q (w 0x27a44168945865e 0x6b60d9887d035a 0x6b44c7c4650941 0xe4c1b780ab127a) (w 0xe8c350839f0b66 0x6b627987a48157 0x2ac49ec3a31335 0x267c437499b8c86))))) (q (q (q (q (w 0x75c4f4899b098a 0x190c05585b304d6 0xc1c126832c9337 0x17e419989b2933f) (w 0x26ce341868704c2 0x25b24c8c9910c85 0x21ac43789c108c6 0x16c41c984c5076e)) (q (w 0xb544f486430156 0x1740c0899b03b6 0x21ba1dbc5b30c8a 0x26744ac851f12b6) (w 0xedc0e884c51056 0x2ac2d981b30726 0x190c055893d0c86 0x18408840ab8d42))) (q (q (w 0x16c63ba86d2876f 0x6040ed82a112c9 0x25662628648927b 0x2596250862d059d) (w 0x25924cdc5270ac1 0xa34059499d81e6 0x1ffc293880c9383 0x11d4154863c93d7)) (q (w 0x27be08b80ca93db 0x27ce23a89f18552 0xb024fac3450d25 0x1a8430f49f78526) (w 0x27ee08d812e93f3 0x12b24fec6a10c85 0xc2c31e49ff88e2 0x23643a8430d861a)))) (q (q (q (w 0x280629988d987be 0x128232dc65b13e9 0xa041b049f581d2 0x2816062847c9407) (w 0x16cc02e89971321 0x26440eb842c9323 0x10b632285b30302 0x190a2d9c2e70c89)) (q (w 0x10b44448991898e 0x14fc2b6442d8156 0x2ac3538888940f 0x10b6216869b085a) (w 0x161a504c471091d 0x102430c4a0b8c56 0x281431e4a0d8c3e 0x175c1f885d510ae))) (q (q (w 0x128431485a6940b 0x284606c87a4941f 0x19c431a823f0579 0x24c05a42438486) (w 0x12ec22d83c29427 0x285e3538644942b 0x12aa50cc57d0b71 0x16c43744a1b8a76)) (q (w 0x12aa2d8c21d032e 0x12ba50ec4770a6a 0x216a50fc0ff08f2 0x15143474a2181fe) (w 0x1c563bb87149447 0x17416f4a258e66 0x61c1624a2780b6 0x17cc2fa890a9453))))))) (q (q (q (q (q (q (w 0x28b631485aa9457 0x48a517c57d0b6d 0x113c2ba4a3189ba 0x22ea51ac50f1467) (w 0x15ca45dc8131042 0xe4c2de4a378892 0x24c13a4a398be2 0x28f60eb82da9477)) (q (w 0x104a516ca2d0941 0x12d44ff4a3f86ea 0x29061ba858893ff 0x76a521c0330589) (w 0x291613582d900b2 0x1a32523c5df0ce1 0x18e415e4a498c62 0x293631c82c09497))) (q (q (w 0x3a527c45b0c3d 0x14f425846b78d6e 0x294e02982de94a3 0x2d252ac09302a1) (w 0xd241a14a578122 0x296622d86208687 0x1a3452dc26f05b5 0xb7a52ec6530692)) (q (w 0x297e15088a904d6 0xb02530c5790b51 0x14f425649c7938e 0x299619782da94c7) (w 0x16aa533c0370269 0x192c33a4a698af2 0x25fe52f897e94d7 0x10e2536c2810f31)))) (q (q (q (w 0x29744b04a6f812a 0xe140d74a5d8542 0xf22538c2c1091e 0x15c0564a7388b6) (w 0x142c2464a7580a6 0x17841c0859094ef 0x29ee2be85b494f3 0x1a4434786051331)) (q (w 0xf7c4b4871694fb 0x237c53e496986fa 0x1a3a32dc5fd0cb6 0x237e4cc822d068a) (w 0xde01b8247035d 0xda522c1811489 0x6040ee403782fe 0x18362e9860c83bb))) (q (q (w 0x15fa1d7c36f075d 0xdc423e457f86e6 0xe461b6839088fb 0x76a465c4bb1195) (w 0x6040ef41db8302 0x6be0bf81ae83bf 0x6c20d5c17f0355 0xc2c15541b182fe)) (q (w 0x17762e485dc8557 0x71a0e1c1790385 0x5e40e241c782f2 0xa7e0bd829e838b) (w 0xdf2237c36908dd 0xd9c1cc437d86ca 0xe6e1b3839a8733 0x17ea0c9c1770325))))) (q (q (q (q (w 0xd941bd45fb8b96 0x17e62e585f886f7 0x6522bdc5cd0af5 0x5dc0cb419582ee) (w 0x29fe1748648832f 0x109a121c3270485 0x14b421044278446 0x28ae2e58a2a8843)) (q (w 0x3a12fc29504bd 0x1ab400746b58d6a 0x3e359800e8d5b 0x872359c6e90439) (w 0x1bbc10e46e98dd6 0x1bae37d829e843b 0xa7a377c6fd053d 0x1bfc14f46f98df2))) (q (q (w 0xa7e380829e8df7 0xf7a37ec72507bd 0x1cac1ef46ff8e4e 0x1c9639683de8e03) (w 0x11ba1efc72f07bd 0x1d0c23747278e82 0x1cb639f846e8e57 0x15ea237c73d08dd)) (q (w 0x1d6c2bd472f8eba 0x15ee3ac857a8e7b 0x194239fc7790ca1 0x1dd436546518ef6) (w 0x1b763ba86dc8d97 0x1aca3a0c7750e9d 0x1dd437e46b38eea 0x11be3ba846e8dfb)))) (q (q (q (w 0x1b1a2bdc7750af5 0x1ddc3b046c78eee 0x1ab63bb86ac8e87 0x1be2374c7770dd1) (w 0x1ddc37f46f98eee 0x1cb63bb872c8dff 0x1b8236ac7730da9 0x1dcc38b46e18ee6)) (q (w 0x1c7e3b9871e8e2f 0x1b5a375c7730dd5 0x1db435f46d78eda 0x1cde3b687368d7f) (w 0x872007c76d001d 0x1db4380421d8eda 0x1c663aa87188e03 0x1ce2390c7550e41))) (q (q (w 0x1d543a547398eaa 0x1ad63aa86b48e97 0x1c3a392c7550e49 0x1c44362470f8e22) (w 0x1b6e38886da8d8b 0x1b9a368c7110da1 0x1c4438446e78e22 0xa7e388829e8e13)) (q (w 0x82388c8570041 0xdc401043e987d2 0xdb61b6802086e3 0x823a7c7cb0041) (w 0xd8c010475590aa 0xdbe1b7802086c7 0x821b9c3730041 0xfbc01043e387c6)))))) (q (q (q (q (q (w 0x1d663fd802087df 0x823adc84b0041 0x217c010475d907e 0x1db642180208ec3) (w 0x823b9c8290041 0x211c0104775909e 0x1de640980208eef 0x823bdc78b0041)) (q (w 0x7c1f940218f52 0x1e2e3e783f2803f 0xfca00ac01507e5 0x1fac3c5401b8036) (w 0x1c463f5871087e7 0xaaa2bfc1850afd 0x5d43a742ab8306 0x1d563f487548e9f))) (q (q (w 0xdca1b1c7cd06c5 0x5f43974373830a 0x1cf60be873c8e5f 0x1d622bdc17d0af5) (w 0x1f7c3ad47598f7e 0x1d763e9875c8eb7 0x1db23b0c7f30ec1 0x1f1c3b9476d8fae)) (q (w 0x1dd63f187748ee7 0x1de23bbc7db0eed 0x1e043bd47798f86 0x863cf80208ef7) (w 0xdc23c0c98905c1 0x180c3c5c01b002a 0x16323d4c475116e 0x23dc15b47cb8316)))) (q (q (q (w 0x15043c547cf8316 0x11cc2e885e50f52 0x142c24688c108ea 0x11d41c383708f17) (w 0x1ea6285848d0926 0x1fae22d83850795 0xb044e38033035d 0x6c00f885a8ff7)) (q (w 0xf2a409c89f002a 0x6a414c45b0712 0xb0241fc5370a82 0xd82421c1a1054a) (w 0xffc48548478632 0x161c2c485c9046a 0x213e2fe86189097 0x2156150819f0581))) (q (q (w 0x215e49b81cf06e1 0x150442fc4490ad5 0x23de2fe88b49183 0x24de2fe81d10b6d) (w 0x12424c4c4eb0ac1 0x29d416f4a8186ea 0x193c4814a75820e 0x2a1625b848e9507)) (q (w 0xdea543c55112b5 0xdc09a4a898e26 0x11a4233895c9517 0x2a3e0c38588951b) (w 0x2a460db81bd12bd 0x7b2549c6530d1d 0x2a5e0c38a958366 0x26aa54cc2a3057d))))) (q (q (q (q (w 0x148c4994a9b81d6 0x2a760dd8a609267 0x2a7e00786cd01f1 0x7c2550c2a31395) (w 0x257a164c1110592 0x5dc0f64aa38536 0x19541874aa582f2 0x204c1168117054a)) (q (w 0x24404a809310b6 0x2d404080850106 0x2a9e44f87ef016e 0x19542a4847712e5) (w 0x111c229881292e7 0x32a553c061154e 0xa9423c8aa981fa 0x12c54f4aab822e))) (q (q (w 0x4440f880dd01a2 0x3bc35b4aad954a 0x2abe08880dd01a2 0x2abc03480650d6d) (w 0xa741664aaf81a2 0x121a559c0eb1563 0x148c2b04ab589da 0x2a4a55cc4ed156f)) (q (w 0x151c4094abb8aa2 0x2af64f48a930866 0x162255fc62d0599 0xd941b588491452) (w 0x2b062a886929453 0xa84561c1870585 0x21244138589158b 0x19ca563c36506d6)))) (q (q (q (w 0x8743824ac98cae 0x3c3644acb863a 0x2ade2778ab6959b 0x16142c3818d06f5) (w 0x1232568c623159f 0x11c428c8ad3896e 0x2b5e28f868695ab 0xcd416486af0dd9)) (q (w 0xd8418d835f0662 0x2b2a357c0cd154a 0x6ec2d54ad9847a 0x2b76205881295b7) (w 0x2af456fc4110ce5 0x22c255ec65311f6 0x145447c48b1873a 0x153c2a4881295c3))) (q (q (w 0x2b8408284ad15c7 0x1ad2572c471096e 0x189c1654ae7819a 0x2bae0dc82ce95d3) (w 0x228c00a801b0ec1 0x20403a80b695db 0x295e0388a5695df 0x5dc0be85870fb9)) (q (w 0x2a6e0778a9a95e3 0x216c47fc10311fd 0x2bd62388ad295e7 0x7cc2c6806906f5) (w 0x2be614d862e95ef 0x2bee5778a5710b5 0x2bf607e810310b5 0x1a12510c1071441)))))))) (q (q (q (q (q (q (q (w 0x121a57fc25504ae 0x1a22580c36906ca 0x1aa2581c25504ae 0x4440f781790096) (w 0x1ac06e80d10b06 0x1ce42338441090e 0x17743af87650dfa 0x15942b083fb0832)) (q (w 0x8d40b385c91602 0x173c2e586848b07 0x20d4562884a960b 0x2abc10d82190b9a) (w 0x2b16399873b0dfe 0x2b14583c2810881 0xb0c15082f0958b 0x12c0f74b09858a))) (q (q (w 0x2c1a585c0650222 0x61c58586b70e76 0x78419480d11612 0xde41bb8af11602) (w 0x158420c858312fa 0x1ed2583c1670aca 0x110439986ff01b2 0x2a4a586c2811602)) (q (w 0x2c4634b8b0f8696 0x2ae406c87bb0f4a 0x110439d8aaf161a 0x147c20c8b070502) (w 0x2c040b385650ac2 0x160c4be837715e2 0x1bf43af85dc8b07 0x172411a83fb0e77)))) (q (q (q (w 0x2c4e03481ee960f 0x8d439dc5c90e75 0x94c5748afe962b 0x17e43414ae984aa) (w 0x163258bc6230af2 0x1bf43984b19805a 0xcec1654b1b8882 0x1bfc1b58ace963b)) (q (w 0x2c7e22087330e2a 0x1772590c3a30955 0x7c1b64b23846a 0x12c428183a5073a) (w 0x2334570848d091e 0x20dc3e38471096e 0xa6c58e4b259056 0x1d7c2c486b303c6))) (q (q (w 0x17743e4836506d6 0x1c6a58ec5c90e76 0xb4593c37b0d6e 0x17345674b2986ca) (w 0x1c543a18b23163e 0x12b258fc4410e66 0x28ea595c471096e 0x18040eb8a3b868e)) (q (w 0x1f4c4358867045a 0x2c92596cb2b0f1a 0xc9c1908b2d1292 0x78c08880e91612) (w 0x18ac2bc818703ce 0xfdc1fd85850b1a 0xa0413b81e1163e 0x2c9620c851f0a46))))) (q (q (q (q (w 0x17f4597c69712b5 0x21ba598c8331076 0x2cc40828b2b1622 0x2c8c5678b338af2) (w 0x110439987150e86 0x161259ac4190a3e 0x2cd41fb83fb1666 0x7941674b338a3e)) (q (w 0x63458c4b358222 0x3ac07786ad1633 0x2bc4567862b166a 0xf6c38a87431646) (w 0x2cde2208b1f0e66 0x3bc35687510a65 0x18ac0c68b3501d6 0xfec2c2858d15e2))) (q (q (w 0x2cdc1e783d107ee 0x2c9414084191666 0x59c2b085650b06 0xf7c19986f28b07) (w 0x2c9641a827906b6 0x161a599c1d712c1 0x1a5c5494b398b9a 0x2cf637586ec9677)) (q (w 0x2ccc44d4b3f85fa 0x2582599c1811146 0x2d060c085d304de 0x16aa5a1c5f90d09) (w 0x94c1684b458c56 0x1ce42204b4784aa 0x289651284409693 0x2c22566cacd01cd)))) (q (q (q (w 0x1342d54b4b830e 0x95c1298a60969b 0x2d462bc8586969f 0x2d4e20e84230b4d) (w 0x1ada5aac71b06f5 0x79c0c681110176 0x2d360258b4c96af 0x187a5acc3f706f5)) (q (w 0x15e42c24b5b8bfa 0x1aa45ab8b1296bb 0x1102589c75f0ece 0x1cea5abc3d707a2) (w 0x161c10a8b5f8802 0x10042c64b619096 0x33427d4b6387fa 0x26ac3a48b6581a2))) (q (q (w 0x16125b3c7290e02 0x2b3e5678b69890a 0x2dae16186350ce5 0x2c925b6c4011629) (w 0x9dc1fe8485165a 0x13d436480e6964b 0x1734485821d09e2 0xccc5308b250b0a)) (q (w 0xc9c190835b0d02 0x3a405d8b090622 0x79c0f1818d0222 0x59c0f082ad030e) (w 0x147c13e82790502 0x2d0a592c529099a 0x242c37f83330ed2 0x161c5a886230b9a)))))) (q (q (q (q (q (w 0xbc44fb4b2d96c6 0x78c59282c71292 0x2db45788b2d030e 0x160c0f084cd0a52) (w 0x1d9a4fbc27d04f2 0x2c962e48b230de6 0x2cb62e785cb0d05 0x39e27684ef01cd)) (q (w 0x106c56786230d05 0x1b2438d80e71216 0xccc592821d0de6 0x2ec584831106b6) (w 0x5dc0f3818d0222 0x9e40f082ad030e 0x59c2b183f904fa 0xccc49946c9965a))) (q (q (w 0x26ca5a1cb2516da 0x2d0c2c38b510c46 0x2c942c34b43965a 0x1a2434183330c46) (w 0x2d0e1fc8b430836 0x1d9438c848506f5 0x5f457885891646 0xfe43648b43000a)) (q (w 0x59c2c189f70ac6 0x2b3a002c27d04f2 0x193c34285f90af2 0x242c3b487170666) (w 0x1a1a38cc6ff0e52 0x2d0a4fbc3330c9e 0x3e2364c5630d92 0x2c74088875f0d96)))) (q (q (q (w 0x16242c281e71646 0xd941b583cf07b6 0x141ea800b001a 0x160b3827904fa) (w 0x2ca2365c4cd1401 0x10042c24a01890a 0x1c5c3a384fa963b 0x1214500837b019a)) (q (w 0x1d1e22f861a8e2f 0xe8c2da4a018bfa 0x2d325b7c5fd1687 0x17345674b718af2) (w 0x1d0c0738b230dfe 0x110439986c70e2a 0x1b1e34b883a81cf 0xb8c5998b411581))) (q (q (w 0xd6c19786c70542 0x1b1e58483110cc2 0x2cc2567c4710921 0x27a2598c83b0aa2) (w 0xcbc1718b331682 0xa845b5831106b6 0x3a454f8b711662 0x2a7c5b886c69663)) (q (w 0x78459880bb01d2 0x61c002858309d6 0x79c08880bb031a 0x17345b046c782ce) (w 0x1b2e5b184cd0d96 0x1d0c1bd8b230b19 0x110406887330e2a 0x2d8c365856301ce))))) (q (q (q (q (w 0x2d92073c11100d2 0x2c8c3b28b130e96 0x39c1eb87170b1a 0x2c2c088806903ca) (w 0x2d440e340e796c6 0x1d9c36f8b2306f7 0x7bc05d86b70d5a 0x1d0e188835a8d97)) (q (w 0x2d8c585810d0d95 0x59c140827901ce 0x1b740e346cb855a 0x162459185790ebe) (w 0x1a401681ef0b1a 0x1b1c5858b630d96 0x9e40b380050b06 0x228434b8aba8d8f))) (q (q (w 0xd6c19783310dda 0x3bc4d582c50622 0x79c0c6811101d6 0x1b2e13e8279030e) (w 0x2c8c2c68485164d 0x1b765b186b70ece 0xf5c2668b370ac5 0x2c8c3b2874b09f6)) (q (w 0x374016858d01aa 0x2d8c07380eb0dba 0xb1c17886cb1616 0x160c0f082ad0d8e) (w 0x9e41408167000a 0x194c2ec866e81cf 0x1fc457886c78d2e 0x217436385848d97)))) (q (q (q (w 0x1b2c073836506d6 0x162c184eb000a 0x14a42b1841b0d05 0x160e2e48b3881cf) (w 0x158a363caf51079 0x2b32365c5330882 0xec1b646dd8176 0x2c4e2758af48ecb)) (q (w 0x2a7a561cac31615 0x37442487dd01a2 0x117c01b89c4964f 0x2c9c08880610586) (w 0x78414087931586 0x13cc3d8832904ee 0x18ba593c8310542 0xbec0dd873d0902))) (q (q (w 0xcc414d835b0596 0x120613e82790de2 0x120239ec06513cd 0x374068873d0d6a) (w 0x22345898865164e 0x140b388490fba 0x279e59588648903 0x3fc3ad84b71199)) (q (w 0x21945958471020e 0x2cc601581ee964f 0x1ad24f3c0e913cd 0x2cd4088829d00d2) (w 0x1f7444686f113ce 0x1ec24f3c73d1092 0xcc41ad831515aa 0x2194593883113ce))))))) (q (q (q (q (q (q (w 0x279e13e827902ce 0x1ad436a81971615 0x1ec2593c6f10dda 0x2a7c561832901b2) (w 0x37442487dd01a2 0x2b0e41882a102ce 0xe8c1e2803b0721 0xb0c31485ab1116)) (q (w 0xfd41fb8329090e 0x1cd439184410732 0x3644d586b70f62 0x18403281e501a2) (w 0x20c41508ac30222 0x10ec14088490fba 0x59c06e847f0832 0x1a14233853283cb))) (q (q (w 0x6ec39785f90c5e 0xa6c1ad82cb05f6 0x2c9c3ab87710662 0x3740f280d1155e) (w 0x159428f841913ce 0x59c13c827d0ac2 0x21243ee888d055a 0x7c00d875a83cb)) (q (w 0xfdc243472f802a 0x1424081e493cf 0x796073833e800b 0x8f40f68b0b06f5) (w 0x1c3437486e30312 0x39a1bdcaa50e16 0x13d439285dd15a2 0x1c4c3af831d09de)))) (q (q (q (w 0x2a9435986f10e06 0xd8417b837b067e 0x1b9c38d448186be 0x2c2c5a88af7038e) (w 0x62411e81ed16c6 0x7ca240c3610902 0x122a386c18d00d2 0x16142388375096e)) (q (w 0x2abe2e485cd10d2 0x2b0e2668b570ac5 0xf341fc85330ac5 0x1cdc3a58ac309f6) (w 0x1c0c38287070e82 0x12dc478474b863a 0x4a43a54ad188e2 0xce412c81f100d6))) (q (q (w 0xd7c17b82ad0426 0x1b1c2404b2786c2 0x13ac1568aaf164e 0x1ccc56187168d8f) (w 0x16345b18af70e2a 0x1c345528189047a 0xf5436547158e7a 0x1abc27a87310eae)) (q (w 0x1d2c35986f309de 0xcdc0358aaf0e2a 0xab436382c9066a 0xd7c17b8aa509d6) (w 0x79437f42c986c2 0x188c58581c70dbe 0x8f40f68b510b0e 0x2a941bd8acb0312))))) (q (q (q (q (w 0x13b427984f105ee 0x17242e68b6883cb 0x19ca0f2c2ad03ca 0xf56329837b8d2e) (w 0x1c0c03280d10d51 0x794109831d155a 0xc4455282ad158e 0x1c341b0835f05ee)) (q (w 0x1b1e00282c909e6 0x62411e84850b19 0x28a40078705063a 0xb1c068873d05e2) (w 0x1c3416484f30d8e 0xd7c552831105ee 0x140f082ad06c2 0x1b1e2fe85ba8593))) (q (q (w 0x1b2e1e2840f0721 0xb2238acb4b03e5 0x2a2c58442c982ce 0x1d2e19786868e2f) (w 0xd823b2c17f0ec9 0x4141714a298622 0x1c560f087149517 0x1cd2556c1870b19)) (q (w 0x1ac22080d11356 0x25f2557cb0100ca 0x1c524bec3f707f6 0x25f406e8aaf1452) (w 0x2a942b285610832 0x2abe29486869453 0x28965ac83f71449 0x160c2c6825915b1)))) (q (q (q (w 0x2b0e17b8aa503da 0x14cc1e983391595 0x1d0439b8b570882 0x62418e87030e0a) (w 0xbdc20c8aa51586 0x1b8435781c68a67 0x964376836b0af2 0x2a940f685830b12)) (q (w 0x14cc18d8b4b06be 0x1c54032806b144a 0xd841af831105ee 0x106438681e1055a) (w 0x14299c5650ac2 0x193c34246af8592 0x1cde301895a8e0b 0x1d0619385e711f5))) (q (q (w 0x1abc16480051451 0x1abe54c822c8593 0x289604a844d0165 0x10e2561c5f11371) (w 0x25422685ff0752 0x14643be4ac78a9e 0xb260b382c895b3 0x59c1b0831107a9)) (q (w 0x2c2e00f836e95ef 0x13ac2b0851f1675 0x59c1af832f15ee 0x8dc2d84af7800a) (w 0xb8c03481b303da 0x20c415081050e2a 0x2bdc44983370672 0xc441af832f05ee)))))) (q (q (q (q (q (w 0x14156816706c2 0x1616487dd111a 0x93a164c7710bf1 0x1d6a127c0830bce) (w 0x16c622f8aef14ae 0x15443498a450965 0x17f42da86310c6e 0x1c5a38ac1e10d8e)) (q (w 0x3643d8832902d6 0x21940f082810f26 0x272a522c5c515ea 0x8bc1168af78cae) (w 0x223c3ef87b11596 0x36418887dd111a 0xa8408282e303ae 0xccc19c883106c2))) (q (q (w 0x224c1af832f066e 0x219452287158e2a 0x222c1d182ad15ea 0x291600285c50b86) (w 0x11c425b89e30955 0x16c60b585b093c7 0x219406c87b11556 0x9dc140879313c6)) (q (w 0x17142e1888b0746 0x278c38a8864964f 0xab452284eb164e 0x17142e1888b0746) (w 0x16da002c167000a 0xcbc4f447158bfa 0x2584188860506b6 0x1f5c43c83d50d2e)))) (q (q (q (w 0x2916302896093c7 0x147c1ea869712b6 0x9f43784b278ac2 0x17143644b3384f2) (w 0x1c62364c27d04f2 0x9f413c85c5162a 0x2cd61948b088e33 0x2d8c3d68b37830e)) (q (w 0x14a438c4b3989ea 0x1202364c6c9099a 0x1b241af83370672 0x1f540f082ad1672) (w 0x11fc2e288771082 0x1c6619c835e8903 0x2ce630081d70b6d 0x21d44168b0912c2))) (q (q (w 0x18ac2bb85791292 0x16342c2818703c6 0xa045838b1f07ee 0x159420c85230a66) (w 0x278c43e84810ac2 0x1f5c43c81e108fe 0x1443985c51082 0x278e19483d48903)) (q (w 0x21e459384f30f5a 0x1424088610fae 0xcdc19c81e4964f 0x13c4364836106be) (w 0x171443b88410faa 0xa0420c8b1a83cb 0x28a42b0856512fa 0x2c9c43e8ab903ca))))) (q (q (q (q (w 0x21dc420848110c2 0x79600288730b8a 0x17f44168a9d10e9 0x2a4c4ad83430be2) (w 0x1a5c2e287d710f2 0x158428f86970e82 0x1443981e509d6 0x1b2634b87408903)) (q (w 0x2c24336866b0c41 0x2c7c1fb858d030e 0x78413b8281160e 0x159421d84191082) (w 0x171427585610a46 0x13ac23f853308fe 0xca456245338b8a 0x2184514897d161a))) (q (q (w 0x120443e85230a66 0x13ac2b085650832 0x171442087d503ca 0x1db2002c00510e6) (w 0x21e400f80150036 0x160b3800483cb 0x2aac240c16b15f5 0x1e6413b845f0a67)) (q (w 0xa344dd4a298502 0x1fbc0b58afb029a 0x1ac0f849bb913e 0x28a651487b8958b) (w 0x29c2510ca210959 0x2bcc46682a5138e 0x1fbc28f8a2105e2 0x12ba538c471119a)))) (q (q (q (w 0x2b72579c3a5020e 0x123424784e3073a 0x216c07f80cb143e 0x23341508a2115e6) (w 0xd0c34740cb88e2 0x287e32986970e82 0xccc19c831b0de1 0x2af2510c35f06c2)) (q (w 0x1d041a189e9148a 0x291644f87ef0d2e 0x242a55ec31506b5 0x119c2434add93ee) (w 0x1abe4b086ae960f 0x179430e84070cdd 0x151c2a682671026 0x1abc302895b0d1a))) (q (q (w 0x1fbc32986970e82 0x1abe52282f1113e 0xa244dd83410459 0x117c0b58afb051a) (w 0x1fa4ddc89f0fde 0x29c19c823b11b6 0xa041af83610152 0x2aac4dd879900d6)) (q (w 0x13cc37e87b90d82 0x216444e855909e2 0x41429185290a3e 0x26ea03fcae510da) (w 0x1ee2360c1051556 0x1e6436088db81b2 0x20e443d806b1377 0xb0c0c381f2948b))))))))) (q (q (q (q (q (q (q (q (w 0x146c2094afb8502 0x216c2f283830112 0x16e42ff81d91026 0xe8c25986370b6a) (w 0x25cc57d85c11132 0xa843dc83291556 0x10fc3928a21020a 0x159421d89bb0502)) (q (w 0x2b94436807f148a 0x1fb428f85290a46 0x20e443d8859113a 0x32e25b80ca80ff) (w 0x19d24ddc2770a65 0x1e6248ac289122a 0x24524ddc06b1376 0x2b8c55385e5051a))) (q (q (w 0xcbc360897302d6 0x1ac3cc889f0fde 0x26ec1af46c18652 0x1b04035879908be) (w 0x32c43684f30f72 0x141c40946c189d6 0x1b042b049158a36 0x78435788a500fe)) (q (w 0x14448887b1072 0x6cc0c481ea8d83 0xce407482e31596 0xd84088832f0666) (w 0x195c33a49bb86be 0x13cc51489ba9443 0xa8444e87ed055a 0x32e2b080cb10da)))) (q (q (q (w 0x8ec023c0470145 0x1fc36080ca8147 0x1abc45288911072 0x1fe00281e110f6) (w 0x236a065c4b714e1 0xa043cc845f0a66 0x32c436835f04ee 0x1582065c33703c2)) (q (w 0x13cc51445339626 0xcdc1af853310da 0x229403f80cb0ac2 0x140f0887b0d5e) (w 0x2bf457184b0800b 0x32e2bc858880ff 0x16aa357c76f0bf1 0x15e42e08a9d083e))) (q (q (w 0x17f450646c18376 0x12dc2388b209377 0x29162f886829453 0x16e42da826f0459) (w 0x19cc2f386310cae 0xe8c1e44a718cee 0x11142288812954f 0x2bee48f881295cb)) (q (w 0x19c2002c1670009 0x9cc46f4b0d8cae 0x1d063a08a9312b6 0x19c258fc6010b75) (w 0x2c8611689610bce 0x1c92593c01b0ec9 0x1ca25a5c5290a46 0x16ea5b0c5290a46))))) (q (q (q (q (w 0x2ad25b2c5ff073e 0xca45b54ab588ce 0x228c00f8aec96d3 0x2dce2a8886e95db) (w 0x2dd623884b90919 0x21725bbc5f10d11 0xca448f4b798aa2 0x4144734b7b8d42)) (q (w 0x2dfe34a88fa96fb 0x2e06278843f0ac9 0x2e0e0c1817f0579 0x2e1625986370b71) (w 0x2c2e1ce83a51615 0x12aa5c3c4711199 0x125c4c39d0a9e 0x9bc0ed4b8b8d42))) (q (q (w 0x15fa5c6c5b90b6a 0xd41e04b8f8baa 0xe441e04b918792 0x2e5656f8b7e9727) (w 0x1425f8b8b0c85 0x8b41a2868c972f 0x2e6614682891332 0x2e6e2f285151189)) (q (w 0x2e7614480930165 0x2e7e302834d0d19 0xafa51ec3471479 0x2440564ba1937e) (w 0x2e9635085b29747 0x2e9e0028b97105a 0x26525cccb990c3d 0x136c31e4ba98d42)))) (q (q (q (w 0x7945c782a307aa 0x180c2fe8b2112c2 0x18844fc85e50c0a 0x9dc140878f08be) (w 0x194c35087d710f2 0x245e48b89e89757 0x2e5431e84db03c9 0x25845c782a307aa)) (q (w 0x181430185fd1642 0x21e43298bab122e 0x2c8226dc6a10fae 0x141c15181e50c0e) (w 0x21e45b582c30cc6 0x6bc19485e50fae 0x179c22f816b15de 0x245e06c87ac8cc7))) (q (q (w 0x117c31089f90cc6 0x78413b82810f1e 0x145d488610d42 0x21f419b835f172e) (w 0x2e5c0b3800509b6 0x2d3c1af4005974e 0x198e580883c89b7 0x2e5e01586d50325)) (q (w 0xe625a9cb530ac5 0xe942594ba7809e 0xcd40df82ca9757 0x2a6c0e082ce975b) (w 0x2ebe37886ed0d6a 0x2ec620d84170b4d 0x1da42fd4b5396a6 0x2d401880b29767)))))) (q (q (q (q (q (w 0x2ede13f8360976b 0x64a5dcc1c905b5 0x10b42db4bbb8472 0x6ba216c6790b6a) (w 0xc40464bbd870a 0x2752018c0b3016a 0x150c51b408d82c2 0x52c138809c946f)) (q (w 0x1a94337409d829a 0x9c628584928297 0x18825dfc5df0cdd 0x543ac4bc18bc2) (w 0x15e42ec85849787 0x7c00d8bc2978b 0x2ef61c38bbc9787 0xdf2526ca4d0b29))) (q (q (w 0x12425e3c6a90e26 0x69c2c94bc988e6 0x2ac2db4bcb8bc6 0x15f42c940ab8b6a) (w 0x2f3e2be8590979b 0x2f4604982650159 0x1d6252dc27314b5 0x12ba5e9c0fb0202)) (q (w 0x2ef42494bd588e2 0x2f5e3508644977b 0x1cea5ecc57d0155 0x122a5edc5890472) (w 0x12fc3244bdd88e2 0x1a3c52d899897bf 0x122a5f0c3430d22 0x2ef25f1c4c1070a)))) (q (q (q (w 0x2f961608bbd8982 0x2f525f3c50b0ced 0x6fc5514be9820e 0x2a8e16882cd1566) (w 0x12ec2b9c45b0ae5 0x5e40bd82ca97d7 0xda41b389d297db 0xd9c08684a097df)) (q (w 0xcdc42e4bf186d2 0x2fd606b87a697e7 0xb3a5fbc0df1079 0x46c3d34bf98376) (w 0x2ff606c87a697f7 0x1374246883d0236 0x1d925ffc4bf09ca 0x124416282bf054a))) (q (q (w 0x300e5f788409803 0x300a5fdc4f317f5 0x2325ffc82717fe 0x18143484c058a4e) (w 0x116c25d856a980f 0x302e4e988409813 0x198a606c3870925 0x302a5fdc83d17f6)) (q (w 0x302e1b48367096e 0x13945fd8c0f891a 0x87439f4bfb89ba 0xcdc19882311823) (w 0xd6c15b8361066a 0x21443e4831902c2 0xd6a609c29507b6 0x19bc188869717e6))))) (q (q (q (q (w 0x196c4264bf38cea 0x161419b85bf10ba 0xd9442987cd06b6 0x17642ef884906d6) (w 0x19cc3378311049a 0x137427184e70d4a 0x15b2273cbfb108a 0x5643d3465b88ba)) (q (w 0x11842b84bfb8236 0x139a60bc6a5182b 0x37c40844e797f6 0x209a60cc83d17f7) (w 0x139e5ff885909ce 0x16225ffc39f0b69 0x17f43454c1b8b8a 0xda41b3896c983b))) (q (q (w 0x2be617d8af8983f 0x18ba610c36b06d2 0x308e1b58369052a 0x30961b483670941) (w 0x309e30185410d21 0x30a600f801506c5 0x30ae41e84eb1601 0x306a616c385091d)) (q (w 0x306e1b583650316 0x2b6a617c1170f4d 0xd8a618c36b06ce 0xb1415f81a9054a) (w 0x30d62c784909867 0x1a4261bc5450d21 0x19d261cc6030aa6 0x2e445c94c3b8a32)))) (q (q (q (w 0x116c25d85e51727 0x116c2b64a5994b2 0x30fe25d8840987b 0x1a7c5114c4197de) (w 0x30841198b249887 0x1f241af835b0b16 0xf3e1e7836b06ca 0xf3a622c653127d)) (q (w 0x684116884904a2 0x311e06c883c879f 0xbc40c38199079d 0xd6c18882bf0586) (w 0x209c31f88530f9a 0x2de460584ac879f 0x36441e83cf066e 0x5644138bef1082))) (q (q (w 0x31262be894c879f 0x45c3d3811f079d 0xf3e06380c30192 0xf3c408811717e9) (w 0x312e260848c879f 0x312c626c4711805 0x67c1784c4b8a16 0xca4627c2bf0586)) (q (w 0x37c40880d90f4e 0x314641e863b0c7e 0xa4c16680e911e5 0x237442e8337189e) (w 0x36427587a70652 0x2fbc40888410cc6 0x3104628863f01be 0x209c6258827107a))))))) (q (q (q (q (q (q (w 0xf52479c3cf06c6 0xca423f866309d6 0x37c40880d90f4e 0x30841198aca9883) (w 0x30861af835b15d2 0x3104625c85d066e 0x21443e480df01b2 0x35c4084c4182ce)) (q (w 0x48c1858307189e 0xd8c31f84e7024a 0x313460743cf879e 0x20f41e787a70a32) (w 0x209c47988451882 0x19cc5cf8978879f 0x1a5442987cd0a32 0x154c00a48f38ca6))) (q (q (w 0x89c18388df172a 0x214c3e681230442 0xd8c47986530d2a 0x15fc1c7848e91e7) (w 0xc342a784ab0752 0x146428a8123002a 0x210425c8471091a 0x21741b18853183e)) (q (w 0x130c3d4457f91e6 0x15fc42248f38f9a 0x2fbc002457f91e6 0xbac0d487f911e7) (w 0x310619482bf0586 0xd62626c653173d 0x310460c4c4f866e 0x15fc41e836317fa)))) (q (q (q (w 0x209c27383cf10b2 0x150c20480149883 0xca45fd4c518aea 0x314e183812317f7) (w 0x300a628cc510add 0x19dc0b68c51097a 0x314c35188530a26 0x20f4620884517fa)) (q (w 0x216427388270afe 0x24fa2bfc363079e 0x14643314c418d46 0x314e4898c5189d6) (w 0x30cc4558b8b0ff1 0x4d409b84ac9717 0x165400a80390a9e 0xbac3fc80050bd6))) (q (q (w 0x21045c582b90c82 0x211431c885317de 0x19d431d8c531882 0x48c31a832918a2) (w 0x209c2bf82ab0616 0xd8c1e7885909ce 0xae615f88108557 0x153c185c4bf0959)) (q (w 0x214c00f80c30192 0x17ac4788b8e8aff 0x324063863d0cea 0x264c4224b8b8186) (w 0xae2619c4eb0a1e 0x2e2c41e864101be 0x31e063867316ea 0x31c27585150cc5))))) (q (q (q (q (w 0x311a063cc030afe 0x29dc41e42b98986 0x32461782b901b2 0x210456b830a8573) (w 0x149c343430b866e 0xcdc15c88450616 0x194c42e80c30192 0x2a4a063c0c70c96)) (q (w 0xcdc1ad42b98d2a 0x1e9c0ac8b790617 0x30c06484ad022e 0x2fec5fe40c38622) (w 0x300c06184b9107a 0x139c41382ab018e 0x186a061c3cf10b2 0x59c2b240c78c02))) (q (q (w 0xf3e140835e8557 0x210225cc3370d09 0x1a744c844e78746 0x12ac02d84ac8aff) (w 0x2b5e25f89fc8c83 0x12f625e86a70c85 0xb325bac5df0b25 0x2e2e14a8b79866e)) (q (w 0x19c45fdc2bb0b25 0x310628f856a985f 0xb32623c5430ad5 0xe142c84c5181e6) (w 0x209c56b8c0298a7 0x315e147861e98ab 0x209a62cc3370d11 0x11c45424c5b97de)))) (q (q (q (w 0x11c425b8ae0950b 0x138c2a7801b18bb 0x317e42984b711fe 0x37c06c86971895) (w 0x209c0b388510f92 0x31861d584b29897 0x21046258c5f1079 0x301a625c0c318b6)) (q (w 0x2b3c4204c5f865e 0x318e2b084eb17de 0x2eaa632c54f11fd 0x21744a381030c66) (w 0x6a4a3c64b0ca6 0x20f42a78acf081a 0x244c337881101be 0x138c28f88531312))) (q (q (w 0x6c6198672959f 0x2b3c091854f060e 0x5c429851f09c6 0x12dc25844e382ce) (w 0x147400d81030756 0x19cc33884dd0822 0x2eaa1d5c55710a6 0xc1c09184e50206)) (q (w 0x251c27180170756 0xeae06188271896 0x37c4088c2b1225 0x146460744dd907a) (w 0x251c1d584dd08e2 0x300c4138c4b0186 0x316c61f43ab904e 0x21443e48c2089bb)))))) (q (q (q (q (q (w 0x1a9442244e3866e 0x2b3e3198640928f 0x23fa607c15906b5 0x2104610c53f0976) (w 0x30c1d5884517de 0x11542b640c3904e 0x13ac28686628757 0x30ce22d85709857)) (q (w 0xdc261fc2690c2d 0xcc1e0847500aa 0x1fac1c28be3129a 0x2ff23f5c7cd08b6) (w 0x312e41e8bfd82da 0x15d23f5c4dd0fd6 0x319e22d8c5b8d4a 0x319a634c3850925))) (q (q (w 0x319a3f5c4dd0fd6 0x20f2633c4dd17fa 0x1fac31b8c6717c6 0x1acc17a822c8fd7) (w 0x186c369828b050e 0x8e42f8825d0326 0x16142d385ab0bb2 0x16fc61887f90b12)) (q (w 0x2fbc4208aa7109a 0x1f2442987cd06ce 0xdac1b2800710a2 0x1232003c45b055a) (w 0xd8c6258c6788ea 0x116c62d80731897 0x1fac4248007006a 0x23c201ac82709ba)))) (q (q (q (w 0x20f4074884108e2 0x21345fe811113a6 0xd43fc85c51862 0xda41b3800700c2) (w 0x316c0aa87eb1092 0x1e41384dd08b6 0x21341e089d309cd 0xd9c3fc85c51862)) (q (w 0x312a01ac45b06d2 0xd41e5807300ee 0x209c22d8c5b000e 0x1e3f5884909ba) (w 0xd6275850b0cc5 0x1a273ca291099 0x6c6144007806a 0x1fae2ef8b0c806b))) (q (q (w 0x187201ac8530069 0x150c2b64b0d84ce 0x30660038c189853 0x210429f89470add) (w 0x155c1b4836713a6 0x209c26e8c190a1a 0x196427444dd82da 0x10ac34849478a6e)) (q (w 0x13745fa4c198852 0x19ba003c0071022 0x1014204848b0c66 0x2fd61d185ba89bb) (w 0x2162618c0f31715 0x216435380070c86 0x1c42c84c7000e 0x116404280b6800f))))) (q (q (q (q (w 0x316e19489069897 0x31ae3298329148d 0x13ac19483d510b9 0x36433187a709c6) (w 0x2114413847f02ce 0x138e06f8811000e 0x2e1a636c4450c3d 0x3132637c8271816)) (q (w 0x1a5c3a04c4d8d2e 0x138c637883c8e83 0xd8c1528aa898df 0x20f423880c318de) (w 0x2b3c2744aa989c6 0x158c01a84eb0a3e 0xf2421d84450aca 0x302c1d280731236))) (q (q (w 0x209c00388450186 0x59c271883d08e2 0x30e5548007108a 0xe14631851f0c81) (w 0x30c3fc88f31816 0x1c4228167104e 0x2aa4271883d08e2 0x1e9a061c8271806)) (q (w 0x177c6098bf30a32 0x192c0038845104e 0x308c0b384e3107a 0x30c4088007108a) (w 0x153c2734641904e 0x17942c280350b7e 0x14644b98bf30bb2 0x19044248c130f4e)))) (q (q (q (w 0x138c41e836b06ca 0x2104611864b02ce 0x2044003884517de 0x209c62a88590186) (w 0x11141c283c0800f 0x181c30c4035873a 0x138e28f89d68187 0xcbc273c16106b5)) (q (w 0x209e60c861c8c83 0x1612479c3a70b69 0x246e1b583650b7e 0x12b24ebc38517b9) (w 0x18dc2c84aa988ee 0x2f7618c835a959f 0xd625f9c34b05c5 0xd0c3c04c03865e))) (q (q (w 0x302e00388530f9a 0xb8a609c6a5120d 0xcbc33e862f0526 0x3066003836b06d2) (w 0x194c2ef86970cdd 0x315612e85fa9847 0x147c2f8865313b5 0x25b424e85a710ba)) (q (w 0x1c1b5836906ce 0x191e34a864698c7 0x122a637c34b05b5 0x1a644624c718a16) (w 0x74416f4c738a16 0xcbc13b835898eb 0x31e631c82de98ef 0x1cda63dc4eb0ce9)))))))) (q (q (q (q (q (q (q (w 0xaa41b147378a82 0x23b40d182e3074e 0x92460582f303ee 0x1c2be85950b22) (w 0xc5c1288c109817 0x18bc15b822d05f6 0x214c3e68293054e 0xdac42887c906d2)) (q (w 0xbca1edc00707b6 0xf6c16e82e303ee 0x16542c881870492 0x16ba1edc007055a) (w 0x1a4c17185f10366 0xdac1b386310c72 0x302c42683db000e 0x25b442e83850696))) (q (q (w 0x147c07482ad000e 0xd9c1b484a1093a 0x130442243db9082 0x37c41e863f07b6) (w 0xd2c47b82e287b7 0x1304422896d10ba 0x37c41e800703a2 0xd9c1b484a101d2)) (q (w 0xd6a2d7cc1b0ff2 0xa5c317810b05fe 0x70c36f86e90626 0x169c2c4825d031e) (w 0x16bc42685bf14d2 0x12841ed88491836 0x21443e4836906ce 0xb1c1b583650016)))) (q (q (q (w 0x21721edc841000e 0x1c325867b13b6 0x2cf22d7c5f10a3e 0x1f2459f835b05f2) (w 0x1c163800d10a2 0xd7c60c833e91ef 0x1b8c38581c304fa 0x23dc10a86ef0df2)) (q (w 0x1c163800d0016 0x18bc085825d0366 0xd9c2d385ab0b5e 0x2e074836b06d2) (w 0x16be17281a112d5 0x170c2df87f91092 0xd9c250849d0016 0xf6c408884106d2))) (q (q (w 0x20c3c4400b800e 0x30ac1928281026a 0x36408587a706be 0x2114260883d17fa) (w 0xd043fc8c1f045a 0xb8c172832f068e 0x210442987cd05be 0x1c1ed88110542)) (q (w 0x21c11646e381d2 0x4d408b811906c6 0x1e9c61589bf025e 0x20f42648bfd01b2) (w 0x276e31f88530f9a 0x211259ec57d11d5 0x7644ed84c112da 0xda41b386e303ae))))) (q (q (q (q (w 0xf6c4088841000e 0xc3a371c00b109a 0x8b44cc8363023e 0x25340d381a90576) (w 0xa8442987cd0afa 0x1e2208fc0070696 0xd8413b82811402 0x61c2ec8b090622)) (q (w 0x21242e285890b0a 0x13044228167023e 0x75c0ec87f913b6 0xd2c16e8bf305ca) (w 0xd9407486e310ba 0x2044150863f06d6 0x2c426800707b6 0x21041b483670942))) (q (q (w 0x47e17282be8017 0x1e221edc4b70015 0x9f414481f300d6 0x8b41dd88f70c36) (w 0x192c32b85910c5e 0x1f342ef86750c62 0x198c275836b10a6 0xb0c0d3818702ce)) (q (w 0x1fe425d88450652 0x3643d3800b0b5e 0x204400382a106d2 0x17c41ed883d01be) (w 0x170c2d585a7036e 0xdac1b385af0ff2 0x20f400380df1022 0xca416146e387b6)))) (q (q (q (w 0x276e00382a111ef 0x16fc500c589030e 0x20441b586e31092 0xd9406c87a701be) (w 0x2802371c3db107a 0x1e9c06f881106d6 0xf6c41e836501b2 0x1fe417289249403)) (q (w 0x20440038a010b8a 0x20f406c87a701be 0x4741874a0187b6 0x6a411683630cae) (w 0x24f44ed82d5034e 0x16e40eb81d9137e 0x21242be85af0746 0x1e9c371884d1402))) (q (q (w 0x37c40882a101b2 0x1f3400583db107a 0xb3a005c00710a6 0x7c3ae411d917a) (w 0xf6e435801b002a 0x26fc371c3451541 0xa34144822d1332 0xcc405d895e927b)) (q (w 0x276e1658bad059e 0x28060d082a30579 0x1862550c395135d 0x19dc4bc8601050e) (w 0x734143820e9817 0x10bc02a83ae9823 0xf7a60cc3c10796 0x190a615c401099a)))))) (q (q (q (q (q (w 0xec0d54c7d8986 0x31fe2c882450357 0x241c33786310b26 0x70a640c6a10bbe) (w 0x320e2d385ab04ba 0x2882223c44714dd 0x1ada510c22d12f2 0x6a069c0d301ca)) (q (w 0x27a2072c443089e 0x22f41664a6f8686 0x8b2643c0f3190b 0x19cc337824d0606) (w 0x23e628488f89913 0x3dc167804f0941 0x323620b839a9917 0x323e19b85271285))) (q (q (w 0xb3a648c69b0fe1 0x149c4564c9381e6 0x1ef42d787dc992b 0x1f5264bc5c30b7e) (w 0x261433a4c9997be 0x1e7419489bd0492 0x59c2b089d509d6 0x297c1978341045a)) (q (w 0x1f4464a80e90d62 0x149c17387e702ea 0x26161738c9912b2 0x285a3a7c1010e9d) (w 0x261464849bd85ce 0x26164de87d90b66 0x2e1a487c107121d 0x41416f49bd896e)))) (q (q (q (w 0x29ae2758a6a970f 0x32463f3817512c1 0xd1c17080fb0e9d 0xb040cf8c910392) (w 0x1d3e17282a1057e 0x28ba648c51f093d 0x17642c34a2f83ae 0x28bc30d87dd1933)) (q (w 0xa043bf860108be 0x5f40bb8aa504ee 0x1f743008a2e9937 0x326e3f08c9b0b8a) (w 0x1f7464ec3a31431 0x177c3ee4c9f8b8a 0x117c30d85d916a2 0x9dc14085f10efe))) (q (q (w 0x5dc0bc8aa50b52 0x1ef464b8ca182fa 0x326c4c287ed0e9e 0x1d3c3de89850fda) (w 0x11e44c6801e992f 0x164c2c887650702 0x16d42ff898d8bbe 0x1f9c64f83a303b2)) (q (w 0x1f842e287dd0afa 0x31ec2434c9b8b86 0x1f4432b846518f7 0x69c1ba8385045a) (w 0x25842ef85930b22 0x1f9c0ba8c9b0faa 0x1f742be8c970542 0x1ef42e187e10b8a))))) (q (q (q (q (w 0x1fb64c287ed0e9e 0x158247ac8f5093d 0x59c4b0868314d6 0x1f9c0ba87d90a4e) (w 0x17f43f885f1192e 0x1ac3bf845f0c36 0x9dc0bb817903de 0x1fb465087e1154a)) (q (w 0x1884352874f0f7a 0x1dfc552827708be 0x5dc0bc81ef00d6 0x5d63a787bd0fda) (w 0x26162ec85df15e1 0x17e422087390edd 0x15841fc868301ce 0x1ce629381670ac6))) (q (q (w 0x5d63f6898502e9 0x2612535c57d16dd 0x7644c649858fda 0xe8c2be85ff1432) (w 0x26342d487e0931b 0x5e422f861b0be2 0xa8413b817d0fce 0x12ec1e547e18fda)) (q (w 0x16243ec837508ba 0x26143f087dd000a 0x1ac3bf81750faa 0x5e455281ef00c2) (w 0x1d3c3de817d02ee 0x5e44a441758fda 0x1d3e0ba87c502f6 0xbc23bfc0f31159)))) (q (q (q (w 0x12dc61647bd83c2 0xcbc55d47dd88e2 0x1f543a787f117da 0x1f1464981750f8a) (w 0x5d60bd817902ea 0x19d20bcc5fd13d1 0x15f45a147c58622 0x1a5c3a787f08fc3)) (q (w 0x147c348417582ea 0x1f9e25d84ac8e9f 0x2c7a3f6c4bb0961 0xe142484985839a) (w 0x2a963018c6c931b 0x2aee0e983a70b71 0x10b2578c4c511c1 0x37c3e0442d8bfa))) (q (q (w 0x13ac4f24b6f82ea 0xe442ef867497db 0x13ac09a8039081e 0xe623f8375090e) (w 0x1e72207c2e90c89 0xc4418c86730a32 0x325e319849098db 0x31b60ba8c6d0f81)) (q (w 0x18ba64dc4290ae9 0x5ec2358c9f8c9a 0xfe427d4ca182fa 0x264e29389929947) (w 0x118c652c4c114ed 0x31b2653cb6f0fa2 0x329c317864b0d4a 0xadc5b787d102fa))))))) (q (q (q (q (q (q (w 0x5d43e0817b02ee 0x31b61a3815082fb 0x264c0bec17d0fb1 0x116c26085748fb3) (w 0x105c312896c994f 0x1d1437e8ca981ce 0x59c2b18ca307f2 0x1f2429380d71942)) (q (w 0x5d43e08b6f0fca 0x272a0bec17d0fb2 0x10ec2b147c9854e 0x1e7428c837a8fb3) (w 0x194c15b80d70622 0x5dc0bd817d0fe2 0x5d43e08b6f0fa2 0x128c51c88f482ef))) (q (q (w 0xb8416d80e90c72 0x59c1b0417b8a4e 0xdee2be88ee82fb 0x18823f2c0df0fa1) (w 0x29da3f8c5e508aa 0x1f92477c471096a 0x1f040bb87d5096e 0x2dbc3e847e582ea)) (q (w 0x5de0bb87d508e2 0x1f9406b89190f39 0x1f440ba87c102ee 0xdac2bd417596de) (w 0x5e634b817882ef 0x21522bdc4b713ad 0x1a7c460479d85ca 0x1f462df8a688f83)))) (q (q (q (w 0x2dc23eac5bf14c1 0x101c26e47e58b7e 0x230634b8c6a89bb 0x30aa01ac4b70069) (w 0x13043d449d78b92 0x2dbe2df8b508f53 0x1e2a5b8c6531729 0x58c1e7478b8d3e)) (q (w 0x2a762e08a9c972b 0x29625f2c9c717c9 0x1a545b84a598d4a 0x25f61fc897c96e3) (w 0x30ae2e185c51115 0x31ae40580790f31 0x3286405807310b5 0x32ae27684f107bd))) (q (q (w 0x2b9a4bdc57912f5 0x316a573c17501aa 0x18cc61a4c5b8a26 0x1464339867716d6) (w 0x7c5934c358652 0xeec30f8607164f 0xec20681af03fe 0x123424882bf045a)) (q (w 0x195c32a817f0492 0x19dc2eb86330c6a 0x1464194891316d6 0x32be2df897a995b) (w 0xbdc05d8b4d12bd 0xb3c0f682b704aa 0x5d40dd829512ee 0x7b411982b692bf))))) (q (q (q (q (w 0x940dd829512be 0x17ea4afc2c7000e 0x1940f74cb18ed6 0x5d45e34cb3837a) (w 0x32d634c895a978f 0x188265bc69f1829 0x4d265cc5e7051a 0x244a65dc03702da)) (q (w 0x19da65ec6550a0e 0xbe41654cbf881a 0x25d42d44cc185ee 0x95612b825512eb) (w 0x18f2397c88f0e5d 0xc9c33b4cc38ca6 0x13042b54cc58bce 0x2ec5944cc788b6))) (q (q (w 0x127a664c1750222 0x17144064ccb81da 0x3b41ca895c999b 0x25760ba88ad093a) (w 0x333e37f87510a61 0xb3a668c3b30919 0x65a669c0f5053a 0x3cc08e4cd58462)) (q (w 0x161411c85dc99af 0x336e3148cd98b12 0x6c00a801f0ef5 0x326c2b74cdd8f2e) (w 0x337e34a895a9937 0x15c2670c5130ce9 0x31c2671c4550a22 0x134c3934c71896a)))) (q (q (q (w 0x47e150811e89a7 0x12c2393c163176d 0x287202ac05100aa 0x14ac3414a1d8746) (w 0x22e43424bb78c9a 0x339e391839a99cb 0x115e22b844b0029 0x1242674c699161d)) (q (w 0xfe42b04ceb8c6e 0x5d44d943f98ac6 0x28ae0ba8a2a9367 0x212a548c1751521) (w 0x5d4354484b82ea 0x3e0ba800e8d53 0x2a32356c1750d59 0x5d435b4a8d82ea))) (q (q (w 0x26ae0ba89aa8d6f 0x1bc235ac1750d69 0x5d437946f182ea 0x1bb60ba86ec8de7) (w 0x1ba2359c1750d65 0x5d410e46e982ea 0x2a7e0ba8a9e843b 0x242a56ec17515b9)) (q (w 0x5d459f490b82ea 0x2cce0ba8b32967f 0x2d9a565c1751595 0x5d45664b6782ea) (w 0x1b760ba86dc959b 0x2c92594c1751651 0x5d454d4b2582ea 0x2ebe0ba8bae9537)))))) (q (q (q (q (q (w 0x276a551c1751545 0x5d406949db82ea 0x5d6350840e81a7 0x33b635a86e50389) (w 0x33be41885bf1065 0x328c3a4c7010e91 0x21cc624887499e3 0x33ce35a86f09893)) (q (w 0x33d658d827f1215 0x91c30d84370161 0x183430d40b18bce 0x161c1ff85dc848f) (w 0x33de0c5857912f6 0x33e6124823f0c35 0x1aee03686a90d75 0x6560ca86b50db1))) (q (q (w 0x33ee37686e10385 0x7c00a801b0eed 0x114430b4cfd910a 0xcc45994cff8bca) (w 0x16a2680c35b06c2 0x12b2681c2cf0c56 0x1882682c47901fe 0x4f409a4d078bbe)) (q (w 0x102c65f413d8266 0x83c0198208997f 0x342e31a866e9a13 0x37c686c0d70f55) (w 0x26de0c089b69a1f 0x13940914d118b76 0xac0ca4d138192 0xb944da4195856e)))) (q (q (q (w 0x149429087289a2b 0x346612b85f89a2f 0x314268dc3430d25 0x13ac33b4d1d852a) (w 0x17446294d1f8ba2 0x174c4794c538baa 0x1c7c1cd48f38baa 0x6ec4bb4d218e52)) (q (w 0x34960dd8cd69a47 0x16ea693c68105a1 0x1adc6734d298726 0xb8c1c989d899cf) (w 0x1eda695c5bd13b3 0x267441b4d2d9876 0x16d40d981d10726 0x17545a188790b6e))) (q (q (w 0x6ac2c84d2f8ba6 0x174411181ab8b26 0x3d424f4d318baa 0x34d627585649a67) (w 0x221435384610c2d 0x17542e885d30156 0x175c231863c9a6f 0xe8c43c4d398baa)) (q (w 0x118435286169a77 0xa442e885d31a7b 0x1ce269fc2290446 0x25b431288af0672) (w 0xe8c1c988790a4e 0x221404f859b1146 0x8a411182911a7e 0x174c2eb89dc8e73))))) (q (q (q (q (w 0x20841508d3893bb 0x54c0b581229a73 0x174c2da4d3f82a2 0x59c4b84d418baa) (w 0x35026a1c88504ee 0x62c69c47398e72 0x314c44785c503da 0x277424e846510d6)) (q (w 0x6cc1c98d37113e 0x34ec2e985d50b6e 0x1ce42db88f303b6 0x9dc2ea85d31a82) (w 0x8a411182911012 0x223c48085928e73 0x17542e8822b0452 0x24060b3835e91e7))) (q (q (w 0x27760798abf13a5 0xc4418c8ce10f6d 0x31c255fc5d706b2 0x34bc39c4c7188e2) (w 0x5a414787968e73 0xa3c0b187969a5f 0xcdc69cc35f1a6f 0x34dc1b04d3b84ee)) (q (w 0x221427589929a6f 0xc643db8ce10cea 0x338618885d10bae 0xc4415f81ff0585) (w 0x290652084909a83 0x175c18883191a59 0x2fb433a4d2d8ba2 0x351e06f886a9a8b)))) (q (q (w 0xad42c44d499a5a 0x1ce444b85790b7e 0x144c35286769a97 0x1e5c21d896e9a9b) (w 0x17442e9828f0c2e 0xcdc56088a29a9f 0x175c29e86929583 0x18ec3f34d518ba6)) (w 0x20dc082853f05c6 0x22146a888a3189e 0xd641b0832f02ce 0x3f3c2771a92))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(3,1491011),(5,14563614787),(7,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,515044718053547161499015979150),(26,125908511531215),(27,125355601207437),(28,75565132589844066395136082),(35,14508290530588405591506951),(42,999917878961578119),(63,74961370777932934717407352),(70,53332622876701),(78,67102983767830900373586054),(81,151043193563002863555249766407),(85,1121527164602957921),(88,62871780364735886086250632),(97,1153051260871901359),(99,1062976519612530863),(101,468430992873914404),(105,1842018981268332550),(114,1053966022494265479),(115,572024229395554336),(142,423386197419933718),(143,103366375415977),(158,1004423675800428684),(165,137454793007324),(186,16711606441),(187,213861857525859),(188,17114652862),(189,571985728915503451014106456151),(190,6510051376),(201,10773132750418941878276),(202,2028404386586195586886435954900998),(203,10773348927599370608644),(213,8707894651362471149736),(214,6715317457704702353462),(215,1026915284316102788),(216,1026919682631049348),(225,10846928735012546469894),(226,10847144907794660253702),(227,10847144912193109417990),(237,819750800968704134),(238,1035927981531660455),(239,1035923583082487942),(242,981902380337037398),(270,1806001728584532012),(289,1153022671824756909),(291,76775497444674020832575662),(295,6936768500367971557521),(298,3837386668333064380454),(301,30239925592079),(303,96113661366432238636785710),(312,123709555384516),(335,15089697890763104739346),(341,6510313552),(348,140204444467390),(356,1837529677708247086),(389,69823015346208),(390,124258908332187),(417,9408893424920318804130),(433,80273342496835),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(445,1040457422433869993),(446,1459221259950268420),(456,1026937276964839556),(460,1468220762757849094),(461,1468229558850871302),(469,8302034753247350726816),(471,1035945575865442438),(475,9194176534),(487,34087612186641),(490,17114562748),(493,981901280825409620),(495,15053020595190753755202),(497,923326993851793540),(500,932334193106534532),(503,986377388634980484),(505,119860593524899),(508,53332622811168),(519,140754199961769),(528,69824827482127),(530,968383332164452484),(531,9445804942310728138925),(534,140204444541154),(547,1071978770998018193),(555,8634089656273022886021),(567,14351972260597132320786),(574,981902380739747986),(576,74961075454361527884324984),(604,69827176546359),(606,16711950551),(617,14757823148216879308818),(621,3837386693622704234528),(622,1153040266158547149),(625,122602056810525),(627,53330475188253),(665,968391024383344672),(697,1153045214564909216),(701,125908847091925),(703,17114800353),(705,58830852235300),(727,125906363785385),(728,8412508017467434606692),(729,140754199961781),(750,200118431744044),(756,140753461969069),(764,1648378493358686254),(765,1648386740299874350),(774,1144045712428351662),(800,105009870503965),(803,140204444418232),(808,1819523526945357882),(813,8302034753247350358161),(817,14227832899),(852,1751936540138848260),(853,6509740040),(854,1769950938648330244),(855,1819515279198765102),(856,1121500773102297238),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(860,945855437886111891),(861,19948751844240868136501252),(863,3285257),(864,463926292258414633),(866,3350799),(867,140203236311206),(868,17114243245),(869,68916594074378699415814276),(872,3350811),(874,3252517),(875,3285285),(877,3350821),(878,25389877416327517659250692),(880,3252519),(881,9408965480865357799581),(883,3350823),(884,1769972931565568044),(885,14646976032994075500562),(886,1783483730447679532),(887,14757656497436332810258),(888,1819512527466643500),(889,1842030525603495980),(892,14499402080404399087634),(893,14905230450026009223186),(894,14352044320389790793794),(895,14499618272979467206722),(896,14794766178158820032578),(898,69826370846779),(900,3350845),(902,468429889805295621),(903,3350847),(904,129202415255684),(906,140203236540582),(907,614087176374680818892150145181),(908,69822209974304),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,4026900497),(916,14610298737421724516418),(917,15052948535398095282194),(918,14499546213186808733714),(919,1026940575633997924),(923,140754602959055),(924,15772475569),(925,4021795574921199894572),(926,30239321489415),(927,1801509128435875898),(928,1148546562739576994),(929,12684083232),(931,130857722839185),(932,12876304794493026664514),(933,105011884277854),(935,1153061708312854623),(938,80273342496875),(940,756685010740740136),(941,1026900988382969956),(942,954843394345042004),(944,1143994578694602878),(946,108312969494662),(950,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(955,1008886589873487968),(956,810728206269186100),(957,657604719426961424),(959,51682885673015),(960,70730683699002957085638806),(965,1148541614534860962),(974,100617462030469),(980,123709353640070),(990,136351858475049),(992,1148541614803321039),(994,137454792966205),(996,9224227824150620070045),(997,3984965149812410720297),(999,3837377668281373466665),(1000,544992186539229222),(1002,544996034964398118),(1004,114905475432480),(1006,15369691349),(1008,130857387729111),(1010,544992186538844167),(1011,1058464121811681333),(1013,140752857825467),(1014,1013431976379072662),(1016,140752589529264),(1021,8412544059460740776073),(1033,1117012568181407864),(1043,77380661366800326631866544),(1044,1031448024222597253),(1055,9408893443614701092999),(1057,1031425481885687955),(1059,29140279623709),(1061,17282012711237326575327518455906025508),(1063,1153061708178972848),(1066,828762948898201733),(1067,522466313918402277334697787524),(1069,1116972980930379896),(1071,9445746397716005191887),(1107,828761848849604741),(1108,855785096552554646),(1109,846777897163497605),(1110,51682885672982),(1111,69825297276990),(1112,1148536666665402575),(1113,125909249400996),(1114,130857387319462),(1115,1153061708313116883),(1116,67624126308374),(1117,1013432525396541492),(1118,51682885394454),(1119,138003475005653),(1120,140203101954205),(1121,34088551882774),(1122,140754603049180),(1123,846776247694729353),(1124,846764701413171340),(1125,123709488226454),(1126,118761551708293),(1127,140204444582108),(1128,130304208306228),(1129,130306355789908),(1130,495453140528439366),(1131,977380083239649332),(1132,12950091770787864870978),(1133,136349911810133),(1134,140202833838268),(1135,77380661348778229326250146),(1136,17114800344),(1137,7932847631706153353351),(1138,1148519072331514006),(1139,1148519072331612310),(1140,15369781444),(1141,15369781461),(1142,1040455772025577641),(1143,15101255893),(1144,1040450275608510614),(1145,129204764352612),(1146,572017632124526614),(1147,99517749035165),(1148,1013428677710069965),(1149,140754603049148),(1150,1148519072331636886),(1151,122060287959175),(1152,6510067760),(1153,69827176415287),(1154,8412724170455587283040),(1155,140752858087612),(1156,8744810635517391839394),(1157,262470492037476332793191841836),(1158,9408915966558156980386),(1159,7932928714643804070023),(1160,103366442524819),(1161,1153058958325751965),(1162,1117014217448464504),(1163,117658213859413),(1164,118761551708317),(1165,544994935452770371),(1166,140752253984956),(1167,140751247212701),(1168,118761551667357),(1169,572010484829126688),(1170,101167352160413),(1171,7010591510958125162646),(1172,8117526766917590098084),(1173,8449599694787602456745),(1174,17114800312),(1175,140754199945385),(1176,101166412488840),(1177,69825498669118),(1178,140753462141136),(1179,1148544913740587177),(1180,999920078253867162),(1181,9445746397715736690893),(1182,77077654891907956163715217),(1183,1153058958661296285),(1184,140751448416425),(1185,572008835561537558),(1186,105007051751446),(1187,9408852908469007302810),(1188,69822679760934),(1189,9371954918370892693659),(1190,125909249728676),(1191,1017933926738911410),(1192,118761014722696),(1193,274854729019115366590001463342),(1194,743151116342337574),(1195,69825297047590),(1196,16711852216),(1197,140754603065566),(1198,144296839291692997547935750815164783443972),(1199,2150192940648704088677855290228745),(1200,1053946228801650850),(1201,117112082825309),(1202,391851654179504150),(1203,32989040255012),(1204,262473514794756239832709087236),(1205,101167352160420),(1206,572010484829143110),(1207,53332488618001),(1208,69822679744544),(1209,14698602653),(1210,4058752127206357917734),(1211,34088551882790),(1212,1053946228331790493),(1213,3837386693623106936873),(1214,468429892288651341),(1215,8633904989444968300694),(1216,1126024165750956215),(1217,8707894651356564856914),(1218,127006881996969),(1219,3837377660034230853670),(1220,121502545199136),(1221,69822679785510),(1222,125908847075538),(1223,47834460635158),(1224,17181909217),(1225,69825498677335),(1226,17181909205),(1227,833265998501306502),(1228,1148555905367113890),(1229,572010485164728352),(1230,47833453879334),(1231,1067457027616506011),(1232,572010484829044791),(1233,11878760480),(1234,10133700616),(1235,12080873557),(1236,114905475416096),(1237,1787965337157812228),(1238,8191210155471317213334),(1239,572010484829167686),(1240,22542136033297),(1241,38387896255756103330676780),(1242,846777897297813668),(1243,8634116660276118233255),(1244,105011884277870),(1245,1153061707843215536),(1246,14430150789),(1247,8633927506343123763357),(1248,7674624745369370738828),(1249,9224371956933029675165),(1250,7674638254518985392264),(1251,101167217918125),(1252,6510329936),(1253,9224227824150620029085),(1254,69825297104947),(1255,572008833883758630),(1256,436895898602676292),(1257,47834259308599),(1258,436900846605959197),(1259,15053034108739421585474),(1260,60151070112832410555760727),(1261,2150190453584475243968700463759364),(1262,47833453936695),(1263,47834460635191),(1264,140203706245310),(1265,140202497974429),(1266,108308070047826),(1267,414377900465856589),(1268,140754603065534),(1269,9371909852130196578344),(1270,1126024165952250003),(1271,945853788819996819),(1272,945856537599066259),(1273,959367336481177747),(1274,83018967040070),(1275,8523595835),(1276,136905171271856),(1277,990912327162527901),(1278,2040024),(1279,1013431976379195542),(1280,8449455565305607004329),(1281,32988100558865),(1282,1058463574404776087),(1283,8302025743849005645984),(1284,118761685950660),(1285,486445941139071012),(1286,140753461944496),(1287,4058752127208035762198),(1288,100066027806774),(1289,7674638264415596716168),(1290,1013428126947508360),(1291,16711950520),(1292,127008962560166),(1293,8302007728900404797638),(1294,1040455223679320279),(1295,9408893441962749108386),(1296,71335257424377204454998173),(1297,1153061709118447806),(1298,932341890627543180),(1299,896317493198864519),(1300,127008492937429),(1301,314470321470415540720478142508),(1302,3837386685926659637270),(1303,1071983720276615343),(1304,995397782700515474),(1305,9445746396616225038496),(1306,1153045214162165920),(1307,1153045214162182304),(1308,1040455769877504071),(1309,8781474434586324025489),(1310,1040432681274720431),(1311,8707854109071897624645),(1312,66498779337593108009074724),(1313,846777897163235461),(1314,131400163344478),(1315,140754267447484),(1316,1153061708313157822),(1317,1022420481855627428),(1318,1031432079156879524),(1319,140753462108336),(1320,9408852906269715513494),(1321,6789226075723526119559),(1322,8191210148874247389329),(1323,936845490254913671),(1324,8412728725739442585776),(1325,1076461478293684399),(1326,633902377769042641351234461858),(1327,828762948898250902),(1328,495453140528439334),(1329,9408852906269715611798),(1330,828762948696850495),(1331,8117414159882596360325),(1332,468430992873930790),(1333,140203236565207),(1334,1116971880478548009),(1335,77380661366799225509478562),(1336,77379886572015236742086818),(1337,123709555261576),(1338,4361173682034490242070852326752391),(1339,123709555384530),(1340,15369781453),(1341,130857387729094),(1342,9445881505702812680354),(1343,136903694672041),(1344,120960574963781),(1345,69825297080375),(1346,14430150852),(1347,140754603065559),(1348,1747442840008957956),(1349,968378385771675814),(1350,262468981064678267941168398340),(1351,743151119899574340),(1352,2150190453584585897409895756611588),(1353,140754602934462),(1354,752158315597078564),(1355,752191854459879465),(1356,103366643876021),(1357,1787965339640979460),(1358,495452590638030889),(1359,25994340335139282386731012),(1360,4685936918815998386255),(1361,2150190453584733520903729460592644),(1362,140754602811568),(1363,1040450275608494216),(1364,999919528296767638),(1365,118209647976595),(1366,743153319124181060),(1367,572024229395554366),(1368,34088551628819),(1369,4161200147),(1370,53332421550148),(1371,572010485097168925),(1372,572010485097603104),(1373,127008760995975),(1374,34088820146205),(1375,8707921672402559737904),(1376,75566645434557531848958007),(1377,131404458352762),(1378,468400752277372945),(1379,127008023109777),(1380,140752253845691),(1381,32038784983802034472189980),(1382,25389877416327517323706372),(1383,129757741736132),(1384,127008023158934),(1385,120960709206226),(1386,14430150813),(1387,2040023),(1388,995412625301143568),(1389,3837386691973973729321),(1390,2576128491365168170659189658861612),(1391,1153058959466799292),(1392,118761551708365),(1393,1117015317564457080),(1394,136354073288824),(1395,222655534047238),(1396,69822679752751),(1397,247725470047715335),(1398,1144034165945630846),(1399,7674638256169058181253),(1400,17114800341),(1401,972895731106373767),(1402,14765711573),(1403,855787295844221085),(1404,441397847553171511),(1405,77380403022294808200978552),(1406,1117010915222388856),(1407,69827176046639),(1408,6174711875),(1409,69825296998447),(1410,8523702334),(1411,50583642480708),(1412,1116996073828974756),(1413,70730204196258027511496836),(1414,9445804952206936891567),(1415,140754602934455),(1416,17114579127),(1417,14430150749),(1418,4021795574921199894577),(1419,110621398422651286210592814),(1420,486445941138989061),(1421,32039854998555396720312336),(1422,3837377684776262672452),(1423,127006881996966),(1424,77380476881317701491212450),(1425,200118431744049),(1426,4021732513529488326700),(1427,8634058124478226407589),(1428,378344154771636230),(1429,122060220833942),(1430,8523702366),(1431,17114710238),(1432,468396903785103365),(1433,1819512527466668073),(1434,1116992224665829533),(1435,1116992224665772069),(1436,127008761110703),(1437,17114579134),(1438,15504023765),(1439,262462330902642123870004674578),(1440,131404324577447),(1441,130857387704535),(1442,468430990793400358),(1443,30239858483222),(1444,1824002384541089808),(1445,122408425186410819356295234),(1446,468430992672219143),(1447,468430992873758767),(1448,486445941273698340),(1449,3837386691975785865248),(1450,1837514832556367876),(1451,184724061036560),(1452,1459212464192790532),(1453,1153061707843240112),(1454,486445941273698372),(1455,4021809092317285990444),(1456,119688342092277903713206338),(1457,468429892825489444),(1458,15503843494),(1459,262471399174571914231451533316),(1460,1153042463033950365),(1461,1153042463503851684),(1462,4021809092317285990449),(1463,544994935452770340),(1464,140204444328124),(1465,1004420928631717972),(1466,15369781412),(1467,131400163115070),(1468,69822679760918),(1469,136902956458141),(1470,1148536114828992690),(1471,140204444582076),(1472,436895898266763281),(1473,103366442524835),(1474,8523395679381877997718),(1475,968375087236792486),(1476,118761685926095),(1477,69822679785494),(1478,8523413684433464918150),(1479,15436906723),(1480,118761216065669),(1481,8412688191693260423366),(1482,4161085457),(1483,1787957642321526821),(1484,77380661366799227187118225),(1485,140754602860749),(1486,936844940499099788),(1487,140754603163823),(1488,70728949664524332602507421),(1489,6493974569610130817159),(1490,16711606453),(1491,1468220762757849127),(1492,2040021),(1493,999917328870326407),(1494,56628540227631),(1495,17614360195764928077450771906454241284),(1496,468430992672694351),(1497,1765480330611507246),(1498,7674638256168252850309),(1499,69826371084375),(1500,7010591510958326538409),(1501,10773389459995748507652),(1502,8302025742196852195493),(1503,140754267447516),(1504,1153047412648550576),(1505,8634058124478226169896),(1506,1067410293204492356),(1507,30225949706249592599789572),(1508,120960977641668),(1509,125909249466541),(1510,129757876101284),(1511,129757876101316),(1512,6457112614906776092808),(1513,824251100920053800),(1514,972895731307823254),(1515,2039992),(1516,1121527164602982497),(1517,2211040168855196347782115659120706),(1518,34088417493021),(1519,16711868600),(1520,5192928278685214803058177340702882),(1521,1031448024491663570),(1522,68010194880083211127767208),(1523,1153051262080164028),(1524,7969961830873688367239),(1525,1153045214564901024),(1526,121509256011858),(1527,5839020087),(1528,5839020041),(1529,1148518522240155798),(1530,130857387614374),(1531,14227628085),(1532,463901001544704022),(1533,8707894651363075236021),(1534,123705863348291),(1535,130857387704527),(1536,66498779337639293068157062),(1537,12818284592),(1538,572010484829167645),(1539,1153061707239112879),(1540,1153045214564942039),(1541,633896635371588642837273788573),(1542,120960776315013),(1543,4161241117),(1544,1040432680737775752),(1545,125909182677180),(1546,9445746397716004733073),(1547,1013431976714305681),(1548,8818579613909079687364),(1549,544991084745760809),(1550,1153061709118496990),(1551,69825498636355),(1552,15101255815),(1553,17114636508),(1554,5839020054),(1555,1153061707440578750),(1556,8302025743848535875744),(1557,1035953266741813289),(1558,125908578640082),(1559,77380476890348543265939637),(1560,69824827285557),(1561,1153045214564941984),(1562,1153047412983898269),(1563,1153061708313141438),(1564,140754602811582),(1565,1126029663510429853),(1566,1013431976714764448),(1567,1153051260939018415),(1568,9445746396616225063007),(1569,140204511600830),(1570,1153061707440365725),(1571,9445746396616225063119),(1572,7896165820435117408342),(1573,7563957791726800871560),(1574,2089135),(1575,69823015346224),(1576,47832917008434),(1577,15772459221),(1578,1648386740299874343),(1579,1153052360450580625),(1580,69826371108919),(1581,1153047413789204637),(1582,14430150861),(1583,1153061707238989887),(1584,8191322758109539254407),(1585,468430992605634627),(1586,118761685901447),(1587,120960776315027),(1588,125908847100117),(1589,1116968032187777040),(1590,8191178623676855795854),(1591,1148519072331612326),(1592,123709488275652),(1593,140203572076757),(1594,8523224525002509721750),(1595,12819243068),(1596,1022418282765140118),(1597,9224434989726633181252),(1598,140754200305877),(1599,71335072983966311997833381),(1600,1121522216062058664),(1601,727940178971584252433408524294),(1602,423386197889835030),(1603,51682885484599),(1604,77380476881336393859973282),(1605,391858251249369095),(1606,1468229559052197894),(1607,572010484828921878),(1608,122601385639958),(1609,47832447205414),(1610,572010484829167638),(1611,138003474981060),(1612,1067410293070250020),(1613,9445746396616225054880),(1614,127008962699430),(1615,572011034853392434),(1616,9150242661430939549736),(1617,12839352759550854438940),(1618,15101239506),(1619,1153045214430666912),(1620,4685909891720273322016),(1621,123314344747336099095494722),(1622,1153046863228084381),(1623,4464575992129231691817),(1624,1783494729120989230),(1625,468430988847120391),(1626,140203706294494),(1627,9408852909568585629841),(1628,140751448416401),(1629,68917073743762315646640285),(1630,140752186679453),(1631,140751247286460),(1632,33539064520742),(1633,140202900865202),(1634,140752253788333),(1635,1153045214564942037),(1636,3099395315890183536646),(1637,51682885648403),(1638,9371702663459204046949),(1639,311992929976338370547801489474),(1640,990909030104359109),(1641,47832447107091),(1642,10773348927599706152964),(1643,51682885427238),(1644,13429698115553714602052),(1645,13429698115552707969092),(1646,981897982155816976),(1647,140204444598494),(1648,1058415737259401269),(1649,9445746397714998100125),(1650,572017629976780822),(1651,30830486412040401280090116),(1652,140202833854647),(1653,124809335447748),(1654,252559716987521837668862312452),(1655,8486529194685113376822),(1656,2150165702038314504837535380291612),(1657,262463237744553761983627837444),(1658,2150158271677774314969489413120046),(1659,110016086971624876998492201),(1660,130855843766437),(1661,262460819745340580137078677510),(1662,1008926177124515936),(1663,17181819085),(1664,14905446626106859135008),(1665,4058752127205888016406),(1666,999917878961954963),(1667,140752857989296),(1668,828759099802173573),(1669,140753327849651),(1670,116558702215221),(1671,14228357173),(1672,71939720383737310022566057),(1673,116010960257179),(1674,846777347407683748),(1675,119687567288493311217205314),(1676,1648378493358686257),(1677,631424986680973997978596769954),(1678,47832917008437),(1679,140753260478557),(1680,262474119257666047147430658054),(1681,463904850171043881),(1682,463922444504588329),(1683,4685972946511357853718),(1684,130857387212871),(1685,4827785482278566801817606686490711),(1686,129206910951477),(1687,1058443230553317409),(1688,129207985668264),(1689,423386199232012307),(1690,121502545084448),(1691,1058443230553014320),(1692,1058443230553030704),(1693,1058443230553563191),(1694,130857723240593),(1695,549711270910478339358724333710),(1696,815249400968585277),(1697,1058469069613686839),(1698,9224434994681347743826),(1699,15772319797),(1700,15771082805),(1701,71030922594752642008195125),(1702,129757473112221),(1703,9445791408969843744860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751182,get4 s2751182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x338613b8ce11a6d 0x338445185450d25 0x33862e985d7065e 0x2afa69bcd4d0f6d) (w 0x2afe13b85d119c2 0x2afc4428d4902f9 0x1f9e13b87e710f2 0x221255fc19f0e21)) (q (w 0x1a4c13b854502fa 0x9dc60185d30bae 0xb9415082da9807 0x228c63b8c4f106e) (w 0x1f9c41082771806 0x31de24d82d09807 0x2e5c3764ce18fa2 0x8dc07982cd0662))) (q (q (w 0x22125cbc1e10b8e 0x1a4c28f85450ac6 0xcbc19b83511146 0x31421a8c5d30bae) (w 0x47c41b8d410526 0x208443c8c030622 0x11ac24e4c518fce 0xf14392851f0726)) (q (w 0x228c21d8bb10d26 0xcc419b83510de2 0xffc11e8c51065e 0x2e5c2c4858706ea) (w 0x214c2e385d30bae 0x35041498bad0af2 0x300c188811f106e 0x1ce444b88f30b7e)))) (q (q (q (w 0xd4643c87e71042 0x81452180730e21 0xc446a082a506a2 0xd463f388211806) (w 0x174c2eb832f1581 0x8dc11e85868d27 0x9dc3498d389583 0x243c55f820c972f)) (q (w 0xb7c07f82e50542 0x2e5c41b82e50542 0x2afe1a887e71042 0xb125cbc2a1170d) (w 0x20dc34983590622 0x2afc1028201172e 0x9dc3f3882106a2 0x16fc629888e8403))) (q (q (w 0xcb428c8d46840b 0x1a54337892f1042 0x8ac2eb822316fe 0x98448543518ba2) (w 0x8041a8889e8d27 0xa8450282de86a3 0x804263889e8fcf 0xc4c18b86f2940b)) (q (w 0x1f9c06f8820957f 0x20dc174886b097e 0xd444518a051a86 0x227c2628201113e) (w 0x9dc1af47e78402 0x29fc69d8836940b 0x227c1a888a30fce 0xa6454842018402))))) (q (q (q (q (w 0x117c30b4351852e 0x117c35086168fcf 0x88c14885d10ba6 0x25225cbc2010452) (w 0x1c8a5a2c1bb168a 0x164c1c84c038d6e 0x31462ea85d107ce 0x17442e98d3d1109)) (q (w 0x80411482230522 0x1f442368a909a73 0x34ee42985c712da 0x3a40808c8f106d) (w 0x34f6038809100be 0x26ac53085f50dd9 0xe5c38880b91522 0x63469d83931a7a))) (q (q (w 0x223c2bc85890312 0x214c2e38c53070e 0x27dc11482230522 0x225c40485c30a4e) (w 0x2e5c44f82010e72 0x2082548c3751a72 0x5ac06980390652 0x121c1cb87b71956)) (q (w 0x11944d78aa1180a 0x175c1ba8a9110d6 0x88c14888530b8e 0x80439c88970452) (w 0x11d44b140399a72 0x1d426487111326 0x117c1e28d3d0782 0x155c11482230522)))) (q (q (q (w 0xe469c8b970402 0xcbc69f403990f2 0x5c04888af0e23 0xe4c1d7805b12da) (w 0x21e42aa85270072 0xa441f883ed0456 0x80433c82290446 0xe669c85570e72)) (q (w 0xb8c17082a105e5 0xcdc41b810500b7 0xe40b3835f065e 0x34e45cb820104ee) (w 0x1ede07482e28073 0x258e1cb80f71459 0x185a4d7c23706c1 0x17442e9845f0d2e))) (q (q (w 0x80414880391146 0x1bb201cc2290446 0x28b60c982018daa 0x2a460dd8ce11a49) (w 0xb42502c3371409 0x31dc4e74aa18376 0x2e5e0dd8337168a 0x7f602981fd03bd)) (q (w 0x77c0ee805d17d1 0x17440fa859297d3 0x2fa263bc0390baa 0x7f41e44be9896e) (w 0x174111829108be 0x1ce401c822903be 0x59c388835e9a73 0x34e426088850aaa)))))) (q (q (q (q (q (w 0xfc41f6822b0cf2 0x5c111829104ee 0x2fa40ef805700b2 0x5e39c82290072) (w 0x175c1a586970d19 0x77400b88a30ba6 0x5e11487390072 0x13043e8839314e5)) (q (w 0xe411481fd0366 0x31dc4478739112e 0x1bcc3b841dd802e 0xbdc56082610bf6) (w 0x1e5c0b4836106be 0x107c2bc82770b8e 0x77444287d114c2 0x5c63b888f040a))) (q (q (w 0xe40d98739112e 0x20dc1498c9283bb 0x34b44108d15057a 0x21e40b383610622) (w 0x7ec0d98277096e 0x8ae01c801703ea 0x77600b828f03b9 0x158c11c84cd16bd)) (q (w 0x10ec2c485850aca 0x5a41e383c906ea 0x8a40fe88530456 0x1f441c985f30af2) (w 0x814530828f0f2e 0x31dc44780390366 0x5c39c889703ba 0x22142608a7283bb)))) (q (q (q (w 0x223c3e8839303ba 0x7f40d9801718ee 0x1ce444b82290072 0x7760fa8598802f) (w 0x7d40ee838918a1 0x170c2df8809111e 0xe439c88970ba2 0xc4469b41dd802e)) (q (w 0x9dc2e88361108e 0xaf616288208457 0x9dc1b0822b0622 0x1e5c0b181f503f6) (w 0xf12115c039051e 0x5c2c083ed8722 0xa440fe846100ba 0x77c008822307ce))) (q (q (w 0x1ce401c82290456 0x223c628859887cf 0x4400b85d107ce 0x61c39c822903be) (w 0xe40d9880903da 0x22140ee822b04ee 0x20244aa859283bb 0x9dc2ea85d111e6)) (q (w 0x8ae2c080390366 0x8ae1158c771a61 0x8ac2e18c771011 0x223a115c739112e) (w 0x353a1f3c22b1a96 0xf140ee86151a3e 0x7f418883e706ea 0x223c3e883930452))))) (q (q (q (q (w 0xe40d98739112e 0x34bc1b041fd8456 0x20240ee827703fa 0xe40d98277130e) (w 0x225c115888f0b7e 0x59c0ee41fd8e72 0x7d40fe82bc87cf 0xd820fac03903f6)) (q (w 0x9dc0fa831107ce 0x17ec340856083eb 0xbdc37987711956 0x59c1b0835f04c2) (w 0x7d440481ed0312 0x21ac13b88530b8e 0x1f44530841f002e 0x8ac44781dd0b7e))) (q (q (w 0xe40d98739112e 0x5c322889e802f 0x227a01cc03903f6 0xe601c80170d42) (w 0xa442e885d30fcd 0x1a8411180390452 0x186400bc017113e 0x1a8401cc5d10ba6)) (q (w 0x320c35a86e483bb 0x62c15b41f581da 0x36c0678bae83fb 0x8a60d987d48447) (w 0x8ae2c48bbb0b09 0x1a0a15ec29b0595 0x7ca1f3c5290be6 0x320a1f8c18904fa)))) (q (q (q (w 0x15e43f2849b01e6 0xaa407d89ee8aab 0x1622388c4750baf 0x1f420c6c18d06f2) (w 0xf7a39cc1bd072e 0x174c30d47e78a5a 0x2d9a41bc0170ba2 0x7c402480290806)) (q (w 0xa0403580a70152 0x158c3cb84cd0a52 0x20dc21d845f0aca 0x228c40488530b8e) (w 0x1a9444281670d2e 0x2d0c49188788093 0x170c30d88970876 0x17542e885d30092))) (q (q (w 0x1a5c4518809002e 0x227c352888502ce 0x23ca01cc03903ba 0x3744108b670fca) (w 0x227c42985c701be 0x2bd443584f103ba 0x2d0c44b84eb0222 0x2d9a024c5d30baa)) (q (w 0x14a426688530b8e 0x314c5ae888e814f 0x13c41fe840110d6 0x1240338063014e) (w 0x149c43c8b43112e 0x158c3cb84cd0a52 0x186c21d845f0aca 0x5c2ea85d10ba6))))))) (q (q (q (q (q (q (w 0x22140b386971146 0x34c65540a78d4a 0x814479886b1042 0x1e5c03188970b7e) (w 0x171c22f80491686 0x77444f88530baa 0x17442e980170c36 0x1334294852710f2)) (q (w 0x186c21d85650ac6 0x228c4428167014e 0x17442e986970d4a 0x174c01c8619002e) (w 0x1c1200bc0170ba2 0x12ec50340398666 0x29e0d982da8093 0x22b2054c46d1355))) (q (q (w 0x3c435b41dd8216 0xcbc348420581da 0x171e18886768807 0x15b22e8c2e51151) (w 0x10c4b245d38982 0x1b7a2eac0f3008a 0xcbc1ad47978dd2 0x1e5e3cb81c49013)) (q (w 0x1bc2410c10513fd 0x263a41bc3390666 0x1b9c0e148538fca 0x21e60d982d090d7) (w 0x654442c231056d 0x225e31185a8911f 0x258a3a7c32f0e9d 0x9842d4489f8382)))) (q (q (q (w 0x78c15b48a384b2 0x23ce14a835912ee 0x62c2bc895f03dd 0xf3e0b483ce9247) (w 0x255619781b312ed 0x257e022804f03e1 0xc6c41b49638736 0xc3a4f7c36112cb)) (q (w 0x7c08b865d0682 0x2543ac89bf045a 0x1efc15080910126 0x151467449ff802e) (w 0x29ce6018c8c940f 0x1bc25afc6991525 0x1ad412c82f7046e 0xd7c1b081f103e6))) (q (q (w 0x2eee085810d01e2 0x7b408789af032d 0xe5c25049af83e2 0x2c1a5f4c2050d6e) (w 0x1c6c1ef837d099a 0x7c4020898e960f 0x77a020c1bd072e 0xd2c0a8805704da)) (q (w 0xd620dec16d17e6 0x300e37d82fd05f2 0xddc24389d70b09 0x128420e84d50e52) (w 0x3742328bbb115a 0x300c31785cf01a2 0x11945f486b51356 0x15e402080d101ba))))) (q (q (q (q (w 0xd8417b8aca8083 0x42c1f881b706be 0x21446128bf10fa2 0x10606c804106ce) (w 0xc724ebc6a5127d 0x1ad417b8ac10e0e 0x42c3f2835f06c2 0x311444d47078af2)) (q (w 0x121a5f8c8810f66 0x1eea58ec377163a 0x2222628c7a517e6 0x1bbc3174c53943e) (w 0x17ea377c5cf0436 0x78c53087d1083e 0x1d9c3b88b2316de 0xca433b4c77969e))) (q (q (w 0x246c3d384eb0bb2 0x14ac4fb491b9602 0x172c2f986f107be 0x2c8c5b781e314c2) (w 0x2fa435a876718ee 0x2c8e39c827904fa 0x2c8c42286a51235 0x2c7406880dd01b2)) (q (w 0x2da248dc4650af2 0x16a25b4c6a50a26 0xb3c19b862b0bf6 0x2fa40dd877105a2) (w 0x13443174c7781e6 0x6f62a281bc9927 0x30cc48f85431785 0x5b43528329197a)))) (q (q (q (w 0xe5c4294bc3802e 0x33a62758bc290a7 0x2d42188091075d 0x116c26443af878a) (w 0x13e2218c3c7078a 0x314c4174d1f87ae 0x323424e4c538fb6 0x32de2a28cb69a5b)) (q (w 0x246e48d82ad0081 0x81435b895f0941 0x128420e839a92bf 0x128420e89629a5f) (w 0x2eea698c465115a 0x1ab436f81c70432 0x34c408680f103e2 0x374232895f0e46))) (q (q (w 0x2c2b64d3181a2 0x116c28f8bfd1a6f 0x2c04422849d09d6 0x34e6698846506ce) (w 0x5e269dcb690f65 0x1e943dd8d3d8696 0x220269dcd3b16d2 0x34ec41788891a7a)) (q (w 0xf640c386ed13ee 0x1274086839b03de 0x34fe06c8465115a 0x14b46a0cd190e09) (w 0x34ec6294d43906e 0x350c3764c53802e 0x1bbe2e686ee9a77 0x4340f7818718a5)))))) (q (q (q (q (q (w 0x147c3778d3b1a5e 0x1dc436f81c71a7e 0x1ab435a800f0e46 0xab423286b71356) (w 0x9f406880dd01b2 0x35043764d2f84f2 0x188c3424d3b8ed6 0x1dc41ef8d19163a)) (q (w 0x18ac58e86fe9a7f 0x193c2fc83010ed2 0x1b4437981150e0a 0x314c2958b051a7e) (w 0xd4c1aa81ef030e 0x44428f841d009e 0x3c403288ad0942 0x34406c84651a5e))) (q (q (w 0x45669c827904fa 0x116c0b8851f1a6d 0x1e9c3c4849d09d6 0x4541b38b01108a) (w 0x3642328d390502 0x2c7459141159236 0x119463185790082 0x1ca2020c0d101ba)) (q (w 0xfe42b0841709da 0xc062328563093a 0x32ac368c97d0ac9 0x1bbc18085251a2e) (w 0x3c410289ab001e 0x339a3c4c16708ca 0x1284088852500ca 0x59c2328789115a)))) (q (q (q (w 0x1e9c59b85889237 0x10448d836506d6 0x364156863f022a 0x1c5a020c0d101ba) (w 0x2e6208ac3290a26 0x5c22d85fd0d3e 0x18fc0b681149237 0x1e842c081159002)) (q (w 0x121a582c04101b2 0x1adc65583df06ee 0x128402285250a42 0x59c3c48111115a) (w 0x1043fc8807160a 0xab423280dd01a2 0xcd419b8cb08083 0x1ce45488a9d1356))) (q (q (w 0x37420e8ce68f13 0xd4c0f84a9181a2 0x1cf40dc806505a2 0x37406887891522) (w 0x11944e9841d17de 0x2a8a3c4c0f3115a 0x345c08a4aa3866a 0x15e41cb8b1d1356)) (q (w 0x11944e98bef0b02 0x34406e80f3115a 0x1e2440380d90f42 0x2fbc67341158082) (w 0x22b423289d3083a 0x10406880dd01e6 0x246c4064b05822a 0x58c19b88010f06))))) (q (q (q (q (w 0x13c08882d102ce 0x4544028b050baa 0x3cc4e987890f7e 0x2c7a020c4650082) (w 0x94c0e3411583ae 0x7ca48dc1ef03e6 0x13c0f74b0580d6 0x2c7e07880650942)) (q (w 0x2c8e33a864b0d05 0x222459bc6a518b5 0x31445f98c539126 0x230441d4c5b8542) (w 0x316c658c8310f4a 0x7c410981c698b7 0x246e48d8cd5032e 0x1ad44fb8b331775))) (q (q (w 0xd5a697c0ed01e2 0x8541098237067e 0x316a19fccd5032e 0x34bc19f81ef0366) (w 0x1c2c36c86ef0602 0x1ab435a800f1356 0x36406e810b021a 0x3cc0748041055a)) (q (w 0xd9c45680f101da 0x2f1a19fc465093a 0x1c2e076835786ca 0xbe438285a10c5d) (w 0x36468b84f88b43 0x1bbc35487451356 0x3740688465001e 0x133415680f301e2)))) (q (q (q (w 0x193c2d0835a98b7 0x335459981ef0666 0x13c42d0c5311776 0xcfc2668c5b079a) (w 0x3c37787510216 0x1ad436c891b08ca 0x43406886ad0dbe 0x10407980f101ba)) (q (w 0x3c43854c5b855a 0x1d4408585a08e17 0x1b6448d800f0dde 0x43435686df0d6a) (w 0x159415680f301e2 0x1c2c1e683d107ee 0x1042328c5b090e 0x42c06880dd067e))) (q (q (w 0x2ff40058c3c8b43 0x2172385c51f108a 0x13ac38585271182 0x168458088490f4e) (w 0x168606c833f0082 0x257c35b8cd5163d 0x65c58f46db8db6 0x85c37786d7001e)) (q (w 0x193c2d28684801f 0x3354599835303de 0x19fc1ac46d78db2 0x168c0cb862f046e) (w 0x1b5c0f881f31806 0x107435a8ce70db2 0xd4c36a8d3a8daf 0x258c118827919aa)))))))) (q (q (q (q (q (q (q (w 0x44436b8397163e 0x1b6c39184a1083a 0xbe43174353801e 0x193c382835b0b3e) (w 0x1b5e13e8b33106e 0x19fc377c5a30c5d 0x1b5c1af89af1806 0x43c35a8ce70db2)) (q (w 0x14c4087c35300ca 0x309436d800f0eae 0xab402080dd01a2 0x11942d084a1083a) (w 0x3c655833f099a 0x1b6c19f84a1083a 0x37406885a1184a 0x1b5e23282ad0082))) (q (q (w 0x2e5c16881b919cd 0x14c436b870b866e 0xcfc250841d099a 0x168461286db0eae) (w 0xab402080dd01a2 0x31dc673491b88ca 0x156c655873d0432 0x34436d86d71236)) (q (w 0x3094156804101ba 0x11942d084a1083a 0xf4458346d7867e 0x43a4b1c5311237) (w 0x309400784a1083a 0x258c23280dd01a2 0x1d5c250841d001e 0x3740688c250db6)))) (q (q (q (w 0x3094385400f88ca 0x43e23284a1083a 0x43c29883dd1235 0xcfc250841d001e) (w 0x168461286db0eae 0xab402080dd01a2 0xfdc1be400f88ca 0x1c6c00781670aca)) (q (w 0x3442d08c250db6 0x121c156804101ba 0x1dca007c4650dae 0x4bc08b857101ca) (w 0x33540f8410f802e 0x27fc636433f83de 0x69c08c8085045a 0x1efc161812f026a))) (q (q (w 0x2f0a2d0c0170542 0x1b5e3d088010a26 0x6a40d385a10115 0x144c19482c3026a) (w 0x20040b682a107ea 0x279c2b2408b8a3e 0x149468b85a19956 0x8144d586d70602)) (q (w 0x1fe423280f10216 0x36406880dd100e 0x75c48446d7801e 0x16e42c8859505ea) (w 0x2014317857d053e 0x1c4c1cb84d502ee 0xdf45e38b0712d2 0x1efc40387f908ca))))) (q (q (q (q (w 0xdd420e83931006 0x2e320bbc0170fee 0xfc1cb88050afa 0x200c3fc8bc7053f) (w 0xab40bb82c70726 0x2f4c0d48b3482ef 0xb42045c63f0116 0xcdc385cce50b4a)) (q (w 0x1ab467387510a62 0x1fdc14f8713883a 0x1fe40bb83d10116 0x12841c988ad1006) (w 0x34406e804108ca 0x3c36b80d90f42 0x10467484868083 0x119406c87a11002))) (q (q (w 0xfdc2b24041801e 0x1adc2d083de8117 0x59c2908111008a 0x37440387f90082) (w 0x1194250841d01a2 0x3e00786d7115a 0x2092020c5a5130d 0x27bc1af417791ce)) (q (w 0x281c412429f9666 0x310a1e8c80f1032 0x5dc41286350696 0x207c40788191a5e) (w 0x3a417980df01ba 0x12741b388ad01e6 0x168631f800f08ca 0x207c10287e707a1)))) (q (q (q (w 0x9e42bc8d3a8daf 0x20dc36b8bbb163a 0xf441f8852b0a5a 0x3c408686b51356) (w 0x207c40880d108ca 0xf4236bc78901be 0x350c1e847518a56 0x257c3b4827d1666)) (q (w 0xf7c37f872517d2 0x1d463a8881f1022 0x4443c28155182d 0x2a4469880650502) (w 0x10743a88b1d0af2 0x119428986d70942 0x204406889a70a3e 0x1b5e3c480df1032))) (q (q (w 0x1e1237dc6b50df5 0x2eec1408751982e 0x144c40f881102da 0x1ac3a847899032) (w 0x1b5c1e8816d06a6 0x1e2440c85131022 0x37c068851f134e 0x6e41cd435388ca)) (q (w 0x1c8c19b8b9705a2 0x11944e9841d01e6 0x207c40889628373 0x274c20e81b90eae) (w 0x204436b86db06a6 0x168423280d101be 0x27420dcc0dd001e 0x42c180435386ee)))))) (q (q (q (q (q (w 0x3c406e89ab103e 0x12741b388ad01da 0x1aaa180c0df08ca 0xf7c4d5820500ca) (w 0x37429085251a2e 0x2044180881f01a2 0xaaa1a9c46506a6 0x32ac24382ab87ee)) (q (w 0x3441a986db07be 0x1194408881f01ba 0x3c18085210a4a 0x1fd20dcc0df0372) (w 0x3e00781b901be 0x27a2180c6991889 0x30ca1a9c60b069a 0x116c1e045a18d3e))) (q (q (w 0xe6c2cf862e8daf 0xf5e1eb84d1176e 0x16ea36dc653177d 0x244c3d8475196ee) (w 0x1b6e32986970db6 0x16e23c4c41f1645 0x1d2c16e47e783b2 0x176455649098c96)) (q (w 0x2cc248dc67716d6 0xac0f9495f804a 0x1a6449f4963804a 0x261e329882f0f4a) (w 0x314c19486a51235 0x18ba4d7c8890f76 0x244a4e8c5cf0b9a 0xb467349e78d2e)))) (q (q (q (w 0x19341ef49ef883e 0x27fe3448687083e 0x1a1a548c09100bd 0x158a556c64f05ee) (w 0x17f453d4b07882e 0x21fc50388929663 0x177c2cb4b779062 0x21fc28987b09777)) (q (w 0x2f4e2ef85989787 0x165a1e6c3cd1a3d 0xbfc31745978cda 0xfca601c2cb17fb) (w 0x308c40d4c258a96 0x15c0ef4c3d904a 0x256c181890c80af 0x2f4c0bf824514fa))) (q (q (w 0x243600b8653148e 0x5b46194c438d2e 0x1d8e4d58762988b 0x314e0c1818105b5) (w 0x1c5262dc5fd0d19 0x287c4504c6d8afa 0x1a5c352888898ef 0x347e352881899d3)) (q (w 0x20d2697c8370e09 0x31de00b87e918ee 0x20ba698c6310b21 0x2c444074d378d4a) (w 0x3d45584d39904a 0xbc01381ee9563 0xd6a69dccd30d6e 0x2f3a093c129024e))))) (q (q (q (q (w 0x34fe40d881d11a2 0x1e02116c0170459 0x5c4bf4781802e 0x25e600b897892ff) (w 0xd0a4dfc017137d 0x5c4b04343802e 0x237e00b88de92c3 0x5252ec01714b9)) (q (w 0x5c00d4015802e 0x7e00b801e8037 0x287a41fc017107d 0x5c3a04a1f802e) (w 0x29c600b8a708e83 0x2e82590c0171641 0x5c5cc4ba1802e 0x2c2e00b8b0a9733))) (q (q (w 0x32225f0c01717c1 0x5c5374c89802e 0x302e00b8c0a94df 0x39249ec0171279) (w 0x5c51040e5802e 0x115e00b84569443 0x346a593c017164d 0x5c6884d1b802e)) (q (w 0x5e00b89b69a23 0x1de24dbc29b1805 0x10746674c03802a 0x350e19a86f09a83) (w 0xd8252dca5b1a35 0x116c2b547c58f8a 0x5400f87729a37 0xa243008a3a9a8f)))) (q (q (q (w 0x179c33a4a3b83ae 0x352e5b487a49a93 0x3536227844315d9 0x5400f801b0ee9) (w 0x17c42018ce09a9f 0x6e2201ca9d0376 0x2fa41ef41b983c2 0x121c58080d106ee)) (q (w 0x12826a8c46501ba 0x37c4124d538726 0x29360d08a4c9aab 0x300e00f801b1805) (w 0x355e0ce85e30b31 0x356600a801f0eb1 0x301a6adcb9f11bd 0x35764b08c07869a))) (q (q (w 0x47a6afc34d0459 0x37c4074d6194ba 0x3596040803c9ac7 0x44435b80450941) (w 0x11940b380d1040a 0x148429283df1acf 0x1194243802d1602 0xaae23284870556)) (q (w 0x1bb2580c2e5001d 0x18e42ca4aa39546 0xc5c3784d698586 0x3ec3ad4d6b8626) (w 0x37c40c4d6d8202 0x35c630289609adf 0x322c1e38293118d 0x10c2645c39319ce))))))) (q (q (q (q (q (q (w 0x15e43178293118e 0x13243d783291916 0x18fc232849508fe 0x288a463c393001e) (w 0x2516673804f128a 0x1e456087270ef9 0x26ac14d84311546 0x25142bc88530c5e)) (q (w 0x13544638699127e 0x3cc1c9841d199e 0x11fc329898713a6 0x1c007863f092a) (w 0xdd406880d901ba 0xaac232848706ee 0x5b435285708863 0x107466784cb1a9a))) (q (q (w 0x22243dd89d30a26 0x1c28f84311076 0x1194243837701b2 0x58c3be44318556) (w 0x6841948d688efb 0x231e5f4894490a7 0x1a5c36d890d1785 0xdd406c82ab0a3e)) (q (w 0x1eea36dc465090e 0xdd436d889310a6 0x1194218848701b2 0x1a645f04431801e) (w 0x271c3d787bb02fe 0xaac06c89250582 0x147c21882a11602 0x60c0bf82c08863)))) (q (q (q (w 0x214e1a686908db7 0x15c2486c65314b5 0x147c622494582da 0x35bc4d385130d32) (w 0xaae2188d550556 0x10c600e80130ee5 0x45c11680870ee5 0x10c409a812f0232)) (q (w 0x19dc2838cfc8863 0x180c4bc85e7123e 0x1a5c3ed87af0686 0x17545b34a238692) (w 0x359a52dc0dd0222 0x2f866558aa381ba 0x322e1558525000e 0x353634b8d5d07a9))) (q (q (w 0x1b6c4e3890d12c1 0x147c00782a1023e 0x1dca486cc8b1602 0x1e1c04080850036) (w 0x45c08d807d014a 0x351a03ec12f026a 0x277a645c7730112 0x1f1c6a64d419a82)) (q (w 0x357615584eb0a3e 0x194c15584eb13cd 0x37406888c693cf 0x1a6420e85310eae) (w 0x11943d789df01e6 0x14c632982ab099a 0x279c29884f71a81 0x1c15584cd1aba))))) (q (q (q (q (w 0x16b44404531921a 0x108c16d81b303a2 0x2114667834b083a 0x13ac4f187af09ee) (w 0x2c0415082ab099a 0x24340dc88010a62 0x13de1a18bb88847 0x1e7c34c8a5d11b9)) (q (w 0x108c58089e301b2 0x108e29882ab09d6 0x13342ad84f114b5 0x13364ef841d01e6) (w 0x133440c816d134d 0x20642d082ab1022 0xaac275851f099a 0x2b2298c4231022))) (q (q (w 0x147c588455b8126 0x108e2118531101e 0x8b2298c0630221 0x108a2d0c2870516) (w 0x25e4218442381be 0x46411644318f8e 0x25e409a812f0106 0x231e0d08d148eaf)) (q (w 0x23761a383410459 0x2492486c5791905 0x3643dd49e39602 0x20ec4f1c9e313cf) (w 0x296e2118d550846 0x36406f89af1049 0xaac27584cd090a 0xaae52d842310ba)))) (q (q (q (w 0x1582211c63513ad 0x105c65541dd83ba 0xd9c0b38aa30ac6 0xaac23281dd093a) (w 0x13362f388c483bb 0x25824d7c5f111a9 0x33fc338862104d2 0x187252dc5e508a2)) (q (w 0xc844b085a10c0a 0x17943378671080e 0x6c0104aa38ca6 0x154c667c015003e) (w 0x1a5c5518d4d0a96 0x25540bc4d418f3e 0x23f441749558d8e 0x281c4c348fd81d2))) (q (q (w 0x23f606c88ad11fa 0x60c0c082df0f8d 0xd765a7835c9abb 0x23f60ee82ab11f9) (w 0x261a6b3c5451889 0x23f41e8498781b2 0x2c044c348fd83ba 0x1dfc0ee88fd07a2)) (q (w 0x45c3bc41dd8556 0x152c2a98cfc91fb 0x35ce2a28d4c930f 0x35d618b818f056d) (w 0x18620eec0df03b9 0x35626bbc5fd0516 0x6c6a34d598036 0x59c5f085609a8f)))))) (q (q (q (q (q (w 0x36449287ba97c3 0x20ec4f188249af3 0x37c15581dd0efe 0xaae1508c7483bb) (w 0x7124f1c63911d9 0x31d66698ab104b2 0xfe4102841707bd 0x42c06e85631572)) (q (w 0x32626bdc3670a4e 0x23b43ba4d7d830e 0x36060e4822c9aff 0x360e4b088dd124d) (w 0x18626c2c6570459 0x9740e24d8791a2 0xcdc67282d10b4a 0x1b94390839a9b13))) (q (q (w 0x13c6c6c1c51b17 0x339416885a504ba 0xcdc29684650942 0x36326c7c1b903ba) (w 0x273c20f85a504ba 0x1340dc83370d12 0x7744568465093a 0x3ec08087769b1b)) (q (w 0x47c4e38d831b23 0x2c0415087db0f3a 0x360e0ee8527001e 0x13c35686df1b11) (w 0x277c55982d101ba 0x360c417833701e6 0x77429381b9108a 0x34406e86b693bf)))) (q (q (q (w 0x35fe1b98d7e9b07 0x35a26c4c8ed0f65 0xdd41bb88310342 0x4469b810e9ad3) (w 0x5b4289812f0236 0x10e41398150821f 0x322c084809b0886 0x46c08b810f0862)) (q (w 0x144c194812f026a 0x147c24a8a1102da 0x12840ee83930a4e 0x24943d9410988ca) (w 0x3ec097c2ab021f 0x360c5f4803f1afe 0x36442a80d108ca 0x215649287b08863))) (q (q (w 0x15dc2bc89251b11 0x37421883df163a 0x14ac23280d910aa 0xe4c1b381dd0a5a) (w 0x42400785af1602 0x4264ef84650942 0x352a218cd371235 0x10c448dc8310342)) (q (w 0x144c19483df1ad2 0x1c50880d91b06 0x14ac293800f01e2 0x4244ef81dd0a5a) (w 0xd6c17c86f88863 0x1b7c340867b0c5e 0x43c2aa88d50af2 0x119408580d910aa))))) (q (q (q (q (w 0x3b4580849b0372 0x10c458085af0556 0x774007810901d2 0x10c60798d8e8213) (w 0x66446e41098212 0x29822aac9611a2a 0x19ee19c867d0386 0x15e41eb8b6d0b09)) (q (w 0x215439183950e0e 0x3646c1810f0df6 0x27dc2d782ab01ba 0x1274026836701d2) (w 0x22b423280bb090e 0x1c1e2bc8b1c821f 0xf3427c8ce71236 0x1bec391874d07ae))) (q (q (w 0x20bc06e80d91b06 0x43a27cc36708ca 0x27dc00784f91602 0x2ec243849d009a) (w 0x4240ee88ad08ca 0x42424e88ad1af6 0x3542087c1dd08ca 0x21541ca8579193e)) (q (w 0x4be23285af025e 0x28441948423057d 0x3a406c812f105e 0x1054210807c825f) (w 0x135a03ec39b191a 0x1f44ae839b8cf6 0x144c6b48bc713fe 0x20bc508816d0652)))) (q (q (q (w 0x12140dc812f1602 0x1ab436f86b70e46 0x364089810d0216 0xd9c01689ab0d9e) (w 0x2ec232849d009a 0x264c0ee89f7115a 0x2ec01684850df6 0x1341b389f7001e)) (q (w 0x7744568465093a 0x4246c68109021e 0x206468f8c32801f 0x269c289816d00fb) (w 0x77429388190a3e 0x22ec03e4109801e 0xf5c4ae807d87ea 0x1d340b683cd19ce))) (q (q (w 0x360c40c86fb0e46 0x269c6bd80dd01b2 0x204424380bb09d6 0x127402689f7001e) (w 0x77408488ad08ca 0x2f840b38b06821f 0xf7a097c465093a 0x1ab436f8ce70736)) (q (w 0x7444f182e28737 0xcbc1cd8395103a 0xe4c074837713fe 0x26ac36781131b06) (w 0x121406c804d005a 0x1fd4407849d1022 0x3b423281b9021e 0x4244fb88ad001e))))))))) (q (q (q (q (q (q (q (q (w 0x1f41be411383ba 0x144c0b6871b0226 0x206401689a71b06 0x1274026810f025e) (w 0x20442328109115a 0x10c46c6400f801e 0x15c2007c0df001e 0x8b203ec6a50892)) (q (w 0x34c2084c8dd135a 0x44e5df810f8bbe 0x6cc0e885a91129 0x2232097c5cd0b96) (w 0x7760c381a10b06 0x36416183290f69 0x11942e7862f0526 0x201c40f81dd0b9a))) (q (q (w 0x3e06f800f0372 0x216a0dcc8dd1771 0x1eba0eec10101f6 0x3c435a437d81b2) (w 0x22b46bd849c8737 0x67445943cd88ca 0x10860b1811087af 0x3252211c6010b6d)) (q (w 0x2664371443181e6 0xe4c4e94485845a 0xa1c0e5820e89af 0x19542a18afa89f3) (w 0x1b3e0ac87b88cf7 0x30ca371c5431025 0xca44eb86a50cf6 0x150c03e467b82da)))) (q (q (q (w 0xa1c303861c9237 0x19ea4aec9610cda 0x152c409467b8a26 0x277e2a58690935b) (w 0x8b24f1c6a5177d 0x22cc11649ff8bda 0x9944b08a011496 0x1212106c20d0422)) (q (w 0x24c41064485937e 0x360c1ef420d8342 0x30441dc89849167 0xa8c0cc822c9263) (w 0x32aa500c2bf058a 0x374068846517d2 0x2bee218880e9497 0x1ad2043c0870079))) (q (q (w 0x1a743214b018086 0x13c2d28ce68d3b 0x25e2583c9d30d0a 0x194c3398b1d989a) (w 0x2ee6224895c96db 0x16625e3c6091969 0x26b25f0c5e10702 0xd142d049ad8aa6)) (q (w 0x2b9465083ca9823 0x78465e88ab1222 0x16843028d869917 0xc8e3e1832312f2) (w 0x327e27f850f1805 0xf7a650c5f10b75 0xe242cc4d15840a 0x289c1b741a38346))))) (q (q (q (q (w 0x34b6696855e944f 0xf126a5c34705c5 0x35a60308d518726 0x83a6bdc18f1215) (w 0x7046794d7f8772 0x32861c98ca09b0f 0xd7a6c4c6b5106d 0xcc46a14d8d84f6)) (q (w 0x278c3188b749a87 0xa9c211822c9b1f 0x364e46e82e30c72 0x17ac1c08d310cdd) (w 0x365e08b81309b2b 0x29c64c2897914e1 0x36662a585531a8d 0x1eea6cdc9790ce5))) (q (q (w 0x5fc5ba4d9d81c6 0x2ae52280aa9b3f 0x368633b85d90f95 0x348a6d1c39f0b71) (w 0x62c2c34da5866e 0x26c26d4c5791b4f 0x14e46a349b182ca 0x4402983ec9b57)) (q (w 0x272e4e5822c87db 0x20626d6c4c7105d 0x17fc30f4daf942e 0x36ce26c88129b63) (w 0x36d61c481a90b29 0x119469680d30e45 0x1e84289880081a7 0x21fa696cbc30b8a)))) (q (q (q (w 0x1f7a6dbc8010b8a 0x6143df85c516ea 0x33344494db982fe 0x182e30585b6999b) (w 0x36ee40d85c50fe9 0x2ec070804d14e5 0x11944b688ad0abe 0x20c2070c4f30a4e)) (q (w 0x18c44c14a738bbe 0x177c4838a4709d6 0xb8c0eb89ca9b7b 0x36fe22d8d069397) (w 0x20bc4198601149d 0x35de2f38d769b83 0x5e11680170c15 0x186a305c4451b61))) (q (q (w 0x141c3394db1850e 0x17f42ff8aec9b87 0x272e46e89ca9b8b 0x19dc6e3c5e70459) (w 0x19cc31886571672 0x372e1a2822c9b93 0x18626e6c5270799 0x284a6e7c5e70482)) (q (w 0x37c4114a138512 0x2ccc41b835e9ba3 0x28843188b389ba7 0x17fc5ff4dd58cea) (w 0x375e132861897ff 0xfcc3e4c7c90459 0x2c3c1a58c4d0aa6 0x19cc283891f0ca6)))))) (q (q (q (q (q (w 0x2dfc2f386a10ca6 0x376e176892c9bb3 0xae26eec5e515d9 0x37641a1851d09b2) (w 0x19cc26385e705da 0x24b44708b7f16e2 0x37c3e188250ca6 0x2d4215cc6a108fe)) (q (w 0x17046d4492d8b82 0x131c6e6881896a3 0x36a640f86a10c86 0x36ba6ecc4451805) (w 0x37c6d44daf85da 0x181453742b98572 0x377e4bc832b1b53 0x375a6f0c6070c2d))) (q (q (w 0x377c4d34dd784de 0x37344124de38f86 0x190c26388191bc6 0x36ba6f1c81f0d42) (w 0x378c6ed882515f6 0x1a3a15cc2b901be 0x29bc1a186031b66 0x23ec33985e70bca)) (q (w 0x2bee34b86530fde 0x1eba15cc2b91ba1 0x8fc2c94daf82b2 0x141c33a423f8356) (w 0x99430d4db38caa 0x378e0d98ca09bb7 0x357a4c8c6a11321 0x6cc2dd4d5f868a)))) (q (q (q (w 0x195c59c822c9bcb 0x23740a84de78c62 0x18c432580aa9bd3 0x35466a8849c8157) (w 0x311a6f5c16d0ae9 0x23743c04c478886 0x37b621e85628f03 0x27fa6f7c6b51ad5)) (q (w 0x261c58749ff8cae 0x17b446e87c8930f 0x146c33747c98cea 0x152c6ac4df18bd6) (w 0x97e12f82b69be7 0x22ea6fac0650221 0x28dc64f856f146a 0x28de1978d22946b))) (q (q (w 0x19da6fbc54b1a9d 0x27fe4bc867313fe 0x19da6fcc3030659 0x17be4bc822d0bde) (w 0x27fa6fdc1d71a95 0x2142094dfd8a26 0x17ac1c0851b08a6 0x324272847c9bff)) (q (w 0x11f61538981061e 0xaaa272c4bb1439 0x1a6439b42ab85ca 0x25ee2e0897a8e6f) (w 0x32da3f8c6a50fe1 0x6146cf498182de 0x32de3528dbe943b 0x1d02546c3691519))))) (q (q (q (q (w 0x8d459247418aa2 0x339e1b38ce6964b 0x2802551c6971545 0x1a5c6ef4a019706) (w 0x261e50389869b3f 0x25a26dfc6db12fd 0xd9c690496986ca 0x35861728d609a43)) (q (w 0x95252cccb714b1 0x170467b4255837e 0x2c614680b099ef 0x31d2484c6351211) (w 0x1a5c1914c758012 0x2ee63528bb88647 0x1c4a4d9cb2d1365 0xca4488471386ce))) (q (q (w 0x12341df84f89bbf 0x6bc5c182a3045a 0x163c60080110492 0x18d433a863b0922) (w 0xca41628519057e 0x163e61a8cac89f3 0xc8a058c44d0161 0x25e43e443238652)) (q (w 0xfb61f689968f93 0x2c824cbcba50571 0x1f7c1a68b83868a 0x36ac2b54ba58ca6) (w 0x177c6174c01988e 0x2d941f6860a985f 0x2dec67e8445073e 0x2f5c3508991197a)))) (q (q (q (w 0x2a86550888087db 0x188430b82690459 0x14e427f856a986b 0x11145e58c34995b) (w 0x6044b04c358c62 0x19dc32b8dc69b57 0x8b26e3c9790ce6 0x1f24318865707ae)) (q (w 0x38061758bd68f93 0xb8a60ccc190c2d 0x14e43714e038c6a 0x354e6a988ec8dc7) (w 0x180c5528c110d21 0x30466038dc6954b 0xa42698cd310ce9 0x182c2f48291888e))) (q (q (w 0x18c45e54e05873e 0x25843f58a47045a 0x422703c61704d2 0x52084c8dd14aa) (w 0x29ba52ac44f0886 0x1a5c3f78afb1ae2 0x2e0c0bc4afb8d92 0x35c634b865306a6)) (q (w 0x53256fcadf11f5 0x9940ed4e098236 0x32da705cb650c16 0x382c00a4e079c0e) (w 0x10c46a340118022 0x14c1e24e0d95da 0xe441cf8b651c16 0x266a008c4450022))))))) (q (q (q (q (q (q (w 0x81441d88351956 0x59c06e800701e6 0x20ec41a8dcc9c1f 0x38461db83c49b9b) (w 0x292c4e9839313ca 0x373464a88a11136 0x105422280111c1e 0x11fc5bd8cbd1c1a)) (q (w 0x59c350800708ca 0x1e9421887ba8023 0x181c11649e581b2 0x292e31886171796) (w 0x291c2ef87eb1869 0x2dec65e80111c1a 0x4635089e50652 0xcdc23f83ed1541))) (q (q (w 0x291c3f58a4a87db 0x33f422283ed0bbe 0x3cc1948b7b197a 0x36b41be88011112) (w 0xc2a008c6a10022 0x10c43e343ed82c2 0x265c00887db0fe6 0x1ac21040118572)) (q (w 0x4600889fc8843 0x9e413e8aad1595 0x265e0b3890106b6 0x2294293889d0799) (w 0x237a008c011110e 0x256c301860507e6 0x154c1f949e58d2a 0x1b2462689e5090a)))) (q (q (q (w 0x27965bd8695197a 0x25842a5851d07a9 0x1a543298a5b1ab6 0x1e7a525cc4d0d92) (w 0x27945258aa181b2 0x279600882b908fe 0xb12525c3211531 0x258411688fb0492)) (q (w 0x292c61c834d0db6 0x247c65e82f11026 0x236c194869715f6 0x464f280110572) (w 0x1fbc24289ad10a5 0x1a42429c9150c06 0x186428e826709b2 0x23045df85df14b6))) (q (q (w 0x194c52389610c0a 0x32ec5b546198d2e 0x1e824f2c5130652 0x26440084a5b81b2) (w 0x112e22585709533 0x2792556cd9d1049 0x236c15c80110d4a 0x7740a842b99532)) (q (w 0x5b446e86e30136 0x17ac15f881305e2 0x2dac33b86350352 0x87c1948913197a) (w 0x37c2898dfd1046 0x2a643f7801111b6 0x4600886a50572 0x179c6ad85531805))))) (q (q (q (q (w 0x371c5bf8b710a0e 0x2e7c06f87c3163a 0x339a15cc653134e 0x3cc4e982d1009e) (w 0x17ae558846501ba 0x355215cc2b91aa9 0x358a15cc2b90d2a 0x1a84008840f0862)) (q (w 0x28d215ccd6f0572 0x37c4d384c702da 0x20ea15cc2b90d46 0x380415c440f9af2) (w 0x1cc1b642b98022 0x2934421820d0712 0x210e06c87b2841b 0x214a4f2c2b91ba1))) (q (q (w 0xf5436486971546 0x20e42188329114a 0x443f782e511b6 0x214e4f282b9110e) (w 0xca464588ab0721 0x1a5c23f88db0992 0x83424a87ef1546 0x279415c87ef10a6)) (q (w 0x249441c40118022 0x83615c88db0862 0x25842d081c9041d 0x2292455c11f0642) (w 0x221c4298011041a 0x2802008c9e50572 0x19ec008420d92c2 0x4615c89e511b6)))) (q (q (q (w 0xaec5938db313cd 0x2f342c88bff14f2 0x226c44985df0afa 0x3c40685c30b8a) (w 0xae6008863f05e6 0x6943ac85c50eb5 0xb8c6fd81d9045a 0x4ec08b8119026e)) (q (w 0xdc1508133026a 0x13ac4c98d2c8cf7 0x494008800f0cf6 0x18fc1948b090652) (w 0x2fb46ea467b8022 0x177c2be81a70b22 0x3c6dc84650cf6 0x4431f83291612))) (q (q (w 0x200c2df88048cf7 0x170c44048539856 0x2cb41e649e59002 0x19ec4f283cd8a4e) (w 0x1ec233dc011001e 0x36dc60287a10b8a 0x379c6a24a01801e 0x2f345e585910576)) (q (w 0x1eca51ac5df0afa 0x279460287a10b86 0x119433d8a01146a 0x36e431f82f105e6) (w 0x214a33dc011001e 0x1b241a181790c32 0x19ec15c4a359b72 0xbcc178800f146a)))))) (q (q (q (q (q (w 0xae623f80110c7e 0xe4c13387b7131d 0x75c30085bb0c3e 0x155c06c8d2c8cf7) (w 0x258422d867a8f6f 0xa8442987b71b92 0x1a94008800f1b72 0x20342e1889a946b)) (q (w 0x177c22d8e06949b 0x3c6dc86a5146a 0x4431f82f105e6 0x373c33842b98572) (w 0x5e42fe83430bce 0x348251ac6530d2e 0x13406984f109da 0x1a22069c465093e))) (q (q (w 0x149c4b689cf1bc6 0x2a66656872e939f 0x29e45768db31559 0x15f40d5824517fe) (w 0x26ca556c5df179a 0x149c4b68b23083e 0x26ce33a864b08ca 0x15f45ff8a7919f9)) (q (w 0x19545ff8aec95f7 0x2c9e2ef8c7a963b 0x116c4b086050c2d 0x194c34b8619148e) (w 0x27bc5934b7b8bbe 0x3d419486890c96 0x20cc3d983371206 0x127c4b6804d180a)))) (q (q (q (w 0x260a07ac4650a4e 0x30a24f7c4eb0cce 0x42c2b04b7f8886 0x1b1c1358c8909d6) (w 0x119424f849d0726 0x307428f81791b72 0x3c42986530d2e 0x17146ac46c78022)) (q (w 0x36dc39b85370e5e 0x17f460e8cff0d8e 0x3c42986530d2e 0x171441846c78022) (w 0xcdc4e74bed8fee 0x2fb44928dba939f 0x36dc50089cf01be 0x3c42982b908ca))) (q (q (w 0x37c6dd4a018022 0x1882602c011001e 0x19ec11685e70486 0x36e46028a4b0542) (w 0x116c35288530572 0x3c3638ccd1402 0x30c45f64c058022 0x3c3638ccd180a)) (q (w 0x18046f24c298022 0x277411682d10726 0x36e43db8cc501e6 0xcdc50086a510a6) (w 0x1b1c6668c0517da 0x3c6148dbb1496 0x2ab2363c2b90022 0x15f42ef823f109e))))) (q (q (q (q (w 0x379c59347b78d8e 0x16441ba8bcb12c2 0x28062be8b390bbe 0x1b1c55686970f6d) (w 0x25846eb84228f6f 0x292e2ef857d1b7a 0x18666dc86191111 0xca45938a791639)) (q (w 0x292c27986970f76 0xdd43db8619090e 0x119423f857d0b22 0x177c008800f1b72) (w 0xfdc1ab46198d8e 0x12742af80bb009a 0xdd4621851f093e 0x308c2758487005a))) (q (q (w 0x119430c89e5149a 0x1b1c2c08011001e 0x26cc32a8afa8c33 0x166c1178245164e) (w 0xdd424384eb179a 0x1b1c2ef857d0b22 0x1e224d9c61908ca 0x1343d28d210652)) (q (w 0x2ad42788b2d093e 0x149c4b689cf01c2 0x119424384eb0b36 0x36cc57d40e1800e) (w 0xcdc09387af0652 0xdd424380e1105e 0x6ac50086190b22 0x1b1c2ef857d1366)))) (q (q (q (w 0x1194008800f1b72 0x1674069881c81c3 0x34e1b3800f083e 0x2c9a3c4c63905b9) (w 0x164c0d58375048a 0x177c48487890b22 0x20cc2e187f6848b 0x1a241978245066e)) (q (w 0x25b436382b901a6 0x149c24f80e9165a 0x186400780e113ca 0x25fa069c01108ca) (w 0x127c07482b91b72 0x3c07089e50a4e 0x34c00884650c32 0x167462c87f6848b))) (q (q (w 0x34c12280f50b86 0x2794293896d06ce 0x3c232861901c2 0x3562069c6c70022) (w 0x143c3018d4f0b86 0x116c611861709fe 0x38635285df149a 0x185c0a584ff1b89)) (q (w 0xe0422d8b7b163a 0x3842be87b70b22 0x440078db908fe 0x34c35286c70bbe) (w 0x15f463f8bcc81c3 0x554183814e81eb 0xd841168433065e 0x9a4306843706b2)))))))) (q (q (q (q (q (q (q (w 0x32dc30b82770482 0x177c6dc80f508b6 0x91618886790d4a 0x258422d8c3f196d) (w 0x1a940708dbd048a 0x119436385df01a6 0x34e008800f1b72 0x3863bf852d0bd5)) (q (w 0x1a5c0bc8d770685 0x16842138016848b 0x30741a285b50a96 0x194c34b81790bfa) (w 0x5c0c085b6802f 0x5e0698d550bfa 0x168411685e7109d 0x1a5c0bc8c4d068a))) (q (q (w 0x5c0c280d31aaa 0x109e1c9898e802f 0x7446c988ed01d2 0x9140c289368bd7) (w 0x224c2df889a848b 0x206c2df881c8c33 0x5c3dbc0df0d8f 0x220200bc011001e)) (q (w 0xcbc344484f920a 0x16ec31c85f105c6 0x127c1c980e90b72 0x2064482c52712da) (w 0x24de06f81d108ca 0x37c40789cf1031 0x5c069893708ca 0x5418384e8926f)))) (q (q (q (w 0x19ec2f2822d1176 0x18dc3bc8dc90296 0x379c07d81010c72 0x250464f8d930bd6) (w 0x37c3e1845b16ca 0x24dc35280d303a2 0x19ee19b80e08bd7 0x5c2f580df101e)) (q (w 0x4400787b70b36 0x9dc4d48620802f 0x1e8c0b085eb86c2 0x23ec19184eb0622) (w 0x209461e88190d2e 0x5c2ef858101be 0x167424e432381a6 0xc8c1e688188f6f))) (q (q (w 0x367c3d9432381be 0x4043b049379136 0xa1c6fe89a692ff 0x287419186a5196e) (w 0x103a00bc0d3002e 0xc8e17282c7048a 0x29bc21984df1a9d 0x1a5c3f18a1f1546)) (q (w 0x137c397440f8d92 0x287c5518a6f0866 0x1b2420785bf0fbe 0x2e3c30c8cc30d2e) (w 0x35c2191c2a10646 0x6142db440f8f8e 0x175467344df8302 0x3cc4e981110a4a))))) (q (q (q (q (w 0x34406e81670efe 0x222441d877f88ca 0x3c06980170646 0x5a4d9c59b0022) (w 0x26cc2fe84df1ae2 0x13cc4898d4089bf 0x244e34b865309d6 0x1dfc1fb85bf06ad)) (q (w 0x274c0888565008a 0x3c068816701e6 0x244c2328487005a 0x137c30c884f19de) (w 0x34c008800f0646 0x109c4c24323802e 0xaac07486db041a 0xd5e00b80d305ca))) (q (q (w 0xd5c1e6867b105d 0x1ec21e6c3230b36 0x16fc42a44278b7e 0x137e492884301b2) (w 0xf3400b80d305ca 0x33ba3bfc011001e 0xf34427877f0862 0xc8e008800f0646)) (q (w 0x25841948c4d13cd 0x18c45e98375164e 0x5c23281a116ea 0xf360698323143a) (w 0xf34508843106f9 0xdd42d78b270652 0x6845ba8bd30c62 0x5c06984650646)))) (q (q (q (w 0x2584564822c8647 0x1f7c2df87e2879b 0x3c1ab84de8863 0x44069801705ca) (w 0x61438a87f286af 0x135c6e044df8302 0x89c14386011a22 0x247c58e44d78b36)) (q (w 0x279c4eb83290c62 0xdbc2da47158d4a 0x20fc00f801506e6 0x307455185370a82) (w 0x137c38a86530bfa 0x19ec50847158d4a 0x2da4550467b8a26 0x135c1e6477f82fe))) (q (q (w 0x155c232867b198a 0x34c38a859b0d4a 0x5c191877f06ae 0xc042138bf088cb) (w 0xc0635285570c32 0x38429583970e25 0xc0419b88ad131e 0x3cc06c80d101ba)) (q (w 0x44007846519de 0xd5c1918557002e 0x7c00a83728023 0x291c5dc80e18036) (w 0x2dd427f850f0c62 0x440d08a1d1b1e 0x34c00b83230d4a 0x5e31886728023)))))) (q (q (q (q (q (w 0x34e10a83130329 0x22940cacba910dd 0x19c42f389ca842b 0xc8e4bc86748603) (w 0x371a1abc3131649 0x1e443d785191476 0x3234267849c88cb 0x127a26bc7210e4a)) (q (w 0x1c9426b84cf01e2 0x1c4e4c888628cf7 0x3ec3bc471590da 0x10c0e3477f8202) (w 0x140c28a8d58838f 0x215623a8918907f 0x404456c0711521 0x187a489c1d9074e))) (q (q (w 0x34f4437498f8c02 0x149c4fb8dd29367 0x20f443489b30d6a 0x17941f949cb8022) (w 0x19dc00b8dc917fe 0x24224e7c6730caa 0x9343374a3b8a4e 0x25b2525ca3b0ce6)) (q (w 0x14643ae4aa388d6 0x7400980190f3e 0x2b262f38c3a955b 0x240435a83131665) (w 0x5dc450885d06b6 0xd2c19786351476 0x1e044bc8d4882ef 0x60c0c082de95f7)))) (q (q (q (w 0x28ee51d8afa963b 0x22b60ec83a71159 0x11ac457841f0d25 0xfe424f84a311ea) (w 0x1c62349c52713ee 0x1a5c444471984f2 0x2da651e8978964f 0x20424881350c76)) (q (w 0x1ebc6c88519070e 0x1e025dcc7db0f22 0x20409a4781963a 0x51422b80ae97e3) (w 0x2540a841458236 0x13fc28783da88af 0x27cc5f88776980b 0x54421480b49853))) (q (q (w 0x9240d84c35812a 0x204a0d8c2091a12 0x8b2124c5030a2a 0x4fc663426784ce) (w 0x1454667413f994e 0x31ee28c8c3f8a06 0x14643d789930f75 0x1f6c2324c7f89d6)) (q (w 0x322e2a58c0288cb 0x16da64acb250b0d 0x18c43258e031586 0x2b0e6c985e70cea) (w 0x17c42dd88b513b1 0x18944578683065e 0x1eaa482c527120a 0x30ca4ecc50b0a26))))) (q (q (q (q (w 0x23b265dc3db0a72 0x339a684c37306de 0x179465d4d11808a 0x30143e986a51816) (w 0x5b40a24d2d82da 0xc6c37841458102 0x9c2c44d45862a 0x2b84319814a9a93)) (q (w 0x7444824ae18bca 0x16f431c82da9aab 0x22bc1c985f1065e 0x16f624f84a311ea) (w 0x33942f88d2913b9 0xcdc079887901e6 0x34a62368cec90f3 0x268408e8de311e9))) (q (q (w 0x127c19e8d289ac7 0xb1c0038c87023a 0x328447a4d2981e6 0x149c0798d629943) (w 0x35be02784a29ac7 0x366a6bbc0f7059e 0x371c3d24d798a32 0x366e0c081d1039a)) (q (w 0x331a634c4c118d1 0x354a6cec51f0a16 0x33446754d5388c6 0x29c46e38b390c6e) (w 0x1f6c3d78a718a32 0x35c6ce8cd1905e 0x192c5228d2a9b3b 0x192c3a586310c6a)))) (q (q (q (w 0x3a465084a28e97 0x1d2c33785e71b26 0x3292522c7a50f3e 0x5b46534ca18c66) (w 0x29146d6c50b1a57 0x334406b850b1b36 0x305a522cd9d01ae 0x7c1b64cd182e2)) (q (w 0xe3c1c583f30036 0x50c0ec82e08717 0x331c65387a9027e 0x50e28587a50f3e) (w 0x50a1c7c1d71b8d 0x50e06b82f31b5a 0x1ac0b189a50f01 0x14646e38465043e))) (q (q (w 0x20bc40087db0f5e 0x35c52282f30286 0x5b448d8d2c8287 0x342c5b444658022) (w 0x246c65d85e5123e 0x27640b6846505e6 0x20ac43187d30f56 0x50e06b80110286)) (q (w 0x366c2ef82870361 0xbbc28c8c0b1b8e 0x35c6aa87c70f4a 0xe6c34941b18286) (w 0xc441b0827d1666 0x1e9c63f89f7139e 0x19e43d287a102ce 0xe6e2938b2d0aae))))))) (w 0xd6a1c7c181071d 0x1a4e188846582ce 0x1d2c0bd8673065e 0x3a5c527071e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227353051177),(3,1491011),(5,14563614787),(7,66527433515093),(8,712789),(10,119860593524869),(11,140752723869884),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,515044718053547161499015979150),(26,125908511531215),(27,125355601207437),(28,8523726907),(32,274854124593148583168899940393),(35,14508290530588405591506951),(36,1013430876867526816),(42,999917878961578119),(43,1035923583082487951),(45,9150440845105727586454),(62,1013431976714690720),(63,74961370777932934717407352),(67,7231902889800170012805),(69,436899746557763616),(70,53332622876701),(78,67102983767830900373586054),(81,151043193563002863555249766407),(83,855785096552529959),(84,14647106653327127003140),(85,9261387048311526793310),(88,932340241695645832),(97,1153051260871901359),(99,1062976519612530863),(101,468430992873914404),(105,247607957310054215329660420102),(112,124809201172684),(114,123709689569415),(115,572024229395554336),(122,8707903660211597377704),(132,549700692145365843807141281937),(135,16846201028),(137,140752858087620),(138,127006882062511),(142,423386197419933718),(143,103366375415977),(147,6241632285),(151,824251651749404776),(158,1004423675800428684),(159,1153045214430666903),(161,5192910946616420659768151645798453),(162,68007870329103000978653317),(165,137454793007324),(186,16711606441),(187,22929436907273230999249751522715447627397613010948),(188,17114652862),(189,571985728915503451014106456151),(190,6510051376),(198,3837377684775725506565),(201,10773132750418941878276),(202,139654687866964),(203,10773348927599370608644),(209,129757741392005),(213,8707894651362471149736),(214,6715317457704702353462),(215,1026915284316102788),(216,42540326474691693638516175551529926709),(220,55617340012340872215863458),(222,631418941572030871145016434838),(225,10846928735012546469894),(226,10847144907794660253702),(227,10847144912193109417993),(237,819750800968704134),(238,1116993323036344440),(239,1035923583082487942),(242,981902380337037398),(250,141574580437447695475963887612291631333380),(254,454896551270432809),(256,1319612968828518444),(258,1842020080779714564),(262,828761848916811938),(266,139646433427540),(270,1806001728584532012),(273,2150190453584585946956089465880620),(276,752167665607172197),(277,722988418740655753939327975428),(278,102266259734690),(287,8707894651362471190696),(289,1153022671824756909),(290,140203236188329),(291,76775497444674020832575662),(292,1117014217918627960),(295,6936768500367971557521),(298,468430989786751023),(301,30239925592079),(303,787363113913812902760973451300),(307,860289795288826018),(312,123709555384516),(328,589326561720673479331610460328),(335,122106193731485717961637917),(341,1040432131384615062),(348,101716100571221),(350,34088820334630),(356,1837529677708247086),(384,5192915898376873201441094738616470),(389,69823015346208),(390,124258908332187),(401,9224435007324792570013),(415,722988418703555085364703068164),(417,1148522920622260386),(424,2150190453584401461496005454520324),(425,140754603008175),(427,4021732515179024228398),(430,31435871794157193961791520),(433,80273342496835),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(445,1040457422433869993),(446,123155772080213),(453,1031444175731146949),(455,9445773418211774357661),(456,1026937276964839556),(460,1468220762757849094),(461,2854809841713057928119289924602946745524174852),(469,8302034753247350726816),(471,569517103277352646072343863432),(475,9194176534),(486,9445723857174792601762),(487,53330475032593),(488,810717208602132532),(490,17114562748),(491,125909249401001),(493,981901280825409620),(495,15053020595190753755202),(497,923326993851793540),(499,572024229798355023),(500,932334193106534532),(502,572010483016982557),(503,986377388634980484),(504,468429889603969032),(505,119860593524899),(508,53332622811168),(513,42540468429248190358116312044968271913),(519,1148544910787780662),(528,2751643665),(529,127008761045158),(530,968383332164452484),(531,8412417925680926089244),(534,140204444541154),(536,1035953269560516713),(547,1071978770998018193),(549,77379554490089513927573649),(555,8191286718314249896081),(562,6510067772),(567,14351972260597132320786),(574,619038331847659695132846284983),(576,74961075454361527884324984),(578,9408654724793481052317),(604,69827176546359),(606,16711950551),(614,140754602918061),(617,14757823148216879308818),(619,551275048751903001356574278560723528859654),(621,3837386693622704234528),(622,1153040266158547149),(623,15503483006),(625,122602056810525),(626,127008694296791),(627,53330475188253),(635,631405037375556281070769217698),(636,117110337872029),(664,17593662578695),(665,968391024383344672),(682,7047480494406338158754),(685,6494042131851214160008),(697,1153045214564909216),(701,125908847091925),(703,17114800353),(705,58830852235300),(711,140751784026269),(715,8449626720783950127268),(720,102266461036706),(727,125906363785385),(728,8412508017467434606692),(729,140754199961781),(734,571983915489803958286568579094),(739,140753327849533),(744,855784546662424726),(745,8302034753247149424800),(746,47832446869511),(747,115461003124883),(750,200118431744044),(756,140753461969069),(757,9445795868583838318624),(759,77379369946068889254510749),(764,1648378493358686254),(765,1648386740299874350),(773,140752992198832),(774,1144045712428351662),(780,9371981942711529709673),(800,105009870503965),(803,140204444418232),(808,1819523526945357882),(813,8302034753247350358161),(817,14227832899),(829,67294317474597534345284946113369571394),(841,12684369982),(846,140204444491992),(852,1751936540138848260),(853,6509740040),(854,1769950938648330244),(855,1819515279198765102),(856,1121500773102297238),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(860,945855437886111891),(861,19948751844240868136501252),(863,3285257),(864,463926292258414633),(866,3350799),(867,8486529193585601749044),(868,17114243245),(869,68916594074378699415814276),(871,136349911810081),(872,31435797989182994966487072),(874,3252517),(875,123709555261636),(877,12349513891),(878,25389877416327517659250692),(880,3252519),(881,1117016417612955768),(883,3350823),(884,1769972931565568044),(885,14646976032994075500562),(886,1783483730447679532),(887,4501469469831491633191),(888,1819512527466643500),(889,1842030525603495980),(892,14499402080404399087634),(893,163425616602537183589726994436),(894,14352044320389790793794),(895,14499618272979467206722),(896,14794766178158820032578),(898,69826370846779),(899,3837386693624248025165),(900,3350845),(901,4685936904520669257750),(902,468429889805295621),(903,3350847),(904,117110270566547),(905,136903425523796),(906,116556286394452),(907,614087176374680818892150145181),(908,69822142816288),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,4026900497),(916,14610298737421724516418),(917,15052948535398095282194),(918,14499546213186808733714),(919,1026940575633997924),(923,17114603727),(924,4464575992130506661895),(925,4021795574921199894572),(926,30239321489415),(927,1801509128435875898),(928,140202162430114),(929,12684083232),(931,130857722839185),(932,12876304794493026664514),(933,5192868853330686779086281443647575),(935,1153061708312076351),(936,8523287566048020906046),(938,80273342496875),(939,8117351107838545731729),(940,756685010740740136),(941,1026900988382969956),(942,954843394345042004),(944,1143994578694602878),(945,1643850149081956356),(946,108312969494662),(950,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(955,1008886589873487968),(956,810728206269186100),(957,657604719426961424),(958,85771570913308),(959,824257697989820468),(960,1040432681274671254),(964,1022421581367271574),(965,1148541614534860962),(971,262474118076930293647676858374),(974,100617462030469),(980,123709353640070),(987,4095650118955552137298),(990,136351858475049),(992,1148541614803321039),(994,1126029663979044896),(996,69219120564584353117782173),(997,3984965149812410720297),(999,3837377668281373466665),(1000,544992186539229222),(1002,544996034964398118),(1004,114905475432480),(1006,15369691349),(1008,130857387729111),(1010,544992186538844167),(1011,1040455772025577607),(1013,140752857825467),(1014,1013431976379072662),(1016,15101173936),(1021,8412544059460740776073),(1028,12818284576),(1033,1117012568181407864),(1040,1013431976379195575),(1043,77380661366800326631866544),(1044,1031448024222597253),(1051,1819524075560099884),(1055,995412629463040040),(1057,126454307012693),(1059,29140279623709),(1061,17282012711237326575327518455906025508),(1063,8486529217774857560160),(1065,1035953269896061033),(1066,118761551274131),(1067,522466313918402277334697787524),(1069,1116972980930379896),(1071,9445746397716005191887),(1077,15089679871965743341574),(1084,127002116546615),(1090,270245118056210477),(1095,2028404386586195586889184733970438),(1099,554003234286264358),(1103,468430991934283783),(1105,468430992672546863),(1107,828761848849604741),(1108,855785096552554646),(1109,6789226077374068834440),(1110,1040432129304043655),(1111,69825297276990),(1112,1148536666665402575),(1113,32039855016569795229794310),(1114,130857387319462),(1115,1153061708313116883),(1116,67624126308374),(1117,1013432525396541492),(1118,51682885394454),(1119,138003475005653),(1120,140203101954205),(1121,34088551882774),(1122,140754603049180),(1123,1031427681043259561),(1124,846764701413171340),(1125,123709488226454),(1126,118761551708293),(1127,140204444582108),(1128,130304208306228),(1129,130306355789908),(1130,495453140528439366),(1131,977380083239649332),(1132,12950091770787864870978),(1133,136349911810133),(1134,105015642783906),(1135,9445881505701738938530),(1136,17114800344),(1137,7932847631706153353351),(1138,1148519072331514006),(1139,1148519072331612310),(1140,15369781444),(1141,15369781461),(1142,1040455772025577641),(1143,15101255893),(1144,1040450275608510614),(1145,279256165937225769),(1146,572017632124526614),(1147,99517749035165),(1148,1013428677710069965),(1149,140754603049148),(1150,6641535016898080571444),(1151,122060287959175),(1152,6510067760),(1153,69827176415287),(1154,8523220012053610373207),(1155,140752858087612),(1156,9261094287949012394078),(1157,262470492037476332793191841836),(1158,727940178971597763232290635782),(1159,7932928714643804070023),(1160,103366442524819),(1161,127005875118215),(1162,1117014217448464504),(1163,117658213859413),(1164,118761551708317),(1165,123709823770784),(1166,140752253984956),(1167,140751247212701),(1168,118761551667357),(1169,262474724200294771623815618598),(1170,101167352160413),(1171,7010591510958125162646),(1172,8117526766917590098084),(1173,8449599694787602456745),(1174,486445391383175204),(1175,140754199945385),(1176,1040450823283663017),(1177,69825498669118),(1178,140753462141136),(1179,69520208321348840463319068),(1180,999920078253867162),(1181,9445746397715736690893),(1182,9408654726442077364369),(1183,1153058958661296285),(1184,140751448416425),(1185,572008835561537558),(1186,9445746397716005126301),(1187,9408852908469007302810),(1188,69822679760934),(1189,9371954918370892693659),(1190,125909249728676),(1191,1017933926738911410),(1192,118761014722696),(1193,274854729019115366590001463342),(1194,1148544911860490293),(1195,69825297047590),(1196,16711852216),(1197,140754603065566),(1198,633892100940426292712290197666),(1199,57177356419077),(1200,103915996954786),(1201,57177826205701),(1202,14905541226988338389021),(1203,32989040255012),(1204,32040223973969267557703684),(1205,101167352160420),(1206,572010484829143110),(1207,53332488618001),(1208,69822679744544),(1209,14698602653),(1210,4058752127206357917734),(1211,34088551882790),(1212,103915527094429),(1213,463926291520200745),(1214,468429892288651341),(1215,9371770231199187894398),(1216,140202833838225),(1217,8707894651356564856914),(1218,127006881996969),(1219,1153061706031095904),(1220,121502545199136),(1221,69822679785510),(1222,125908847075538),(1223,1153048512159940783),(1224,2040033),(1225,69825498677335),(1226,17181909205),(1227,314468810091798100250483564572),(1228,1148555905367113890),(1229,572010485164728352),(1230,47833453879334),(1231,1067457027616506011),(1232,572010484829044791),(1233,11878760480),(1235,12080873557),(1236,114905475416096),(1237,1787965337157812228),(1238,1148554259388268664),(1239,1076417492459233350),(1240,53329065590801),(1241,1040448074437083220),(1242,846777897297813668),(1243,441397847418920998),(1244,105011884277870),(1245,1153061707843215536),(1246,14430150789),(1247,851279847053607069),(1248,7674624745369370738828),(1249,9224371956933029675165),(1250,7674638254518985392264),(1251,101167217918125),(1252,6510329936),(1253,314456135288756584642427214271577778601988),(1254,69825297104947),(1256,7181320242),(1257,47834259308599),(1258,436900846605959197),(1259,137454054449309),(1260,123709889871900),(1261,2150190453584475243968700463759364),(1262,47833453936695),(1263,1153061708313092286),(1264,140203706245310),(1265,137454323245276),(1266,8486511172590022500448),(1267,139648446742613),(1268,140754603065534),(1269,9371909852130196578344),(1270,1126024165952250003),(1271,9482657902461023068242),(1272,945856537599066259),(1273,959367336481177747),(1274,83018967040070),(1275,8523595835),(1276,136905171271856),(1277,990912327162527901),(1278,2040024),(1279,9445764411011915595933),(1280,69823915515788842297368658),(1281,32988100558865),(1282,97315302334496),(1283,17114603703),(1284,118761685950660),(1285,486445941139071012),(1286,140753461944496),(1287,4058752127208035762198),(1288,100066027806774),(1289,936844940499099784),(1290,1013428126947508360),(1291,16711950520),(1292,127008962560166),(1293,8302007728900404797638),(1294,1876131),(1295,1148539963052564642),(1296,8707854090377985540253),(1297,77077839553011175226343452),(1298,932341890627543180),(1299,60150848751903525773131908),(1300,127008492937429),(1301,314470321470415540720478142508),(1302,262460819671553603842240454660),(1303,1071983720276615343),(1304,995397782700515474),(1305,9445746396616225038496),(1306,140203236188322),(1307,860244157368016937),(1308,1040455769877504071),(1309,314457464537247731147199404611883240267863),(1310,1040432681274720431),(1311,8707854109071897624645),(1312,66498779337593108009074724),(1313,846777897163235461),(1315,140754267447484),(1316,1153061708313157822),(1317,5192841607769453185660579107053655),(1318,9371981909726180876393),(1319,140753462108336),(1320,9408852906269715513494),(1321,6789226075723526119559),(1322,123709689569413),(1323,936845490254913671),(1324,1013428127887048880),(1325,92369446412328),(1326,77380661146095355977703586),(1327,828762948898250902),(1328,495453140528439334),(1329,9408852906269715611798),(1330,828762948696850495),(1331,8117414159882596360325),(1332,468430992873930790),(1333,140203236565207),(1334,1116971880478548009),(1335,9445881514498435940514),(1336,77379775810465658280624285),(1337,130304342523958),(1338,4361173682034490242070852326752391),(1339,123709555384530),(1340,15369781453),(1341,130857387729094),(1342,9445881505702812680354),(1343,136903694672041),(1344,120960574963781),(1345,69825297080375),(1346,14430150852),(1347,140754603065559),(1348,1747442840008957956),(1349,968378385771675814),(1350,32039670540121858879045636),(1351,743151119899574340),(1352,7305658333200229924999),(1353,140754602934462),(1354,752158315597078564),(1355,752191854459879465),(1356,633894217187840459663155495012),(1357,1787965339640979460),(1358,495452590638030889),(1359,25994340335139282386731012),(1360,10940022869),(1361,572010485097619526),(1362,9445881505703953506466),(1363,1040450275608494216),(1364,999919528296767638),(1365,118209647976595),(1366,121506974302236),(1367,572024229395554366),(1368,47832917008403),(1369,4161200147),(1370,53332421550148),(1371,572010485097168925),(1372,572010485097603104),(1373,127008760995975),(1374,34088820146205),(1375,1842030525804879918),(1376,468429893160902701),(1377,571994796006724513324942409855),(1378,468400752277372945),(1379,127008023109777),(1380,1126017017448865949),(1381,32038784983802034472189980),(1382,25389877416327517323706372),(1383,129757741736132),(1384,127008023158934),(1385,120960709206226),(1386,14430150813),(1387,2040023),(1388,995412625301143568),(1389,3837386691973973729321),(1390,2576128491365168170659189658861612),(1391,1153061709118283964),(1392,1013430876934676685),(1393,1117015317564457080),(1394,136354073288824),(1395,222655534047238),(1396,69822679752751),(1397,247725470047715335),(1398,1144034165945630846),(1399,7674638256169058181253),(1400,17114800341),(1401,972895731106373767),(1402,14765711573),(1403,855787295844221085),(1404,441397847553171511),(1405,5071174395708776756551946134069398),(1406,1117010915222388856),(1407,69827176046639),(1408,14942159958721828036612),(1409,69825296998447),(1410,468400752277356561),(1411,172883714887545140667082944837916496642052),(1412,1116996073828974756),(1413,8043748802220791185540),(1414,9445804952206936891567),(1415,140754602934455),(1416,17114579127),(1417,14430150749),(1418,4021795574921199894577),(1419,110621398422651286210592814),(1420,486445941138989061),(1421,32039854998555396720312336),(1422,101167352012950),(1423,3837314625581896466439),(1424,9445858967912862564514),(1425,8707854098071546609758),(1426,490934144717955118),(1427,141302277587040),(1428,378344154771636230),(1429,122060220833942),(1430,8523702366),(1431,17114710238),(1432,140203236565190),(1433,1819512527466668073),(1434,1116992224665829533),(1435,125909182357661),(1436,127008761110703),(1437,17114579134),(1438,15504023765),(1439,262462330902642123870004674578),(1440,131404324577447),(1441,130857387704535),(1442,4685941425713019543593),(1443,30239858483222),(1444,1824002384541089808),(1445,122408425186410819356295234),(1446,468430992672219143),(1447,468430992873758767),(1448,486445391383273513),(1449,3837386691975785865248),(1450,1837514832556367876),(1451,184724061036560),(1452,1459212464192790532),(1453,1153061707843240112),(1454,486445941273698372),(1455,140202833854654),(1456,119688342092277903713206338),(1457,468429892825489444),(1458,15503843494),(1459,262471399174571914231451533316),(1461,1153042463503851684),(1462,1153061707104665757),(1463,544994935452770340),(1464,140204444328124),(1465,1004420928631717972),(1466,15369781412),(1467,1026889990984695862),(1468,69822679760918),(1469,1148543813289418914),(1470,1148536114828992690),(1471,1013430876934627488),(1472,436895898266763281),(1473,77380661420818781403725986),(1474,8523395679381877997718),(1475,968375087236792486),(1476,118761685926095),(1477,69822679785494),(1478,8523413684433464918150),(1479,15436906723),(1480,118761216065669),(1481,8412688191693260423366),(1482,4161085457),(1483,4685941425714160394281),(1484,9445881514500113580177),(1485,140754602860749),(1486,936844940499099788),(1487,140754603163823),(1488,6789217068525882196125),(1489,6493974569610130817159),(1490,9445881509001414746212),(1491,1468220762757849127),(1492,2040021),(1493,999917328870326407),(1494,56628540227631),(1495,17614360195764928077450771906454241284),(1496,468430992672694351),(1497,1765480330611507246),(1498,7674638256168252850309),(1499,69826371084375),(1500,38386002165458737879775653036592168976),(1501,125909249589412),(1502,8302025742196852195493),(1503,140754267447516),(1504,1153047412648550576),(1505,1026942217787015196),(1506,1067410293204492356),(1507,1148544913673797839),(1508,120960977641668),(1509,125909249466541),(1510,129757876101284),(1511,129757876101316),(1512,6457112614906776092808),(1513,15369535652),(1514,972895731307823254),(1515,2039992),(1516,1121527164602982497),(1517,2211040168855196347782115659120706),(1518,34088417493021),(1519,16711868600),(1520,15369609380),(1521,1031448024491663570),(1522,68010194880083211127767208),(1523,1153051262080164028),(1524,123616465476733269268643844),(1525,1153045214564901024),(1526,8412535045110834733110),(1527,5839020087),(1528,8117414157133615865989),(1529,1148518522240155798),(1530,130857387614374),(1531,14227628085),(1532,463901001544704022),(1533,8707894651363075236021),(1534,441397847687389234),(1535,15503999183),(1536,633893310309008307954044551222),(1537,981897982156111924),(1538,1013431426421997652),(1539,140754602934447),(1540,1153045214564942039),(1542,120960776315013),(1543,4161241117),(1544,9445881505704825864349),(1545,125909182677180),(1546,9445746397716004733073),(1547,1013431976714305681),(1548,77379960354485734003572932),(1549,544991084745760809),(1550,1153061709118496990),(1551,69825498636355),(1552,15101255815),(1553,17114636508),(1554,1148540514352070819),(1555,1153061707440578750),(1556,304929558851663714796525518857635022028896),(1557,1035953266741813289),(1558,125908578640082),(1559,9445858991555382550709),(1560,69824827285557),(1561,1153045214564941984),(1562,62568921720526574835605640),(1563,1153061708313141438),(1564,140754602811582),(1565,1126029663510429853),(1566,990890882524545076),(1567,995412629462941724),(1568,9445746396616225063007),(1569,140203102290116),(1570,1153045214564941981),(1571,1153045214430691535),(1572,7896165820435117408342),(1573,7563957791726800871560),(1574,2089135),(1575,69823015346224),(1576,53803323994527483543601180),(1577,104465954168995),(1578,1648386740299874343),(1579,1153052360450580625),(1580,69826371108919),(1581,1153061709118496958),(1582,14430150861),(1583,1153061707238989887),(1584,8191322758109539254407),(1585,468430992605634627),(1586,118761685901447),(1587,120960776315027),(1588,125909182677205),(1589,1116968032187777040),(1590,140203236565158),(1591,1148519072331612326),(1592,123709488275652),(1593,140203572076757),(1594,10847144930335655264275),(1595,999898631535157302),(1596,1022418282765140118),(1597,121510330744860),(1598,140754200305877),(1599,9371954917271312982044),(1600,1121522216062058664),(1601,727940178971584252433408524294),(1602,423386197889835030),(1603,51682885484599),(1604,9445858986605231325346),(1605,9408843893572164288564),(1606,1468229559052197894),(1607,572010484828921878),(1608,122601385639958),(1609,441403896880578610),(1610,257522057164208510473557360676),(1611,138003474981060),(1612,1067410293070250020),(1613,9445746396616225054880),(1614,127008962699430),(1615,1013431426019131444),(1616,16846168277),(1617,12839352759550854438940),(1618,15101239506),(1619,1153045214430666912),(1620,4685909891720273322016),(1621,123314344747336099095494722),(1622,1153045214363582672),(1623,4464575992129231691817),(1624,6715430063638774726684),(1625,468430988847120391),(1626,140203706294494),(1627,15369773232),(1628,140751448416401),(1630,140752186679453),(1631,140751247286460),(1632,33539064520742),(1633,140202900865202),(1634,140752253788333),(1635,1153045214564942037),(1636,3099395315890183536646),(1637,51682885648403),(1638,9371972902526926135401),(1639,981897982155915292),(1640,1013431976714281105),(1641,47832447107091),(1642,10773348927599706152964),(1643,51682885427238),(1644,13429698115553714602052),(1645,13429698115552707969092),(1646,981897982155816976),(1647,140204444598494),(1648,299612623073587295913683378214),(1649,9445746397714998100125),(1650,572017629976780822),(1651,3763487110841554223108),(1652,17248010336),(1653,124809335447748),(1654,252559716987521837668862312452),(1655,8486529194685113376822),(1656,2150165702038314504837535380291612),(1657,262463237744553761983627837444),(1658,2150158271677774314969489413120046),(1659,13429693611951067070505),(1660,130855843766437),(1661,262460819745340580137078677510),(1662,1008926177124515936),(1663,17181819085),(1664,14905446626106859135008),(1665,4058752127205888016406),(1666,999917878961954963),(1667,140752857989296),(1668,69822218352273219801628804),(1670,116558702215221),(1671,14228357173),(1672,3763487110841554247684),(1673,116010960257179),(1674,262470492369526738817313333252),(1675,119687567288493311217205314),(1676,1648378493358686257),(1677,1153045214564942040),(1678,47832917008437),(1679,141299324551220),(1680,32040297760945562395926534),(1681,463904850171043881),(1682,463922444504588329),(1683,4685972946511357853718),(1684,314467601055266492132563664900),(1685,1153045214430666909),(1687,14905541229190247309356),(1688,1062975420906373308),(1689,423386199232012307),(1690,121502545084448),(1691,141299458768950),(1692,999898081778909236),(1693,8295763045718387087059775989792774),(1694,17114652855),(1695,882804489857040436),(1696,9408830369027037823004),(1697,1819512527802261548),(1698,1819512527667970077),(1699,981897982156128310),(1700,3837377684772436910085),(1701,824256600089084054),(1702,1148539965535592610),(1703,1035947774888738918),(1704,7674728314963237724242),(1705,69823804961426289587838998),(1706,8523220013702877814871),(1707,125907236135081),(1708,981897982156013608),(1709,9445881521098122952866),(1710,101166009729078),(1711,140200551743650),(1712,9445881484261731934370),(1713,1040401339421220919),(1714,7231862353554427674757),(1715,1153061707440685213),(1716,114362363207689),(1717,1819512527668027438),(1718,1026921330488934500),(1719,423386196346060807),(1720,140203236171938),(1721,1148541614803034274),(1722,55528894382125),(1723,423386197420032007),(1724,9445858982755799679133),(1725,17614319690372888063741565640496234533),(1726,1067443828376248418),(1727,8006783245482674430118),(1728,6863013048721104756898),(1729,224855832674310),(1730,138000387637410),(1731,17614360195764928077432756408097587204),(1732,314468808947960346194156240900),(1733,1328617970402385926),(1734,34088014839825),(1735,125909182677156),(1736,1008906931979452512),(1737,8523220015354763034774),(1738,140752858087629),(1739,8117414157133615882380),(1740,1148540514217672758),(1743,1148521821110550685),(1744,633891797970637706958899421225),(1745,127008761307302),(1746,572013781216305193),(1747,3984965149814423986217),(1748,9445881484261329305762),(1749,103915996954791),(1750,140752589594781),(1751,123155772080161),(1752,1071986467646333097),(1753,129757070459037),(1754,125909249466501),(1755,8412724196295184293984),(1757,8412526037911579992116),(1759,101167352160406),(1761,1153058958258700445),(1762,1076487319165960318),(1763,1153042462564171933),(1764,9445773418212110033058),(1765,1148522920018280610),(1766,9371765697908786765878),(1772,981899631423553588),(1773,1071986467646333095),(1774,1144044612111417470),(1775,101167217746067),(1776,1153051260939264175),(1779,1130530512345333922),(1780,67102135271651103980306574),(1781,9445746396616225063069),(1782,436900846203306001),(1783,262463237855265752722788368388),(1784,1153058958929928349),(1785,9408843893572164190248),(1786,22542136033287),(1787,9408875428115539132518),(1788,860291444757594268),(1789,1040432131183337622),(1790,9445764413760694665373),(1791,125907839983761),(1792,16711590057),(1793,1130507972356915350),(1794,633897239723777446718437965992),(1796,8191340761509778399382),(1797,9445773411064881676422),(1800,936857587297812502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fb43c3818b1609 0x177c13b82891062 0x180421d86170c3e 0x1fdc6e381670ac6) (w 0xe6c28c874b0f8e 0x22d451e439b8a4e 0x14641c78dc70c02 0xe6c41c87ef0f72)) (q (w 0x36c06b81b105e6 0x1d2a0d8c143019e 0x15842758d5505e6 0x6c441587ab02ce) (w 0x35c00881430a4e 0xd9c1b4849c8287 0x2b0c1958d928363 0x33ac6a9439b83a2))) (q (q (w 0x3a46c883870922 0x218c28c87db0736 0xcac614439b8022 0x5ac5dc8781115a) (w 0x1d2e3d785190f22 0x44419c80f11bdd 0xa040b1835f06c2 0xbcc400874b00d6)) (q (w 0x218c44187af0736 0x443528d37108a 0x50c06780db01ae 0x25e430786748287) (w 0x18cc31b84230b6e 0x23d420f8d108737 0x33c06d810d0946 0x2a8c651474b8a4e)))) (q (q (q (w 0x814391874d191a 0x264c3a5811101e2 0x1d3600381670ac6 0x35c2cd80111aaa) (w 0x2402456c52701b6 0x1ad41178b33106e 0x44407480f10f02 0x1e840b387a713ee)) (q (w 0x28ea3d3c527165a 0x59c08889a581d2 0x1e9c28c859b0e96 0x1d2c482818103ae) (w 0x33c06d80d70b36 0x4440328ce68f4f 0x273e25188f5083e 0x166c00887a70e99))) (q (q (w 0x22b429380db01ae 0x1e0411789ca8e9b 0x1d2c08880e901e2 0x1d3441587fd02ce) (w 0x440a188ad05e6 0x50e06780db0b36 0x364a3a5c463093d 0x37240a5824d027e)) (q (w 0x142c3e181d11942 0x1d3628f8cc6827f 0x1e0448485e70295 0x1fd43a689cf01d2) (w 0x33406a813f05e6 0x203c2cd87a302b2 0x440a188150a16 0x4440a850b1a56))))) (q (q (q (q (w 0x292c3c0413f8286 0x273c4c980e909d6 0x3546aa82f30fea 0x203c2cd87a3019a) (w 0x4fc40c81670a4e 0x22d416d413f8286 0x29c4300834705e6 0x4fc28c8dc7071e)) (q (w 0x203c00887c3102a 0x3c46fa413f8286 0x20da456cae70f4f 0x49c3c08ae7045e) (w 0x273c4c980e901e2 0x3546aa82f30fea 0x204440f859b019a 0x347c0b38527101e))) (q (q (w 0x2c6a093c143027e 0x127c47a841f08d6 0x269429384a31362 0xfe4197817b03ae) (w 0xbcc3fa89970ac6 0x49c3d185191aaa 0x4fc68f852702ce 0x1f0c408881f102a)) (q (w 0x49e0a1880f0022 0x146432a84731385 0x50e0798c8e827f 0x2c1a093c879024d) (w 0x321c24b82d10a5a 0xb1c00380f313ba 0x4746b78d2882f7 0x2ea4093411d81e6)))) (q (q (q (w 0x1c560088714883f 0xb4c16b89790601 0x2f5c48280ab03ae 0x1c5429381270d42) (w 0x107c41587d30f56 0x35c093863f0022 0x370c1ed40ab9862 0xc061998b3285a7)) (q (w 0x27f220fc36106b6 0x4438ac63f11ae 0x1fca055c0ab024e 0xd4c6bc4127940e) (w 0x35ac68048b58ca6 0x179429b8cce91af 0x194c6398c1d0e6e 0x265e67487bb0f5e))) (q (q (w 0x36b43ed88b51111 0x2ac67480d7132e 0x26966cf891e932f 0x14dc64383db1056) (w 0x307439b832f0a3e 0x1eac431865302f2 0x33a44cb87d310de 0x265e06b80ab0022)) (q (w 0x34424e1c5d519d9 0x272e24f84a10a4a 0x1aaa51dc37f0921 0x183c6d946ab8baa) (w 0x26142dd8aed12f2 0x12441d9837f16ca 0x744538839b1232 0xe6e28c8d3d0fe6)))))) (q (q (q (q (q (w 0x12443ab83b30229 0x1e6c231816b1232 0x166c08889b11396 0x45669e85190fe6) (w 0x2bec31a817705b9 0x3a40788781043e 0x36c1798167022a 0x203428c87f3019e)) (q (w 0x265c06b87bb0736 0x2d9a08ac0ab1a7a 0x3cc3554177882e 0x33b40b388d68737) (w 0xb3c12c839b0d6a 0x20ec07982951a3a 0x36c055859b1142 0x4540038997019e))) (q (q (w 0x357445a87a48737 0xcbc0a38d1d05de 0x194c34b8179183a 0x45608a80d70736) (w 0x147c64389b31055 0x1a5c0bc8c1d065e 0x4408a886f0ca6 0x51e5d481158156)) (q (w 0x18241cdc55319bd 0x25e45b882d28c13 0x194c3e983530c12 0x51c43787ab0d2a) (w 0x45406b80ab0022 0x51e28a8c02822b 0x2e7c644854b0aa6 0x1f0c34b8179183a)))) (q (q (q (w 0x4440a82d38ca6 0x182608a80ab104a 0x127a0a3c503028d 0x1aae295869588d6) (w 0x1d5a46bc46d1a65 0x6d44bb475782d6 0x28e424e41b5867a 0x2ba4cbc8af0d12)) (q (w 0x10ac00d40af8122 0x3dc57549b3880a 0x272e23a849081ef 0x7f251cc3110f9d) (w 0x17640c58a0b9416 0x29165df866f10fe 0x21fa525ca810f9d 0x29c62ec85df1b4e))) (q (q (w 0x7f2164c6f30591 0xc640fe4a81852a 0xe145678c2c9547 0xa645944ac38bbe) (w 0x2bae50e8430959f 0x3d257dc29517f1 0x34ec3b840f58bbe 0x18a45204b078bf6)) (q (w 0x252c0a84b6988c6 0x252e0498c350292 0x30e25b8c3bb0c3d 0x2dc42464b9f868a) (w 0x11cc31e4b718922 0x2ee60c1818507e6 0x10a42f382410c39 0xe6e301839a97db))))) (q (q (q (q (w 0x2fe6329834d1911 0xe2a605c631148d 0x44e5df81130caa 0x20ca614c655177d) (w 0x18cc5224c2d881e 0xdd43e54a459496 0x1f2e31985d90922 0xc4461ac6730cee)) (q (w 0x32640a54a45948a 0x292c0fe86330c56 0x19ca525c18b0a16 0x292c1888be70f96) (w 0x18cc24547cb8a16 0x261e5cd89869497 0x180c5378bed12b5 0xc1c09f832c97db))) (q (q (w 0x142c4068537128e 0x14dc663430788e6 0x142c18387cb1126 0xcb629b8c1c860f) (w 0x19941838ccd10a6 0x17143e543078bce 0x1f02332c72f1ab2 0x20323e0c50b0982)) (q (w 0x251e4498ccd0f96 0x179418386650f82 0x142c4628946860f 0x31344b04307860e) (w 0x147c64347c18fb6 0x27a44ad8947865e 0x33f43018a6f105e 0x1b243e083d50a06)))) (q (q (q (w 0x301a3e0c7db1736 0x11343c84c738aa6 0x321e13b82810c3a 0x3292646cda90799) (w 0xb1c1788be50c76 0x2ee46464c998a16 0x194c2858cc50e6e 0x1f1c6b94c8d9736)) (q (w 0x328664c850b191a 0x32ee0748dfb1135 0x54a3a6c74d093d 0x23746ee809b0a86) (w 0x344c0a5874d01d2 0x142c319846308e6 0xf3465282270fe6 0x326465087f31076))) (q (q (w 0x1d362858cc50b1e 0x142c53b863b17c9 0x35c5b687ae9943 0x22da5b6c8190fb6) (w 0x3cc5b884631922 0xa1c3028a6f105e 0x1f6c2668b6d079a 0x2db606b8818916f)) (q (w 0x187c44084291839 0xb0c0c381ff16de 0x2c8447d82a30bb2 0x194c6398961041a) (w 0x33f20ffc6030fb6 0x8b25b8c5030a2a 0x195c1eb85a10186 0x1ad2061c5df0c62))))))) (q (q (q (q (q (q (w 0x337e06780db0baa 0x1bc2685ccad15d9 0x44419a833119be 0xa540798d1d1aea) (w 0x142c2608c4699bf 0x52c4cf86729a23 0x142c32a847309d2 0x30e06181129a27)) (q (w 0x2a4a089c1bb1339 0xcbc24884631922 0x1242648c0f31a3a 0x18c45fd4d298e96) (w 0x2efc5eb89071902 0x14643d74bfb8bbe 0x34ae1f983709903 0xf325e3c541178d))) (q (q (w 0x6ec4914d2d998a 0x34ce04c84389247 0xd0a69bce0b073e 0x1f0440c4d3b8bd2) (w 0x30e46398dca8f83 0xc4456781fc9aa7 0x2dbc1ff85d911f6 0x440c58739195e)) (q (w 0x35762a5872e9aab 0x14643d94d6f8aa6 0x7f418883190ce6 0x2a8c6ac4d9b900a) (w 0x154c2a58bf9187e 0x30740bc84df116a 0x2e6c32986791b36 0x222c6b78c1c89bf)))) (q (q (q (w 0x2e6c329829509be 0x2ccc58f86b489bf 0x18b414b8299005a 0x62c2c181fd0f9e) (w 0x301c5c14aa38b8a 0x154c6fb4d6f8d22 0x2c845cf8d4e9b37 0x366c6a68c070a06)) (q (w 0x2e6c32987e3103a 0x366e2a58d4c973f 0x2e9461c872f0a06 0x35ba6cec81b174b) (w 0x1b243298a6f1b32 0x62c2c1892294df 0x1eec28c8c349adf 0x33340fe83110632))) (q (q (w 0x33ea61ac295101a 0x33ee3168ccd9aea 0x58418c8aa3108d 0x2a8e1448030908f) (w 0x35146804da7843e 0x36b627a85649b53 0x36a419a827906bd 0x2adc392829e9b73)) (q (w 0x36f66a28360853f 0x158459484eb1b41 0x282a6d0c01107f2 0x19cc46283110bb2) (w 0x28e2505c6530316 0x2c7c05d8da11652 0x15842758b69093e 0x62c2e2801107f2))))) (q (q (q (q (w 0x36860ad879e9473 0x1e8461c83190c81 0x3242320c519107e 0x23142ec858506ea) (w 0x16fc2bc8d6f0c82 0x37ca320cc3509be 0x2e6c1a58b0f1872 0x1e9261ac80d0fee)) (q (w 0x1ca2648c7bb161e 0x26ac657892d07fe 0x36c067889b163e 0x1464505860916d2) (w 0x147c29285211922 0x62c2c18c1b055a 0x154c64845838b8a 0x282e28c8c3f0f76))) (q (q (w 0x160c51cc1671471 0x190461a8c1b108e 0x30e46398b828b07 0x20fc6cd46418ca6) (w 0x1fd45cd86411ab2 0x277a5b4c7bf101a 0x30e454e8c030be2 0x2e6c1698bf9103a)) (q (w 0x16124efc8250f86 0x6ec54e86c1160e 0x5e45cf85790e72 0x17145f7832f066a) (w 0xf542ec831108ca 0x1cf45734b07918a 0x5841288da91707 0x22843f987bb1a5a)))) (q (q (q (w 0x2fbc4ef858f160e 0x6ec67049df96d2 0x30e440e8561065e 0x1e8c60182d302c2) (w 0x100c5cf42d3904a 0x100e329851f183a 0x1e7c583c641187d 0x13ac201856102c2)) (q (w 0x1c946d444038a32 0xb443cd8335087e 0x17c41c9849b088e 0x2fbc0dd8a9d0fa2) (w 0x147c20a81611142 0x371469b4bef8a42 0x159428f8bef1136 0x2bb40b084450ac2))) (q (q (w 0x145416984030f76 0x277c27585190a06 0x2c3a169c2c716d2 0x1f0c4078bed1916) (w 0x29bc61286908807 0x24b40f18a610be2 0xcbc0bc8c39173e 0x17642e2835b06c2)) (q (w 0x19cc2018311118a 0x100e0b38b9b0ca6 0x1f1c40786411a8d 0x5842b0851f161e) (w 0x100c27585031416 0x32ec25144039736 0x106e20d841711aa 0x1c9458d8d451405)))))) (q (q (q (q (q (w 0x15841fc84ef0836 0x217445085c50ac6 0x1f5220dc25102c2 0x1a4649681e383c6) (w 0x117c348898f1135 0x9dc1408b150f36 0x1da46a285fb06c2 0x217445086ff0e4a)) (q (w 0x2ce444d469184a2 0xfec2c285770af2 0x1a4427a856507ee 0x171420d85250a42) (w 0x228c6a2441b82c2 0x2c6c14083cf06c2 0x1612348c1610e4a 0x15e434883f707f6))) (q (q (w 0x3714702498f8b8a 0x148421d898f1136 0x1594576851f0a4a 0x13ac28185150ac2) (w 0x1eec0b0841b1a5a 0x20ec41282a10b1e 0x100c450885d0fe6 0xb4e2c182d3186a)) (q (w 0x15e45b78b531af5 0x2c943048853100a 0x2adc1ad83610672 0x27dc5968c1f0632) (w 0x100e29383f9055a 0xd8459282b316dd 0x19dc2ec8b6e8567 0x18bc1598311055e)))) (q (q (q (w 0x2d4c678846b0c9a 0x2cb460f80110af2 0xfe42b0856313ee 0xe3c48242af8a4e) (w 0x214c1578804871f 0x1e846e38251071e 0x50c3fb87bf0806 0x5843d042af82ce)) (q (w 0xabc27585190ac2 0xabe2938a390a4e 0x242c201c31b0e4d 0x94420dcca91636) (w 0x15841fc84eb1a5a 0x1e840b08ab70ac6 0x307c3df87f50b1e 0x160e29389f7165a))) (q (q (w 0x1bec034c06907e1 0x15e43178905967e 0xa846fd87b301da 0x1e8c3d2879f1a5a) (w 0x35241f849df81d2 0x30459f86fb0312 0xe3c40e85790c5e 0x1344ef858f101e)) (q (w 0x24cc4b6849f0672 0xa7c678846b0c9a 0x15841fc84eb1952 0x2cb460f80110ac6) (w 0x160c2e2852713ee 0xb4c0b38143055e 0x170c4af89da8183 0xa5426f81bb01ee))))) (q (q (q (q (w 0x367c1b0883104fa 0x1ec428c86730622 0x21243ef888d01ae 0x3de32980c11006) (w 0x1f7c3208d5d1a99 0x2e6c07b8d9c855f 0x3de06081670fbe 0x2adc1b082811635)) (q (w 0xa043c942d38632 0x99418885b106c2 0xbcc48482e10ce6 0x127c19780e913e6) (w 0x33c46e3846b1266 0x13ac65482d30f62 0x15842b183f91062 0x18fc00882ad0286))) (q (q (w 0x200c42487df111a 0x106a169c52702ce 0x27dc2b183f9156e 0x34b4128838f8a4e) (w 0x1ec442487df111a 0xb4c40d81670b1e 0x3dc44985271312 0x20ba060c0c102ce)) (q (w 0x1f046aa84df130e 0x3de060887f1002 0x182c506865519f9 0xc4413b86010ce6) (w 0x2e5c1ad835f1102 0x2ccc6de42d3866e 0x1ce407889ce8837 0x106c57380090002)))) (q (q (q (w 0x78c425400193ee 0xd841ad83330d02 0x2b9c6a240098af2 0x2639c800903c7) (w 0x106e000852b0a5a 0x18dc26fc3870921 0x22046fd8b391b22 0xb4c41782a10836)) (q (w 0x163c69687af04a2 0x220c4228a451032 0x21fc6db88010fb6 0xb4e06080f71112) (w 0xd7c44082770c15 0xa4220dc337172e 0x2d941cf85e903ae 0xa4622285ff0c16))) (q (q (w 0x14ac14880091101 0x20bc38c80010a3e 0x2dc43d784150836 0x220c42282d30a32) (w 0x222443f8db71002 0x36ba004c0c101ee 0x3de52288190b1e 0x2407b85191b5d)) (q (w 0x304400887f1b6e 0x2cc12580308013 0x2efc319898c8063 0x3de3ec861c8183) (w 0x30e2125c36104ee 0x20fc3d081611012 0x17aa148c519101a 0x28dc61c42d38622)))))))) (q (q (q (q (q (q (q (w 0x1eec61f87b31416 0x584169441b8a32 0xc4407a82910836 0x30427582ad0bbe) (w 0x58418c85ea8523 0x177c14888fb0f76 0x264c06084eb0a32 0x209a148c0c109d6)) (q (w 0xd841ad8277065e 0x177c4128c030c06 0x1d3c125441b8622 0xfcc4b0860506b6) (w 0x92e18885df15da 0x181c30187f312c1 0x9dc4d4861c8b07 0x106c125858306c2))) (q (q (w 0x145428184eb0bbe 0x92e06082910622 0x1eec3d18aad160d 0x185a20dc51902c2) (w 0x8b430385650876 0x2bb441282c3034e 0x1fac47d86350fe6 0x4420d824b148e)) (q (w 0x145428184eb0bbe 0xc2125c2910182 0x258404d844d0512 0x1e8c5568c3f15b2) (w 0x266c0aa816102d2 0x145428c84eb0022 0x69c6d3822c8063 0x2b64161844d012a)))) (q (q (q (w 0x5a43d18aad187e 0x18d44cd815502c2 0x92c0188a470fd6 0x13ac28c85150522) (w 0xc600480110182 0x2202125c7db0c81 0x206407a8c39146e 0x2dc45f6882f0496)) (q (w 0x242ef8c2311f6 0x3d601888010fb6 0x22125c2890459 0x35c3d740c18182) (w 0x185a20dc8190523 0x11346d34583888a 0xd840aa815d0f22 0x25843038c870136))) (q (q (w 0x14545b887af0836 0x177c18880c10a32 0xc440087db0012 0x321c21586208183) (w 0x160a20dc36104ee 0x8b2215c9e50bfe 0x113404a8da71972 0x106c0aa815d0f22)) (q (w 0x1ebc3ed85df0632 0x20bc6c882e28837 0x2a8a2c1c32f066e 0x5540ae8791089a) (w 0x6cc04d858306be 0x8b43038c8703da 0xb0c0c381a9034e 0x1ebc215841b1032))))) (q (q (q (q (w 0x18d428c851516e2 0x30452387eb120e 0x1f6c40080f51112 0x2600485df0062) (w 0x7cc018c1c703d9 0x7c1b985968183 0x140c00d80150716 0x2540a740f58a2a)) (q (w 0x106e5258672838f 0xfe441b8ca91691 0x9f4140835b0ac6 0x2402215c52706c2) (w 0x160e0b0836112ca 0xe3c19c8b031201 0x125434b880d13d6 0x165e0b088070ff2))) (q (q (w 0x1ad22f5c5570012 0x19066b5860b81b6 0x127c07689330672 0x8c67346fb88d6) (w 0x8dc11e81af16de 0x1fd45658b09045e 0x1fe431f83110df6 0x158c65489f7100e)) (q (w 0x134499833902ce 0x11ac24f80ed12da 0x33245ae474f9006 0xab4055810d100a) (w 0x339a055c1670022 0x16345b78cc9004e 0x1fd41948b09030e 0x1d3c1b08b250156)))) (q (q (q (w 0xce44fb87a10c7e 0x3b44b6804d1266 0x32a4678846b093e 0x201c0b383f90ac6) (w 0x1fe440689930bd6 0x2434b89eb0022 0x2ae40184950aae 0x2ac2df84d70d5d)) (q (w 0x25b424f8339009a 0x33c42358933176e 0x264c1fc85631952 0x1a5c40689eb02ce) (w 0x155c0048011092a 0x17ac40188070ff2 0x2bbc52b87588157 0x1d2427d45eb82d6))) (q (q (w 0x1f3a3a4cb6309f7 0x2d9a3a7c1fd159e 0x1f06102811100ca 0xa7c3eccca90ac5) (w 0x5a458d480993ee 0x4427d85610abe 0xd3c02084d6904f 0xce42e2842b1ad6)) (q (w 0x2282020c5630ac2 0x1f041ef4965965a 0x1d9c5ac8cda8f83 0x127425182050e36) (w 0x13bc06a87c1082e 0xfe42b0856312ca 0x261e0b085c50362 0x8142b289b10881)))))) (q (q (q (q (q (w 0x1bf41ef87c10e62 0x1f060498da68e63 0x19a44b08289018d 0x1e6c2c681871612) (w 0x10fc1fd83f71136 0x13d42b2898f0876 0x35442388250e62 0x148442e88a10fe6)) (q (w 0x1a5c4c385270a4a 0x155c004863f0022 0x211e0b080ab0b8a 0x1a5c4b281b1104e) (w 0x1d8a413c5570012 0x25ec67b8cc9004e 0x1d3c18b86091136 0x2c12013c011055a))) (q (q (w 0x5ac3cd87638502 0x2c240c38037026a 0x1eec01388250652 0x1abe33d86ae804f) (w 0x104482862f0af2 0x27dc4998bb70e32 0x134407980ed004e 0x171431f856109d6)) (q (w 0x1344b281b1108e 0x2724235849d093e 0x155c0048697104e 0x9a020c1670156) (w 0x105c25180f101da 0x15842b18ca909d6 0x211c05585c50c7e 0x6c42ab80090d2e)))) (q (q (q (w 0xca438b40278082 0x59c01340418a32 0x1c5e0b383f8804f 0x2c5458c4027804e) (w 0x1cc62e287310e1a 0x61c0c58b351049 0xfec1fb858c904f 0x1cc441387490aca)) (q (w 0x217445087bb02ce 0x9c29385250a42 0x2431f80110d2e 0x211c05585c50aae) (w 0x1cc62938808804f 0x149c3ec474982c2 0x59c37d842a9013 0x149c235849f01e2))) (q (q (w 0x61c3b187928857 0xca40208b0902d6 0x158427d842b1036 0x2024293863f0022) (w 0x224c3a487b102ce 0x21242ab80090d2e 0x10ae01380ab111a 0x8b40ec81a50eb5)) (q (w 0x46408b82e31bf6 0xdc099813b026e 0x1044188b090542 0x214c30481430652) (w 0x1d243d885190856 0x1f7c44680ab0c7e 0x2434b88931092 0xd82055c0270aae))))) (q (q (q (q (w 0xfe209dc31b04fa 0x2aa0ecc52702c2 0x1a5c44985270e2e 0x9e01385570012) (w 0x2ae34182610bf1 0x3482215c625115e 0x13624e849f009a 0x3340328be919cd)) (q (w 0x35410284a10222 0x17ea38bc3df040b 0x13bc2b04827836e 0x2d4c34848478a42) (w 0x1d242bb857d1136 0x177c2cb89650b22 0xfe40d883850d2e 0x9c2ab80090ac6))) (q (q (w 0x2a468b4691908e 0x2a606a85250e2e 0x169c2d58771104d 0x1c5e23684970d6e) (w 0x126e1c9849b1c21 0x126c2d388270b55 0x10ec38b82050ee2 0x32cc05484f50aca)) (q (w 0x3542bb857d1136 0x21744508591030e 0x1a5c2ef8bd30b2e 0xe142928527108e) (w 0x9c2ab80090d22 0xe1467585908153 0x13ac24dc5df040b 0x812348c0270ac2)))) (q (q (q (w 0x177c3dd87178a32 0x2a434885270d2e 0x2a601385570012 0x2a2348c2891295) (w 0x165c3d040a982ce 0x1cc22cbc5570012 0x21343d9889503b2 0xe142c8857d149a)) (q (w 0x2a42cb81670b86 0x177c2ab80090d2e 0x9c2ef8717004e 0x2a600d8370804f) (w 0x22520ecc64d1205 0xb4a2cbc8a102f2 0x308c34b8a4709d6 0x8b2169c5df0ca6))) (q (q (w 0x11cc2748121099a 0x1f1c5528d470a06 0x1a5c5cd8b0f180e 0x13bc5b347178ca6) (w 0x15841fc84a3082e 0x10fc6d644ef8ac6 0x1b42778d170e63 0x3344d586ad0d7a)) (q (w 0x1a5c60844ef804a 0x127c2358ca28e93 0x1bba413c5630ac2 0x19442fd8a0f092e) (w 0x1d1441385250a42 0x1ab435486b50ed2 0xcd419885d519da 0x44416780db019e))))))) (q (q (q (q (q (q (w 0x78400880f31a3a 0xb1c33c8007004e 0x19460b380d7052a 0x1aec09480a106c1) (w 0x235c2b18561159a 0x1bbe01282c7000e 0x64c5cf8b6f1119 0x1b6434b8d7105a6)) (q (w 0x17243f48217103e 0x9c0f084ef15ce 0x1e8a0c9c111004a 0x350210bc7c31af2) (w 0x30e410b858f187e 0xcbc3298697180e 0x1c0c98acd1566 0x1754377851f004a))) (q (q (w 0xb1c32880f30222 0x59c008802703c2 0xfe423581768327 0x128c24f85630ac2) (w 0x22141b0417792ca 0x1ad46768baf1ad6 0x33c16780d3066a 0x1c14a8cdf1a3a)) (q (w 0x34e0798167058e 0x1b410bcac10e4d 0x18bc39f86bf043a 0x7842d1892b1126) (w 0x371210ec46d1142 0x1b7c2dd86ff07ea 0xe4c10e889b18ea 0x274c0d982590662)))) (q (q (q (w 0x11b4669829d1566 0x34c4128acd0652 0x147c2928521027e 0x13bc0bb8c7f0f76) (w 0x44445085d5004a 0x64c0b380f30286 0x155c00882c7000e 0xf12069c02703c2)) (q (w 0x13dc4b04177870a 0x64e15082e5064e 0x87631484970b4d 0x1aea14ec2e509f1) (w 0x127c088846d01b6 0x13de25183970362 0x127c23580db16cd 0x168e1fc85610362))) (q (q (w 0x1a5c5cd8d990e2d 0x2a2328c0d3004e 0xc142a5863d002a 0x30e43028bb9045a) (w 0x27b41978a930d1a 0x13341888b8f08ca 0x1a5c5cd83d51846 0x168a054c6530c12)) (q (w 0x444251843d008a 0x33c2182c56309ee 0x18a423580d716a6 0x13ac0548650899b) (w 0x11b456640a98ac2 0x128c012804509de 0x13de0d88111093e 0x9dc1598a730c35))))) (q (q (q (q (w 0x17c42cf83610c5e 0x2edc37d849d0672 0x33c423584d11266 0x20ec40489f701ae) (w 0x3c421d83f90362 0x442b18561060a 0x33622d1c1e112ca 0x1adc38d876716b2)) (q (w 0x20da328c57901b6 0x16c43c987270c16 0x1bec4f9836104ee 0x6c444987b11266) (w 0x7e463c45b192ca 0x5dc2cc85910406 0x10ec2d885df070a 0x3c432885a301d2))) (q (q (w 0x3b406b8cf10726 0x9c0f080d3060a 0x158c1fc89650362 0x127400883950ac2) (w 0xfe40d88011099a 0x5de4b285610ac6 0xe3c3928b030b05 0x20241fc81b1108e)) (q (w 0x2b043938b5683f3 0x18bc3758b3f0e6a 0x23446d887c8860b 0xc121c7c7c31036) (w 0x17c41c7846b0af2 0x13444998bb70672 0x10ec0fc87a319e2 0x203c2b084eb0ac6)))) (q (q (q (w 0x13dc07689f71012 0x7840d883f90022 0x2a44b28177104a 0x17e20bbc0d3004e) (w 0xe3e4998bb70672 0x19ec06b876f19e2 0x2074054889b1012 0x15841fc8177112a)) (q (w 0x182400881b10ac6 0x36c0678be88153 0x34c38b802682ef 0x133605483958a3e) (w 0x125c10e8c550b55 0xf7c3b481770c52 0x26c13a45838dfe 0x72414383470c0e))) (q (q (w 0x2bb45ae88930f92 0xff420087bb027e 0x9c2b284eb09ea 0x34c41d87f30a3e) (w 0x9d61fa80a90a4e 0x5ac4498385075d 0x1e6c5ae828f00f2 0x10fc1fd83f70f76)) (q (w 0x160c13a843b01ae 0x125426688a110ba 0x14942938609004e 0x34c69c80a90a42) (w 0x9d605485270a3e 0x9d44198b111135 0x1824054851f0a4e 0xbc68a40a981a6)))))) (q (q (q (q (q (w 0x15e45b7858516a6 0x350434b8847055e 0xb4c2c788c50bb2 0x9c05486971736) (w 0xab40f0801109ee 0x2a42b084eb07f2 0x64c1ea402f804e 0x13ac01787e9106a)) (q (w 0x2a406980270ac2 0x167c1828830805f 0x2edc495849d0672 0xca423584d11266) (w 0x27dc0fc87a519e2 0x158c069883b1012 0x3b42b084eb07f2 0xab4017896509ee))) (q (q (w 0x4401381e10152 0x249c6d582e084eb 0xb941888465065e 0x3a413a82af823e) (w 0x44017896509ee 0x2a4156802703c2 0x61c1ba8928805f 0x19d42ec8b6f0b0a)) (q (w 0xe5401742758af2 0x11941978c52860b 0x64e17283110326 0x3ec4bf411f823e) (w 0x20ec3ce82af072b 0x9c0178527060a 0xbe63180a901a6 0xabe06980a9185a)))) (q (q (q (w 0x24cc5db82610d5d 0x20d400881f919e2 0x15842b18809005e 0x34c157883b07f2) (w 0x149c207883a84c3 0x2a4069883304c2 0x64c1ea40d3805e 0x1ecc0fc889a8327)) (q (w 0x259427b80e90556 0xab40f080110326 0xa74017856109d6 0x64e01380a901a6) (w 0x47c44d83950555 0x34c3ce81930a4e 0x34e01780a9004e 0xda442689f50555))) (q (q (w 0xbc0698367000e 0xbe0b380270152 0x235c6bb888f06c1 0xf546778311052a) (w 0x1c2b084eb1846 0x1642054c5bf0b36 0x33ba069c409080a 0x47e2cd86190286)) (q (w 0x35c6038d790f61 0x2a4169851f0fbe 0xbc2df802703c2 0x30e2054c6970ca6) (w 0x140c6ab8c031bf2 0x30f452383850a32 0x1a5c5cd80a90d8e 0x182401386790ca6))))) (q (q (q (q (w 0x812054c02f0b7e 0x64e2ab80d718fe 0x11ac5db859d12d9 0x47c2ef819283f3) (w 0x20920c9c0a9005e 0x2a40c9880f0286 0xb3c4e181108153 0x230c06d80cf066a)) (q (w 0x20cc40e80f3052a 0x78430480a9000e 0xe145e940a9804e 0x2e92102c1a10327) (w 0x98634b8b9b0fbe 0x2574301842912b5 0x28746118a4701ea 0x3d634b86530342))) (q (q (w 0xbc2df802704c2 0x9c102811e84c3 0x47e0548261005e 0x8161568697173d) (w 0x3cc1028c8f1135 0x5e44a38c1c840b 0xabe329869704c3 0x11b463a8d8b13a5)) (q (w 0x175429284ef159a 0x3cc08884f7004a 0x8141578d631142 0xab401381e10022) (w 0x1c0548c2d040b 0xe3c02642af823e 0x3c426b876f0856 0x264c27b856307f2)))) (q (q (q (w 0x20ec026c8090a4e 0x47c1028835055e 0x1c01381e10022 0x2a60b380a9055a) (w 0x47e23587b7176d 0x15841fc80d709f5 0xdc2102c5270fb2 0x109c49b42af802a)) (q (w 0xc1633c84311b3e 0xb1c1828a0b0ce5 0x194c33c802f0152 0xbc36380d70d2e) (w 0x47c19c86ae860b 0xfe41028933176e 0x2cb460f89930ac6 0xc1430c85271012))) (q (q (w 0xbc0b380110d8e 0x81634b8d60823f 0xc1617281c90419 0xb941828d6d05bd) (w 0x132182c2a10f3a 0xc142df884d112a 0x47c15682050c32 0x784008843102ce)) (q (w 0xbe054802f004e 0x186c11885f104bd 0x9dc58188370e1e 0xd6c1ef87250876) (w 0x20242b183f906c2 0x307c0b08319108e 0xdca08fc527165a 0x140c5f6801f0036))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c61188fb1736 0x35c41242058bbe 0x1e240fb82e284bf 0x23743bf83058c72) (w 0x33aa08fc25f023e 0x81408f855718fe 0x68c6ab8bd30b22 0x28742ef80a9070a)) (q (w 0x82208fc027005e 0xc844b085a10392 0x47c17281a1118e 0x2a4013802f143a) (w 0x342208fc609005f 0x123a102c2ab0202 0x8344988985076a 0xb9410284751156))) (q (q (w 0x1343f942058f3a 0x8143e687e91b42 0x4408f82ad053a 0xbc122859b03c2) (w 0x2062013c0270152 0x2004417887f1246 0x3292017c8831102 0x142c663851f0e96)) (q (w 0x20c43e5880e809b 0x132054c6a50fee 0x2a408fc6a501e6 0xbe4298027005e) (w 0x2a64178b9719d1 0x9c44080091002 0x18fc64c420990a6 0x1e94000874c848b)))) (q (q (q (w 0x9143fb88351062 0x5540038d2d04a2 0x142c663851f194e 0x1a9431f802f0b1e) (w 0x34943f1402f8412 0x147c01787bf0f8e 0x82428586a5198e 0x20044f280a8805f)) (q (w 0x2a601388810012 0x142c0a5863317c5 0xbe01785df0152 0x1acc19c85f50d09) (w 0x33dc61d875f0c96 0xc6418983170f5e 0x24b41ff874f0622 0x62c4bd873914e2))) (q (q (w 0x9c44180110af2 0x33ac28c82908153 0x21fc2ef83850b22 0x33a440088190152) (w 0xc02054c0270012 0x5641ad836115ce 0x24b41ff8cc88413 0x61c2bc858902aa)) (q (w 0x126c584887f0082 0x4410487af0652 0x200444188450c7e 0x916013800919d2) (w 0x1ebc0b5849b0081 0x91403587910412 0x200444188450c7e 0x916013800919d2))))) (q (q (q (q (w 0x97e2ef83851a61 0x32cc43f81870325 0x29020c9c0270e72 0x2c2413a81870c66) (w 0x97c43f85790c7e 0x20040c982450622 0x78c1044245804e 0x31fc0ac871904bf)) (q (w 0x33a40548193048a 0x2440089e50d2e 0x9c42288831102 0x203418383d48153) (w 0x1e143e587928327 0xe1460c42458d4a 0x142c0c942758bbe 0x19920c9c7f50d4a))) (q (q (w 0x311c656814b0bca 0xbcc02680e91212 0x130431f87f50326 0x1a94663851f08b6) (w 0x1f2c5bb414b8a16 0x9120c9c6a507a2 0xc441b0828102de 0x3a40c989090ce6)) (q (w 0x18fc0a582f3009a 0x329c0aa82c7004e 0x142c3528cc70a3e 0x13042858ae08297) (w 0x311c6568d588327 0x466742458d4a 0x25946238cad0e5e 0x9143a687190362)))) (q (q (q (w 0x52c646858f0326 0x55428f827510a6 0x130422d8ca7198e 0xbc054850b0d4a) (w 0xd82017c63f092a 0x2a618883291b5e 0x18bc36f82990d59 0x52e451867f0386)) (q (w 0x916352813f1a25 0x2dc43d781ff16d9 0x33a444488b70a32 0x27720ffc02710fe) (w 0x9d607983370e16 0x35ac22f87270f21 0xe4c35a83c5106e 0x127c24e87e501da))) (q (q (w 0xa6619c8883108a 0x298446a83970295 0x15e442282990d02 0x118c24842ab84ea) (w 0x8c03b83870556 0x189c66642ab83c2 0x298446a8683072e 0x33ea180c3390666)) (q (w 0x1694251849d0fca 0x36c06786b4860f 0xdd414c4369908a 0x63c06d862d0b12) (w 0xe5c1b488371aea 0xce418083070b56 0x78444182750666 0x272c3bb42998af2)))))) (q (q (q (q (q (w 0x52a1b4c073077e 0x235410e839701b6 0x52e2bc868114c2 0xaac0a583690531) (w 0x8760f08275108a 0x1e746c889270419 0x1dda106c7db05ca 0x87414c807318ce)) (q (w 0x211413a814b0556 0x35c63f414b83c2 0xcbc10688190296 0x9c13a882f0cf2) (w 0x1f940768cf28297 0x27344a185f51aea 0x5210ec68913ee 0x7d214cc44508a2))) (q (q (w 0xf141c984a10fca 0x15e423184730532 0x2f720fac3870046 0x7d424842ab82b2) (w 0x7d60f08077070e 0xf7a10ec0db0439 0x26400d817707ea 0x21141c9849700be)) (q (w 0x111469941779106 0x1bfc1fa8cfd0742 0x235464185f10dbe 0x14b4295813f02ee) (w 0x1cc0e7821d0a3e 0x36444f98777007e 0x78415587af03ea 0x20bc2bc8883108a)))) (q (q (q (w 0x5de0a5802704ea 0x1f6c10683470aa9 0xaac63f817683eb 0x20bc0a581f51032) (w 0x21fc0ff867904ea 0xbc08f814b804e 0x49e09387c6823f 0x64c22d878b1a15)) (q (w 0x49c3528d110982 0x47e017814b023e 0x22f42368d751b11 0xffc1594127893e) (w 0x63c085858916de 0x1ad431788371ad6 0xe5c09380ed0932 0xc0433e83070b56))) (q (q (w 0xccc2bc8275165a 0x31040d840ed8672 0x3b2005c45b0016 0x331c28f81b101b6) (w 0x49e596821c81db 0x2d3c18982b51095 0x5de2bc835f06b6 0x15c422a824519b9)) (q (w 0x5540b18c1700fa 0x147c296852b02ee 0xab4352850b024e 0x142c352800b01da) (w 0xfcc49383cc8017 0x3004623853905ca 0x331c07489411176 0x1304026819308b6))))) (q (q (q (q (w 0x13619786a50a16 0xd7c2f88277149d 0x329c28f81550d12 0x784005804d198e) (w 0xbc0a586a50a16 0x2a62005c11f04ea 0x13040c9845b188e 0x2c026c6a50a16)) (q (w 0x132005c02f0296 0x9c005884f0b7e 0x3c41cb84a28017 0x1f62368cca809b) (w 0x287428580c313c5 0x364418240c38d4a 0x3b60d185910b32 0x146413a8c231111))) (q (q (w 0x47e01380d70f5e 0x1f241a385df01d9 0x146408f882f070a 0x9c3ed80d70f5e) (w 0x3b407a881881db 0x7d441740f5804e 0x3d44448275023f 0x3b601380ed1032)) (q (w 0x277450786810945 0x30c07640f581e6 0x353a005c02f0016 0x64c623802f8a72) (w 0x142c35284c1198e 0x30e00580271102 0x36e2076cac11595 0x1ebc093c1591706)))) (q (q (q (w 0x18fc16382f109f2 0x9c4008883108a 0x220a5c0c30c12 0x2af20bbc027164e) (w 0x1b84060418f8666 0xc6c58486ed030e 0x220c31f83610152 0x2582054c1591002)) (q (w 0x822060c669018e 0x1a141a78629163e 0x2c240c3884b0c46 0x1da422f8d190182) (w 0x9f414086e90f22 0x1f6c2cd80a904ee 0x4295852d0c12 0x200442288830e32))) (q (q (w 0x2431f8159031e 0x21fc0a580c302ee 0x1d8c3c84001804e 0x10459a816b030e) (w 0x200430480010f5e 0x601380c30c7e 0x2004c6090185 0x3540bd404183fe)) (q (w 0xcdc55880f31172 0x9c0008041023e 0x21e402040a98012 0x2a43d7829d105e) (w 0x401380c30012 0x33a432982608003 0x81441788791112 0x1f6c0008db70c12))))))) (q (q (q (q (q (q (w 0x2aea000c0c3004e 0x3c408840278c6e 0x2582020c1590412 0x2dac59c8bff07e6) (w 0x2ef431b847305e2 0x64c2608a771942 0x18fc352850b198a 0x2600080090186)) (q (w 0x1ea40c08da31771 0x18cc31b802706fe 0x242608a7704e2 0x30a000c0010186) (w 0x1fda000c001167a 0x12aa004c80d066e 0x165a054c53d0976 0x30641a88a10696))) (q (q (w 0x298a061c2e717bd 0x18ec5be40c7820a 0x31e25d8835018e 0x21dc08fc1051069) (w 0x22840b382d28297 0x201c09788e482ef 0x20d42e48b6f0316 0x8a416f412f8b7e)) (q (w 0x2234097881f0542 0x20d42e5814b02ee 0x228406080c71106 0x12fc32340c790ee) (w 0x21dc063889d1142 0x5400f8754818f 0x12fc470412f8036 0x36c37c862e8297)))) (q (q (q (w 0x2ec6c186ad0e5a 0xf7410d85cf1362 0xbca0bbc8510b9a 0x11042b1851f18ee) (w 0x1cd40e181e102ee 0x1c74391871f0dce 0x169c2d4804f0732 0x172c1e9821907b2)) (q (w 0x21dc450814b0b9a 0x2232063c0c70182 0x227406385bf05a6 0x30443b88a10296) (w 0x543aa40c182ce 0x2aa4644850f0036 0x2a4c32987e91a0a 0x12ec44140c78a7a))) (q (q (w 0x10bc1a480c68297 0x14f465a86991526 0x170c2d340c794a2 0x220c0a580c682ef) (w 0x21dc060811f106a 0x5a450140c19142 0x172c2e185a8818f 0x12d448c411f8b9a)) (q (w 0x35c43487b508e2 0x414465414b81be 0x6c641a887702f7 0xb8a0e1c5ff14f5) (w 0x12ec68241f59372 0x7fc3ce875483ff 0x7fe15082e5121e 0x4be27f850f025d))))) (q (q (q (q (w 0xb8c0eb86a51a59 0x173c3f48685065e 0x7d2102c2a10b96 0x81444a811f0366) (w 0x41415085cb0b9e 0x4be09781ff100e 0x304097814b103d 0x4be0d8883510ee)) (q (w 0x21dc09784bd1139 0x1d52097c8770a7e 0xb720a5c0ff020e 0x173c342832f020a) (w 0x2c2c25741b18b96 0x317425b85030296 0x11c43f4857b137a 0x280423184b28297))) (q (q (w 0x6cc08f88950746 0x4140a582e310d2 0xcbc28f8807000a 0x6c4342896505ca) (w 0x21dc2e585cf0fd2 0x21da08fc2a10cf2 0x47c44e40c38186 0x21a2061c8830186)) (q (w 0x41428f8b2b01be 0x30c40f867912ca 0x20d443b80c1025e 0x11443068cf88183) (w 0x164a061c21f07c2 0x7b42d481870aee 0x1064314849c823f 0x1740ed412f9762)))) (q (q (q (w 0x346a0a5c5b70b6a 0x13fc62241b189fe 0x19bc4cf84e883eb 0x195443084730ce6) (w 0x1e320ffc1f509fe 0x55e0aa8157182a 0x7fc0008d0d1029 0xa840dc41ff83ea)) (q (w 0x301c43741b985ca 0x1ff40dc882b0616 0x2584193831100d6 0x195427f86730fa6) (w 0x816000816f0f1a 0x1ff2104c0f30221 0x281c0dc886f0082 0xc4410282091056))) (q (q (w 0x258441e8869064e 0x13fc33980010fa6 0x1eac0ab8c330caa 0x13fc0ff81f50002) (w 0x218426081b08083 0x1060d884bb0082 0x55e0c181850c79 0x6e640a8011102d)) (q (w 0x40fac0110eb9 0x64102c7d703ff 0x12aa104c01d0026 0x14ec42f420d873a) (w 0x87644b86848437 0x83629d84bb0419 0x541b68b0b0dad 0x8a625d801b003e)))))) (q (q (q (q (q (w 0x1ffc43d85c510e5 0x79400883da848b 0x9c629a81b084c3 0x9d608380ff06d9) (w 0x2672012c0250221 0x161a0e0c1c1072e 0xa3405b41918322 0x7ec16e40b788be)) (q (w 0x7ee46e810505c6 0x31b214ec53d16bd 0x70a02ecb3100ba 0x1142d541c3873e) (w 0x1163f281110086 0xd7a155c27b1635 0x10c67942b3968e 0xb4401281110536))) (q (q (w 0xc0655982b3059a 0x1d82182c63b0955 0xc1e1978337053a 0xc2e41680111055) (w 0x280a020c5390081 0x1014123434982c6 0x4431424787c2 0x143ff43698022)) (q (w 0x16e21cac817071f 0xe8c1cbc181030a 0x151c60143af8fae 0x40dc43b58a9a) (w 0x26dc37443d1902e 0xf4e1cc8a8d0e3a 0x624496823503d9 0xb3c14d86e887b3)))) (q (q (q (w 0xf4c2fd8b4d0ed2 0x177c5e643d3801e 0x194c238815687bb 0x101646c852e82af) (w 0x2ee2204c33719c9 0xb41a8440f8cb2 0x194c34b8a4686a3 0x6140bf8bba884f)) (q (w 0xeae28883aa8857 0x6160c2817f1299 0x103a220c5091465 0x1c121f2c3eb07ca) (w 0x23dc3e1433b8676 0x5fc0c180df1542 0x16a45d385a687d7 0x125e0a18772881f))) (q (q (w 0x42224cc45d0091 0xa84661449f820a 0x128e20e83988943 0x12ae06880dd0d69) (w 0xd72266c0cf0d59 0x28b21aec5791146 0xbfc42581e70462 0x341ae836106b6)) (q (w 0x136a001c5790006 0x2b2c006c5791146 0x135400182fb1582 0x33c05e862f13a2) (w 0x2ba001c5790222 0x198415f41e780e2 0x1a9c63e42ff8c6a 0x1d82268c88906bb))))) (q (q (q (q (w 0x21ba26ac0fd0206 0x141400a44d78fba 0xea450d44db8a2e 0x226c30c80ca89df) (w 0x224c238818711e2 0x12dc01d84d506ea 0x282410a886f09ae 0x135e43784b710de)) (q (w 0x13de11e823506c1 0x21f227cc475091d 0x85443784d70002 0x135e29a8aa8842b) (w 0x1232288c3a30dad 0x14342e9452b8a0a 0x155634f8b5a8a5b 0x15c61d18609102d))) (q (q (w 0x160e585839d0029 0x6e22c4c4fd1805 0x12ba0dcc47f15ae 0x317459585490b06) (w 0x1c52257c10508e2 0x11645ce41b98372 0x5ac3038c03010a 0x1676119835a8b2f)) (q (w 0x2f020b8c1710ae9 0x464096457588a2 0x13941bf8c028b3f 0x13be23884ef0a22) (w 0x15ec01a88f90b11 0x12d423884ef0d8e 0x1386270863c89df 0x4422c4c5e1179d)))) (q (q (q (w 0x18403c878502ca 0x11c447880e9154e 0x10a42a48c028b47 0x36ec51485a308a2) (w 0x10a625b87dd0d8e 0x10a621484ef1031 0x186a277c0fd0ef1 0x41425945a384ee)) (q (w 0xef61de84928b63 0x10ec22f896f0f09 0x124e22d84eb1032 0xa603380290149) (w 0x157c40a8c711031 0xf441fe83f706ee 0x2961ba81b91046 0xe746018c9f1b29))) (q (q (w 0x14441e082710d8e 0xf4422d84bb0d4a 0x1e8a1fec1b91046 0x159427985c992e6) (w 0x17360dc882307a2 0x13cc274811b0f45 0x174e2b185650a3e 0x20521dac3b51839)) (q (w 0x25e42148619934e 0x1b1c1d18dbb130a 0x1f0c0dc882307a2 0x17f467f83b48c8f) (w 0x208c1e886530d2e 0x19542e943b58372 0x11442228c0308ee 0x10a440a843b0926)))))))) (q (q (q (q (q (w 0x19460dc882307a2 0x102419b8d191201 0x12cc2d880e9101e 0x19860dc882307a2) (w 0x199633a860f0ce5 0x198431b8b430c66 0x147c2948b4b0ede 0x15942b184eb09e2)) (q (w 0x206c2df881f1022 0xf4421488150746 0x1b1c1da882502ce 0xf12334c1b91046) (w 0x300c33280770816 0x9c5ff8b430ef2 0x18cc31b847908ee 0xf4436383a31b76))) (q (q (w 0xb42013c1b91046 0x1dac4d583370086 0x19840688111101e 0x14a425980e9020a) (w 0x20442b080dd0a3e 0x59c0dc882307a2 0x19ee4ab880e8087 0x19f62dc88ed0366)) (q (w 0x19ee0d981d10cf5 0x19ec31886650b75 0x10c27585590cfa 0x59c3288669004e) (w 0xe8c40d85bf1b76 0xf4421488150c8e 0x208c36383b5104a 0x32fc5c940278372)))) (q (q (q (w 0x347c22d84bb07fa 0x10a432380271032 0x208c1e886c70746 0x30a460140278372) (w 0x15d43108493088a 0x1732021c0270bbe 0x117c601878502d2 0x206421d8451088a)) (q (w 0x10a440a8027196e 0xed60dc882307a2 0x10a440a8973134d 0xff60dc882307a2) (w 0x19d456581250a39 0x192c57483110466 0x12e419d890106b6 0x238a2bac167066e))) (q (q (w 0x2dd43bc81f70406 0x16c431b847910ae 0x177c0d187c3020a 0x9c0dc882307a2) (w 0x17c440f85748407 0x177c1da861b07fa 0x10c34b8825101e 0xf4465b88190852)) (q (w 0x80c0dc8823004e 0x10dc40e85c30fea 0x160c60184330386 0xed430d87c307fa) (w 0x208c1e880270bbe 0xbbc6bf42038372 0x1a2428f84ad0966 0x203c204833701d2))))) (q (q (q (q (w 0x9bc13987f51516 0x15f469f860d0b86 0x29e41c086390c6e 0x186c2f8820307c2) (w 0x10c34b8825076a 0xf4401385df0b02 0x300a021c1b91046 0x34fa101c5490a9e)) (q (w 0x68c1c487f50b86 0x208c01385df0b02 0x15f440e42ef8372 0xed63fa823f0b86) (w 0x9c21fec16906bd 0xf4440c8d1f0976 0x2092214c1b91046 0x203c1fe833705a6))) (q (q (w 0x15427743fd82d2 0x300c1e484331196 0x12ec22d87c30b06 0x278c02ac6170a1e) (w 0x206468f842908b6 0xed42d0865705de 0xf443e180270bbe 0xbbe02181b91046)) (q (w 0x7ee1fe82a703f5 0xa3c2d0878505de 0x10c13b83b50516 0xf443e180270bbe) (w 0x51a013c1b91046 0x208c1e8857b006a 0x29c40740358372 0x20943408337023e)))) (q (q (q (w 0x24041698561065e 0x327a021c5df02ce 0x13ac0218819041a 0xbcc3fa827707a2) (w 0x15f440e86370c72 0x208c01385df047e 0xc440be40438372 0x10c4f186751032)) (q (w 0x9dc2ef823f0c62 0x29e2ef87c48087 0x6e441181fb07a1 0x1f0c2d0828b04ee) (w 0x15208fc28f0f0a 0xf4440c8d1f0852 0x47c0dc88230926 0x1e1432b8163014e))) (w 0x10c0d1828f0b42 0x10e2ef87c304ee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14295179351),(1,17282053283485685419283147776415940627),(2,1026920227353051177),(3,1491011),(4,1144014372185038888),(5,1035945020404588631),(6,468430992873742368),(7,66527433515093),(8,712789),(10,119860593524869),(11,140752723869884),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,2147663877),(19,12080455732),(20,360305563516649477),(23,8486515706431924699238),(24,5963285945831363328468749115490313),(26,125908377042996),(27,125355601207437),(28,8523726907),(32,1153045214362804308),(33,125906162425908),(34,36573843430036157654892551),(35,14508290530588405591506951),(36,1013430876867526816),(38,56631157776391),(43,1035923583082487951),(45,9150440845105727586454),(46,140203236565127),(52,468429889603969029),(62,6308945939),(63,74961370777932934717407352),(67,7231902889800170012805),(69,436899746557763616),(70,53332622876701),(78,67102983767830900373586054),(81,151043193563002863555249766407),(82,6641282781780017455156),(83,1126025815688347680),(84,1148541614467727558),(85,110621398517228527652814911),(87,7674566190327542120583),(88,932340241695645832),(91,779210706197250184),(96,7181353014),(97,1144040762948034725),(99,53330340814865),(101,468430992873914404),(105,125909249695949),(112,124809201172684),(114,123709689569415),(115,572024229395554336),(118,2150192940044241205894887984447516),(122,4685941425714160517175),(123,77380034168461628520775712),(132,549700692145365843807141281937),(135,16846201028),(137,463918595073040425),(138,127005673316405),(142,38387158331941710465400836),(147,477417848076312605),(151,3837386685927398170694),(157,24741763350557),(158,1004423675800428684),(159,122060489269405),(161,69825498636343),(162,68007870329103000978653317),(163,995412629463138356),(165,8781690634856698331304),(171,140202162692259),(184,77379554481080115716661393),(186,16711606441),(187,4464607518428148318249),(188,17114652862),(189,123709488226487),(190,6510051376),(194,15369674915),(198,3837377684775725506565),(199,69822948048925),(200,3984965149814423920645),(201,15101239501),(202,139654687866964),(203,10773348927599370608644),(213,8707894651362471149736),(214,6715317457704702353462),(215,1026915284316102788),(216,1153045214564933848),(218,571987392802971689),(220,16711581748),(222,631418941572030871145016434838),(224,56630687752199),(225,15504023759),(226,10847144907794660253702),(227,8191286718314249928849),(236,69825297342519),(237,819750800968704134),(238,1116993323036344440),(239,1035923583082487942),(241,3911007014740023287814),(242,981902380337037398),(243,936836693155217543),(250,954843394345042007),(252,4685945929314459148375),(254,454896551270432809),(255,657599221734514775),(256,1319612968828518444),(257,1004420928095289396),(258,7895940630560291979385),(260,14362632313),(262,123709488251087),(266,139649050722388),(267,468429893160771601),(269,9445746396616225120463),(270,4685968447862754230310),(273,2150190453584585946956089465880620),(276,8302016736099391078562),(277,722988418740655753939327975428),(278,102266259734690),(289,1153022671824756909),(290,9150611998933997396054),(291,76775497444672370961154222),(292,1117014217918627960),(293,837766849014022289),(295,6936768500367971557521),(298,468430989786751023),(301,30239925592079),(303,38387305779770969647456262),(304,981902380739707084),(307,860289795288826018),(312,1153045214363582679),(314,7932987261437885997188),(328,123155772080181),(332,14631444613),(334,140202833797310),(335,21103644608687471038461502757770887197),(341,262470492148165809932798926895),(343,65894242622850079749456006),(345,279253416621113366),(348,101716100571221),(350,34088820334630),(356,33551602663459632861003820),(361,140203101265952),(383,141304090001589),(384,32038969469258819210313750),(386,999917878962077875),(387,68010010110873807918456887),(389,117661972742198),(390,124258908332187),(401,9224435007324792570013),(406,9445881521098727366875),(413,69826370822199),(415,722988418703555085364703068164),(417,1148522920622260386),(420,4026867729),(424,2150190454491575450563941530673191),(425,140754603008175),(427,4021732515179024228398),(430,16711950549),(433,80273342496835),(436,123153423269975),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(445,1040457422433869993),(446,123155772080213),(453,1031444175731146949),(455,8412679167448890220630),(456,1026937276964839556),(458,8412679160297299820596),(459,15503769763),(460,1468220762757849094),(461,17114800335),(469,8302034751047588905117),(471,15503482966),(475,9194176534),(478,990910679573209225),(486,9445723857174792601762),(487,53330475032593),(488,117659824758836),(489,6328060360181297961070076001270360651977022056877330660638724),(490,17114562748),(491,125909249401001),(492,3837386693621563334694),(493,981901280825409620),(494,15504023716),(495,15053020595190753755202),(497,923326993851793540),(498,140202431127715),(499,572024229798355023),(500,932334193106534532),(501,1335381),(502,572010483016982557),(503,986377388634980484),(504,468429889603969032),(505,119860593524899),(508,53332622811168),(513,3020136465),(514,262472306053458114634320543810),(516,69826370789398),(519,98531513050719486512644174),(525,9445723876418863530172),(527,14905541226988136898592),(528,2751643665),(529,127008761045158),(530,968383332164452484),(531,17114636476),(532,120408603623476),(533,15369535651),(534,140204444541154),(536,1035953269560516713),(544,9445746394417000456352),(547,1071978770998018193),(549,77379554490089513927573649),(555,8191286718314249896081),(562,6510067772),(567,14351972260597132320786),(574,619038331847659695132846284983),(576,74961075454361527884324984),(578,9408654724793481052317),(585,121510062096436),(587,55011511845290076996902999),(588,1013430876867133585),(589,15369732309),(591,549710363957796167558135783569),(592,1148542163887775925),(593,1468225711097044998),(597,222656809418758),(599,972895731307700386),(604,69827176546359),(606,16711950551),(614,1769950940997140484),(616,1144051208844984416),(617,14757823148216879308818),(618,1144032512986611838),(619,1013430327178879126),(621,995412629462950021),(622,1153040266158547149),(623,120960574963845),(624,1017936126030790834),(625,122602056810525),(626,127008694296791),(627,53330475188253),(631,7932910682650155450420),(635,7315234848),(636,118761551593619),(637,262471399174598936929398964252),(648,1040455223477985476),(661,986407079945846941),(662,8302034749398522790045),(664,17593662578695),(665,968391024383344672),(682,1148544913673683120),(685,6494042131851214160008),(696,127006949146676),(697,1153045214564909216),(701,125908847091925),(703,17114800353),(705,981902929958592674),(708,127008962617540),(711,140751784026269),(715,72241361313134381284597812),(718,34088149164064),(719,846779545021554828),(721,130857723101233),(727,125906363785385),(728,999917328870719671),(729,140754199961781),(734,571983915489803958286568579094),(739,140753327849533),(740,986406527974146076),(744,855784546662424726),(745,41542837540672636849528329900439011360),(746,47832446869511),(747,115461003124883),(750,200118431744044),(756,140753461969069),(757,62870636630565721706995752),(759,77379369946068889254510749),(764,1648378493358686254),(765,1648386740299874350),(772,15503622231),(773,1823994136525684742),(774,1144045712428351662),(780,116560313417780),(800,32038969464754120205418502),(813,8302034753247350358161),(816,60816684022086576825513808669109239860),(817,14227832899),(818,137454994292924),(840,5152286701149666038394332898271368),(841,12684369982),(842,51683154124822),(846,140204444491992),(852,1751936540138848260),(853,69825095983126),(854,1769950938648330244),(856,1121500773102297238),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(860,945855437886111891),(861,19948751844240868136501252),(864,463926292258414633),(866,3350799),(868,17114243245),(869,68916594074378699415814276),(871,136349911810081),(872,31435797989182994966487072),(874,3252517),(877,12349513891),(878,25389877416327517659250692),(881,1117016417612955768),(883,3350823),(884,1769972931565568044),(886,1783483730447679532),(888,1819512527466643500),(889,1842030525603495980),(892,14499402080404399087634),(894,14352044320389790793794),(895,14499618272979467206722),(896,14794766178158820032578),(898,69826370846779),(899,3837386693624248025165),(900,3350845),(902,468429889805295621),(904,117110270566547),(905,136903425523796),(908,69822142816288),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,4026900497),(916,14610298737421724516418),(917,15052948535398095282194),(920,436891497200328721),(923,17114603727),(924,4464575992130506661895),(925,4021795574921199894572),(926,30239321489415),(928,140202162430114),(929,12684083232),(931,130857722839185),(932,1148539965535436957),(935,257522056647699677509469937670),(936,8523287566048020906046),(938,80273342496875),(939,990887586406047889),(940,756685010740740136),(941,1026900988382969956),(942,954843394345042004),(944,1143994578694602878),(946,108312969494662),(950,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(955,1008886589873487968),(956,810728206269186100),(957,657604719426961424),(958,85771570913308),(960,1040432681274671254),(964,1022421581367271574),(971,262474118076930293647676858374),(979,47831507533831),(990,136351858475049),(992,7674764365205163180177),(999,3837377668281373466665),(1000,544992186539229222),(1002,544996034964398118),(1008,130857387729111),(1010,544992186538844167),(1011,1040455772025577607),(1013,140752857825467),(1014,1013431976379072662),(1016,15101173936),(1021,8412544059460740776073),(1028,572010484829118496),(1033,1117012568181407864),(1040,1013431976379195575),(1044,1031448024222597253),(1051,1819524075560099884),(1055,995412629463040040),(1057,126454307012693),(1059,436899197472735261),(1063,8486529217774857560160),(1066,118761551274131),(1069,1116972980930379896),(1077,15089679871965743341574),(1084,127002116546615),(1099,554003234286264358),(1103,468430991934283783),(1107,828761848849604741),(1108,855785096552554646),(1110,14942254549158953484317),(1112,1148536666665402575),(1113,32039855016569795229794310),(1114,9445881510652158427293),(1119,138003475005653),(1120,140203101954205),(1121,34088551882774),(1124,846764701413171340),(1125,123709488226454),(1126,118761551708293),(1127,140204444582108),(1129,130306355789908),(1130,495453140528439366),(1131,51682885427219),(1133,136349911810133),(1134,105015642783906),(1135,9445881505701738938530),(1136,17114800344),(1137,7932847631706153353351),(1139,1148519072331612310),(1140,15369781444),(1141,15369781461),(1143,15101255893),(1145,279256165937225769),(1146,572017632124526614),(1149,140754603049148),(1150,6641535016898080571444),(1151,122060287959175),(1152,6510067760),(1155,140752858087612),(1156,9261094287949012394078),(1157,262470492037476332793191841836),(1158,727940178971597763232290635782),(1160,103366442524819),(1161,127005875118215),(1162,1117014217448464504),(1163,117658213859413),(1164,118761551708317),(1165,123709823770784),(1166,140752253984956),(1167,140751247212701),(1168,118761551667357),(1169,32040371606481295364235305),(1170,101167352160413),(1174,486445391383175204),(1175,140754199945385),(1177,69825498669118),(1178,140753462141136),(1180,999920078253867162),(1181,9445746397715736690893),(1182,9408654726442077364369),(1183,1153058958661296285),(1186,9445746397716005126301),(1188,69822679760934),(1191,1017933926738911410),(1192,118761014722696),(1193,274854729019115366590001463342),(1194,1148544911860490293),(1196,16711852216),(1197,140754603065566),(1199,57177356419077),(1200,103915996954786),(1201,57177826205701),(1203,32989040255012),(1204,32040223973969267557703684),(1205,101167352160420),(1208,69822679744544),(1209,14698602653),(1210,4058752127206357917734),(1211,34088551882790),(1212,103915527094429),(1213,463926291520200745),(1214,468429892288651341),(1216,140202833838225),(1217,8707894651356564856914),(1220,121502545199136),(1221,69822679785510),(1222,125908847075538),(1224,2040033),(1225,69825498677335),(1226,17181909205),(1227,69823804758733514997424190),(1228,1148555905367113890),(1229,572010485164728352),(1232,572010484829044791),(1233,11878760480),(1234,9445881496356494000285),(1235,12080873557),(1237,1787965337157812228),(1238,1148554259388268664),(1239,1076417492459233350),(1240,53329065590801),(1241,1076480171736342663),(1242,846777897297813668),(1245,1153061707843215536),(1246,14430150789),(1247,851279847053607069),(1248,7674624745369370738828),(1250,7674638254518985392264),(1251,101167217918125),(1258,436900846605959197),(1259,137454054449309),(1260,123709889871900),(1262,47833453936695),(1264,140203706245310),(1266,8486511172590022500448),(1267,139648446742613),(1268,140754603065534),(1270,1126024165952250003),(1271,9482657902461023068242),(1272,945856537599066259),(1275,8523595835),(1276,136905171271856),(1277,990912327162527901),(1278,2040024),(1279,9445764411011915595933),(1282,97315302334496),(1283,17114603703),(1284,118761685950660),(1288,100066027806774),(1289,936844940499099784),(1290,1013428126947508360),(1291,16711950520),(1292,127008962560166),(1294,1876131),(1295,1148539963052564642),(1296,8707854090377985540253),(1297,77077839553011175226343452),(1298,932341890627543180),(1299,60150848751903525773131908),(1300,127008492937429),(1301,314470321470415540720478142508),(1303,1071983720276615343),(1304,995397782700515474),(1306,140203236188322),(1309,120960574963917),(1310,1040432681274720431),(1311,8707854109071897624645),(1313,846777897163235461),(1315,140754267447484),(1316,1153061708313157822),(1320,9408852906269715513494),(1321,6789226075723526119559),(1322,123709689569413),(1324,1013428127887048880),(1325,92369446412328),(1326,77380661146095355977703586),(1327,828762948898250902),(1328,495453140528439334),(1330,828762948696850495),(1331,8117414159882596360325),(1332,468430992873930790),(1333,140203236565207),(1334,1116971880478548009),(1338,4361173682034490242070852326752391),(1339,123709555384530),(1340,15369781453),(1342,9445881505702812680354),(1343,136903694672041),(1344,454896551404675113),(1345,69825297080375),(1346,14430150852),(1347,140754603065559),(1348,1747442840008957956),(1349,968378385771675814),(1350,32039670540121858879045636),(1351,743151119899574340),(1352,7305658333200229924999),(1353,140754602934462),(1354,752158315597078564),(1355,752191854459879465),(1357,1787965339640979460),(1358,495452590638030889),(1359,25994340335139282386731012),(1364,999919528296767638),(1365,118209647976595),(1367,572024229395554366),(1369,4161200147),(1370,53332421550148),(1372,572010485097603104),(1375,1842030525804879918),(1376,468429893160902701),(1377,15369699541),(1378,468400752277372945),(1379,127008023109777),(1380,1126017017448865949),(1381,32038784983802034472189980),(1382,25389877416327517323706372),(1384,127008023158934),(1385,120960709206226),(1386,14430150813),(1387,2040023),(1389,3837386691973973729321),(1390,2576128491365168170659189658861612),(1391,1153061709118283964),(1393,1117015317564457080),(1394,136354073288824),(1395,222655534047238),(1396,69822679752751),(1397,126454776930409),(1399,7674638256169058181253),(1400,17114800341),(1401,972895731106373767),(1402,14765711573),(1403,855787295844221085),(1404,441397847553171511),(1405,463901001746030614),(1406,1117010915222388856),(1407,69827176046639),(1408,14942159958721828036612),(1409,69825296998447),(1412,1116996073828974756),(1414,9445804952206936891567),(1415,140754602934455),(1416,17114579127),(1417,14430150749),(1419,110621398422651286210592814),(1421,32039854998555396720312336),(1422,101167352012950),(1424,9445858967912862564514),(1425,8707854098071546609758),(1426,490934144717955118),(1428,378344154771636230),(1431,17114710238),(1432,140203236565190),(1433,1819512527466668073),(1435,125909182357661),(1437,17114579134),(1439,262462330902642123870004674578),(1440,131404324577447),(1441,130857387704535),(1442,4685941425713019543593),(1445,122408425186410819356295234),(1446,468430992672219143),(1448,486445391383273513),(1449,3837386691975785865248),(1450,1837514832556367876),(1451,184724061036560),(1454,486445941273698372),(1456,119688342092277903713206338),(1458,15503843494),(1459,262471399174571914231451533316),(1463,544994935452770340),(1464,1008927826861736032),(1465,1004420928631717972),(1466,15369781412),(1468,69822679760918),(1469,1148543813289418914),(1471,1013430876934627488),(1472,436895898266763281),(1474,8523395679381877997718),(1475,968375087236792486),(1476,118761685926095),(1477,69822679785494),(1478,8523413684433464918150),(1479,15436906723),(1480,118761216065669),(1481,8412688191693260423366),(1482,4161085457),(1484,9445881514500113580177),(1485,140754602860749),(1486,936844940499099788),(1488,6789217068525882196125),(1489,6493974569610130817159),(1492,2040021),(1493,999917328870326407),(1494,56628540227631),(1495,17614360195764928077450771906454241284),(1497,1765480330611507246),(1498,7674638256168252850309),(1499,69826371084375),(1503,140754267447516),(1505,1026942217787015196),(1506,1067410293204492356),(1507,140203236532431),(1508,120960977641668),(1509,125909249466541),(1510,129757876101284),(1511,129757876101316),(1512,6457112614906776092808),(1513,15369535652),(1514,972895731307823254),(1515,2039992),(1516,1121527164602982497),(1517,2211040168855196347782115659120706),(1519,16711868600),(1520,15369609380),(1521,1031448024491663570),(1522,68010194880083211127767208),(1523,1153051262080164028),(1525,1153045214564901024),(1528,8117414157133615865989),(1529,1148518522240155798),(1530,130857387614374),(1531,14227628085),(1533,1153058409174237352),(1534,441397847687389234),(1535,15503999183),(1537,981897982156111924),(1538,1013431426421997652),(1539,140754602934447),(1540,1153045214564942039),(1541,140752858144956),(1542,120960776315013),(1543,4161241117),(1545,125909182677180),(1549,544991084745760809),(1550,1153061709118496990),(1552,15101255815),(1553,17114636508),(1555,1153061707440578750),(1557,1035953266741813289),(1559,9445858991555382550709),(1560,69824827285557),(1561,1153045214564941984),(1563,1153061708313141438),(1564,140754602811582),(1565,1126029663510429853),(1569,140203102290116),(1571,1153045214430691535),(1572,7896165820435117408342),(1573,7563957791726800871560),(1574,2089135),(1575,69823015346224),(1576,53803323994527483543601180),(1577,104465954168995),(1579,1153052360450580625),(1580,69826371108919),(1581,1153061709118496958),(1582,14430150861),(1583,1153061707238989887),(1584,8191322758109539254407),(1586,118761685901447),(1587,120960776315027),(1588,125909182677205),(1589,1116968032187777040),(1590,140203236565158),(1591,1148519072331612326),(1592,123709488275652),(1597,121510330744860),(1600,1008927826860834844),(1602,423386197889835030),(1604,9445858986605231325346),(1609,441403896880578610),(1610,257522057164208510473557360676),(1611,138003474981060),(1613,9445746396616225054880),(1614,127008962699430),(1615,1013431426019131444),(1619,1153045214430666912),(1621,123314344747336099095494722),(1623,4464575992129231691817),(1624,6715430063638774726684),(1625,468430988847120391),(1627,15369773232),(1630,140752186679453),(1632,33539064520742),(1635,1153045214564942037),(1639,981897982155915292),(1640,1013431976714281105),(1642,10773348927599706152964),(1643,51682885427238),(1649,9445746397714998100125),(1650,572017629976780822),(1652,17248010336),(1653,124809335447748),(1658,2150158271677774314969489413120046),(1660,130855843766437),(1662,1008926177124515936),(1663,17181819085),(1664,14905446626106859135008),(1665,4058752127205888016406),(1666,999917878961954963),(1667,140752857989296),(1671,14228357173),(1676,1648378493358686257),(1678,47832917008437),(1679,141299324551220),(1681,463904850171043881),(1683,4685972946511357853718),(1684,8117526766911281094678),(1685,65894242622850078675615876),(1686,1153042463034032290),(1687,14905541229190247309356),(1690,121502545084448),(1693,77380661366784932395278498),(1694,17114652855),(1697,1819512527802261548),(1698,1819512527667970077),(1699,981897982156128310),(1701,824256600089084054),(1702,1148539965535592610),(1703,1035947774888738918),(1704,7674728314963237724242),(1705,1153061706232332450),(1708,981897982156013608),(1709,9445881521098122952866),(1711,140200551743650),(1713,1040401339421220919),(1714,7231862353554427674757),(1715,1153061707440685213),(1716,114362363207689),(1717,1819512527668027438),(1720,140203236171938),(1721,1148541614803034274),(1722,55528894382125),(1726,1067443828376248418),(1728,6863013048721104756898),(1729,224855832674310),(1730,138000387637410),(1731,17614360195764928077432756408097587204),(1734,34088014839825),(1735,125909182677156),(1736,1008906931979452512),(1737,8523220015354763034774),(1739,8117414157133615882380),(1743,1148521821110550685),(1746,572013781216305193),(1751,123155772080161),(1753,129757070459037),(1754,125909249466501),(1755,8412724196295184293984),(1756,14905446623357140467741),(1759,101167352160406),(1763,1153042462564171933),(1766,9371765697908786765878),(1772,981899631423553588),(1773,1071986467646333095),(1775,101167217746067),(1776,1153051260939264175),(1779,1130530512345333922),(1780,67102135271651103980306574),(1781,9445746396616225063069),(1782,436900846203306001),(1783,262463237855265752722788368388),(1784,1153058958929928349),(1789,1040432131183337622),(1790,9445764413760694665373),(1791,125907839983761),(1792,16711590057),(1793,1130507972356915350),(1796,8191340761509778399382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156314857713dd 0x103c027886b0e45 0x1a0402a85a70b52 0x15942b086210832) (w 0x9c24a84eb0926 0x10c65b88190bbe 0x20740f08035102a 0x6e441183d106f6)) (q (w 0xf5c6c04055901e 0x19d431886571c06 0xcbc2ef87c300aa 0x2a5c2c94055901e) (w 0x2c0208fc6311c06 0x7cc0f686f112c6 0x27bc0c3822f08d2 0x207c40885930356))) (q (q (w 0xbcc3c441a38fea 0x47c0538a470346 0x203c08280550fea 0xcbc17b83370672) (w 0xb4c1af8311104a 0x9c2ef83d106c2 0x20540218cb71032 0x1560dc8823006a)) (q (w 0x10c65b81671031 0x37fc4b98c02814f 0x33d420a843d0f0a 0xfe42b18b030f46) (w 0x207c40889d513ee 0x209455c805507a2 0x32dc40c80a705a6 0x208c01a88150086)))) (q (q (q (w 0x16c4407411f8372 0x68e31284630972 0x121c1fb802d12d1 0x186c2f881a30357) (w 0x147c40f843b0ab2 0x165c3ab41a38a52 0x208c1e889730f86 0x34bc48541fb8372)) (q (w 0x186a11fc27f04f6 0x8fc3c2845f03f6 0x37620fdc81f1022 0x7ec2f8861b08a2) (w 0x13cc5a587a312e6 0x68c69a856509e2 0x2ae41e8881f1022 0x68e29481b91046))) (q (q (w 0x186c2bb85f1081d 0x25cc2c1845114f2 0x13cc5b087a30e3e 0x1f0c40f881109e2) (w 0x207429483d1092a 0x209408f81a30ae2 0x29c02a802705a6 0x208c0218cb71032)) (q (w 0x177c01a88150372 0x15dc4c141fb8b02 0x186c2f885a70c52 0x20740fd85650876) (w 0x47c0d183930ae2 0x29c02a82d3104a 0x20642ef8581004e 0xd440a8043196e))))) (q (q (q (q (w 0x1e404289c4806b 0x15604484128087 0x2b041b040a78706 0x13b44fb8add19ea) (w 0x15442b08563104a 0x16ac12e809d0a3e 0x20640b488d516a6 0x9c40f88110092)) (q (w 0x20742bc839d0726 0x1e1401a881b0746 0x3f462e881507ea 0x146c0538779022e) (w 0x25cc2c184510bca 0x208c1e883a50f86 0x2b745d9409d8372 0x47e2b084ed0dfe))) (q (q (w 0x1cec4d5837916b9 0x2cbc4128ab916c2 0x17c410b811f0a3e 0x11446a8b53001a) (w 0x2740aa816d1032 0x205405387790172 0x11442f28c5d0a36 0x20444b9858307ea)) (q (w 0xe4c01387c3103e 0xe8c40e8579074a 0x206c0dc882307a2 0x2d2a04ec785006a) (w 0x57440f88110e62 0x12ec64f856a8173 0xf4440c8d1f08b6 0x351208fc1b91046)))) (q (q (q (w 0x57c40f835b0172 0x1a041ce851f023e 0xf441d1881d0bea 0x2e63d181b91046) (w 0x17c405c8b2f1049 0x206c01388d50a3e 0xe8c40e8393006a 0x2e60dc882307a2)) (q (w 0x27542b08b131029 0xf441ce811f02be 0x27520b4c1b91046 0x317440c881502be) (w 0x2e40b482030a7e 0x208c1e8809d0f46 0x2aa204ec7850372 0x1f0c2f28583020a))) (q (q (w 0x2e60dc882307a2 0x8b41a082a71515 0x57e3e18289051a 0x6cc04e845f0c3e) (w 0x23542f885790b56 0x9c1c980351036 0x208c1e883a3103a 0x117c62b41698372)) (q (w 0x5a45a2880e8347 0x209404e81a30fea 0x206c46a85f1165e 0x20740138393006a) (w 0x6e441183d10746 0x59c58d85d282d3 0x129c265881506ee 0x2e45ae8583096e)))))) (q (q (q (q (q (w 0x17642f2865f0cce 0x27c3e1881f1022 0x203c0b485f3013a 0x2cbc41287f5168a) (w 0xe7408f88d50be2 0x9c1c980351036 0x208c1e883a3103a 0x203c0af861b0372)) (q (w 0x27422f87f5168a 0x20942bc85ab0366 0x206c46a85f1165e 0x20740138393006a) (w 0x6e441183d10746 0x186c6be820a813f 0x6cc04f828f00f2 0x9c46a85ab0be2))) (q (q (w 0xe8c40e85790726 0x206c0dc882307a2 0x27e04e845f006a 0x1e41478a8f0415) (w 0x2e40d98a688173 0x1e41e583750af2 0xe4c01a881b004e 0x27422f83a3103a)) (q (w 0x208c1e8809f0952 0x57c40740b98372 0xa240ef85ab0376 0x15e41d28393004e) (w 0x208c1e883a3103a 0x27401a881b0372 0x187a0afc0b90fea 0xd440d8027135e)))) (q (q (q (w 0xf441d1881d0726 0x27422f81b91046 0x132c515416982be 0x2d742c18189014a) (w 0x186c2ec85e516de 0x20940bb89f70be2 0x20440af81690d2e 0x15e41c980270f86)) (q (w 0x208c1e883a3103a 0x117c01a881b0372 0x1fd404f851f013a 0x14fc08f409d8172) (w 0x208c1e8881907c2 0x144c4d3409f8372 0x86c40c850b102a 0x347c214809f1806))) (q (q (w 0x208c1e888190976 0x51c30c409f8372 0x300c2838dc6814b 0x2e63e18979123e) (w 0x5841ad80a50b8d 0x2e43d18d5b0bce 0x2cec597832f04e6 0x1a5c329809f0f86)) (q (w 0xf444128551104a 0x2402052c1b91046 0x2e44d3411f84ee 0x208c1e88c5d102a) (w 0x188467f82690372 0x31a05cc5e508a2 0xc8c144878501da 0x1a0c19c864b0c46))))) (q (q (q (q (w 0x206c3e1881f0d12 0x146c4fb87f50bca 0x317440a808d0f46 0x27c01a802707a2) (w 0x1bf20afc1b91046 0xce42fb87031266 0x5a65608acb063a 0x20720d1c17d013d)) (q (w 0x5a42bb85791686 0x9dc309815f0346 0xfd440d881f1022 0xd4013808d13ee) (w 0x27c1e88c5d102a 0x16120afc1b91046 0x1e145928085147e 0x188c07680c70346))) (q (q (w 0x17c434486830672 0xfd440d881f0c36 0x27dc3fa85e508a2 0x9c04687a30a36) (w 0xf4462e8815006a 0x57c0dc8823013e 0xfc42bc803082bf 0xcdc41b80ed046e)) (q (w 0xa041e783330672 0x23f409840318dca 0x1e14042816b03ce 0x1e8c40f83110062) (w 0x1de44bc8d968063 0x2140b581e7173a 0x29c01880c70f0a 0x206c3e187a30a36)))) (q (q (q (w 0x9c04f85e508a2 0x63c14f4031806a 0x2d2c294803102c2 0x20443fa80b902be) (w 0x29404f83f5103e 0x205409289a68063 0x6e441183d118ba 0x12c447f84ee8173)) (q (w 0x5a601f8d8282bf 0x12ca0c7c3370e85 0x5a43bc847901fa 0x147c291852907be) (w 0x2741e8881f1022 0x68e0dc8823013e 0xc741098b171581 0xd8413d8cf483f7))) (q (q (w 0x2c6c381876903f6 0x158c4fb86fd0dfe 0x1e14147804283f7 0x2ae42b181fb087a) (w 0xfd440f881102ce 0x29c0d187a308a2 0xc405c87a30a36 0x11442f28c5d102a)) (q (w 0x206c01383d107ea 0x27c0dc8823006a 0x2342e44031814a 0x6e4411809f07a2) (w 0x24e408d89a68087 0xf4423b80430a3e 0x57a021c1b91046 0x2b4c40a40a58a3e))))))) (q (q (q (q (q (q (w 0x208c1e884770086 0x141c30c40438372 0x10c0188c03028e 0x292018c0311806) (w 0x2a6c29840439722 0x3445b08b1b1356 0x374291856512fa 0x2e60b3809e814b)) (q (w 0x17c440e8579081d 0x105424a8447158e 0x23c01489aa828f 0x11434085f51566) (w 0x68e38f8579081e 0x1c7c0a387850cc2 0x1b145a58b610ede 0x2942ac8cab09e2))) (q (q (w 0x10c25b88150172 0xf4424a881f1022 0x111420a809d1036 0xd404f80270062) (w 0x2cba021c1b91046 0x10c40742038c06 0x80c412809d0b62 0x6e441183d10062)) (q (w 0x4940ec81fa8087 0x105440d881f1022 0xd401383f90062 0x30340af41d9813e) (w 0x7644d38815096e 0x1e140b2856109d6 0x80c412809d088e 0x6e441183d10062)))) (q (q (q (w 0x17c462c415f813e 0xc4101882502be 0xf442d8880f02bf 0x10c04e81b91046) (w 0xc42a783d08087 0x10a0ecc1b91046 0x6e441183d10a9e 0x68c3c240438062)) (q (w 0x1bfc2ac81470d86 0x2d8429180a50e3e 0x80c412815f0172 0x203c3838b93094a) (w 0x9c24a881f1022 0xf8404e80351036 0x20542318445082a 0x207404f83d108e2))) (q (q (w 0x10c018863717fe 0x2d72052c1b91046 0x1dc1e2837517b6 0x20441ef81690ef2) (w 0x2d5a05cc579103e 0xbf405e86f90e66 0x2ae4317855f02ca 0x193427685231266)) (q (w 0x11405d80f8817b 0x51c3c281651362 0x2e4366871f0fea 0x1c1c05e87010e52) (w 0x20440ec8203104a 0x2740138495103e 0x11e42318445082a 0x27c1e88471102a))))) (q (q (q (q (w 0x20742bc81b91046 0x10c018863717fe 0x29416380351036 0x180c2a68b2e804f) (w 0xd605586868063 0x121a021c16b093d 0xb7a04ec0dd151a 0x163204fc2a901fe)) (q (w 0xcdc23240a5846e 0x2e60418a248157 0x2ac05dc23306bd 0x59c05ec3370602) (w 0x51e119830081f3 0x256a0afc6971735 0x194c3478c8904e6 0x31820d1c69702d3))) (q (q (w 0xcdc1e741d98206 0xe1c13a8ad083f7 0x84e06d84cc8407 0x99a097c417025d) (w 0x79a10bc3030482 0x35c3d641e788a6 0x90614081f0847f 0x1f9a133c0011079)) (q (w 0x15f45e54289874e 0xafc16b86b8853f 0x9cc17142ef8542 0x7a139c1d7145e) (w 0x16e417ec42f14f2 0xafa191c47b0afa 0xb56150830305aa 0x164c2068bff003d)))) (q (q (q (w 0x11f445482bb0b2a 0x11e423a86330afa 0x16da062c47b018a 0x15f406282d50646) (w 0x16e417e85b6818b 0xa84062863d0cba 0xc3418482ef0afa 0xa842be80c50c7a)) (q (w 0x164c12682c2818b 0x3ec139424d834e 0x74062824d045a 0xa22062c2a10afa) (w 0xae43b642738afa 0xb9406282730eba 0x5fe0bf83dc84e7 0x25841168de708f9))) (q (q (w 0x2f2c46e82a1147a 0x36d413942b98afa 0x932139c57d0572 0x9ca126c2a10afa) (w 0x9ce2be88eb02fe 0x1f9a15cc10515a1 0x17fc00a42d5875a 0x253c474836d071a)) (q (w 0xe5c0eb824d045a 0x31415085b90b6a 0xe8c2be827305aa 0xe2c2c840c584e6) (w 0x21b4008887a83af 0x9ce3138948849b 0x4c00e81570409 0xfac3e942058032)))))) (q (q (q (q (q (w 0x42c1ad4205840a 0xbbe2858c0485ab 0x2a17ec50b16e1 0x14fc410400b8b36) (w 0xc362898cd08607 0x1442191c16f0931 0x146c2f743418976 0xb262e582c886f3)) (q (w 0x8a2084c16b0211 0x1034123422987e6 0xdee2e083d8848f 0xaaa159c3350565) (w 0x170449142198432 0x86610c8cf48557 0x1552022c5bf0089 0xe042c4433588b6))) (q (q (w 0x16dc132814a871b 0x1964196414b8c36 0x14e44a2432d8d3e 0xd0c53e43978a02) (w 0x8161028342873b 0x18c44cc82650b6d 0xf3e2a28c1c876b 0x70c27283810451)) (q (w 0x25ec44043418682 0x4443243d190fe 0x360a1ecc87307af 0x161a1eec11101de) (w 0x2140f343f18462 0xfde3528be683cf 0x16d40d083b10295 0x52e5e78bcd0afa)))) (q (q (q (w 0xec6008800110cd 0x15ba1fec53f0619 0x130c2898c9b005e 0x219c1d888990d46) (w 0x353a017c8750022 0x15a40d884138886 0x130c35184dd005e 0x4443383b11132)) (q (w 0x144c3518deb10ea 0x219c1d888990986 0x14fc017c8750022 0x25cc209856c8363) (w 0x104e017851302da 0x104c29d85351a9d 0x5b41d54413805e 0xba0d8c4130362))) (q (q (w 0x30ea017c1b10976 0x2c3d541b192f2 0xeae00087fc8017 0x104e1e0840b1725) (w 0x2aca20bc50d1819 0x1aa414d80bf17fa 0x8e411586d30d66 0x15e40658b5d0056)) (q (w 0x46c28084e88057 0x11cc27e8be2817f 0x10662d288f48237 0x10a6480823308c9) (w 0x6e205bc083016d 0x152c34741b98b66 0xb9c324442f8cb2 0x114e15082de886f))))) (q (q (q (q (w 0x78a234c0670505 0x3e4077897115d2 0x190223bc1670156 0x11da23dc2c7000e) (w 0x346223bc2c7000e 0x7160e286e70ee2 0xbec6608039155e 0x3bc23d82331596)) (q (w 0x2ba4163800701f2 0x2ac19b8ab312e2 0x2d72055c47702ce 0x1a7c663447b8b7e) (w 0x124e37e8a8888fb 0x2e2125c28d0495 0x20c4e040b9851a 0x127e2f0861a8933))) (q (q (w 0x12960798d2719ad 0x129e438808d0f59 0x1872254c6a51269 0x130e2f28677042e) (w 0x169a266c17910e9 0x159c26144dd883a 0x2f1c60e81e50ad2 0x1f5c0bc832d0bfa)) (q (w 0x143c0f2432d8ca6 0x15040f244c389fe 0x9cc34244e98a6e 0x2eba139c3370376) (w 0xb424944ed81d6 0x124e352893a805b 0x8b21ebc00107ad 0x14144fd43098612)))) (q (q (q (w 0x79e0b581e689df 0x7aa280c7210731 0x14e405f42b5856a 0x6fc12a8262817f) (w 0x6fe19e825b0bea 0x230c16782591b0d 0x12dc2574255852a 0x96e2a785b084b3)) (q (w 0x5260a684350291 0x21ba0a6c91710c1 0x1f5a131c87d0022 0x1eaa19ec7d30022) (w 0xb8221ac7ad0022 0x219a257c05300a2 0x9a282c8750022 0x160c25945119642))) (q (q (w 0x13ee1fc84fa8a6b 0x21c21d8c3b110e9 0xf5c439453986d2 0x131425f830a87af) (w 0x35ac20f454d93fa 0x152c704441f8e32 0x159e00888708abf 0x12ca176c2ad05d9)) (q (w 0x9a2b4c3a90a9e 0x444314005800a 0x2b5c2b7c8710adb 0x17f452445719752) (w 0x26442b8442d885a 0x15d64df81348ae3 0x1616283851b07b5 0x18242c3c0df10c1)))))))) (q (q (q (q (q (q (q (w 0x16cc0138995097e 0x16ea2a6c54d0c86 0x15321d4c5ff0752 0x4443e454d8d42) (w 0x5c628981708b13 0xb0a2c4cad70b11 0x16240ca42a5854a 0x148629086948b13)) (q (w 0xf1c2dd89b30791 0x16560d989488b1b 0x262c07481b31709 0x11cc29545979716) (w 0x7ee0fd878c8a57 0x53a2d0c5190f59 0x2e420a7c093069a 0x394157434d94aa))) (q (q (w 0x34aa072c44f0886 0x1642c642af802a 0x10b42c4405980a2 0x10b62a6832f066e) (w 0x9a157c01b055d 0x47c4fc44439c02 0x162208fc5710bfa 0x1e3422f811f1ac6)) (q (w 0x3cc350842d0842 0x15343fe84bf10c2 0x13144fe84430ae2 0x12fc1c7411f93fa) (w 0xe3e2b889fd004e 0xa7c61786011b09 0xe3c2be8bd902fe 0x445eb86a105d6)))) (q (q (q (w 0x47e08f8571004e 0x5fe26284bf10c1 0x4540bf80df023d 0x47e4fe811f055a) (w 0x9a1c7c54919f9 0x14fc43942eb85d6 0x10b60ac877c8843 0x2f8c1e5847501c9)) (q (w 0x10b2072c3850236 0x303208dc1550cb6 0x140c24643cb8a32 0x113e3a080268887) (w 0x115a15fc2bf004d 0x3f425844578aa6 0xe6620a83988a9b 0x1a3220ac4550925))) (q (q (w 0x1ffa22ac605161a 0x1ac401345718022 0x16361a5842e8b13 0x12922d9c00110d1) (w 0x3cc07a84090b4a 0x102207ac01110ce 0x1a9422d86170be2 0x3cc24a81430a72)) (q (w 0x219c07a85bf11a6 0xf6a07ac8790022 0x2e744bc45b599c6 0xe5c1ed891f010a) (w 0x1f4c23086a51236 0xf6e09289d902de 0x9a192c325004d 0x66401341a5834a))))) (q (q (q (q (w 0xb0616080268333 0x9a2dbc8a7004d 0xb9c01345c79152 0xb0e161802685cf) (w 0x9a162c2c5004d 0xb94013419f833e 0xa86150802685cb 0x9a151c2a3004d)) (q (w 0xc84013431f863e 0x6860d080268643 0x9a0d3c1a7004d 0xab417941a98352) (w 0xaee15d802685e7 0x9a194c329004d 0x24bc0134327864e 0x17364da80268b93))) (q (q (w 0x9a2e9cdbf004d 0x26fc01345e1924a 0x17de52180268bdf 0x9a121c243004d) (w 0x258401345ff938e 0x186652e80268c13 0x9a30fca5f004d 0x1fec01346259556)) (q (w 0x190650f80268c4f 0x9a323c6c9004d 0x2d0401346499612 0x19465d080268c97) (w 0x9a32dc93f004d 0x2304013465d97ca 0x16be2d780268cbf 0x9a330c96b004d)))) (q (q (q (w 0x2cdc0134667927a 0x19ee65e80268cd3 0x9a2c7c58f004d 0x1744013467d9962) (w 0x19fe4eb80268ba3 0x9a340cd4d004d 0x24440134485890a 0x1a566b980268d0f)) (q (w 0x9a351cddf004d 0xab408a46a79ae2 0xab65bd8026822b 0x9a1e6c3cd004d) (w 0x1b6c01346af9a5a 0xbfe17f80268d63 0x9a250c4a1004d 0x52c01340c5818a))) (q (q (w 0x114e22980268297 0x9a21bc437004d 0xa7c01342a5854a 0x9e2ba8026853f) (w 0x15d6436811f10cd 0x1ae608080fb0ed9 0x21d2087c10f148d 0xb0a35fc5750022)) (q (w 0x2faa18fc2a3063e 0x12dc45846c38a7a 0x22b441b46c788e2 0x1b260b084e70276) (w 0x52366c3f915b9 0x20a40198be109ae 0x143c2c144d78976 0x5b467146d789fe)))))) (q (q (q (q (q (w 0x6ec2528d028db7 0xb2c3158ada894b 0x1b8606588648597 0x1a7c1cb85450b69) (w 0x8d611a83f08b6b 0xfc632c85470d15 0xa2165c1bb0595 0xa6141808f087e)) (q (w 0x1662047c3190b41 0x177c0eb45a18342 0x142c29c40e181c2 0x18dc281898c83af) (w 0x177c000859103ca 0x114456184b7070a 0x140c070468b888a 0x11d423982ae81c3))) (q (q (w 0x1b9625b853888eb 0x178e2f181a70b31 0x1b9656184c10dc9 0x472373cbff08e9) (w 0x3cc66b89a10832 0x78404780db0a4e 0x168414a898d056e 0x18dc3728ac3096e)) (q (w 0x177c2cc81870b22 0x35a42d5411d870a 0x21d42e181bb03de 0x170c25242b78ffe) (w 0x50c15b441981e6 0x16642bb8187023a 0xe142ef8591179e 0x1b943458ac3096e)))) (q (q (q (w 0x185c21980e0823b 0x57c62186971846 0x1a2c070c3850bbe 0x2b0c25b811d10fa) (w 0x146411f411d8002 0xade56184b70002 0x12dc41689931075 0x2b0c275811d0dca)) (q (w 0x7b42f885a2823b 0x237402d81b30b52 0x1ffc2bb85c30d72 0xec42c881870352) (w 0x16bc2ef8bd30002 0x12dc0c2811d018a 0x178c561868b098a 0x1a2c0708385056e))) (q (q (w 0x4a4364411d8936 0x19ac6f086088253 0x56c4cd88a4856f 0x146422287b901c2) (w 0x18dc4c684eb0492 0x221c1c285df0b22 0x131408e887b0982 0x10e2070cac3096e)) (q (w 0x441d5409b8136 0x5b422d852c823b 0x23bc08e87fe8493 0xeae34f8c26870b) (w 0x1fda219c1a50585 0x1efc403825908ee 0x14643d083851002 0x1ffc41f86c7101a))))) (q (q (q (q (w 0x4743ff8af5023a 0x4745d4880a823b 0xe163508bfa823b 0x126e08e85710ff9) (w 0x2882252c53f1811 0x17c4515822f1bb6 0x2ae44fb85df0f7e 0x10ec04687a107f2)) (q (w 0x41402d81670ac6 0xcbc3fc811d0ffa 0xe1424d86790012 0x168e06f83288b43) (w 0x167448045a99646 0x1e842d48a2b0b42 0x59c0468ab907f2 0x1ff44fb85df0ff2))) (q (q (w 0x1a94252459d823a 0x126c2ce8801094b 0x1686611880c8b3b 0x8c44b3459d8b3a) (w 0x183c6d98d588b53 0x1e844ff89790386 0x1ff43df8801011a 0x32743f0826f023a)) (q (w 0x20142be8a790936 0x201424d83410b3a 0x2ec1ad43418b3a 0x3a407c87f68177) (w 0x29e42c185350b62 0x200431886330caa 0x201c2ef8c130cea 0xd0428f87f90f7e)))) (q (q (q (w 0x188c38e840e81f3 0x126e38286850dd2 0x94e57f8253112d 0x30222cec31101f1) (w 0x37c32545af8d4a 0x2430d810500b6 0xd841ad8277065e 0x18fc33c843b0aba)) (q (w 0x1e0a02dc11d0ffa 0x1efc117827f0086 0xce419986f28abb 0x13cc00487a10aba) (w 0x15941b0835b1956 0x200402d852902ce 0x16742ef80f90b5e 0xd0428f87f9100e))) (q (q (w 0x16e08e87fd0cf2 0x202a07cc7650b25 0x1ff202dc05b070a 0x16821a0c11d14b6) (w 0x4743fe857100b6 0x25dc02588c280b7 0x26604c805e8abb 0x6a401e812b0585)) (q (w 0x37c4f882a10eb2 0xee402d811d0ffa 0x16c425683b3074a 0x10fc3c1403d820a) (w 0x9dc02585eb013a 0x244b88949059a 0x120c312803d0fee 0x6ac316846301be))))))) (q (q (q (q (q (q (w 0x1ffc21d851f0a52 0x264c2b28ab90ac2 0x16c2758581100e 0x4743fe81670cf2) (w 0xc46ac40098682 0xd0402d85070a36 0x1ff42b88009101a 0x144c52d4009823a)) (q (w 0x200402d811d0ffa 0x11544bc40098012 0xf622885e5123e 0x1da402dc5fb081d) (w 0x37c227409d8e3a 0x6ae08e87fd0f7e 0x1d643b280330789 0x201c5b089ab007e))) (q (q (w 0x162a166c43b0ff2 0xddc1fd84870c52 0x160c3248187059a 0x1894283851b0652) (w 0x15842b280df01a2 0x13ac0d5880d01ba 0x59c00488030f7e 0x6ae56b811d0ffa)) (q (w 0x18c40287e50221 0x2d8416689ab0746 0x4d40b58783087e 0xca43128649006e) (w 0x15842b280df01a2 0x200c3fc880701ba 0x202c0d581670012 0xb3608e87fd15ae)))) (q (q (q (w 0x5f408880a30639 0x32ac10c80630e12 0x5ac3c1843d16ce 0x3743248037026a) (w 0x49400487f9100e 0x1ff419484f102ce 0x37ec40240a3823a 0x59c55c80a28433)) (q (w 0x4743fe855913ee 0x28e08e87fd01be 0x1fdc3f282a10431 0x8b403183dd0222) (w 0x5ac09b81190f06 0x1d6409a8133034a 0x2d9c324803f006e 0x168c06f862501ba))) (q (q (w 0x28c2b185291956 0x201c55c82cd09e2 0x2440187f90f7e 0x202c08e87fd02ce) (w 0x3562004c1ab15ae 0xc434b8979123e 0x244068973189a 0x144c25240098f7e)) (q (w 0x260048801006f 0x19da051c23d0149 0x15c2052c6a50652 0x2608e87fd0012) (w 0xd0208ec53f0925 0x143c48e40098012 0x6962a1844a826f 0x1e5a0d5c38b0921))))) (q (q (q (q (w 0xcc412a42198aba 0x3cc68e80cf0762 0x16cc1638007022a 0x1adc5aa423d8022) (w 0x36c35a841e84ab 0x41c0ea8d4a859b 0xc7622f8cf883ab 0xd0607580ef0d51)) (q (w 0x2a20d6c1ad1055 0x443c740a98746 0x47c35f438b8f1a 0x7842e085c5048a) (w 0x37c002424587b2 0xee619b8692874b 0xeec28f86070135 0x190c2b082610766))) (q (q (w 0x13ac32a822d0702 0xe1452387eb021e 0x59c3eb81a70d42 0x18c4338409b83c2) (w 0xee42ef86a10b26 0x2654430410f872a 0xb321cac6a101be 0x37c0bf43bb9966)) (q (w 0x21f2225c6a10c86 0x190c244810f055a 0xe142ef87d70b32 0x7844c88871000a) (w 0x1a8422581b9105a 0x21f41dc809a821f 0x143eb80e1055a 0x6e4416899110e2)))) (q (q (q (w 0x26e08786a10896 0x2435083950b91 0x29e40f2409b8136 0xe162ab86e4821f) (w 0x142c0af84e908f9 0x11ec5ff83b0872b 0x176432a837503ca 0xfdc00b86730836)) (q (w 0x13040c98155031e 0x1a942858873194e 0x1b94416839510fa 0x6940d540178aae) (w 0x18cc32a81630f1e 0x63e352850b177e 0x187407186070c11 0x1eb4224836104ee))) (q (q (w 0x177c3eb85130986 0x43a0d2c3110d4a 0x2efc31886551236 0x1a9443081a5021f) (w 0x26c43d85570dca 0x43e352810e834b 0x1e3c3e080e30c11 0x130c3d6844902ba)) (q (w 0x218408785130a1e 0x43e3eb81a5031e 0x57604d838510f5 0x43c0ae816d0299) (w 0x304c289814c821f 0x43e2ef810f07ee 0x220a6c2110011 0x18d415f415d8342)))))) (q (q (q (q (q (w 0x68617b8704831f 0x160a0d2c54f071d 0x6ae2388c5d0886 0x79626c841103c9) (w 0x314c16d81c90bdd 0x77a108c2e50542 0x10c0a8821f0122 0x2ca17bc34b0aa2)) (q (w 0x9c049826508b2 0x1d405640278a2e 0x105a056c0930102 0x24c02b40b38982) (w 0x15141a581510ba2 0xa84163842d18a2 0x15e0ac867902aa 0x15e02b82a10379))) (q (q (w 0xa8402b82e511cd 0x3c013886280af 0x33f443889e5010a 0x115c2e882f7110e) (w 0xd2c5f9855f0b12 0x15c3d787db0f22 0x59c0b181550542 0x199c056402782b2)) (q (w 0x12142f7843280af 0x36443ed82a100ae 0x16d202bc7af0f22 0x2604230850d0022) (w 0xd2c3bd876d0756 0x1b6c2178014815b 0x2b42a2869f0756 0xd2c082810101f6)))) (q (q (q (w 0x59c0ac802700ae 0x237a056c15502c6 0x6f62a2879f0d3e 0x13f46678123038d) (w 0x48e11084350a12 0x53e1138a31029d 0x15140a781230379 0x130408d41238696)) (q (w 0x41407d8123086a 0x15c056842d0a8a 0x58c0b38159004e 0x59c6d7402782aa) (w 0x40452980ae80af 0xc9404188c90eba 0x4b2056c2a10b6e 0x46e04085f7028a))) (q (q (w 0x46e08d8b9d0bdd 0x40407d875d0102 0x1f4c05688dd0b8e 0x237408d85c6815b) (w 0x46e3eb85b70102 0x1a1c3b68053015d 0x187c46e85ef0106 0x46c35c85c705be)) (q (w 0xa8405680110fae 0x58c0aa838b08ba 0xd1c108865c80a7 0x14343588651057e) (w 0x1fb2029c2a100a6 0x171c46e85b7144e 0x41429f8625163a 0x1e42029c2a100a6))))) (q (q (q (q (w 0xa3453a40ad82ce 0x16dc04181670eee 0x189458e85c711ba 0x2b40aa82a1020a) (w 0x14e2041c05302c6 0x14e029808302ce 0x17bc0198bd105b5 0xafc160808111ba)) (q (w 0x59c3ed8d910bfe 0xa840b180ad0ba6 0x11745da408382aa 0x285c0ee411b8126) (w 0xd1c16d82650236 0xa84328411b8542 0x48c50b87ee8247 0x20c02981550236))) (q (q (w 0x58c50b87988237 0x20c029811b0247 0x20c02981228237 0x4b650b80828247) (w 0x12bc3718085015d 0x24424c88dd0212 0x216a057c4610fde 0x23742f785b70d0e)) (q (w 0x1fbc05785c7068e 0x20c08d8123025a 0x10d2029c15500a6 0x171a041c7ad0002) (w 0x5640298083020a 0xa8430482be815f 0x56405783470f3e 0x264436740af80a6)))) (q (q (q (w 0x14e0298057015e 0x20a057c50f0645 0x232c66741098646 0x414057810909fe) (w 0x15c0ac842d0106 0x2be02982e70d9e 0x6c1b7853f0b61 0x163c00a8261003e)) (q (w 0x246c31986550bca 0x55433f80a50d4a 0x1f5a052c0af0a26 0x1fbc0ff877b07fa) (w 0x29400e80130032 0x58c057805305ce 0x4261b785b0814b 0x1ddc12580711745))) (q (q (w 0x21433a8bf10cae 0xca43ed851b0bca 0x33f405c80428237 0x1f6c4b9811b034a) (w 0x55400788710c4a 0x221c0b180ad015e 0x59c02982e7014a 0x218c12c85388087)) (q (w 0x14c17388870086 0x10e0b380a50fb6 0x10c6db80c513c9 0xb940b380a5110e) (w 0x792021c05305ce 0x1a5c32088fb1872 0x14e104820507aa 0x116c25440a58c8e))))))))) (q (q (q (q (q (q (q (q (w 0x2e63528136815f 0xc2a08dc65315bd 0x351a091c82d0002 0x1612096c51b0a0e) (w 0xaac00241378a32 0x1d5425d8777028b 0x1d720a7c75b092a 0x116c3bb83a5091e)) (q (w 0xffc06f8b28837b 0x2bec65780eb01de 0x333a0e3c00516a2 0x1a940b8875d01b2) (w 0xf0c03d8cfd11de 0x71c0a782af037a 0x125456b885b0eb6 0xfac3ae407b8012))) (q (q (w 0x6f662e83e302e3 0x1ec29d83050c4d 0xb1c1788a15037a 0x348c0a786a504e2) (w 0x216c0e38777060e 0x1d6c3ba849515ae 0xe4c165407b8012 0x71c3bb830700f6)) (q (w 0x1d6c2e284950eea 0x1ee0048ad710b6 0xe420dec3a31719 0x1ddc477845b023a) (w 0x1d6c03d814f038e 0x6f43ba84950012 0x2b5c42d8373058e 0x177c07c88e880f7)))) (q (q (q (w 0x5c203dc37300f6 0x1fba07cc36d11de 0x1db4000811d9752 0x1db40fa836d01f2) (w 0x233c30640f981f2 0xdb408f82250c2e 0x102c1f084510d42 0x1cea0a7c391081a)) (q (w 0x8e42bc816716a6 0x10c455a80cb16ba 0xdd41b183af0eea 0xe441fa875b06da) (w 0x3e43bb814f10b6 0x1aca0a7c1f50eba 0x1cec3af852313ee 0x10042b241bd8bba))) (q (q (w 0x345a981bd07f6 0x11ec065823902ce 0xd8c3aa87750af2 0x55c3b0875b06ea) (w 0x3e43bb876d029e 0x55e1b683af06da 0xdb40ab83af15d5 0x55c56b87ee82af)) (q (w 0x40abc76d06da 0x25ec21b41bd829e 0x1dd43b081430f8e 0x1fbc08f84c511c2) (w 0x1d6c1b68375037a 0x55c07c8777029e 0x53c57887f2838f 0x7961b681bd0fde))))) (q (q (q (q (w 0x1ddc2628a7f092d 0x71c004815701f2 0xdb40de87ef029e 0x3e61b68a1d03ca) (w 0x2b5c3e382f3170d 0x31c43bb800500f6 0x240c08183092a 0x47203dc0f90856)) (q (w 0x8203dc07b0412 0x1ec0b84021861a 0xfac54287d280f7 0xe6c1f9411d81f2) (w 0x1dda0a7c15f07ca 0x53c3b081431322 0x1fbc3e981750ee6 0x4743b682090022))) (q (q (w 0x2ea4409407b80f6 0xfa41f783e30002 0x3e4504411d80f6 0x1d820a7c11d0eda) (w 0x12dc0a74157889e 0x124208ec11d0eda 0x1d720a7c0d718f6 0x99a0b8c11d01be)) (q (w 0x442d941758022 0x60e00f82ae8303 0x13a200ec01d00f5 0x41435c407b8a7a) (w 0x69629f81a4837b 0x2a056c1630159 0x1304220400b8022 0x79607082ac838f)))) (q (q (q (w 0x29620fac32b049d 0x172c4a941ff91de 0xb61b2802c840b 0x392104c6990659) (w 0x95c12940e5830a 0x84633682b6830b 0x63a022c5790089 0x63e31a85ff0612)) (q (w 0x22110c28b0011 0x664004419b8336 0x89617480088333 0x22113c28f0011) (w 0xa140044239850e 0x1e603c8008849f 0x22037c06f0011 0x67c004407380e6))) (q (q (w 0x94e1728008833f 0x220e4c1c90011 0x73400441cb8396 0x74e0e98008839b) (w 0x220e8c1d10011 0x1dc004419d833a 0x7de0fb800880ef 0x220e7c1cf0011)) (q (w 0x81c004425785d6 0x83e1078008840f 0x76a004c20b0011 0x7840ef41db83c2) (w 0x6be0f081ae83bf 0xbb2105c1e105e5 0x16fc01541e183c2 0x27dc28f84b284cf)))))) (q (q (q (q (q (w 0x2ba41808acb01d2 0xcdc4b8835b0852 0x9841b8836f02ce 0x741f183e907de) (w 0x1d541b180d902e2 0x5c40ab811d0eba 0x4741f483ef04c2 0x1fb20abc01d07c6)) (q (w 0x1ddc29f836f01d2 0xfa41f7826102ae 0xa1600e83e3023a 0x51e1af814706b5) (w 0x58c0ac80210ef5 0xcdc29f8285028e 0x55c3bb844f0ec2 0x9840b883630eaa))) (q (q (w 0x741f183e907de 0x4241304021823a 0xf8c08e83e907de 0x843b9801d06e2) (w 0x1412989088213 0x42428f81a5037a 0x98431e875d0022 0xf8c08e83e907de)) (q (w 0x1dcc25087610542 0x741b883730042 0x3e41b988e902e2 0x4260e885b88043) (w 0xb3208ec26b03b5 0xecc25641578f4e 0xe0457181718966 0x16641c48afd0b32)))) (q (q (q (w 0x88411c822c850b 0xa2e34b89a4850f 0x77a146c53f10c1 0x428240918122) (w 0x265a147c495022a 0xb8416f832f0c72 0xab60e885bd01d2 0x9562e2870d04a9)) (q (w 0xabe4de84f90eed 0x2e3c15484e10b05 0x80c0b8877717aa 0x1f6c1c3837f04ea) (w 0x303213ac47115e6 0x74c2dd42b789b6 0x9d415742cb874e 0xabe1c0895084eb))) (q (q (w 0x11c457980e104e9 0xb7413581de84eb 0x27e15480ff013e 0x83a0efc15d0cc1) (w 0x350c15e420f83a2 0x2862135c27d1666 0x149c02642a983a2 0xaf6070884e809b)) (q (w 0x1152172c54719f9 0x46c3378609080e 0x113a174c6530bca 0x1f52175c5390fb6) (w 0x21fc1e881fd06a2 0xc644408883108a 0x38c281886285db 0x288c11782ed1846))))) (q (q (q (q (w 0x2204691882f073a 0x2a4c60e85f1065e 0x14e43ed854707e2 0x38c43142ed8ca6) (w 0xc41768cfd02be 0x2a0443f42f18a72 0xa2c6f88311105e 0x33f417887af123e)) (q (w 0x194c3ed82eb05da 0x33f2175c5390062 0x1f6c3d78973007a 0xbb629c80310ca6) (w 0x57c17e82e502d1 0xbb20b4c0310fb6 0x14e40b4886301c6 0x4c00c801c82d3))) (q (q (w 0x660cd80088027 0x25d200ec1cd0845 0x13fc114419b8376 0x302c5ba42298a1e) (w 0x15542f483b485cb 0x7c00d802085db 0x24c0484015802a 0x7e26085728037)) (q (w 0x7c2a085370029 0x6742c9401f838e 0x41c22940918bda 0x20b2049c253039e) (w 0x14a083c82b001e 0x4c34b82530c32 0x133c64940538c8e 0x5a634b8168838f)))) (q (q (q (w 0x113a178c7370451 0x10bc00a42f38026 0xbf604a801485ef 0xc44b9803d0029) (w 0x12201ec6530d2e 0xbc4604404988b6 0x1eaa182c53d0d3e 0x37c00980d7007a)) (q (w 0x1c843b8805a807b 0x345a98d6b157e 0x281c083405b8af2 0xc261c48d64860f) (w 0x1a5c1458c3905ed 0x1eac009882b0696 0x1c9c35d42f781ae 0x44411e80cf062e))) (q (q (w 0xbdc079889f01b6 0x59c4308867107a 0xf601e80df10c6 0x35c3d589d91acd) (w 0xf601e80df0d32 0x367c58784e30f55 0xcbc217423d8d2e 0x25e43d5851d09ce)) (q (w 0x259c0c38be1189a 0xc44275823d1056 0x4c34b84271846 0xbba11ec86510c6) (w 0x116c61184a90c06 0xf42df8865047a 0xbcc01ec0df10ce 0x2be4241826685ef))))))) (q (q (q (q (q (q (w 0xb1c00380d901da 0x15e40b38045001a 0x8d425586f081db 0x1c1ad83610662) (w 0x15e4022800d058e 0xb4c083887301da 0x59c007887700a6 0xf417b887510e2)) (q (w 0x18e41614053801e 0x194c32d40ed8b26 0x1a046a984c284cf 0xcf434f86470a8a) (w 0xf4007805305ee 0xb4e12981de80a7 0xec40f285bf10e5 0x14c01e80130022))) (q (q (w 0xc46b405385ee 0x3cc0128acd08da 0x5844234003808a 0xb6410b8206804b) (w 0x13dc1ff873a840f 0x85e41e8b6f0dc2 0x22a16cc7d303c9 0x2d4c016800309ea)) (q (w 0x15e42ea802b0a42 0x219415981110b7e 0x20f4434816705b2 0x1a7c133400381e6) (w 0x350c6a287268057 0xacc08881470d76 0x56406680d515ce 0x218c0e0802b0f56)))) (q (q (q (w 0x21a441580f30006 0x1a32001c861107a 0x17c40a683c90c2a 0x63c030819f0726) (w 0x44401085ab14c2 0x40407d81b30392 0xd2c47382db01d2 0x94c150863f0992)) (q (w 0x10c43285bf0af2 0xc50387d305a6 0xf4029886705ee 0xae2a380148007) (w 0xd3423c805906e1 0x13941d180a914a2 0x1a5c543402d8976 0x14e001803d8bfa))) (q (q (w 0xe7c02cc54b0029 0x33fc51a882d12aa 0x4c008869712b6 0x22e02980030bfa) (w 0x1a5c17483f10029 0x2841af40a98062 0xf7c39283dd1a86 0x59c1638007087a)) (q (w 0x74463740a1887e 0x22c00986a6819b 0x40c548408b8006 0x1be1d681d300de) (w 0x14c43081150005 0x4c00186a70116 0x14e20e81768007 0x253a045ca670585))))) (q (q (q (q (w 0x1d418440d58546 0x1b4c19f40fb8352 0x4064af8341021a 0x109a081c4ab0db1) (w 0x44002817d0622 0x113c438410d8006 0x4400980df021a 0x536535887e821b)) (q (w 0x127a0bbca6b1061 0x5dc41940d381a6 0x63e53c801482ef 0x171444080c510fd) (w 0xba401541c18b86 0x37c34b8b3b0062 0x6341e9402b8026 0x1b042bc87d106f6))) (q (q (w 0xa720c6c1bb153a 0x20b2133c10d065e 0x4340088267140e 0x17f41768c5a84cf) (w 0x21ca159c45b0d3e 0x17f42828a9d021e 0xcbc14e8c370be2 0x4413380030d3e)) (q (w 0x19640c74267821a 0xb43478c2b0c62 0x1a7c00180130a7a 0xacc282418f8756) (w 0xc00985c3031e 0x31b402e811c831f 0xa7634b82ea823b 0xace1af81550d85)))) (q (q (q (w 0xb4e08682670d3e 0x56461985130869 0x55434f80b900f6 0x3c1ac835f0622) (w 0xb4e133810d05a6 0x20ca16cc11d1061 0x63c00185c30696 0x34ea174c10d05a6)) (q (w 0xba42fe82d908b6 0x1a7c00185c50026 0xb6608682d3031e 0x170c13382b30a09) (w 0x43416980030d3e 0xace08e887284cf 0xb641638267005a 0x17140868011031e))) (q (q (w 0xb6001801305a6 0x109c33e831109cd 0xcbc1a585810cf2 0x37c001829d0056) (w 0xa5c1bb8c948057 0x62c0fe87cf0c56 0xc1d2829c821b 0x1902015c02b001e)) (q (w 0x4c071808d0a3e 0x4341aa805a81c7 0x109c1ec80a504f2 0x19e407187ad1b3e) (w 0xc007802d0026 0xac083887510e2 0x341a015c00f0182 0xa043ca845f0d2e)))))) (q (q (q (q (q (w 0xc01585c31856 0x1822015c02d04ee 0x16e21380a90c0a 0x29616380070955) (w 0xe9400980df00b5 0x317a086c00f0006 0x1eb425384e70a3e 0xc4406f865f0c12)) (q (w 0x1a5c0078013084e 0x63c0a28872831f 0xa74086887510ee 0x43600780030056) (w 0x109c02d831112cd 0x7a4615801110ea 0x4c015810d0b86 0x52015c02d0006))) (q (q (w 0x1a5c01883f11376 0xac2fe802d04ee 0x10d418e81f4821b 0x13343c7834301c6) (w 0x4c140810d020e 0x166c01682770006 0xa74007802b0bfa 0x34c00a40e38006)) (q (w 0x15f408e81c313c2 0x17f401682770006 0x34e07182c70056 0x23cc2f2835501ed) (w 0xfc4197851f002a 0xc40bc80a9165e 0x2a62fe82770d2e 0xc00780d30749)))) (q (q (q (w 0x5da069c003053a 0xc2e2859b1a7a 0x38c51a882c81c7 0x4c05440e38026) (w 0x166c15984cc8153 0x4407182c70152 0xb406985c50056 0x5342b340a98006)) (q (w 0xac06985c50152 0x2a6182802b8006 0xac18380df05e5 0x222c1788c2281a7) (w 0x170c2e280e30a0a 0xac008800301a6 0x18841bb8bc481a7 0x118419a8505031a))) (q (q (w 0xe2c087824507b2 0xa0413c80a910ee 0x4401682770cf2 0x34c001802b0d3e) (w 0xac588882a8057 0xac33c8b73005b 0x17c4197819a8153 0x2dcc0018b2f1676)) (q (w 0x219c054802b0cf2 0xac40e340a98056 0x15e40c5874f042e 0x4bc61188650e72) (w 0x15842b183f909d6 0x162069c02b0006 0x34c0b087ab0516 0x1a5c28f80131872))))) (q (q (q (q (w 0x262435740598056 0x27a402c8605004e 0x219c00986970696 0x20ac016851f0056) (w 0x2a4015886110c6 0xc155823c804f 0x52016c02b10d2 0xa8c187811b0242)) (q (w 0x14443048d5f1aa6 0x1a5c603802d0c8e 0x9c43380130ca6 0x147c66b402d8056) (w 0x218401381bb005a 0xac00188670152 0xac4158d3d004f 0xc641bc87aa805b))) (q (q (w 0x152c2a988f3002a 0x256c1a9832f068a 0x17f4009869702f2 0xc01680270056) (w 0x9e01380130d4e 0xb6015882b140e 0x21941d582ef1845 0xc69182ab065e)) (q (w 0xbba02cc02b10d2 0x16432386951aa6 0x166015869f0026 0x194c02c83cf10cd) (w 0xb4013869f0056 0x170c69e8866804f 0xb60158003004e 0x278400a8451093d)))) (q (q (q (w 0xb408e81db04ca 0xe7c02e8c6d0bfa 0x219c2e288651662 0xac00180270b86) (w 0x9e28180148007 0xc0af80310346 0xef2015c5510026 0xe8c1e383c1080e)) (q (w 0x2d2016c37f096e 0xc60b58c4b05fa 0x12e40604059844e 0x5202ec5cf0b96) (w 0x89c6258031089a 0x12642a78de88153 0x5ac082844d012a 0x27c3b040b58026))) (q (q (w 0x23cc2ae8dee81a7 0x522071c1b5066e 0x5ac05440f78232 0x41e31a86748153) (w 0x1e62086c5f117e9 0x1665728c6b00b2 0x237411682a705b9 0x45c010411b8026)) (q (w 0x2140f380a70262 0x25cc0b588130bca 0x36cc00a408588be 0x21b2053c5df071a) (w 0xbc440411781be 0x47625f8642805f 0xb8404881c90235 0x5b402440918f12)))))))) (q (q (q (q (q (q (q (w 0x9c410d80148093 0x156a08dc6a5082a 0x2e4403f4121849e 0x2bd428181ab15ca) (w 0x6203fc01318ba 0x12dc03f401980ee 0x4c60688a9e80ff 0x8203fc07f022d)) (q (w 0x1c445798b89056e 0x21208bc4b708e2 0x4c1164085922a 0x5260098978828b) (w 0x18220a6c0130685 0x4c5cc41618026 0x636009858282ef 0x23720c7c0130d01))) (q (q (w 0x4c6c9419b8026 0x6d60098de68347 0x371a0edc0131bf9 0x4c6cf41e78026) (w 0x79600981e483d3 0x1d5a0fac0130799 0x4c45a41fd8026 0x80e0098202842f)) (q (w 0x6c210dc0130495 0x4c12c41b18026 0x8f60098534845b 0x842122c0130dad) (w 0x4c21242118026 0x93e00987488497 0x6aa12cc0131aa5 0x4c10341ab8026)))) (q (q (q (w 0x99e0098286840f 0x52009c01300b5 0x6340ff405b817e 0x12ec35282710fe2) (w 0x7fe1228412817f 0x4840a4859f0289 0x4140cd80908243 0x1fe56b807e8123)) (q (w 0x6e16b801b02a1 0x147c2938249110d 0x92622f8480848b 0x1e620b2c1650a61) (w 0x26b412742498492 0x7a41ea427182be 0x142c3528cc683d3 0x7440d14279849a))) (q (q (w 0xa2e06b87b8850f 0x1464122824f1149 0xa2c28f887b049a 0x64c371424580fe) (w 0x3632127c24d04f2 0x26ac35a86ed106e 0x17041dd406780ce 0xe8404c42798316)) (q (w 0x25c0a484ee8133 0x14ac1d9805f0282 0x73c04c8813027e 0xdfc1c380f903ba) (w 0x184694805f8e22 0x14640b382450222 0x20e414580df10da 0x229403f887b0286))))) (q (q (q (q (w 0xd6c3938836812f 0x3e413b824881f3 0x25c07886b506c2 0x33c06d889d10b2) (w 0x20e4145871102ce 0x229403f887b0286 0x19a04bc0df10da 0x1244239805900c6)) (q (w 0x227442c806100be 0x9ec3cc40598a32 0x20dc128890103fa 0x3c44d586b50dda) (w 0xc5c18980590222 0x36c44e8859012e 0x21b428c8167019e 0x50c41c828b01be))) (q (q (w 0x166452807f10f6 0x1640b380cf04f1 0x227442c81151132 0x37c43680e11122) (w 0x16603f887b114a 0x64c0b686e30a59 0xa2c02c888708b6 0x9c202cc0df10da)) (q (w 0x37c436828b0a32 0xd1c348405980b2 0x19e28c81fc80bf 0x158204bc0c70f31) (w 0x1cc01040c789f6 0x1a74437407380ee 0x384439413f898e 0x16403f809a8283)))) (q (q (q (w 0x162122cc3100ff 0x4dc0f34249932a 0x343c0f3c39b189a 0x164122824910de) (w 0x914124882a848b 0x9266238014848b 0x16412282250c89 0x916008807e844b)) (q (w 0x1a8403f80110449 0x33c1dd422580b2 0x1640f08bd684a3 0x2ea402c41e1844a) (w 0x3841ae887e84e3 0x20f443482cc84f3 0x9c400887a7019e 0x89603f822502ce))) (q (q (w 0x162145c3970029 0x4411282710e26 0x1640ca807f80fe 0x89602c8af1032b) (w 0x179418c89a30c41 0xe6c00a87ab08a2 0x59c0f0858d03ce 0x16411281950d36)) (q (w 0x21bc2bf8862832b 0x1fc02c8195044a 0x43d64059848a 0x1eac1ed878c80ff) (w 0x2e2c07580e2832b 0x3ae18187a481c7 0x37c0f0c8ef10dd 0x1254000826283cf)))))) (q (q (q (q (q (w 0x226c0158874844b 0x20b4015883a848b 0x38e06d80e284e3 0xd63b58b610069) (w 0xa5e438802b1111 0x46e25a850b0235 0x2402111c2950445 0xb5214ec1850672)) (q (w 0xcdc5bc855d1bde 0x33c06d8295037e 0xa9e48d8014837f 0xf52075c0eb1a1d) (w 0x2eb4276408f811e 0x5a444442ab852a 0xac450416980b2 0xac42e42b190ee))) (q (q (w 0xac0f342b39082 0x313a0f3c16900b2 0x9a15bc3170b52 0xbc3d940278a2a) (w 0x1eec56a886e805f 0x19c41542d390fa 0x7440e687a50f0e 0xcdc10c898a80cf)) (q (w 0xb5e0ca88628433 0x692054c0790151 0x37b216cca2918ba 0x219a170c90b1696) (w 0x20cc3d9811701be 0x16405580d70762 0x28a428f853285d3 0xcac09b866485d7)))) (q (q (q (w 0xa1c1d48bf50c62 0x1eac0e88109020a 0x42606f83a31056 0x18c4144428785d6) (w 0x179c00c81b10042 0x660e8821f0442 0x11d414c85e500a9 0x6f41c3814f08e6)) (q (w 0x1c4428c80190346 0x7445b2858703a2 0xba414387ad105a 0x6606b81670156) (w 0x864574810b06bd 0xcdc5c582d50626 0x35c16c810880ab 0x33fc30081488157))) (q (q (w 0x2d9414586a50172 0x21c40e8845b0d4a 0x15405587ad105a 0x6606b8019005e) (w 0xbac017c0df10dd 0x91402c802b02ce 0xc44047405580b2 0xc0bc832f08ca)) (q (w 0x164122805510fa 0xc104801e80ab 0x5a467481e710fa 0x16400c824500aa) (w 0x30425c82b08033 0x16400c85cf0b96 0x7e154882a8033 0x153c2a4802d0029))))) (q (q (q (q (w 0x7c432402d9452 0x6cc28f8750803f 0x15619b898b0b2e 0x1ebc05689730151) (w 0x2ae34b8216811f 0x6602c828f0031 0x35c4338ad50f65 0x15416940b981be)) (q (w 0xac24a80df01ae 0x65202ac3a300b2 0x15405c410982c6 0x42e0cd8a8a80ab) (w 0x20ac0338d750526 0x35c39380df003e 0xe8c117802d062e 0x7e02a80190172))) (q (q (w 0x35d44b381871891 0x6406f8861062e 0xa5400f83b1022a 0x204090402d80b2) (w 0x161c0b587110042 0x1eb43c780791226 0xc5c11780d70e4e 0x640168115105a)) (q (w 0x6602c801f0762 0x7e163800701c5 0x122a016c04b0569 0x59c17540679902) (w 0x35c101806680f3 0x23bc25b8079105e 0x37c415406788e2 0x2060e180a680f3)))) (q (q (q (w 0x21940c585c503dd 0xcac088804b0102 0xb34082878100ca 0x1e406f80cf1a1e) (w 0x82c24a80c102ce 0x640338bf70c7e 0x12e02c80550172 0xd24088802d0599)) (q (w 0xb5c03581630502 0x35c02580df019e 0x6405c806717ee 0xb602a84950182) (w 0x91413882b9005d 0x125402c802b005a 0x7c00c402d80aa 0xb41d8811510ee))) (q (q (w 0xcac564401f80b2 0x3a41c38781192e 0x146438881110042 0x1ad4430803f00ca) (w 0x107c06d80df019e 0x35c3d683b102ce 0x12e02c884110ee 0x29dc0c986370dcd)) (q (w 0x12c43885870982 0x18fc00f882d0416 0xb41d881150032 0x2ac11f401980b2) (w 0x16408a887d0006 0x16401683b10032 0x59c03e81568033 0x8b43d2401f8a4e))))))) (q (q (w 0x12e4b98030805b 0xaaa02ac1810181 0x2e2c15b835b0626 0xb1c003805d066e) (w 0x19c06f82d280cf 0x12540b380d701b6 0xb2040c0590056 0x29e06b808115aa)) (w 0x15ec0108af31061 0x12dc28c83cb10aa 0x16c471005a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14295179351),(1,17114497145),(2,1026874047126208553),(3,1491011),(4,792724804889280552),(5,702628069236203548),(6,468430992873742368),(7,66527433515093),(8,712789),(9,140203102232628),(10,14631420108),(11,8301998720599758676054),(12,835637),(13,4665503911648129457602633107906601),(14,127008761045032),(15,38387305919405099762229289),(16,9798992004),(18,53332421566493),(19,14832804046),(20,3390080791251400998552736499807782449195302917),(21,17114521721),(22,968391024584343580),(23,139652204838965),(24,8043717261627418091656),(26,8032148676692188641883245681147970),(27,15101255837),(28,8523726907),(30,17114652887),(32,1153045214362804308),(33,12281348129),(34,544992186538917895),(35,14508290530588405591506951),(36,123709823836317),(37,7933036797185160781960),(38,572013784035155975),(41,36574064790963392701128745),(42,8121049142),(43,15033663521),(44,983093),(45,9224385462233481183389),(46,8523702358),(47,5152286701149407783977300964548744),(51,38387195189383468545212420),(52,468429889603969029),(55,1040449721154461736),(57,9799016488),(59,9195003944),(60,116560446799925),(61,1148541615004549206),(62,6308945939),(63,963887428715618332),(64,968330551243497525),(65,117658214146076),(66,74961333843903591807590520),(67,7231902889800170012805),(69,66497856856305024539598900),(70,53332622876701),(71,8265109671721006538780),(72,8449577160846211383336),(73,968374534258720808),(75,9150233644883486670889),(76,932336392398241927),(77,16711860310),(78,970583075800442688314964295726),(79,69521167556555819269013545),(80,262472608100423056806059016209),(81,468429891147636781),(82,222656809328646),(83,968391024786022453),(84,119857304707112),(86,15033565217),(87,15973785825),(88,932340241695645832),(89,123709353599109),(90,968387731620339857),(91,779210707002597512),(93,4161118240),(94,38387305919393554151768086),(95,15101255856),(96,7181353014),(97,1144040762948034725),(98,127008962437172),(99,2150175606767775981934046473355292),(101,468430992873914404),(102,9408879910273146044456),(105,5152301556732147592946906626506793),(106,1017933926738911284),(112,1876181),(114,8449622216635909316744),(115,572024229395554336),(117,8302003192854714163228),(118,1062975418758627380),(122,954832948111794231),(123,7637807833260030664854),(124,14905541226988136824849),(125,1031410636062498868),(128,257521753752067407207605780503),(129,161084158263302),(131,129757137567923),(132,1013426470028320796),(133,968374537145385126),(134,127008022773871),(135,125909182627926),(137,463918595073040425),(139,118211795673245),(141,123709958054101),(142,17181909207),(143,2040039),(145,117659958976566),(147,477417848076312605),(148,314468810091793610395691065373),(150,995408779561639990),(151,468430991934496847),(152,25995041365474321643913220),(155,121509860581460),(157,24741763350557),(158,1004423675800428684),(159,1121520016501489748),(160,117662039179350),(161,69825498636343),(162,12483674284),(163,3911007015290383106070),(164,12685000861),(165,8781713155606768435252),(166,140200551833772),(171,314468809722737113038185562130),(174,125905154768936),(175,17114505421),(176,12685000756),(178,53327790481415),(184,999917328870711446),(186,8120885315),(187,1153061708313002129),(189,123709488226487),(190,6510051376),(191,136903760986196),(192,8121049175),(193,119860929085644),(194,572014334193311791),(198,119861197504711),(199,140202632511540),(200,3984965149814423920645),(201,15101239501),(202,1013426470028279824),(203,10773348927599370608644),(204,95118829191208),(205,12819292332),(206,125905692565544),(207,90718635196456),(208,69826370838587),(210,122609976574048),(211,125905692565556),(212,125905155432500),(213,118761685950663),(214,7822239228153448603702),(215,1026915284114505769),(218,138004212932780),(220,140754199961652),(222,100615448461398),(223,38387305950939093246861365),(224,67706597951743497194602537),(225,15504023759),(226,274853519207667371243443904518),(227,53882311630898),(228,100617059360808),(229,96218475716648),(230,127005338427432),(231,100616522227752),(232,127005875298344),(233,127004801294376),(234,968374537145409671),(235,995413179688231008),(236,999917328870793351),(237,1153047413789147293),(238,1116993323036344440),(239,1031425482018947112),(240,1144038014839668820),(241,3911007014740023287814),(242,17114636340),(244,140202497990813),(250,1153042462564253748),(251,101716034101288),(252,4685945929314459148375),(253,64078381673879059237888041),(254,120957957283985),(255,68917073748281311591301328),(256,1319612968828518444),(258,33551455035463848864268334),(259,472950223541218124266982146088),(261,136351857418281),(262,123709488251087),(263,8523224525002375233576),(264,995409880751251508),(265,216058464477190),(266,139649050722388),(269,12483698833),(270,4685968447862754230310),(273,262474420603587151728038232108),(274,139646433435735),(275,11879456808),(276,123709890945230),(277,722988418740655753939327975428),(282,468429893160804397),(284,11879702568),(286,8191336271657402204310),(288,468396903785177096),(289,1153022671556288564),(290,1035897191648772182),(291,9371981930071911170222),(292,9445746396616359346380),(293,118210855846020),(294,136353804877944),(295,136354543091832),(296,2576128494387962280985837454000160),(297,101717106917416),(298,20106622167613720132847410734847639558),(299,136901613223976),(300,140754602811564),(301,968389382498730167),(303,38387305779770969647456262),(304,981902380739707084),(305,139652339761278),(307,12483698728),(309,14905446623357677412390),(312,819724409534857270),(313,572017632728244265),(314,8265114240753186824288),(316,136903492665440),(322,74962108710752326002180216),(326,1013432525932642388),(328,123155772080181),(331,1008875593884500054),(334,572014334193705007),(335,127008962355252),(336,12282388532),(337,12550823988),(338,103365100068916),(339,1013430877068820640),(342,69822255308792517060386856),(343,125908578574472),(345,69277353427011),(349,103916265316404),(350,8486511197329034125408),(351,103366442500148),(352,101167016476724),(353,103366039732276),(354,103366442385460),(356,4095636594410358423596),(357,130857386958888),(368,4516073783759085583634290969691014211232333841),(370,140752857825444),(371,136901614297140),(377,17114521652),(383,141304090001460),(384,32038969469258819210313750),(386,17114603735),(389,117661972742198),(399,102815344336948),(400,12685107252),(403,12684992564),(404,12684861492),(413,69826370822199),(415,722988418703555085364703068164),(420,4026867729),(427,4021732515179024228398),(436,123153423269975),(445,463926289976598566),(446,123155772080213),(453,117661972430864),(456,1026937276964839556),(460,1468287283748200454),(472,126458199482470),(475,9194176534),(476,103912372445239),(485,118761551274117),(491,125358687854692),(492,125358688600164),(494,15089819494550314680328),(495,15053020595190753755202),(499,572024229798355023),(502,572010483016982557),(508,53332622811168),(513,3020136465),(514,262472306053458114634320543810),(516,69826370789398),(519,98531513050719486512644174),(524,4686017986907825692713),(528,1026944425064693846),(538,117661972529180),(547,1071978770998018193),(562,6510067772),(564,91880170278820815613009925),(567,14351972260597132320786),(570,117112150016204),(571,572015433302335517),(576,74961075454361527884324984),(588,7674624745370176069774),(589,21103725760616665366321801553984733228),(593,1468225711097044998),(597,222656809418758),(604,69827176546359),(606,16711950551),(616,1144051208844984416),(617,14757823148216879308818),(618,1144032512986611838),(619,8449622213886458642565),(622,4058752127208774164559),(623,120960574963845),(640,1824005133320118278),(661,120411020501149),(664,17593662578695),(668,123159664599136),(678,999917878962077843),(692,1040449725517127830),(694,123159530176599),(695,123159665344608),(698,116556286443604),(707,117661971955765),(714,91817744195634),(731,828757449729155124),(742,846777897297674292),(745,101167351906356),(747,115461003124883),(752,101167351963700),(764,1648378493358686254),(767,101167016550452),(773,1823994136525684742),(783,828762948495392820),(786,118208037281844),(803,17114177588),(805,131404324462644),(817,14227832899),(818,137454994292924),(820,125909182160948),(829,140752186482740),(841,12684369982),(849,101165607051316),(853,69825095983126),(854,1769950938648330244),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(866,3350799),(868,314468810091766577252652097565),(869,68916594074378699415814276),(870,21103644608692307258302842932247756832),(872,31435797989182994966487072),(874,3252517),(878,25389877416327517659250692),(886,1783483730447679532),(888,1819512527466643500),(896,14794766178158820032578),(908,69822142816288),(911,3252551),(912,3318087),(917,15052948535398095282194),(926,30239321489415),(931,130857722839185),(935,257522056647699677509469937670),(946,108312969494662),(979,47831507533831),(990,136351858475049),(1013,140752857825467),(1028,572010484829118496),(1051,1819524075560099884),(1057,126454307012693),(1063,8486529217774857560160),(1066,118761551274131),(1084,127002116546615),(1099,554003234286264358),(1113,32039855016569795229794310),(1119,138003475005653),(1126,118761551708293),(1129,130306355789908),(1133,136349911810133),(1136,17114800344),(1137,7932847631706153353351),(1143,15101255893),(1151,122060287959175),(1152,6510067760),(1155,140752858087612),(1157,262470492037476332793191841836),(1158,727940178971597763232290635782),(1164,118761551708317),(1167,140751247212701),(1168,118761551667357),(1174,486445391383175204),(1177,69825498669118),(1196,16711852216),(1203,32989040255012),(1208,69822679744544),(1209,14698602653),(1213,463926291520200745),(1224,2040033),(1225,69825498677335),(1237,1787965337157812228),(1240,53329065590801),(1260,123709889871900),(1262,47833453936695),(1267,139648446742613),(1270,1126024165952250003),(1275,8523595835),(1282,97315302334496),(1288,100066027806774),(1289,936844940499099784),(1291,16711950520),(1298,932341890627543180),(1309,120960574963917),(1330,828762948696850495),(1334,1116971880478548009),(1339,123709555384530),(1340,15369781453),(1345,69825297080375),(1349,968378385771675814),(1354,752158315597078564),(1359,25994340335139282386731012),(1367,572024229395554366),(1369,4161200147),(1372,572010485097603104),(1376,468429893160902701),(1378,468400752277372945),(1381,32038784983802034472189980),(1387,2040023),(1393,1117015317564457080),(1394,136354073288824),(1395,222655534047238),(1396,69822679752751),(1399,7674638256169058181253),(1401,972895731106373767),(1402,14765711573),(1403,855787295844221085),(1404,441397847553171511),(1406,1117010915222388856),(1421,32039854998555396720312336),(1425,8707854098071546609758),(1433,1819512527466668073),(1439,262462330902642123870004674578),(1441,130857387704535),(1442,4685941425713019543593),(1445,122408425186410819356295234),(1446,468430992672219143),(1449,3837386691975785865248),(1456,119688342092277903713206338),(1466,15369781412),(1468,69822679760918),(1471,1013430876934627488),(1472,436895898266763281),(1474,8523395679381877997718),(1479,15436906723),(1482,4161085457),(1492,2040021),(1493,999917328870326407),(1494,56628540227631),(1499,69826371084375),(1505,1026942217787015196),(1508,120960977641668),(1511,129757876101316),(1515,2039992),(1519,16711868600),(1520,15369609380),(1531,14227628085),(1535,15503999183),(1540,1153045214564942039),(1543,4161241117),(1545,125909182677180),(1549,544991084745760809),(1552,15101255815),(1560,69824827285557),(1565,1126029663510429853),(1582,14430150861),(1586,118761685901447),(1587,120960776315027),(1588,125909182677205),(1602,423386197889835030),(1611,138003474981060),(1621,123314344747336099095494722),(1625,468430988847120391),(1627,15369773232),(1632,33539064520742),(1642,10773348927599706152964),(1650,572017629976780822),(1653,124809335447748),(1664,14905446626106859135008),(1665,4058752127205888016406),(1666,999917878961954963),(1671,14228357173),(1676,1648378493358686257),(1703,1035947774888738918),(1704,7674728314963237724242),(1717,1819512527668027438),(1729,224855832674310),(1735,125909182677156),(1746,572013781216305193),(1753,129757070459037),(1756,14905446623357140467741),(1766,9371765697908786765878),(1782,436900846203306001),(1791,125907839983761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3e2053c0a70031 0x11e412d40ab9ad6 0x2dd400a818d0eca 0x2d342bb859114f2) (w 0x2ac35a803f02ca 0x2194469829d02ce 0x1e3405586b5008a 0x343c41589730152)) (q (w 0xa7406f80db019e 0x1540538bf702ce 0x2e600c80590102 0x18dc00a818d04b5) (w 0x52071cb7517c2 0x164453c81710a9e 0x7dc08586390c76 0x25cc071819d0122))) (q (q (w 0x234c41587ab020a 0x2e42df80df10ca 0x6404080a701ae 0x45c017409180b2) (w 0x24413880d70f76 0x6424a802b0102 0x36c033409180b2 0x1b2033c1670286)) (q (w 0x1ad435e81110156 0x21cc0228213153e 0xa7406d80cf01c2 0x4420806702ce) (w 0x16fc0a0406d80b2 0x1b602c800100da 0x2a41c5860b0155 0x202403e80c70996)))) (q (q (q (w 0x161c0088527009a 0x35c21a8167053a 0x31a026c06d17ee 0x44293880903f2) (w 0x2fdc06b804d0b0e 0x24400c816700da 0x6402c806700aa 0xc5c1898222809b)) (q (w 0xa545d682c7000e 0x8c4198822280cf 0x19c1b0835b12ce 0x2eb4163800702ce) (w 0x60443b4067852a 0x21f428c81e880db 0x19c091800100fe 0x19e02c806d01ae))) (q (q (w 0x19c053c00304c5 0x164048804d00cf 0x170c128404d8032 0x25cc071409180b2) (w 0x1e468780df10ca 0x2440c3818b005a 0x369402a816701ae 0x1e602c804d0032)) (q (w 0x306c5fb80d70059 0x16400c8da500f2 0x3842c3402d809a 0x7c048818b07ae) (w 0x1646d2805502ce 0x7c0ba8840803f 0x13400c8059005a 0x233457980d2803f))))) (q (q (q (q (w 0x9c40178471096e 0x166c24a802b0102 0x7c02c806700b2 0x16431f804d0416) (w 0xf2c148401f8032 0x23fc25880fd0042 0x317425b81a50356 0xce410e402d91de)) (q (w 0xbe2e185f5036e 0x126c344862309b9 0x13619b805d0972 0x19e24a805d037d) (w 0x276447780490f55 0x276402480ea80f3 0x20401688628103 0x6400f80d700ce))) (q (q (w 0x14bc38f8752805b 0x19342d3841d081e 0xce434286890c46 0x37c01640678bea) (w 0x30c400b8860805b 0x39200bc059058e 0xe6448640818982 0x248436f871d08ea)) (q (w 0x204439821314ee 0x2cc0398021007e 0x1eb44ec84c110aa 0x14e400b80d710c2) (w 0x3c4298401780b2 0x2ac06d80cf0d6a 0x406b81950212 0x16429c806d002e)))) (q (q (q (w 0x418c8108802f 0xce4033835906be 0x16429c8017030a 0x6400f802d01be) (w 0xb615e8862802f 0x2fc033c23903b5 0x35c47787ab10ca 0x7c2cd802d0d4a)) (q (w 0x6402c80170b7e 0x19c65b402d81be 0x406b84350d4a 0xb429c83d7021e) (w 0x7c02c80170b7e 0x23bc41e40178032 0x5d406f88451082 0x27c010402d80b2))) (q (q (w 0x12dc2388af3119a 0x1e42cd8863105e 0x19e06f8da501ae 0x31a4430810902ad) (w 0x20c28983d7019e 0xb46d2805501ae 0x19e02c80670a72 0xffc3a7835704a9)) (q (w 0x25ec65980cf125a 0xbc01680670316 0x82c06f80590b86 0x7c016863f002e) (w 0x222200bc0590032 0x1ea00cc02b03c2 0x1a6422d856b02be 0x40eb84c110fa)))))) (q (q (q (q (q (w 0x16400c80a70a72 0x5e00f801701be 0x1eb200ccaef0041 0x21ba00fc7bb0056) (w 0x4bc2b1402d8006 0x11d402d402f8a4a 0x13040c98b7f117e 0x8202cc16d0a1a)) (q (w 0x6342a78c650a9a 0x123c2818027070e 0x317423884b715ea 0x19e0fd882a80b7) (w 0x12640cd80f70289 0x17e02f8095089a 0x1b600b83291875 0x2f203cc01701a9))) (q (q (w 0xb0a03dc16701e6 0x5c19489190c76 0x146445f806c8103 0x5c0ae8d8e8107) (w 0x5c19087ea8123 0x12dc4778274813f 0x2e6286848c8157 0x1a4c05ec01701d9)) (q (w 0xee443740bf8bbe 0x2dd431c82c30006 0x33e00b815d01c2 0x5c0ae8337017d) (w 0x177c19480bc81a7 0x7c06ac01702ba 0x33e06780d301b2 0x33c41580d51421)))) (q (q (q (w 0x21a403d40cf81c2 0x34e008800310de 0x1c0698dcd1055 0xbfc33a40d38006) (w 0x5c194867701af 0x37e23b87aa81b7 0x1604469886901b6 0x36e070800310de)) (q (w 0x17c41c9844700cd 0x219c2e18273168a 0x13ac2b0851f0386 0x34c06787bd01b6) (w 0x384001886f02ce 0x19c09b80de80cf 0xc437886901b6 0x38406980cf0f7a))) (q (q (w 0x6ec0738d1880cf 0x2ccc13582fb0676 0xcdc02e897106b6 0x35a06dc76f02ce) (w 0x13ac06bc9070bbe 0x2eac01040df802e 0xafc0d4863b09aa 0x37c2b0851f058a)) (q (w 0x340400f83110c4a 0x36c43e88a101b2 0xc033873d014a 0x34c06787bd02ce) (w 0x35a033c01701c2 0x13ac0d680a58652 0x4b206bc01701c2 0x18ec083802103b2))))) (q (q (q (q (w 0xca416282bf0352 0x147c50886250bbe 0x20ac41680d70ac2 0x59c06787bd00ce) (w 0x19e00b80e101a6 0x26ac37b846907b9 0x39c5b08b4b1956 0x13c456582fb1506)) (q (w 0xa0a067c0170466 0x159405084ab0dee 0x2ba411980ef019e 0x51c1ad8ab301b2) (w 0xcdc02e89711572 0x18dc14240a182ce 0x21ec067c5df16ea 0x384436815d0022))) (q (q (w 0x13ac05240d3802e 0x184c3f540a5802e 0x63404a84390436 0x1e646ff80850902) (w 0xcdc2b0851f172a 0x2b940b38013114a 0x5c19485df1b66 0x294008887b0d46)) (q (w 0x34c070886d0f7a 0x236c00b80671072 0x19e03380e110da 0x79404d814304c5) (w 0x5c07086a1023a 0x21456b830a810b 0x3ea033c06701c2 0x4404d4085802e)))) (q (q (q (w 0x1c403a8020812b 0x1d600b82c080e3 0xb0a052c0170b6d 0x5c15040d3802e) (w 0x36e00b82a281af 0x65a06fc0170641 0x5c0d340e3802e 0x3ae00b81a881cb)) (q (w 0xca2076c0170575 0x5c19340f1802e 0x3ee00b85cc81ef 0x178207ec0170ba5) (w 0x5c0dc4109802e 0x45e00b8242822b 0x58208ec0170bfd 0x5c30f4121802e))) (q (q (w 0x4de00b8624825f 0xbca0a0c0170c8d 0x5c59f414f802e 0x58600b8aca82af) (w 0x192a0b1c0170db9 0x5c0024169802e 0x5c600b82be800b 0x19ea0bcc0170cd1)) (q (w 0x5c66a4185802e 0x63600b833e8317 0x7d20c7c017031d 0x5c1154195802e) (w 0x31600b80c4832f 0xa920a5c0170295 0x5c14f419d802e 0x69600b82e68347))))))) (q (q (q (q (q (q (w 0x8420d3c017063d 0x5c12b41a9802e 0x57600b815c8357 0x10a0cfc017033d) (w 0x5c1294043802e 0x66600b8198835b 0x24a0d8c01703bd 0x5c0094093802e)) (q (w 0x6de00b81c08027 0x402045c0170115 0x18040a24017802e 0x2f2080c1a30296) (w 0x3543d78c0f0622 0x222419b85df02ba 0xb4205ec0e10006 0x2f40dd85c3002e))) (q (q (w 0x22240038581066e 0x5e07080670006 0x1e433a840b0029 0x2f3c08080df0cae) (w 0x4443885df0386 0x15f4070806710c6 0x5e03380171102 0x19c00b8ad7110d)) (q (w 0x384033856c802f 0x5e033801710e2 0x24417281a90451 0x1e60ae845b0d4a) (w 0x9a40a24091802e 0x27c0578cb7022e 0x12f43de809f8d4a 0x43a048c0170122)))) (q (q (q (w 0x384001826301ea 0x32da057c091002e 0x440ac813f140a 0x5e40878435049a) (w 0x5c04880af01c2 0x19c03c882e802f 0x27c4174079802e 0x1e43de8067002e)) (q (w 0x5c033882f097a 0x5e00b80e10616 0x7340a280db01a5 0x254126406782d2) (w 0x246016886c80f3 0x21f204fc297110d 0x6c2057c87b0006 0x34a05ec017035a))) (q (q (w 0x2cca06ac01701ae 0xe42d683e70a02 0x117c30d85f1112e 0x7b413b82810f1a) (w 0x394659810b0366 0x125406080d7030e 0x219c05e85c3058e 0x37e00b80c501c2)) (q (w 0x99413787470f19 0x3dc09083490216 0x218c06f80d50622 0x2f4009886f01ae) (w 0x83206ac01701c2 0x304c33882290c66 0x6a06fc0d50d4a 0x42c3c6812f02de))))) (q (q (q (q (w 0xcbc1468349020a 0xc4407b812106b6 0x2f406b80d501be 0x5c06284950086) (w 0x6e070858111a6 0x21b406ac1a517ad 0x6e07080170036 0x12aa06fc1a517bd)) (q (w 0x1bb436a818d00ca 0x2f42c0827d1666 0x5c16384950182 0x80407140f58036) (w 0x3de1b081ed046e 0x117c06485d702e5 0x186c0a981510042 0x17c428f81d504da))) (q (q (w 0xbd401c89f7028a 0x66c06b810b020a 0x13cc33184aa8193 0x32cc0648b3302c2) (w 0x9dc0c380e501d6 0x24041ad80bb017e 0xb1c24a80c101c2 0x5c021801b0e32)) (q (w 0x4062ef80bd0b86 0x45e1b3836b0b55 0x19411b84ab106d 0x3d41b081f103da) (w 0xccc54581b3022e 0x125406080d7065e 0x6c06e8719058e 0x2f42e180170086)))) (q (q (q (w 0x188c02940f58202 0x17c4342849b0d12 0xa043c8845f0c36 0x1c641af80bb04ee) (w 0x128c34140538b86 0x1942f888970b5a 0x1b5422f818d0c36 0x2ccc37687910e42)) (q (w 0x160413b827d0502 0x5c16380c1017a 0xccc54581b301ee 0x35c2c08053065e) (w 0x1c6416384950182 0x5c021801b01ba 0x3d42ef80bd0b86 0x364064816080a7))) (q (q (w 0x9dc13e80e501d6 0x304480835b017e 0x6c38c82c7092a 0x177c05e80170086) (w 0x21409b8020817f 0x1e542558843007e 0x125406082811666 0x213400d80bd058e)) (q (w 0x58201fc017018a 0xb1c24a80c101b2 0x21619980170036 0x1e5405a8dff1a9d) (w 0x1ecc0f5897300d6 0xd84042831b046e 0xccc54581b3007e 0x1c6406b80bf065e)))))) (q (q (q (q (q (w 0x31444080bd0086 0x51201fc053002e 0x4dc01081d515ee 0xb7407688db01ae) (w 0x33c07280eb0336 0x6c00b80d7020a 0x1c4025403f807e 0x7a025c45f026e)) (q (w 0xa043cd804b01b2 0x384001849504ee 0x38a029c0bd0036 0x7b403282370206) (w 0xcbc54581b303e2 0x1604029890106c2 0x9142e182b301ae 0x6c06280dd092a))) (q (q (w 0x27c00b8043017a 0x229200dc495007e 0x4e01f801b0026 0x308426b8d050041) (w 0x12ec0bd81050a7e 0x5c06f8013002e 0x6e05380788027 0x1b54255818b1965)) (q (w 0x17c401c86ed0de2 0xa043c7845f0c36 0x170c2c0827704fa 0x210406080dd0e32) (w 0x2f416380c510ea 0x38443080af10f6 0xe600980170086 0x6cc0f880650261)))) (q (q (q (w 0x37406b80e905c6 0x31443a85c31082 0x177c01c835f065e 0xb1c02180e110c2) (w 0x4c43d80bd002e 0x6f402f8260807f 0xabc0758db302d6 0x1843c780d3086a)) (q (w 0x35c08889b101b2 0xd8418884c90006 0x21842ef856f0072 0x5c02180bd01c2) (w 0x43c01f801310f6 0xe6009809b0026 0x149c40480250d99 0x7cc035838a807f))) (q (q (w 0x186c0c382770436 0x18c432b85f116ea 0x2f407086751646 0x3c436487aa80a7) (w 0x13ac21d80530622 0x21a429389930ac6 0x170c0098043107a 0x5c06280e110ce)) (q (w 0x78c1b04013817a 0x5e465b87ab04ee 0x21a4469801310c6 0x24438c8581107a) (w 0xe4070886d0f4e 0x4e05e80170086 0x35400980110071 0x3bc0f14013802e))))) (q (q (q (q (w 0x2ba402e82330602 0x5e19b897106b6 0x1b1435b80290e01 0x11bc39584d30dea) (w 0xa60098167000a 0x15dc2bc8b4310cd 0x39c2f8802915f2 0x584327833b1506)) (q (w 0x2ba449980ef0466 0x5c0a3835b1566 0x21a441583371202 0x59c003805b10ca) (w 0x15e40e240398026 0x2a0c073802915f2 0x5843278cc10676 0x2ba449980ef0466))) (q (q (w 0x5c0a3835b1566 0x21cc43b83371202 0x140b38039105a 0x218a014c013000e) (w 0xa6014887100b6 0x1401cc1ad01f9 0x67c03a4053820a 0x17c0de803880bf)) (q (w 0xa406b8005035a 0x3fc07e40658026 0x6b4049805f0042 0x218c055887080f3) (w 0x65a014c02900ca 0x37425584830db2 0x142bc80450c5e 0x13c436840658026)))) (q (q (q (w 0x2abc0328204810b 0x58432782f90342 0x2ae4025878704f6 0x21402e80d90f4a) (w 0x1c00280a11062 0x9dc0b380bb08ca 0x22ca032c0131202 0x2ae42bc804516a6)) (q (w 0xb8407c40a7810a 0xce40b3834f04fe 0x4b40ca40ab8666 0x745ff83c50c22) (w 0x28c2bb83751686 0x5f40b0822f1582 0x25cc05487870156 0x4dc0398831000e))) (q (q (w 0xe8c19983390f4a 0x19405388330026 0x3640b38ab9010a 0x1c00280a11062) (w 0x81200ec01300ba 0x193c0d08aaf1702 0x12c3c3827b02c2 0x9dc3d28ab9000e)) (q (w 0x59c480835b0466 0x14a46f6406581b2 0x18c0238164810b 0x8ec04283df1b06) (w 0x2e04055817d02c2 0x2ae44b980a90f0e 0x1c06c87a502ce 0x16fc03283330672)))))))) (q (q (q (q (q (q (q (w 0x284418805d003a 0x760098007000a 0x10140c383770195 0x2be40d984670012) (w 0x5842bc8cc11506 0xd6c02e804d0be6 0x2ba413b83370176 0x6cc086404792e2)) (q (w 0x1360b08cc10676 0x4dc03980471102 0xd6c05d87af15d2 0x21fc02e801712e2) (w 0x23a023c013066e 0x20bc003804702b2 0x1eba023c029003a 0xa046dc87910096))) (q (q (w 0x25c439e86b504ee 0x36c0b8406381ba 0x2dc50981450292 0x2b409b807108be) (w 0x1ef4031815500ae 0xcdc5598007008e 0xa402e801d105e 0x2ba4119804c808f)) (q (w 0xcdc00b897106b6 0x1bc00c401780ba 0x2b409b822708be 0x171400b815500ae) (w 0x21fc0038047109e 0x4c014801d105e 0x4c12586ca802f 0x76571823c8033)))) (q (q (q (w 0x6404580890c76 0x91a023c137026a 0x4e413388e30396 0xf1409983910232) (w 0x1cc12580210032 0x72026c013026e 0x7631d81070bca 0x64026813d1709)) (q (w 0x34c0fb819f0496 0x2b9409b8073008e 0x5c44b980f1003a 0x664b980f1003a) (w 0x641e2851b0721 0x4dc0398afd0496 0x66009897315ca 0x99c14985950011))) (q (q (w 0x640cf81a701a6 0x11fc09b807301e2 0x242a004c8390cf2 0xc6c0b383151702) (w 0x6437a82828033 0xc6c1af8ae90d66 0x23429483ed062a 0x59c49980090f72)) (q (w 0x22744438337000a 0x1c01480171072 0x2940cd40098026 0x41409b82dd0042) (w 0x5e04981ad01ae 0x6600980530011 0x42a00bc01706f9 0x8bc13e8189152a))))) (q (q (q (q (w 0x9dc025401d81ae 0x5841a483610f22 0x1e42023c1250086 0xd7c13b82810096) (w 0x10c38c80470666 0x21fc16380c1003a 0x2400c8017036e 0x641be80130052)) (q (w 0x1403c40178052 0x2406b8017110e 0x1405040098026 0x2401488711082) (w 0x6b408440178026 0x20b400280d90f5a 0xa40048871002e 0x6ac5ef40098026))) (q (q (w 0x26c00440178012 0x2b5c0044017802e 0x2400288708013 0x1ea004c013002e) (w 0x5e16380070302 0x2c6a00cc1430011 0x10d4012803f0806 0x341fc85630212)) (q (w 0xf642df8167005e 0x5d429384950002 0xec200ec013035a 0x48c0d6801d055a) (w 0x76293849500aa 0x35c02f81dd0071 0x6400e8839035a 0x6ac5eb40198012)))) (q (q (q (w 0x6ba00cc019003b 0xf2c04180810bce 0xdec0ab40258026 0x2edc0e3849d0b4a) (w 0x15e4293846b1266 0xb2403489aa8053 0x19345db8029006a 0x2c4536835e8053)) (q (w 0x1b400a8c97077e 0x19e42f380c31b66 0x96012851901e2 0x2f242318ae51aa1) (w 0x6bc01d803309be 0x14640008527004a 0x58404b40258026 0x6bc10f822f03fa))) (q (q (w 0x34c28c8125113a 0xbe00980d701e2 0x1e6403581630221 0xbc011808b02d6) (w 0x4401283390666 0x1e9c000859b10b2 0x34c28c812502ce 0x1582011c0d701e2)) (q (w 0x9629381670252 0x4017c859113a 0x8e00080230f72 0x2f242f28bff0305) (w 0xec26f806d19d6 0x34c28c81af036a 0xce00980d701e2 0x18cc5ff8a3b0029)))))) (q (q (q (q (q (w 0x179c6d9806d0c62 0x226407885190066 0x401787b90046 0x2400088390012) (w 0x8e00c80090286 0x20241fc8029018d 0x1e9c03e89930e32 0x27dc012801702ce)) (q (w 0x21b4434883d0b8a 0x1254008802307b2 0x4c00480190a4e 0x6608e81ae802f) (w 0x20aa011cba9002d 0x25435081150286 0x8c00b8009092a 0x4c1eb8890802f))) (q (q (w 0xda45d488868047 0x242b680170012 0x7fc6044009802e 0x46c35284bb08b6) (w 0x1243d840178026 0x36400985571786 0x24210811b10ca 0xf62012c01310e6)) (q (w 0x9424a802304f2 0x9600980090aae 0x2400bc53f002d 0x35c0d681708053) (w 0x247c0b682a6805f 0x1a9428980f1030a 0x92201ac0090067 0x10428581930982)))) (q (q (q (w 0x1eb406c86a510c2 0xd60148009006a 0xd7c0308277041d 0xb7c07480430222) (w 0x6b40e882db065e 0x26c43d403981ae 0xec2014c0350052 0xb444ee85a510f2)) (q (w 0x48c079833719ca 0x2b9c3784035892a 0xd6c1b08333046a 0x1142bc81e3004a) (w 0x942df8043001a 0xec019800a8077 0x5d401a80390762 0xa400484950302))) (q (q (w 0xa424a824e8017 0x1fa005c00b0012 0x12541ad805903c6 0x10c3d381750302) (w 0x4ec5738836806b 0x2401a805900fe 0x1e9c0ba8181092a 0xd601480430e32)) (q (w 0xd4019825f0869 0x2402187a70e32 0xa40ba8181092a 0x176c0c886ac8067) (w 0x8142fc82c90ed2 0x13c12e862b0536 0x2de435582d1083a 0x2acc4ee8409190a))))) (q (q (q (q (w 0x48c0798419066e 0x171424a81750066 0x2e0058029004a 0x2c24a824f0011) (w 0x6403a400b8052 0x264400440198026 0xac01140098016 0x2400988911126)) (q (w 0x542a5818e8017 0x1a5c0a08259004e 0x16c43e802382be 0x272012c0010012) (w 0x34435640278012 0x1145a9802701ba 0x1c04f8167001a 0x2400585bf0af2))) (q (q (w 0x244008801b002e 0x2292003c009004a 0x24003887b029e 0x3601188a48017) (w 0x2c0048495049a 0x194c4f64007800e 0x724532400b8042 0xbc188812106b6)) (q (w 0x1c02181ad01ae 0x66410380fa800f 0xb7c16d8051029a 0x35c02f800b039e) (w 0x16c048400b835a 0x199200bc00910fa 0x26431880150a36 0x1cc0e982cb0b72)))) (q (q (q (w 0x3c44b981370042 0x13541d180d9003e 0x1c44d800910fa 0x15a400a40218012) (w 0x21c167838301d2 0x2d0c2dc80670366 0x34c14986390c76 0x36400f80f112e6)) (q (w 0x240cf80770746 0x1c44d80170042 0x2441d800910fa 0x440008090802f) (w 0xa00bc009002e 0x226200bc0170046 0x21ec4528007007a 0x3200fc009002e))) (q (q (w 0x6a006c009002e 0x7c0068575092a 0x360048007002e 0x2e3c44d800b0005) (w 0x1c01c80130012 0x33444c4003801a 0x35c0d68003114a 0x740048007001a)) (q (w 0x2450b88888007 0x1ef431d8018800f 0xc26080b90166 0x319c095819c8017) (w 0xc400a8071144a 0x5ac22f852b1242 0x12006c1a70436 0x600980030002))))))) (q (q (q (q (w 0x3403082410f35 0x541c984450792 0x24842e081bb0226 0x47c262889b0a56) (w 0x8544498001114a 0x4c0048003000a 0xc1408ac4801b 0x117c1db83c8802b)) (q (w 0x44c1c980150f36 0x131444d85c10376 0x56c00088a5023e 0x14079800d0f76) (w 0x4c00180091126 0x22940d28958801b 0x24006883b0002 0x217445081268003))) (q (q (w 0x2c3dd80090006 0x2e004883b0c7e 0x222400584d11149 0x21f2005c0090002) (w 0x3600488ef044a 0x3445281a5000d 0x2400088890016 0x17c468140018046)) (q (w 0x543c6845f02ee 0x5fc41580f30376 0x238434d85c1022a 0xb4437857510ca) (w 0x4c00480010122 0x1404f40018006 0x1e00180130012 0x1a005c47f0001)))) (q (q (w 0x229444985c5001e 0x4c00180090002 0x244f38000801b 0x5401b800c802b) (w 0x224c2e2800f015e 0xc0008009114a 0x1a006c00b0026 0x3418280010022)) (q (w 0x2c00880ae800f 0x1e00380090002 0x4c00184950009 0xc25e88888007) (w 0xe0a780070012 0x40018095000d 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h10 h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h116 h120 h122 h123 h126 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1027,(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨⟨Z284,Z4134,Z284,Z284⟩,(R u32 Z1199 32),(R u10 Z2124 10),Z3231⟩,⟨(R u79 Z555 79),(R Z1470 u157 157),Z2359,Z3561⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1750 100),Z2541,Z3899⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z372,Z4160,Z372,Z372⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R u120 Z3301 120) 126)⟩,⟨(R u79 Z660 79),(R u126 Z1533 126),Z2383,Z3649⟩,⟨Z924,(R u100 Z1798 100),Z2607,Z3943⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R (R Z2034 u36 36) u56 56),Z3097⟩,⟨(R u1 Z420 1),(R (R Z1338 u74 74) u122 122),(R u100 Z2260 100),Z3372⟩,⟨(R u79 Z759 79),(R u79 Z1591 79),Z2416,Z3703⟩,⟨Z956,(R (R u100 Z1865 100) u116 116),Z2651,Z3983⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u21 Z1144 21),(R u120 Z2057 120),(R u126 Z3188 126)⟩,⟨(R u10 Z477 10),(R Z1392 u123 123),(R u101 Z2316 101),Z3501⟩,⟨(R u32 Z793 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3811⟩,⟨Z989,(R u101 Z1889 101),(R u120 Z2791 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1037 u116 116),(R u101 Z1934 101),Z2849⟩,⟨⟨Z291,Z4140,Z291,Z291⟩,(R u120 Z1218 120),Z2154,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z562 u76 76),(R u85 Z1482 85),Z2366,Z3604⟩,⟨Z896,(R u100 Z1754 100),(R (R Z2565 u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4052,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨(R Z379 u136 136),(R u121 Z1277 121),Z2201,Z3317⟩,⟨(R u10 Z690 10),(R u126 Z1545 126),Z2390,Z3665⟩,⟨Z929,Z1808,(R (R Z2616 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4087,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1109 85),(R u120 Z2045 120),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z450 65),Z1358,(R Z2272 u76 76),Z3417⟩,⟨(R u79 Z771 79),Z1597,(R u79 Z2421 79),Z3746⟩,⟨Z967,(R (R u100 Z1869 100) u116 116),(R u37 (R u21 Z2710 21) 37),Z3989⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4118,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u126 Z3199 126)⟩,⟨Z512,Z1429,Z2325,Z3517⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1677 1) 37),Z2470,Z3820⟩,⟨Z1002,(R u101 Z1894 101),(R u120 Z2795 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4036,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1041 u116 116),(R u101 Z1939 101),(R u120 Z2893 120)⟩,⟨⟨(R u79 Z331 79),Z4145,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1229 u96 96),(R (R Z2168 u74 74) u122 122),(R Z3262 u123 123)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1500,Z2370,Z3613⟩,⟨Z902,Z1763,(R (R Z2588 u116 116) u122 122),Z3909⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4057,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨Z402,(R u10 Z1294 10),(R Z2221 u123 123),Z3322⟩,⟨Z721,(R u32 Z1554 32),(R Z2406 u15 15),Z3689⟩,⟨Z934,(R u100 Z1845 100),Z2636,Z3953⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u120 (R u100 Z2049 100) 120),(R Z3129 u62 62)⟩,⟨(R u12 (R u10 Z463 10) 12),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3449⟩,⟨(R u79 Z775 79),(R u32 Z1609 32),(R u79 Z2427 79),Z3752⟩,⟨Z971,(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z3995⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4124,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R u126 (R Z3206 u122 122) 126)⟩,⟨(R u12 Z521 12),(R (R Z1445 u76 76) u96 96),Z2340,Z3524⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),Z2485,Z3825⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1901 101),Z2806,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1052 21),(R u37 Z1960 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u79 Z344 79),Z4151,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1245 57),Z2185,(R u126 Z3293 126)⟩,⟨(R u79 Z647 79),(R u32 Z1512 32),(R u126 Z2374 126),Z3639⟩,⟨Z920,(R Z1787 u36 36),(R (R Z2593 u116 116) u122 122),Z3915⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),Z2009,(R u121 Z2943 121)⟩,⟨Z406,Z1316,Z2252,Z3328⟩,⟨(R u79 Z752 79),(R u32 Z1562 32),(R u79 Z2412 79),Z3694⟩,⟨Z944,(R u100 Z1853 100),(R (R Z2644 u116 116) u123 123),Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4097,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨(R u12 (R u10 Z472 10) 12),Z1384,(R u101 Z2304 101),Z3495⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2437,Z3765⟩,⟨Z982,(R u37 Z1880 37),Z2753,Z3999⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4128,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u32 Z1187 32),(R u121 Z2106 121),Z3211⟩,⟨(R Z538 u15 15),(R u21 Z1452 21),(R Z2353 u62 62),Z3555⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R u57 Z2490 57),Z3870⟩,⟨Z1018,(R u37 Z1907 37),(R Z2829 u56 56),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4026,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1029,(R u37 Z1914 37),(R u120 Z2840 120)⟩,⟨⟨Z287,Z4135,Z287,Z287⟩,(R Z1205 u56 56),(R u10 Z2126 10),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R u85 Z1475 85),(R u126 Z2361 126),Z3598⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1751 100),Z2560,Z3900⟩⟩,⟨⟨⟨Z35,Z4047,Z35,Z35⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨(R Z374 u136 136),Z4161,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 Z3302 126)⟩,⟨(R Z669 u69 69),(R u126 Z1536 126),Z2385,Z3651⟩,⟨Z925,(R u100 Z1799 100),Z2610,Z3944⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u100 Z2042 100),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z443 65),(R (R Z1339 u74 74) u122 122),Z2261,Z3384⟩,⟨(R u79 Z760 79),Z1592,(R u79 Z2417 79),Z3706⟩,⟨Z957,(R u100 Z1866 100),Z2656,Z3984⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4115,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1154 u151 151),Z2064,(R u126 Z3192 126)⟩,⟨(R u10 Z478 10),(R Z1393 u123 123),(R u101 Z2317 101),Z3503⟩,⟨(R u32 (R u12 Z794 12) 32),Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩,⟨Z990,(R u101 Z1890 101),(R u120 Z2792 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4031,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1038 u116 116),(R u101 Z1936 101),Z2850⟩,⟨⟨(R Z296 u69 69),Z4141,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1221 120),(R Z2164 u122 122),(R Z3258 u123 123)⟩,⟨(R u12 (R u10 Z566 10) 12),(R u85 Z1490 85),(R u126 Z2367 126),Z3608⟩,⟨Z898,Z1755,(R (R Z2566 u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4054,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨Z393,Z1282,(R Z2217 u123 123),Z3318⟩,⟨Z717,(R u126 Z1546 126),Z2394,Z3666⟩,⟨Z930,Z1809,(R (R Z2618 u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),Z2046,Z3105⟩,⟨(R Z455 u74 74),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3422⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),(R u79 Z2424 79),Z3747⟩,⟨Z968,(R (R u100 Z1870 100) u116 116),(R u37 (R u21 Z2716 21) 37),Z3990⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4119,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u126 Z3200 126)⟩,⟨(R u12 Z515 12),Z1435,Z2329,Z3519⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1678 1) 37),Z2482,Z3821⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1895 101),(R u126 Z2796 126),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),Z1957,(R u120 Z2894 120)⟩,⟨⟨(R u79 Z334 79),Z4147,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1235,(R (R Z2169 u74 74) u122 122),(R Z3263 u123 123)⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1501 32),(R u126 Z2371 126),Z3632⟩,⟨Z904,Z1765,(R (R Z2589 u116 116) u122 122),Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨Z403,(R u10 Z1296 10),(R Z2222 u123 123),Z3323⟩,⟨(R Z722 u74 74),(R u32 Z1557 32),(R Z2408 u15 15),Z3690⟩,⟨Z936,(R u100 Z1846 100),Z2639,Z3954⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u100 Z2050 100),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u10 Z469 10),Z1369,(R u37 Z2287 37),Z3488⟩,⟨(R u79 Z776 79),(R u32 Z1614 32),(R u79 Z2428 79),Z3753⟩,⟨Z972,(R u37 Z1876 37),(R u101 (R u85 Z2742 85) 101),Z3996⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4125,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R u126 (R Z3207 u122 122) 126)⟩,⟨(R u12 Z522 12),(R (R Z1446 u76 76) u96 96),Z2342,Z3525⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 (R u65 Z1704 65) 101),Z2486,Z3854⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2823,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u37 Z1961 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u79 Z346 79),Z4153,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1248 57),Z2188,(R u120 Z3295 120)⟩,⟨(R u79 Z648 79),(R u32 Z1514 32),(R u126 Z2375 126),Z3641⟩,⟨Z921,(R Z1788 u36 36),Z2594,Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1084 21),Z2011,(R u121 Z2944 121)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1325,(R u100 Z2254 100),Z3351⟩,⟨(R u79 Z753 79),Z1566,Z2413,Z3696⟩,⟨Z945,(R u100 Z1855 100),(R (R Z2645 u116 116) u123 123),Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1141 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z3144 121)⟩,⟨(R u12 (R u10 Z473 10) 12),(R Z1389 u123 123),(R u101 Z2307 101),Z3496⟩,⟨(R u12 Z790 12),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2439,Z3773⟩,⟨Z983,(R u37 Z1882 37),Z2772,Z4000⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4130,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u32 Z1190 32),(R u121 Z2109 121),Z3225⟩,⟨(R u79 Z550 79),(R u21 Z1456 21),(R Z2354 u62 62),Z3557⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1734 u36 36),Z2511,Z3871⟩,⟨Z1020,(R u37 Z1908 37),(R Z2830 u56 56),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4027,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1032,(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨⟨Z288,Z4136,Z288,Z288⟩,Z1214,(R u10 Z2135 10),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z557 79),(R u85 Z1478 85),Z2362,Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1752 100),(R (R Z2562 u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4049,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1065 85),(R u37 Z1974 37),(R u57 Z2924 57)⟩,⟨⟨(R Z375 u136 136),Z4166,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1271 121),Z2197,(R u126 (R u120 Z3304 120) 126)⟩,⟨Z671,Z1543,Z2387,Z3661⟩,⟨Z926,(R u100 Z1800 100),Z2613,Z3945⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4085,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z447 65),(R (R Z1340 u74 74) u122 122),(R u100 Z2263 100),Z3390⟩,⟨(R u79 Z761 79),(R u79 Z1595 79),(R u79 Z2418 79),Z3742⟩,⟨Z959,(R (R u100 Z1867 100) u116 116),Z2662,Z3985⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4116,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u126 Z3193 126)⟩,⟨(R u10 Z479 10),Z1422,(R u101 Z2320 101),Z3505⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩,⟨Z995,(R u101 Z1891 101),(R u126 (R u120 Z2793 120) 126),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4033,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1039 u116 116),(R u101 Z1937 101),Z2858⟩,⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),(R (R Z2166 u74 74) u122 122),(R Z3259 u123 123)⟩,⟨(R u12 (R u10 Z567 10) 12),(R u85 Z1493 85),Z2368,Z3610⟩,⟨Z899,Z1757,(R (R Z2567 u58 58) u178 178),Z3907⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4055,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨Z400,Z1288,(R Z2219 u123 123),Z3319⟩,⟨(R Z718 u74 74),(R Z1547 u96 96),Z2399,Z3668⟩,⟨Z931,Z1811,(R (R Z2619 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4089,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u120 Z2047 120),(R u57 Z3117 57)⟩,⟨(R u12 (R u10 Z460 10) 12),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3427⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),Z2425,Z3749⟩,⟨Z969,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3991⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4121,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u126 Z3204 126)⟩,⟨(R u12 Z516 12),(R (R Z1441 u76 76) u96 96),Z2330,Z3521⟩,⟨(R u79 Z807 79),(R u101 (R u65 Z1692 65) 101),Z2483,Z3823⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1896 101),(R u126 Z2797 126),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),Z1958,(R u120 Z2905 120)⟩,⟨⟨(R u79 Z335 79),Z4148,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1239 57),Z2170,(R u126 Z3291 126)⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1503 32),(R u126 Z2372 126),Z3633⟩,⟨Z906,Z1782,(R (R Z2591 u116 116) u122 122),Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨Z404,(R u10 Z1305 10),Z2250,Z3325⟩,⟨(R Z723 u74 74),(R u32 Z1558 32),Z2409,Z3691⟩,⟨Z941,(R u100 Z1848 100),(R (R Z2641 u116 116) u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u12 (R u10 Z470 10) 12),Z1372,(R u37 Z2290 37),Z3491⟩,⟨Z777,(R u32 Z1620 32),Z2429,Z3756⟩,⟨Z979,(R u37 Z1878 37),(R u101 (R u85 Z2745 85) 101),Z3997⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4126,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1180,(R u121 Z2100 121),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z528,Z1447,Z2344,Z3545⟩,⟨Z830,Z1712,Z2487,Z3866⟩,⟨Z1016,Z1905,Z2824,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u120 Z2909 120)⟩,⟨⟨(R Z349 u69 69),Z4156,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3296⟩,⟨Z650,(R Z1525 u62 62),Z2377,Z3644⟩,⟨Z922,(R u100 Z1796 100),Z2600,Z3941⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4081,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1085 21),Z2020,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u10 (R u1 Z414 1) 10),(R Z1336 u122 122),Z2255,Z3352⟩,⟨(R u79 Z754 79),Z1571,Z2414,Z3697⟩,⟨Z946,(R u100 Z1857 100),(R Z2646 u123 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R u100 Z2055 100),(R u121 Z3150 121)⟩,⟨(R u12 (R u10 Z474 10) 12),(R Z1390 u123 123),(R u101 Z2311 101),Z3498⟩,⟨(R u32 Z791 32),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2444,Z3774⟩,⟨Z984,(R u37 Z1885 37),(R (R Z2777 u56 56) u62 62),Z4001⟩⟩,⟨⟨⟨Z247,Z4132,Z247,Z247⟩,(R u32 Z1193 32),Z2112,Z3226⟩,⟨(R u79 Z551 79),(R u21 Z1458 21),Z2356,Z3559⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1735 u36 36),(R u121 Z2516 121),Z3896⟩,⟨Z1021,(R u37 Z1910 37),(R u120 Z2837 120),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1036,(R u101 Z1933 101),(R u120 Z2842 120)⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z558,(R u85 Z1481 85),(R u126 Z2365 126),Z3603⟩,⟨Z883,(R u100 Z1753 100),(R (R Z2563 u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨(R Z378 u136 136),(R u121 Z1274 121),Z2198,(R u120 Z3307 120)⟩,⟨(R u10 Z684 10),(R u126 Z1544 126),Z2388,Z3663⟩,⟨Z927,(R u100 Z1801 100),(R (R Z2615 u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4086,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1108 85),(R u100 Z2044 100),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z449 65),Z1341,(R u100 Z2266 100),Z3413⟩,⟨(R u79 Z769 79),(R u79 Z1596 79),Z2420,Z3745⟩,⟨Z962,(R (R u100 Z1868 100) u116 116),Z2700,Z3986⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4117,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1157 85),(R u57 Z2070 57),(R u126 Z3198 126)⟩,⟨(R u10 Z484 10),Z1424,(R u101 Z2322 101),Z3506⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 (R u1 Z1672 1) 37),Z2465,Z3817⟩,⟨Z1001,(R u101 Z1892 101),(R u126 (R u120 Z2794 120) 126),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1040 u116 116),(R u101 Z1938 101),(R u120 Z2887 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4143,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1227 120),(R (R Z2167 u74 74) u122 122),(R Z3260 u123 123)⟩,⟨(R u12 (R u10 Z576 10) 12),Z1496,(R u126 Z2369 126),Z3612⟩,⟨Z901,Z1758,Z2586,Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z401,Z1293,(R Z2220 u123 123),Z3321⟩,⟨(R Z720 u74 74),Z1553,(R Z2404 u15 15),Z3670⟩,⟨Z932,Z1817,(R (R Z2620 u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R u100 Z2048 100),(R u57 Z3118 57)⟩,⟨(R u12 (R u10 Z462 10) 12),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3445⟩,⟨(R u79 Z774 79),(R u32 Z1608 32),(R u79 Z2426 79),Z3750⟩,⟨Z970,(R u37 Z1874 37),(R u37 (R u21 Z2720 21) 37),Z3992⟩⟩,⟨⟨⟨Z173,Z4123,Z173,Z173⟩,(R u85 Z1168 85),Z2086,(R u126 (R Z3205 u122 122) 126)⟩,⟨(R u12 Z520 12),(R (R Z1443 u76 76) u96 96),Z2333,Z3522⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1698 65) 101),Z2484,Z3824⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1898 101),(R u126 Z2799 126),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1048 21),(R u37 Z1959 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u79 Z343 79),Z4149,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1242 57),Z2181,(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u79 Z645 79),(R u32 Z1511 32),Z2373,Z3635⟩,⟨Z908,Z1785,(R Z2592 u122 122),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3327⟩,⟨(R u79 Z751 79),(R u32 Z1560 32),Z2411,Z3692⟩,⟨Z943,(R u100 Z1849 100),(R (R Z2642 u116 116) u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),Z2052,(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u12 (R u10 Z471 10) 12),Z1375,(R Z2299 u173 173),Z3493⟩,⟨(R u12 Z788 12),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2435,Z3757⟩,⟨Z980,(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101),Z3998⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4127,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1182,(R u121 Z2102 121),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z532,(R u21 Z1449 21),Z2347,Z3550⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2488,Z3868⟩,⟨Z1017,(R u37 Z1906 37),Z2826,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z353,Z4157,Z353,Z353⟩,Z1256,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3298 120)⟩,⟨(R u79 Z656 79),Z1532,Z2382,Z3645⟩,⟨Z923,(R u100 Z1797 100),Z2606,Z3942⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u85 Z1103 85),Z2026,Z3052⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R Z1337 u74 74) u122 122),(R u100 Z2257 100),Z3355⟩,⟨(R u79 Z757 79),(R Z1579 u15 15),(R u79 Z2415 79),Z3699⟩,⟨Z954,(R u100 Z1859 100),Z2649,Z3982⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,(R u21 Z1143 21),(R u120 (R u100 Z2056 100) 120),(R u126 Z3186 126)⟩,⟨(R u12 (R u10 Z475 10) 12),(R Z1391 u123 123),(R u101 Z2313 101),Z3500⟩,⟨Z792,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),(R u126 (R u120 Z2790 120) 126),Z4002⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4133,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1196 32),Z2117,Z3227⟩,⟨Z554,(R u21 Z1462 21),(R u126 Z2358 126),Z3560⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1749 100),Z2537,Z3898⟩,⟨Z1026,(R u37 Z1911 37),(R u120 Z2838 120),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
