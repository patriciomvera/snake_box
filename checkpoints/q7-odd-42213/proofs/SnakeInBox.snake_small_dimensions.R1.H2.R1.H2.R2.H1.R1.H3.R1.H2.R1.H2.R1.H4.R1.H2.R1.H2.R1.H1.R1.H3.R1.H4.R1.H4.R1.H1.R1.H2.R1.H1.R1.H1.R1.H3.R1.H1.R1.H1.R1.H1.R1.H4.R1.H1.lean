import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2690513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1474612) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 1794253) (lf 139104396091621)) (node (node (lf 110512261111943) (lf 131955757547606) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446959) (lf 8855446076609906966728) (lf 1859763)) (node (lf 954862087049461892) (lf 100617327796375) (lf 1794139) (lf 3162391)) (node (lf 53330676293657) (lf 55530236715013) (lf 9445746397716005191840) (lf 3293515))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 6376005711) (lf 7449927759)) (node (lf 112711552868493) (lf 132503030849705) (lf 14430134419) (lf 2072701)) (node (lf 10268893319) (lf 16845856923) (lf 68725987057755) (lf 3227941)) (node (lf 29140078370853) (lf 1026937276964839556) (lf 55531914428452) (lf 3318163))) (node (node (node (lf 9597689991) (lf 109963377180726) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 16040845519) (lf 508967238280806448)) (node (lf 44533509529617) (lf 3691421747) (lf 990909030104334484) (lf 1139548160517701820)) (node (lf 1677901832) (lf 106115557138605) (lf 53332690034775) (lf 3309873)) (node (lf 125905424130181) (lf 118210990497927) (lf 56631426072614) (lf 3342703))) (node (node (node (lf 13745036271621) (lf 116561655005256) (lf 13745036271621) (lf 13745036271621)) (lf 401455) (lf 123709085573321) (lf 9445818463007429755056)) (node (lf 10134659219) (lf 4026966066) (lf 9076798002144061472918) (lf 3195139)) (node (lf 12550627475) (lf 4362575905) (lf 1843297) (lf 3326271)) (node (lf 10846928735012546469894) (lf 43985364631560) (lf 128108474212521) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 1736788) (lf 1106053) (lf 1106053)) (lf 26391030841380) (lf 14832771277) (lf 139104396091565)) (node (node (lf 92919001325701) (lf 131956428636256) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 1728595) (lf 16577781943)) (node (lf 30238247673863) (lf 1107986125593821334) (lf 6241869851) (lf 3293463)) (node (lf 1297089473536073752) (lf 1459221260487139332) (lf 1859683) (lf 3260753))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 483373) (lf 5302181903) (lf 132507192058063)) (node (lf 113809185431687) (lf 106114751766697) (lf 6174711890) (lf 68727664902236)) (node (lf 118207768879239) (lf 68723839311931) (lf 1567320846489067610) (lf 3211559)) (node (lf 55528894308389) (lf 56630687899719) (lf 130307497435301) (lf 3309923))) (node (node (node (lf 10134610055) (lf 125356540198966) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 53331750412361) (lf 132507192107217)) (node (lf 2951695242168969052172) (lf 3691405331) (lf 47834326425623) (lf 909407)) (node (lf 88520954929289) (lf 864795044787683500) (lf 6510338127) (lf 3309875)) (node (lf 810742502202318980) (lf 127007486173319) (lf 8781695141208057757862) (lf 83572547584016))) (node (node (node (lf 40134925950981) (lf 126457259802696) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 123709085573265) (lf 811091)) (node (lf 12013723795) (lf 103915996881045) (lf 119311441764505) (lf 3293443)) (node (lf 10805797015) (lf 106115557105825) (lf 53332555735073) (lf 3260741)) (node (lf 96218610196615) (lf 128107132035271) (lf 1049465172316979368) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 1884262) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 15906480325) (lf 1080994217999302828)) (node (node (lf 110511187435657) (lf 138553766936676) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 6107619411) (lf 8389615707)) (node (lf 47832446984199) (lf 4094124083) (lf 16846135515) (lf 3326235)) (node (lf 15100813465) (lf 125908377215173) (lf 15436906723) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 4058707078566841466894) (lf 131957436235982)) (node (lf 11745222791) (lf 132504104607917) (lf 121510330785941) (lf 141304224768221)) (node (lf 118209782145171) (lf 68723839311917) (lf 139103053766869) (lf 3162411)) (node (lf 55528894275589) (lf 56630687883271) (lf 1062975421309026468) (lf 3244397))) (node (node (node (lf 13355901063) (lf 109964048269376) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 62127843434513) (lf 141303419347121)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 47834259308566) (lf 141304224555201)) (node (lf 720660063086346376) (lf 4362526767) (lf 123710025195735) (lf 3277117)) (node (lf 30239724216359) (lf 1035945575865442438) (lf 132506789404901) (lf 100065222246416))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 114912724066449) (lf 2056439)) (node (lf 117108257235091) (lf 846776247694688404) (lf 123709622493385) (lf 3178761)) (node (lf 87971266216078) (lf 140750441906352) (lf 53332488618016) (lf 3211591)) (node (lf 127004935774343) (lf 7969930299079227113608) (lf 68727060930661) (lf 116558433779736)))) (node (node (node (node (lf 4630618117) (lf 100066832859176) (lf 4630618117) (lf 4630618117)) (lf 128104447385737) (lf 15906480269) (lf 62129856897103)) (node (lf 7379382255801213173892) (lf 91882494649641645491191848) (lf 14430150867) (lf 16980599003)) (node (lf 10256777044238822162438) (lf 1007675) (lf 16846119067) (lf 3293473)) (node (lf 106113677861009) (lf 117111747289221) (lf 55531981545509) (lf 3277149))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 14027448463) (lf 62129856946257)) (node (lf 927837190414786694) (lf 132503030800529) (lf 121510330671253) (lf 139104127525053)) (node (lf 118209782145159) (lf 11658900734477227950124) (lf 139103053717709) (lf 3309867)) (node (lf 95119098552453) (lf 118211393167559) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 40133315338247) (lf 125357211287616) (lf 40133315338247) (lf 40133315338247)) (lf 15906349229) (lf 62128917192721) (lf 9445818464107210014896)) (node (lf 1204243) (lf 12550824083) (lf 9076798002144061571270) (lf 141304157438144)) (node (lf 972865490711134344) (lf 450607) (lf 15101321423) (lf 3211583)) (node (lf 56628540153895) (lf 44535120453641) (lf 132506789404841) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 138552693194836) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 132506252353737) (lf 2056419)) (node (lf 117110136316053) (lf 3691405335) (lf 1008925627905638600) (lf 3178765)) (node (lf 122056529330318) (lf 1153027620096835744) (lf 141302345474209) (lf 3162443)) (node (lf 819750800968704134) (lf 8560262142083443753096) (lf 1639378441600868452) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 1490998) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 1794255) (lf 132507057823949)) (node (node (lf 84122371432581) (lf 138552827412566) (lf 84122371432581) (lf 84122371432581)) (lf 62125695688721) (lf 8265082710607389065360) (lf 1728691)) (node (lf 1237015) (lf 100617260679318) (lf 6376104027) (lf 3211543)) (node (lf 53330676293649) (lf 55531042021381) (lf 9445746397716005126304) (lf 3342667))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 7449747535) (lf 7449927727)) (node (lf 112161729912964) (lf 106114751783057) (lf 1744981) (lf 68727732019293)) (node (lf 12282175639) (lf 1126003273486450842) (lf 68725718605909) (lf 3309861)) (node (lf 24741763391493) (lf 1630279) (lf 59380406452260) (lf 3162467))) (node (node (node (lf 10134560903) (lf 116560447045686) (lf 10134560903) (lf 10134560903)) (lf 4094009357) (lf 14966972559) (lf 62129789599792)) (node (lf 1771031555610981269512) (lf 3959857203) (lf 990910679573102740) (lf 1153060608667254972)) (node (lf 17593863946248) (lf 139101174472885) (lf 6510338139) (lf 3326257)) (node (lf 125906229502117) (lf 127007083520135) (lf 60480052314150) (lf 3252619))) (node (node (node (lf 40133315338245) (lf 117661166649416) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 132505178595529) (lf 1007715)) (node (lf 10403094675) (lf 3557179428) (lf 9076798001593970114710) (lf 3227907)) (node (lf 14698111123) (lf 4362477601) (lf 53332690051153) (lf 3350935)) (node (lf 10847144907794660253702) (lf 43985364615176) (lf 132506789159081) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 1753174) (lf 1204357) (lf 1204357)) (lf 22542538801160) (lf 15906513101) (lf 132507057627309)) (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 5839167571) (lf 16577650871)) (node (lf 47830433718279) (lf 135252212498582) (lf 6376087635) (lf 3326231)) (node (lf 1297089473536073744) (lf 117111747322053) (lf 6913040483) (lf 3293521))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 483375) (lf 7449862223) (lf 132507192058031)) (node (lf 11745239183) (lf 97318390276241) (lf 5704925252) (lf 68727664902204)) (node (lf 118209782161559) (lf 68723570860085) (lf 1567320846287716436) (lf 3227943)) (node (lf 55528088969221) (lf 47833655336967) (lf 1062977070778040516) (lf 3342691))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 62127843434569) (lf 132507191877809)) (node (lf 114910844690577) (lf 3959840787) (lf 52232641372183) (lf 8188182622)) (node (lf 119307280507017) (lf 1135012671898730668) (lf 6376087639) (lf 3326259)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 9076843046387410583718) (lf 1179664))) (node (node (node (lf 22541666230281) (lf 131954818023496) (lf 22541666230281) (lf 22541666230281)) (lf 909359) (lf 132505178595473) (lf 811059)) (node (lf 14161240211) (lf 103366241173668) (lf 123709622509769) (lf 3318163)) (node (lf 10805797007) (lf 141300197728433) (lf 53332622934096) (lf 3293509)) (node (lf 127005338443943) (lf 128106595147913) (lf 1080992019110232232) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 1966192) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 13758931085) (lf 1135039063399170220)) (node (node (lf 110512261177481) (lf 131956831289446) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 5839151123) (lf 8389615675)) (node (lf 10256632912558071889926) (lf 8254890043) (lf 14832853147) (lf 3178785)) (node (lf 12953329809) (lf 117111478853765) (lf 1876069) (lf 3178845))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 14027448519) (lf 131957436039342)) (node (lf 13892706439) (lf 132503030833297) (lf 117112149942421) (lf 141304224768189)) (node (lf 12282159239) (lf 68723570810925) (lf 123709890928845) (lf 3195179)) (node (lf 10773348923201055662084) (lf 12027664488512367419398) (lf 1062977070777794724) (lf 3260781))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 62128917192777) (lf 132507057660081)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 51682885550102) (lf 141303419248833)) (node (lf 7969714099905612644488) (lf 532535) (lf 15101321435) (lf 3309885)) (node (lf 25841275035655) (lf 1646665) (lf 128108608659657) (lf 105562780467216))) (node (node (node (lf 79791760533807327459983364) (lf 125358553464916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 132506252353741) (lf 2023651)) (node (lf 117110136283283) (lf 103366241058964) (lf 123709622493337) (lf 3227913)) (node (lf 999887088542466190) (lf 140750441906336) (lf 123710025212065) (lf 3227975)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 62129722662957) (lf 117657945423896)))) (node (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 62129856897071)) (node (lf 7379454313395251101828) (lf 91882494649641645491191824) (lf 14698586323) (lf 16980598971)) (node (lf 10268893331) (lf 12685107355) (lf 9224371956933029675162) (lf 3326241)) (node (lf 123708011454617) (lf 125908377182341) (lf 59930162274341) (lf 3293533))) (node (node (node (lf 2617434119) (lf 131953475846196) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 14966972615) (lf 62129856716849)) (node (lf 1187857) (lf 132504104607889) (lf 990910679573217476) (lf 1153060609606910172)) (node (lf 1253401) (lf 106115557187765) (lf 1008927827197329612) (lf 3326251)) (node (lf 125905692598437) (lf 127007486189767) (lf 61029808136231) (lf 3244399))) (node (node (node (lf 22541666164743) (lf 126456722931776) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 12396644407632502259728) (lf 8892402629997261095088)) (node (lf 3422740499) (lf 1482805) (lf 8191327264458147414166) (lf 141303352131776)) (node (lf 972865490711117960) (lf 1432179869768663086) (lf 14967070935) (lf 3244351)) (node (lf 56627600613383) (lf 44535120437257) (lf 128108608430249) (lf 123154966773776))) (node (node (node (lf 110510650499207) (lf 123159664394326) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 123709085524113) (lf 2056403)) (node (lf 117110136283269) (lf 30239992635415) (lf 1008925627905638552) (lf 3244301)) (node (lf 1318945) (lf 1613893) (lf 141302345441489) (lf 3195211)) (node (lf 1035923583082487942) (lf 745551) (lf 1639371844329701420) (lf 131951596797976))))) (node (node (node (node (node (lf 155655) (lf 1572928) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 14631420108) (lf 132507057823917)) (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605737) (lf 8855378520966094717072) (lf 1126035161941164210)) (node (lf 30238247673875) (lf 135252212596902) (lf 6241869907) (lf 3227927)) (node (lf 1297071879269580816) (lf 1459212463588810756) (lf 9445746397715736690848) (lf 3178833))) (node (node (node (lf 10000375941) (lf 125355600674856) (lf 10000375941) (lf 10000375941)) (lf 1044931881915941000) (lf 6375989319) (lf 7449731119)) (node (lf 1216014783430647814) (lf 132504104607919) (lf 51132995625029) (lf 68727731888189)) (node (lf 14429659287) (lf 1548349) (lf 68725987057749) (lf 3326245)) (node (lf 55528357437477) (lf 47834058006599) (lf 130307497681061) (lf 3195235))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 16040714383) (lf 62129655382064)) (node (lf 2951623176328392572936) (lf 3557187603) (lf 1761367) (lf 1007727)) (node (lf 2147688456) (lf 139101174472877) (lf 53332690001999) (lf 3162419)) (node (lf 125905692565637) (lf 127008023109831) (lf 9076870068535266394310) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 385063) (lf 114912858284177) (lf 1007699)) (node (lf 12013707411) (lf 4026966052) (lf 123709622509781) (lf 3252619)) (node (lf 14698373275) (lf 35738221944865) (lf 53332690051105) (lf 3178821)) (node (lf 10847144912193109417990) (lf 114912455614661) (lf 1080992019110461640) (lf 1245208)))) (node (node (node (node (lf 1204359) (lf 1835104) (lf 1204359) (lf 1204359)) (lf 26391030841352) (lf 14027432077) (lf 139104127590605)) (node (node (lf 110512261111941) (lf 126459138850916) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446957) (lf 6107603027) (lf 2056315)) (node (lf 47832447000599) (lf 1107986125593821334) (lf 4501428942933745877018) (lf 3277083)) (node (lf 10805780625) (lf 125907840344261) (lf 194620404039779) (lf 3342673))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (lf 163831125229612) (lf 6375989263) (lf 132507191861423)) (node (lf 13892722831) (lf 132503030833321) (lf 6174711876) (lf 68727664771132)) (node (lf 12282159251) (lf 35738221977645) (lf 123709890978005) (lf 3309863)) (node (lf 29140078338053) (lf 56629748359175) (lf 1062977070778040484) (lf 3178861))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 62128917192783) (lf 141303419347177)) (node (lf 6493974569610265067656) (lf 11289668611578937106450) (lf 51682885648454) (lf 141304224686305)) (node (lf 119307280490633) (lf 4362559543) (lf 6376054863) (lf 3178813)) (node (lf 1026919682631049348) (lf 963883583378350214) (lf 9076870068535266164902) (lf 92368640737296))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 123709085556937) (lf 679987)) (node (lf 7748434236364146507923) (lf 103366241173652) (lf 123709622509721) (lf 3326211)) (node (lf 10805764239) (lf 141300197728417) (lf 53332622934048) (lf 3342661)) (node (lf 100616656707719) (lf 119311039013001) (lf 1080992018976014504) (lf 105563317338136)))) (node (node (node (node (lf 4630585349) (lf 2064508) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 15906611405) (lf 1957999)) (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446929) (lf 6107586579) (lf 1007707)) (node (lf 10256777027746147745798) (lf 483379) (lf 16846151899) (lf 3211553)) (node (lf 15100813457) (lf 125907571875973) (lf 59930162520133) (lf 3195229))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 12483674284) (lf 14966989007) (lf 131407076245678)) (node (lf 113811198697607) (lf 106114751733905) (lf 121510599237781) (lf 139105067180221)) (node (lf 14429642887) (lf 11658630518499585720364) (lf 139103322218709) (lf 3244331)) (node (lf 10773348927599370608644) (lf 12027736546106405347334) (lf 1892455) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 53331750363153) (lf 141303419314385)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 122610110882003) (lf 141304157569248)) (node (lf 972865490711134356) (lf 532527) (lf 123710025162959) (lf 3326269)) (node (lf 56628003282983) (lf 44535120453701) (lf 128108608659625) (lf 109960827043856))) (node (node (node (lf 79791760605864921497911300) (lf 126458065109076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452239) (lf 123709085556881) (lf 2023635)) (node (lf 99516071190661) (lf 1499191) (lf 119311307448473) (lf 3293449)) (node (lf 122056529363094) (lf 1153027620096835744) (lf 141302345490649) (lf 3293511)) (node (lf 127005338427527) (lf 8560262138234951729288) (lf 68727060930605) (lf 123155503644696)))) (node (node (node (node (lf 9463472261) (lf 109962437656616) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957412) (lf 1695823) (lf 7584211023)) (node (lf 147337511018500) (lf 106114751783081) (lf 14295916691) (lf 16846119099)) (node (lf 100615582834835) (lf 16845873339) (lf 1810525) (lf 3178789)) (node (lf 123708011454609) (lf 954875284611965060) (lf 59380406698052) (lf 3342685))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 16040714439) (lf 62129789829200)) (node (lf 26940249612297) (lf 8855234388183685070992) (lf 990910679573217428) (lf 1153060609606910140)) (node (lf 18143619768329) (lf 139101174472891) (lf 1135030266232520908) (lf 3178801)) (node (lf 99517145063557) (lf 113812943986823) (lf 60480052543558) (lf 3285391))) (node (node (node (lf 40133852209159) (lf 131954281152576) (lf 40133852209159) (lf 40133852209159)) (lf 1433647) (lf 12396716465226540187664) (lf 9445818464107209818288)) (node (lf 5570224147) (lf 33538661834789) (lf 9076798002144061571222) (lf 3162371)) (node (lf 155035032051730) (lf 1581121) (lf 14967038159) (lf 3277119)) (node (lf 56628540203047) (lf 43985364631620) (lf 132506789388489) (lf 125353990062096))) (node (node (node (lf 92919001325703) (lf 125358687682646) (lf 92919001325703) (lf 92919001325703)) (lf 26941189333009) (lf 132505178546321) (lf 2056371)) (node (lf 810731505810817156) (lf 3691307031) (lf 1008925627905540248) (lf 3211535)) (node (lf 35736342700049) (lf 55531042054213) (lf 9445746397716005191888) (lf 3244363)) (node (lf 1035927981531652230) (lf 22146662478) (lf 1639378441600868396) (lf 138548666662936))))) (node (node (node (node (node (lf 141838207991812) (lf 1638472) (lf 141838207991812) (lf 141838207991812)) (lf 26940786647049) (lf 14027432133) (lf 139104396091597)) (node (node (lf 110510650499205) (lf 126458870415456) (lf 110510650499205) (lf 110510650499205)) (lf 26941055115281) (lf 8855446076609906966672) (lf 16577781975)) (node (lf 47830433718291) (lf 135252212596886) (lf 8255152219) (lf 3277079)) (node (lf 1297089471455625232) (lf 1459221259681832964) (lf 9445746396616225063072) (lf 3211601))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 7449731143) (lf 13503521126143398363182)) (node (lf 9731956871) (lf 132503030849681) (lf 50583239802948) (lf 68726792364093)) (node (lf 100615582834823) (lf 35738222026805) (lf 1567305453124927572) (lf 3162407)) (node (lf 29139809902597) (lf 56630151028807) (lf 130307766132901) (lf 3228003))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 3984766962290204639244) (lf 1712209) (lf 141303419363565)) (node (lf 2951695233922430500872) (lf 3959873587) (lf 52232641470535) (lf 1007711)) (node (lf 88520954929301) (lf 139100905971885) (lf 6510338135) (lf 3227955)) (node (lf 125906229436549) (lf 118211393151111) (lf 9076870068535266394278) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 125357748158536) (lf 40133852209157) (lf 40133852209157)) (lf 3154436111) (lf 132506252353743) (lf 1007667)) (node (lf 10403111059) (lf 99517816152213) (lf 119311441764553) (lf 3260675)) (node (lf 119859250946194) (lf 35738154827808) (lf 53332689952801) (lf 3227973)) (node (lf 100617059377319) (lf 119311039013063) (lf 1080992019110461608) (lf 92369177608216)))) (node (node (node (node (lf 9798992004) (lf 1867876) (lf 9798992004) (lf 9798992004)) (lf 26391030824968) (lf 14832738501) (lf 139104127590573)) (node (node (lf 92919001391241) (lf 131956697071716) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 5704933395) (lf 1024123)) (node (lf 47832446984211) (lf 499771) (lf 14967087323) (lf 3293467)) (node (lf 12953329817) (lf 112713432342661) (lf 15504023779) (lf 3227987))) (node (node (node (lf 13221798021) (lf 105565196386356) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 7449731087) (lf 131407143362735)) (node (lf 113811198713999) (lf 106114751766673) (lf 121510599237843) (lf 68726725247036)) (node (lf 14429642899) (lf 68723839311925) (lf 139103322218715) (lf 3326247)) (node (lf 55528894341157) (lf 56630687948871) (lf 1044961022799544484) (lf 3195245))) (node (node (node (lf 11208417415) (lf 138550679928886) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 53331750412305) (lf 141303419347153)) (node (lf 7674566190327676371080) (lf 12282405043) (lf 51682885648406) (lf 141304224686273)) (node (lf 119307817394313) (lf 532539) (lf 12913153249393756520526) (lf 3244349)) (node (lf 1368103) (lf 1035941177416278150) (lf 9076870067985174806694) (lf 98965710602256))) (node (node (node (lf 40134926016521) (lf 117661971955796) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 132505178579145) (lf 67076786634802)) (node (lf 99516071190675) (lf 99517749035156) (lf 119311441666201) (lf 3350935)) (node (lf 10403111055) (lf 106115489988768) (lf 53332622835744) (lf 3162439)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 1941613) (lf 109961363914776)))) (node (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (lf 128104984289445) (lf 14832738445) (lf 7584211047)) (node (node (lf 6198790635083801870468) (lf 138554572243056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91880723694654925561987088) (lf 12470404365078758055954) (lf 1007675)) (node (lf 10256777044238889312262) (lf 483355) (lf 14698569883) (lf 3244321)) (node (lf 15101075617) (lf 125908377247941) (lf 59930162520101) (lf 3244381))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 16040730831) (lf 1974385)) (node (lf 13892968591) (lf 132504104607913) (lf 119311307415701) (lf 141304224653501)) (node (lf 14429905047) (lf 11658900736126696767532) (lf 139103322218701) (lf 3260715)) (node (lf 99517413531813) (lf 12027736550504854511622) (lf 61029808365639) (lf 3342701))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 62127843385361) (lf 9445818464107210014928)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 135804653084887) (lf 141304157569216)) (node (lf 972861642219094152) (lf 483383) (lf 15101321431) (lf 3162431)) (node (lf 30239321546759) (lf 40136939708425) (lf 132506789404873) (lf 116557896908816))) (node (node (node (lf 84122371432583) (lf 131955623329876) (lf 84122371432583) (lf 84122371432583)) (lf 1071953480082833550) (lf 132505178579089) (lf 2023603)) (node (lf 117108257235077) (lf 3691405351) (lf 123709622395033) (lf 3326217)) (node (lf 122056529363086) (lf 140750441808032) (lf 123709890961569) (lf 3342663)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 68726792429613) (lf 125354526933016)))) (node (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 5436465223) (lf 7584210991)) (node (lf 95117487743109) (lf 97318524493969) (lf 14698602707) (lf 138555311210682)) (node (lf 118207768879251) (lf 12550824091) (lf 53332555817045) (lf 3195173)) (node (lf 1351717) (lf 1026932878649892996) (lf 59380406698020) (lf 3211615))) (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 13893165199) (lf 62129789829168)) (node (lf 44532435656713) (lf 1466419) (lf 972894631594852500) (lf 1153060609606779068)) (node (lf 2147688470) (lf 139100906021045) (lf 1826911) (lf 3211569)) (node (lf 125906229469349) (lf 127008023060679) (lf 60480052543526) (lf 3309935))) (node (node (node (lf 40134925950983) (lf 138551351017536) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 12396716473473078771728) (lf 9445818464106941382832)) (node (lf 369322658980085779) (lf 32988906012708) (lf 9076770979996205891734) (lf 3187075)) (node (lf 155037179789339) (lf 4362575921) (lf 1008928926708973774) (lf 3309887)) (node (lf 56628540137479) (lf 40136872591368) (lf 132506789388457) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 126458199326806) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688745) (lf 132506252353681) (lf 1859795)) (node (lf 954846693886673028) (lf 30239925518358) (lf 1008925627771322520) (lf 3293455)) (node (lf 53328528744465) (lf 46734143692805) (lf 8302034753247350751392) (lf 3260747)) (node (lf 1384489) (lf 1695949) (lf 1639378441399468076) (lf 1376296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x133244cc3a90999 0xc2a44dc3af0a8a 0xc1a181c3030cee 0x122c267430b859e) (w 0x227e16082e0913b 0x1a450c3a909a5 0x8b2451c05b00ca 0x1b8c372873506b2)) (q (w 0x1a042e348a5800e 0x43409f48a78cee 0x28c05480d09153 0xb41cf40a9880a) (w 0x1aec25d84bd0c02 0x1012455c49b0d32 0x133a456c5590aa6 0x19ec25e48af8cda))) (q (q (w 0x122c25448b18d76 0x22d634786ac9167 0x46c45bc121001d 0x136c33a84e09173) (w 0x13862aa83b909b7 0x22ee07d8393097d 0xb540b348bd8cf6 0x65c42f48bf85ae)) (q (w 0x6440ac48c19116 0x23160c781589187 0x12f2463c58b0b79 0x1f1c3bd48c981f2) (w 0x1ece3de87b29197 0x21c2466c19102a5 0x2182467c86509ea 0x233e46784f709e6)))) (q (q (q (w 0x234643284ef10f5 0x234427684f710c5 0x644462885691a3 0x19a42d048d382b2) (w 0x21442f0885891ab 0x13d442948d79036 0x17842d548d990a2 0x23761df85ca91b7)) (q (w 0x137a46fc68b060d 0x1a3c36548e1877e 0x239616082e291c7 0x1b2a473c55709b9) (w 0x23ae26688e98cca 0x215a476c38b0975 0x136a477c85109ee 0x13d442148f18782))) (q (q (w 0x1a6c19148f39082 0x23de0db823491eb 0x23e640080f91011 0x45247dc67705d9) (w 0xaa411a41158e06 0x23fe00988e491fb 0x161a480c2b706f1 0x13dc406490388f2)) (q (w 0x17bc3604905900e 0x3e442149078a3a 0x18043614909905a 0x1bae37587089217) (w 0xff439c87a10f01 0xb4c1764709845a 0x10bc475490d81e6 0xadc1b844298852))))) (q (q (q (q (w 0x24461e0800e921f 0x1cea489c3430d7d 0x200a39dc22d0dde 0x126425e491591ca) (w 0x24660f68302922f 0x168248dc48b0955 0x1a6c11a491d8cd6 0x1c163e18704923f)) (q (w 0x24861fa840707ed 0x44c385c6ef0e15 0x24961e084de9247 0xc1a493c1e70605) (w 0x66c417492985ae 0x66c429492b906a 0x17bc361492d90e2 0x24c62a888f0925f))) (q (q (w 0xc22499c55709b5 0x146a49ac6750d06 0x38c0b849378d32 0x24ee0c781509273) (w 0x12aa49ec5370af9 0x1ce4116493f8cda 0x176c0f882228e73 0x250e21e86349283)) (q (w 0x143c4a2c40f0809 0x251e2c285870876 0x162c4a4c6170b79 0x253615b83769297) (w 0x253e30482ad0cc1 0x3a4a8c68b0611 0x88a4a9c127023a 0x54a4aac5e3056e)))) (q (q (q (w 0x2440ac49578122 0x256e28e86ac92b3 0x12f24aec29506cd 0x16ba358c6850d62) (w 0x1a74342495f8722 0x258633682e08d3b 0x189c1fe88cb0f71 0xf724b2c35512c7)) (q (w 0x1bc3e4496786f6 0x25ae3e186e292d3 0x184a4b6c0070e6a 0x25be2d585af04aa) (w 0x25c619f83470469 0xff4003896b0ef9 0x25ce2f786aa92d7 0x1df24bac2c105bd))) (q (q (w 0x198c2cf49778f86 0x25ee2a384cc92f3 0x1bb24bec60d0b55 0xb4c07646ed8dde) (w 0x25fe334859c8ddf 0x8d24c0c1a90411 0x1a3c354498385aa 0x261e33484aa930b)) (q (w 0x21424c4c1a90b41 0xdd24c5c85906fa 0x17c4426498d864a 0x434269498f9092) (w 0x264e2fa86aa9323 0x15ba4cac1030285 0x1994254499788b2 0x1b9437180069333)))))) (q (q (q (q (q (w 0x267613683709337 0x267e171866d0951 0x50a4d0c4470cbd 0x127c34e49a380d6) (w 0x269603883de8d3b 0x269e418837d106d 0x1f024d4c32f0d59 0x40c09f49ab8e76)) (q (w 0x21241be8840935b 0x1ffc0388806935f 0x260e4c183069363 0xb3c17549b383e6) (w 0x26de0f58234936b 0x1c44dcc45307c1 0x25b64b6822c9377 0xcbc4dec66705c1))) (q (q (w 0x1cd411649a99352 0x12a433286a88e6b 0x20740f78840937f 0x270e331859c9383) (w 0xff24e2c17b0289 0xcec11a477d8efa 0x272633286ac938f 0xb8a4e5c37d07b9)) (q (w 0x94417649cd927e 0x114c22c87d4939f 0x1b9437188a293a3 0x1b9630785ac8dc7) (w 0x1a451c1811009 0x134a36ec6df0dba 0x14fc2b646df8206 0x2756084814293a7)))) (q (q (q (w 0xc8a4ebc19306dd 0x64c3ec49d985aa 0x189c1a789aa93b7 0xbfa4eec6cb04d6) (w 0xe6c2d749df8582 0x278e2f886a893c3 0x279603881a90415 0x1a124f3c5471041)) (q (w 0x206a4f4c49d05ae 0x204a4f5c83f03de 0x20c06749ed8522 0x334206848093df) (w 0x38c0b949f181aa 0x27d624c84dc93e7 0xc7e190831f0d09 0x27de2fa83330d55))) (q (q (w 0x1e7e1fe88cb0f3d 0x56a465c2710171 0xa3c1b349f9812a 0x271e1a089c693f7) (w 0x15fa4fec61f0d95 0x10cc2bf49ff8aae 0x280e2f785ac9403 0x167a502c499097d)) (q (w 0x832503c2e30cd6 0x19a42de4a0980e2 0x271a506c4d11417 0x283e1bb83730546) (w 0x1af433e824905d5 0x115c1f04a11849e 0x285605580d49427 0x136250bc6170d95))))) (q (q (q (q (w 0x154426c4a198aaa 0x128426f4a1b893e 0x12aa50ec68b0262 0x1f5250fc37d11aa) (w 0x12aa510c07100d6 0x162c2df4a239316 0xb440e582ea944b 0x14c1844a278462)) (q (w 0x10f43194a2980a2 0x188431187089457 0x28be33485c0945b 0x2892518c683060d) (w 0x841774a338c2e 0x16f251ac0f502b6 0x11b42c34a378cc6 0xba42d84a398a6e))) (q (q (w 0x28f62ab85849477 0x28fe23385550b09 0x173a520c5f10d55 0x291630a8a438746) (w 0x552523c5f10b45 0xf8a524c159003e 0x29360378a4b88ae 0x1702527c1f30609)) (q (w 0x1b2a528c58b0752 0x147445a4a538c2a 0x295e1d185c094ab 0x1b4435f853501fd) (w 0x296e27289f494b3 0x297600f802105e5 0x297e1d48a2f0999 0x21d2530c6010d79)))) (q (q (q (w 0x1342531c8770c2e 0x11c2e54a658752 0x29a607c84be94cf 0x2852535c61711c5) (w 0x1a041754a6d86d6 0x29c634082ee94df 0x1a539c49914d1 0x154426d46ed8dda)) (q (w 0x174434385ca94eb 0x1bc1f14a778b1e 0x29ee15289c694f3 0xc2253ec4570c89) (w 0xea42e14a7f83ee 0x2a0e05380d49503 0xbba542c2330695 0x19c41854a87838e))) (q (q (w 0x293e3448a4e9513 0xfda545c6890615 0x273c1774a8d8786 0x2a3e0e78302939f) (w 0x5e2548c6170c7d 0xc0a549c30304e2 0x162c2e04a9584da 0x17bc34686c0952f)) (q (w 0x1f2414987fa9533 0x2a761c881ca9537 0x2a7e23c85d707ed 0x2a8643582930fa9) (w 0x2a8e44782930fb9 0xc12552c19706ed 0x185c2e14aa7809e 0x14d425e4aa98752))))))) (q (q (q (q (q (q (w 0xd1419e82349557 0x2abe2c785c4955b 0x12fa54aca9506ed 0xf0c54f4ab18046) (w 0x2ad61d183f09567 0x25de1fe89770ecd 0x29ec1b94ab7870e 0x19e42d84a7b86ee)) (q (w 0xdca55dc6bb1573 0xdf44484abd8686 0x94c0e54abf90da 0x12c4654ac1804e) (w 0x138627584e09197 0x2462539c4e914e5 0x2044a04ac38266 0x28461a38a109283))) (q (q (w 0x28c24d9c6891365 0x15342144a318cea 0x1ba637480068853 0x1a370c6e1000d) (w 0x1cc411640078dce 0x1cc6399822c8dcf 0xb32116c7370459 0x1d2416647338e8e)) (q (w 0x1d163a282cc8e6f 0xff2166c74b0599 0x1dec1fe47478ef2 0x1d2e3bf83fc8e93) (w 0xff23bcc78107f9 0x1e3c24b43fd8f06 0x125e3c884968ef7 0x16323bfc7a70b19)))) (q (q (q (w 0x1e942c647818f56 0x1e3e3d4858c8f07 0x1d5a2c6c7a30b19 0x1f1438047578f8a) (w 0x1c9e3e287268e03 0x1b9a3b7c7c50edd 0x1f143a246e78f8a 0x1d1e3e287468e8b)) (q (w 0x1c7a2c6c7c50b19 0x1f1c3ca471f8f8e 0x1e563e387ae8f23 0x1cc2370c7c70dc1) (w 0x1f1c3a447318f8e 0x1e0e3e387828e93 0x1c82379c7c30de5 0x1f0c39547218f86))) (q (q (w 0x1d9e3e187668e57 0x1cca3b9c7c30ee5 0x1f0c3bd47338f86 0x1dfe3e1877e8ef7) (w 0x1e223b4c7bd0ed1 0x1ef400347898f7a 0x8b63de822c800f 0x1bd23a5c7bd0e95)) (q (w 0x1e8437f46f58f42 0x1c3e3d0870e8dff 0x1daa38cc7a10e31 0x1e843ba476b8f42) (w 0x1e2e3d0878a8eeb 0x1ba23cdc7a10f35 0x1e843bc46e98f42 0x1d863b187608ef3))))) (q (q (q (q (w 0x1c42392c7630e49 0x1d8c39747118ec6 0x1bde3b186f68e5f 0x1c6a3aac7630ea9) (w 0x1d8c3a1471b8ec6 0xb363b182cc8e87 0x22aa3b1c9b30605 0x2405447a18802)) (q (w 0x1e8e33582e28153 0x3a3d2c1a9140d 0x12f4261849d0726 0xcbc40a47a78a6a) (w 0xb14161896c8f53 0xb9417081a70f57 0x17741c883f88f5f 0x840e547bd88f2))) (q (q (w 0xfe23e1c2ef139e 0x1f162ee8479072a 0x7bc3e3c6890b95 0x185c5478a249157) (w 0x184412c86be940f 0x130c208867b158b 0x2b1e29a88b1097a 0x2b260df82d305dd)) (q (w 0x2b2e07880f7001d 0x2b3623c85e307ed 0x2b3e2cf823d0e11 0x2b4641883a91071) (w 0x134c24983ab1335 0x185c41c4ad3899e 0x49c0074ad59076 0x2b660de82ee95af)))) (q (q (q (w 0x7b40074adb859e 0x2b1656286ba95bb 0x3a56fc4670af9 0x2b12570c8c9093a) (w 0xb7a571c4bb0822 0xa8c1bb4ae58352 0x1302573c373155a 0x199c5724ae986f6)) (q (w 0xac1754aeb9482 0x289e51382d115db 0x1aa2577c7650709 0x25aa578c59f0cc6) (w 0xf8a579c48f091a 0x9543084af588a6 0x2be649f82e095ef 0x1b0c35f824f123d))) (q (q (w 0x2bee4de86ac923f 0x2bf60ea81db12d9 0x72a57fc6150c7d 0xbac176802b04aa) (w 0x2c0636186bf0cfa 0xc140cf81cf0411 0xce2581c2cf136a 0xbb2582c6e70e9a)) (q (w 0x8d2513c2d1144e 0x35a583c2af0546 0x67c560820f00ae 0x4144cd4b0983fe) (w 0x185c0ec85be9617 0x69439c4b0d8b16 0xd6417e83570412 0x2c4622683fc961f)))))) (q (q (q (q (q (w 0x16c08286e9161d 0x2c3e0a2813f00ca 0x19ba589c6950a19 0xbf40a04b158d8a) (w 0x1bb45884b17841a 0x142416480de9633 0x15ac1fe86e90a0a 0x1ce4032805b027a)) (q (w 0xd5c58b86c90e76 0x2c6e34a86ca8a13 0x159c31d8b1d9622 0x2c8633e86c0963f) (w 0x2c8e2a485430ef1 0x1cec39c8b1f0ad6 0x150c58d4b1f86ae 0xff258dc63b1622))) (q (q (w 0x2c6c2b785490a86 0x2892592c3570e76 0x1c1c08c4b2783b2 0x241c3224b29800e) (w 0x4144b549078ae2 0x2cb634686be9657 0x2cbe32186c90add 0x12a2598c29106cd)) (q (w 0x15a42268b3395e6 0x142630e8508966b 0x2cd432286430be6 0xd6458b806500b6) (w 0x19402d8b34966f 0x2ce659b880e966b 0x2c0a59dcb070fa1 0x2ce459d8b038d16)))) (q (q (q (w 0x5ec0bf8a2706de 0x2c3c4074b3b83fe 0x2cfe5138b06967b 0x2cf25a0c1930fb9) (w 0x2c0c4014b3b9676 0x2cee4048b3b1687 0x2d163bc87b50bfd 0x1bb25a3c105027d)) (q (w 0x2d1c0a2806500b6 0x15bc2a483fc9693 0x2d365a48b4b9622 0xb3c5a7c137060d) (w 0x16543374b518d16 0x2c3e59b8b0e96a7 0xc0c59bc17b1359 0x82412481cf06de))) (q (q (w 0xbb40cf802b0396 0x2c3c42282cf136a 0x202459d887d03fe 0x2cee28f84a6961f) (w 0x15b25aac17b06e5 0x8225abc51f0a86 0x2d6e2cc8b5983ca 0x18fc4fe866f0c2e)) (q (w 0x1b0c35f85ef0d1a 0x36c28e8563070e 0x266c09f84a90956 0x1d9c032805b15e6) (w 0x2d2c3be872f028a 0x2cbc5ab844d08a6 0x191428e892e93fb 0x16643374b2f8ae2))))) (q (q (q (q (w 0x2d7657984aa9697 0x1914321859b0c3a 0x834009805b166a 0x73c1864b358412) (w 0xb3c09b8b3516bf 0x216459c883f0d16 0x2c4259ac18110aa 0x2cbc4fe8b4916ae)) (q (w 0x18dc2b086db166a 0x83a4fecb0f1012 0x1a6c35f4b0f80ae 0x2ce6053800e966b) (w 0x1f2c5a4cb0706dd 0x2d860bf817b05a2 0x4d45b1c12f001d 0xfc426f839316cb))) (q (q (w 0x12643428591077e 0x2c344084b6789ce 0x2c5c02b8b670d0e 0x2d9e2298447100e) (w 0x2ce60798b3901a9 0xdd458b86b100ae 0x201c58384e7117a 0x19c433c869b0f96)) (q (w 0x5fc0bd8b6116ce 0x1ac622984470932 0x190c2f9826b0a11 0x2d0c40786b10c8a) (w 0x3a284c80b1146 0xb4c358c4dd026a 0x2c1c58448bd8cee 0x1f2c4018a27136a)))) (q (q (q (w 0x6ac1c24b4383fe 0x2d0a5b0c59d0b3e 0x142459e844708b2 0x1e4c2954b4393fa) (w 0x10ac2818b678e8e 0x1a842b8856f0c86 0x2c0c3e84b698946 0x2da422c8b430326)) (q (w 0x2c0e4fe8509167a 0x204259ec3531009 0xc341df81cf1466 0xb3c09b84e709be) (w 0x200c40788070d16 0xbc1cf4a338932 0x114c59e8a329687 0x18dc2b086db165e))) (q (q (w 0x142658189fd0a12 0x202a4fec4111685 0xef41f845098a12 0x2c0e29c88ec9467) (w 0xf8c107859b0c89 0x2012597c07108a6 0xd0c451832506ce 0x15a458f45098a12)) (q (w 0x2a6654c86ca96d3 0xff430e8b6b8c7a 0x1cec28e851f0aca 0x2da65b48357163e) (w 0x2da25b6c3bf1021 0x1bb25b4c28904fe 0xdf41f14b6f83ae 0x75c17f4b7180e2)))))))) (q (q (q (q (q (q (q (w 0x2a0e03d8a8296e7 0xd6a5bac5ef0c79 0x2de63b08b778d2e 0x2da45bdcb511005) (w 0x2da640485091016 0x2da65b483431145 0x20145bec27906dd 0x2d443e84b7f8522)) (q (w 0x2e0e1498b818326 0x2dfc5c182911009 0x2d365ab8b4c96ff 0x2da4404850916fe) (w 0xa445be885496d3 0x2da442a87d90326 0x2da628482910526 0x2da45bfc3431009))) (q (q (w 0x2c2a5b4c5090522 0x2e0e17f8b0b8212 0x6ac5c182f90281 0xdbc4514b838416) (w 0x2e16284827902f6 0x21425c3c0710285 0x13741d184e71376 0x1cea5c4c49909c6)) (q (w 0x18ec58d86cb0632 0x4dc5c44b8b8ade 0xa2413f8b8b0a7e 0x5125c4c68b0522) (w 0x2db44034b8b80e2 0xa2413f8b2496db 0x2e3e1ab873a971b 0x40c4784b1b9636)))) (q (q (q (w 0x3cc07d813f001e 0x2e2441f4b91897a 0x26b426e4b898522 0x2e4e24c856f0a7e) (w 0x202c5be8b8d1711 0x2df65c28b690a12 0x2e341498b811711 0x2e5609c800e971b)) (q (w 0x2df45c689db10a9 0x14241488293170a 0x1a1c42d49db96d2 0x9fc58d8b0d1726) (w 0x214427382910512 0x21544518b891716 0x2da44ed834310b2 0x23c2284c5090522))) (q (q (w 0x14944c248f1826a 0x2da60bd837493b7 0x158431b86d504f2 0x9e45c0837896fb) (w 0x9fc1498b7d164a 0x158431b86d50512 0x2e0413c8376964b 0x1a3c5204b818526)) (q (w 0x2e2643c8873170b 0x2d3440a8525163d 0x2c941928b891702 0x18dc36a828904fe) (w 0x17c44ed4b1f8ac2 0x2c7c42f885910a6 0x1d3419a4b1f8522 0xc4c5a6c6e7164b))))) (q (q (q (q (w 0x2c425c0c6af0d52 0x15c434883130e76 0x2bc25c4c6af0d52 0x1cd2578c5f10a4a) (w 0x167c10382011706 0x2c7a5c1c6630d26 0x1d1c5924b1f8a12 0x1aa422686910626)) (q (w 0x17c40d286450d5e 0x1d72189c52515e2 0xc4c4074b25845a 0x2e361ae82db102a) (w 0xff4321842b0add 0x14245c64b939622 0x25dc5b04b8d963e 0xcd24bbc6630d22))) (q (q (w 0x8240d28b97861e 0x1a1c1df85cf039e 0x2d842c4858b10ea 0x2c443a387550eca) (w 0x25dc52086a90a42 0x18fc430844d0c2a 0x21cc2f88b2f0c8a 0xb6c1ae8b8d10f2)) (q (w 0x21625b0cb1f0a12 0x2e22189c1810626 0x17c40d2863f04d6 0xc4c407852515e2) (w 0x2e4a189c2db102a 0x9ac39d8b890a42 0xd9c31f83290662 0x21cc42985f10302)))) (q (q (q (w 0x2c7c5b0831310f2 0xc945be43138a12 0x17c45bd8b831482 0x228c40a827f0512) (w 0x2c7e27384bc95e3 0x25dc39c830f1481 0x15bc31e842b0ef2 0x17c45c485210946)) (q (w 0x2c6a5b0c27f0512 0x2dec5b0828904fe 0x203c40a8af11716 0x2492578c3130a12) (w 0x1941c24925826a 0x1cea58dc20f0b46 0x2c6c0d2826b061e 0x15a45c987470eca))) (q (q (w 0x25dc52086a90a42 0x2cbc322863f089a 0xb1c33749778be2 0x2cbe2ae84da858f) (w 0x1c8a5b0c6930d59 0x25dc4074b7d8dd2 0xc4c2518af1102a 0x14f2189c80b0a12)) (q (w 0x7542df45098a1e 0xd0c1ba49778c36 0x5ec40988a30d9e 0x2e0e40a827915e3) (w 0x16c0a1803b0415 0x2e363a487869713 0x1e5439f4b9388ba 0x2e6611e829b0bfa)))))) (q (q (q (q (q (w 0x2e6e3a387ad0bf9 0xdf44034b9d847a 0x2e863678374973f 0xa6c5d1c6e70e79) (w 0x2e0e1898b82974b 0x8e45d3c3571749 0x1a1c1df84d89753 0x2eb611e85fc9757)) (q (w 0xbb25d7c3b90809 0x1ac0a24bb1859e 0x126427384dc9767 0x2ede1038144976b) (w 0x2ee60a1820505fd 0x2e4a5ddc0650289 0x2ecc2a184211716 0x21425dec56d0ae2))) (q (q (w 0x1ccc39a4bbf86a6 0xc4c5de4bc1862a 0x3a5c1cb83177b 0xff25e1c1390262) (w 0x98411d829b0e86 0x2f1645a85430a92 0x1c225e3c18102fe 0x8ec1308bc50652)) (q (w 0x150c2b88421116a 0x162c3374bc59766 0x2f161898bc49793 0x2f2e2fb823b0d5d) (w 0x2e0c1898bc71789 0x9841878ba4978b 0x15b40c0817f116a 0xc4c5c18bcb178a)))) (q (q (q (w 0x2f1601e85c09707 0x98e131825f1449 0x16f25e3c58b0b3d 0x2f362128bcb8856) (w 0x1db40a280710709 0xd0c40a4bcf8dda 0x2f4e1a18bb097a3 0x167a5e2c03b1789)) (q (w 0x984103866b1732 0xbc25eac1431772 0x26d25ebc85f12e2 0xfec22e4bd98686) (w 0x20fc367884c97b7 0x4dc1864bdd909e 0x126458f4bdf8d16 0x42408286e0963f))) (q (q (w 0xa6c0a1873f17c3 0x2f8e11c82070356 0x19ac5dd8b2b1771 0x2cae5c48b9d0b3e) (w 0x1be4052809d0189 0x41437086dd0dfa 0x6ac5f181430212 0x15245958239040e)) (q (w 0x3162b285630a06 0x1cfc5f082070281 0x1bf611c81ab0536 0x1cfe17f82050281) (w 0x4f4595c2fd0415 0x2e642cf866b0e7e 0x1bf6130817f0dfa 0x1b2c3dd84230c4d))))) (q (q (q (q (w 0x4143318bbb1336 0x2f545e3859f1712 0x2ecc1308b9917c6 0x98406286fd0ade) (w 0x3165c1831316f6 0x1bf6178867d0d7d 0x6045db473f8686 0x2ede1a787089733)) (q (w 0x9ec5c185030a92 0x1eda5dcc0c5050a 0xd3c5d6cbad0e76 0x2f1c33189dc97ab) (w 0x167a5eacbd50b3e 0x1b2c1a78663175a 0x15bc5cc8bd50846 0x9ec0c083131772))) (q (q (w 0x1712062c0c5050a 0x162c5e24b99877e 0x2ee624c84c0975b 0xf825eac5ef0d75) (w 0x17dc2d14be180e2 0x15bc21186ca97c7 0x8ec3554be58a92 0x2e9c5bd4be78bee)) (q (w 0xa6a5d3c26102fe 0x2f943a3873d1766 0x2f9c1308521174e 0x2f945db4ba78d1e) (w 0x14845d3818117d3 0x2e9e3478be704c2 0x1a8c2cbc5970cdd 0x270e4e186aa97d7)))) (q (q (q (w 0x5125f6c44907c1 0xbc0074bef8302 0x2fce22a83e297e3 0x2f9e2fb897917cd) (w 0xc4c5c18ba70189 0x3cc00740c5901e 0x2e9e02d89d49707 0xd9c1878be50e11)) (q (w 0x1a941b3833106aa 0x2c125fac3670a42 0x1db25fbc367061e 0x2f1c58d81e50e5e) (w 0x9141048b891716 0x2c6e1b38bf7034a 0x2fde0d58065041d 0x2fe624c84e711c1))) (q (q (w 0xb6c5fa83551635 0x2fd610182fe9637 0x69410482fd027d 0x2c6e1a98b1a97f7) (w 0x7943948be50e91 0x2f1c2cf86631712 0x2c140d282450412 0xb6c28f8525061e)) (q (w 0x31458d836706aa 0x1d445fd83389713 0x2e245a38ba7000e 0xc3c5fb8b1b0a4a) (w 0x2c6e06282db06ce 0x3a5c4c68b0615 0x73c1064bfb81f6 0x2fac5cb89c297fb))))))) (q (q (q (q (q (q (w 0x125c1048751034a 0xbe417e8bcf000e 0x4fc5fb8ba7020a 0x3a4e1c52105b6) (w 0x182434c80f30152 0x1afc45d8b03097a 0x11f415d84990d86 0x202440a86cf09ce)) (q (w 0x2f4440988070f96 0x15c038806b100a 0x2cb45f240a9828a 0x2a2596c6cf0efa) (w 0x3141898b7b1386 0x204a054cb1b0a3a 0x266c5e88815165a 0x20145dd8b47174e))) (q (q (w 0x2a4292851f16f6 0x2a628e83131636 0x126445d8b390979 0x2024273847d0576) (w 0x1c440988070f96 0x2c5c5bd49c380ae 0x5ec0bf88a31386 0x314189851d1387)) (q (w 0x2f441ba4b178152 0x204c3e586cf0576 0x2c6e0bd817f102a 0x2a458b85251146) (w 0x23c400740a98626 0x139c24c8b90962f 0x15b429f88071012 0x136a596cb8b0152)))) (q (q (q (w 0x67c2d14b398a7e 0x2e4634184dc968f 0x2eec0a2805b1665 0x2cce2b8856d0842) (w 0x2ce608183a31671 0x2cb659680a91665 0x26aa052c0a50185 0x9ac2dd8627061e)) (q (w 0xf8c2b384490d96 0x1a3c354859b07be 0x83c0d2820d116a 0x1eec31340c380e2) (w 0x3144e18b2c9667 0xacc32e49c38626 0x9143a78b96974f 0x123c35486ad1336))) (q (q (w 0xb6c02d84a90cca 0x12b25e7cbf70302 0x7445c08bff8b36 0x2e0610781a5041a) (w 0x60416d8bcf16f6 0x2cb44e188a31636 0x270e05480c50626 0x2e9a58dc0a91779)) (q (w 0x228c58d4b2d8c2a 0x103c28488bc974f 0x142624c84bf05e2 0x3c1e0807b07e1) (w 0x2c2428480f30972 0x2cfc273847d1176 0x7fc36a88070f96 0xaec1ba45098932))))) (q (q (q (q (w 0x1a8428488130f96 0x1f2c15d8af08a13 0x142445ec8151026 0x14260bf817b0ac2) (w 0x2bc619288b517a1 0x2dec4048bcf1701 0x142445e818105b6 0x2052284caf102fe)) (q (w 0x1f2c0bd82bb1742 0x1424061881302fe 0x270c58d8ba715e2 0x2a606283130152) (w 0x203a061c10316bd 0x1ed42fd40a98152 0x1f0431340c58ef2 0x142634886ac8627))) (q (q (w 0x22f613d82850e71 0x270e31581f30b8d 0x137a054c0a91015 0x2bc634583c10272) (w 0xf7a584c48d094d 0x7641054b1b8702 0x2d7e3df8626967f 0x2dee15d819306e9)) (q (w 0x8f42cf4b818d9e 0x139c24c8baa9743 0x35c0b680d0974f 0x2ef61d184da82db) (w 0xefc1fb4bcf8206 0x12fc207839e9803 0x2c0798c03897a 0x301e201853c980b)))) (q (q (q (w 0x1af2604c69b0d79 0xdec1ef4c0b8c12 0x12f44a284be981b 0x15242a1877c928b) (w 0x2cee2468b3a981f 0x30462ad855d0809 0x283a609c5f30c79 0xa9411a4a0f8326)) (q (w 0x11542b74c158562 0x30661d184e2982f 0x19fc2e54c1b8206 0xbe43374c1d89c6) (w 0x308609a8bfa983f 0x22ea611ca0f0fad 0x1a443544c258932 0x30a61988366984f))) (q (q (w 0x2fea615c3bf09b5 0x8c1f74bfb81e6 0xe841f74c2d87ee 0x30c607984be985f) (w 0xfc2576caed05d9 0x21e043838f08e2 0x3321c7c4a1001d 0x12e41784c33814e)) (q (w 0x30de21b8632986b 0x8d25f9c06d17e5 0xe7a61cc2ad0542 0x2f342b74c3b8822) (w 0x30f601f83b2979b 0x30fe1c3876b0f69 0x15c10f4c418bf6 0x31160ef82fe9887)))))) (q (q (q (q (q (w 0x1ce439a86e91616 0x108c20f85bc988f 0xf725e6cbcd1893 0xa2c1b34c4b8746) (w 0x313619786aa8517 0x14cc627c52d0809 0x1b9c3d685fa98a3 0x1c383811298a7)) (q (w 0x31560bf8c16800f 0x34c06a801d0145 0x315e0818302803b 0x156462cc4610b09) (w 0x31762a9817498b7 0x93401284170145 0xf4262fc0cf01aa 0x1fc0074c618876))) (q (q (w 0x5540ac80ef18c7 0x22c07a815a98cb 0x31a63688abc98cf 0x130a635c6cd0d75) (w 0x180435d4c6d8a6a 0x31c660a837698df 0x12b2639c373067a 0xc944ad4c7586fa)) (q (w 0x31de02383ce92b7 0x31e626e84df0aaa 0x31ee276812511cd 0x55a533c04514cd) (w 0x167263ec309008a 0x4ac26e4c7f8bde 0x320e08184ce9903 0x31ca642c0530605)))) (q (q (q (w 0x114c2b74c738d9e 0x3226041815a990f 0xf3a645c4590ae1 0x323626f84dd0876) (w 0x634647c12102b1 0xe9c2de4c9180ee 0x46c0074c938c32 0x325e29f88f0992b)) (q (w 0x56a0eec1dd1449 0x2a7264cc1550086 0x29c42d74a9d8726 0x1b743b283869937) (w 0x327e4e781ca993b 0x3286138868903f5 0x1b02651c17b0ad9 0x17bc5484ca58c1e))) (q (q (w 0x2e605c8178994f 0x2262157c2af06dd 0x40c18181cf145e 0x22d2654c3a91142) (w 0x70c2d64cab864a 0x149445a4cad8c0a 0x32c6229856a995f 0x3a659c58f0b59)) (q (w 0x32de0968cb58266 0x130a65cc49909bd 0x13c0fd4a9d953a 0x384027800e9977) (w 0x1b2a65ec307060a 0x42c3764cbf8c3a 0xff45698cc1820e 0x10a42184cc38efa))))) (q (q (q (q (w 0x10c630e83a50853 0x2d22662c4990975 0x9c0664cc78326 0x13c41c884ba9993) (w 0x2a762788a9c9997 0xbba666c06d1495 0x14d43614ccf953a 0x284e0368a1299a3)) (q (w 0x32e2669c19d15cd 0x25fc2554cd58272 0x14842a0856c99af 0x13ac23c858499b3) (w 0x140c28584a899b7 0x337e08684d099bb 0x2baa670c58f0d09 0x1a3c3374ce3865e))) (q (q (w 0x12ec01684bc99cb 0xbb41698bf099cf 0x60409f4ce985e6 0x33b667484c099d7) (w 0x1602677c2c10cdd 0x9d40bc4cf18322 0x33d627988c899e7 0x33de23c84eb0af9)) (q (w 0x33e6366847f0b05 0xbca67dc3bb0b89 0x15545004cfd837e 0x33fe3438b989403) (w 0x137a680c4670809 0x9540e44d038d0e 0x341e0c781549a0b 0x55a684c18f02b5)))) (q (q (q (w 0x1a1c4704d0b812a 0x34362d484c091c3 0x30ba687c391097d 0x163c4af4c2f985a) (w 0x344e1c885b29a23 0x1612473c10311cd 0x10ec26f4d1588d2 0x6042b64d1789ba)) (q (w 0x255e0c689569a33 0x346e0c6808f02a1 0x347625e840f097d 0x137268fc5330985) (w 0x136a690c4d900a2 0x227a691c135078e 0x11043194d25865e 0x34a609a84e29a4f))) (q (q (w 0x15f2695c6010b59 0xe7a696c4470a7e 0x50a697c6010c0e 0x4340a14d3180da) (w 0x34d603e82229a67 0x34de24c84e71605 0x138a69cc17f132d 0x147465143c7878e)) (q (w 0x34ee1e183f49947 0xfc269ec55711e1 0x198269fc46d071a 0xe442614d41856e) (w 0x161a6a2c0f91a87 0x24c42024d478322 0x1804604493189c2 0x1f1604587c49813))))))))) (q (q (q (q (q (q (q (q (w 0x4a41e08d3f1261 0x96c309493180fe 0x352624e8d0e9a7f 0x15fa6a5c58f0b5d) (w 0x154449b4d4d8ab2 0x353e3688912926f 0x12ec6a8c67b0d75 0x17326a9c4070816)) (q (w 0x16126aac687077e 0xcc44c94d578336 0x356622b86429327 0x9643094d5b852a) (w 0x357e24f8d209abb 0xb7a6b0c2910c85 0x12844704d63865e 0x359e04a87c29acb))) (q (q (w 0x118c2ee839107dd 0x67c2d94d698772 0x35b631686589ad7 0x136c03f843507e1) (w 0xf3c26c4d6f8252 0x347429e84030a1e 0x351627a8d449ae3 0x245e07c84e9122d)) (q (w 0x13726b9c3911989 0x156c26e4d75893e 0x19fc2d54d77893e 0x16bc68285aa9af3) (w 0x11e41fc4d058cfe 0x35f60788d489af7 0x49c6bfc07f02b1 0x31f60938c7c9b03)))) (q (q (q (w 0xd9a6c1c5ef0c89 0x111c2c14d858306 0x3626366890a9b0f 0xc226c5c5350975) (w 0x3e41774d8d83de 0x8c01681569b1f 0x364e15f82e09b23 0x27d26cac6810611)) (q (w 0x364c18349f58d16 0x365e28e86c09b27 0xbba6ccc2cf05dd 0x5626cdc1bf01de) (w 0x367e27b8d9d812a 0x7926b3cd6702ad 0x94c0e44da18e56 0x36960b083229b47))) (q (q (w 0xe826d3c1bf1b31 0x36a61f78c2d0822 0x3a6d5c8af05fd 0xe3a6d6c0ef01ea) (w 0x1a1c26d84dd0796 0x36be1378632871f 0x36c60df82d105d5 0x88a47ec29d11f9)) (q (w 0xc126d9c1eb0542 0x11c1e84db58d12 0x36de1f783f9087a 0xe8601684b90741) (w 0x2fe26dcc50307f9 0xd643844bf98d0e 0xbc0e44dbb86ae 0x170413481e09b7b))))) (q (q (q (q (w 0x163c4554dbf8b7a 0x370e09e856e9b83 0x1bbe24e80f30ddd 0x37160d4832f0bfd) (w 0x24da4f9c0e113e5 0x101249bc52f093e 0x1b026e3c46108da 0x28ee33f867b1476)) (q (w 0x232c6e4c1230605 0xac00f821a9b97 0x1eae3d582e09b9b 0x56a6e7c3330d59) (w 0x1a6e8c09509ea 0xb9416082c50036 0xaac10f4dd385c2 0x136a6eac0850372))) (q (q (w 0x37026ebc12b09da 0x14cc4764dc18baa 0x4445b981b291db 0x1ce439a86e90e42) (w 0xb7c12086ae9bb3 0xfc2684ddb8666 0xed26eec11105fe 0x3ec56c4ddf883e)) (q (w 0x30962738c249bc3 0x133a6f1c4f51175 0x1e2c3df4de591d2 0x1b2c5f2862708ba) (w 0x379e2a381810ade 0xbba6f4c535122d 0x184435e4deb8d06 0x63c1b94ded8a6e)))) (q (q (q (w 0x12642738d0e9bdf 0x37ce37b80729be3 0x2e626fac3250d81 0x10441ce4b998b1e) (w 0x37e629f8a169bef 0x1b2a6fdc19b06ed 0x22ca6fec68f0a8e 0x17ec3554dff8a4a)) (q (w 0x380e0c7836e9c03 0xf32702c33b1b61 0x542703c5c7087a 0x382e0938e0980fa) (w 0x22aa706c3910981 0xf0c2e54e079c0e 0x102c2d54e0f83e2 0x384e16a83049c23))) (q (q (w 0x24ba481c4f71205 0x13dc4fc492f864a 0x3856091815093f3 0x5540a8809509f1) (w 0xe1c3b487509c2f 0x5840764e19866e 0x58614f8a1481db 0x15b270dc4350b0d)) (q (w 0x151c68c4e1d8a8e 0x11e427885869a33 0x107c332897a9c3f 0x111c2b74e2197ca) (w 0x3792712c53f1c47 0x40c34084d3148a 0x29163448303060a 0x47c6b24e278a8e)))))) (q (q (q (q (q (w 0x38a6017839c9acb 0x38ae30384730cc1 0x34fa716c4ef11c1 0x103c1d04d3f8832) (w 0x34f62758d3c8743 0x35f26b9c4e71ae5 0x13bc6b24d7d89ea 0x1ef627887bc9acb)) (q (w 0x33526a9c4091aa5 0x13dc3e24cd58d16 0x36ce2ec8db28f8b 0x1e826b4c4e71ad1) (w 0x13c43d347a18a62 0x30860708c208f4f 0x334a498c4ef1261 0x8fc6e24cd38da2))) (q (q (w 0x2f9e11c8be69b8b 0x10c2603c3ff180d 0x273c66744318a9a 0x172433985cc999f) (w 0x17361698d9a8b93 0x10c2602c49d1809 0x6a447244318896 0x38be0db8bd89b37)) (q (w 0x2622718c51f07f9 0x19ec6864e338b16 0x38d635f86c30dfa 0x25a651089690fdd) (w 0x19ba131c2630411 0xbe43768a218f02 0x133c1d583a9021e 0x6c41714e37899a)))) (q (q (q (w 0x76c02d820a9c73 0x182415986609c77 0x38fe0ec82fe9c7b 0x1b0a2c8c5910d09) (w 0x18544d04e418822 0x390e23d85869343 0x3916249810709a1 0x187c39c4e478752)) (q (w 0xb1416186cb0dd2 0x17cc2cd82e30cce 0x392e03e800e9c93 0x208a726c3a90b79) (w 0x2c9e4238887164e 0x2ba2727c58b1c99 0x394626683dd0912 0x30da729c10d0281))) (q (q (w 0xd1c3614c3784de 0x14dc2024e558c12 0x13c42be4e578a5e 0x19a42544e5988f2) (w 0x397608384ce9cb7 0x397e00680090201 0x41c730c3af12d5 0x15c2731c89d099a)) (q (w 0xb2417f4e658a3a 0x8e40da4e67821e 0x322607a8c889cd3 0x39ae08f80ef02a9) (w 0x363a736c10d1b55 0x21ea64fc0f9193e 0x13a46b84e6f94a2 0x221c73780f9122e))))) (q (q (q (q (w 0x23f410d81cf03d6 0x2244428865138e 0xbcc1a182d10cee 0x1a0c6f180f9037a) (w 0x66c0ad4d719bc2 0x2246844e6f89e6 0x23f41bb4e7181f2 0x202c52888109ce7)) (q (w 0x151c4504e75900e 0x39d4433887d111a 0x8940e786d50bb2 0x6f4739836b0436) (w 0x378416881030686 0x34fa1b5c1bd05e6 0x27842d880310bbe 0xdac0a84d3f8736))) (q (q (w 0x13a469f8d71031e 0x1a0c1a18de31ce2 0x6f46f082f314e2 0xdae07c80090112) (w 0x22e269fc53d0981 0x1f449d4d7186d6 0xdac07c85cd001e 0x7a44e34de39ae2)) (q (w 0x1f40a883690436 0x3e417782d3001e 0x3e449d4e7186d6 0xe7c69f4e759ae2) (w 0x39de1a186d49a7f 0x39dc32d855f19e5 0xddc20a84090abf 0x101c2af441587fe)))) (q (q (q (w 0xffc20a84c10822 0x1bbc0b183771a7e 0x86403e800f093a 0x271c47e8e75029e) (w 0xcec6b88de31ce2 0x13d41b580f90686 0xa74701414f89d2 0x4840a84415829e)) (q (w 0xb4420a82348abf 0x53c17981b705da 0x7a410d414f81f2 0x25e64bc8a40882b) (w 0x33ce1b58d35001d 0x34d61b4821502b5 0x88c67980951809 0x3e40a78d35037e))) (q (q (w 0x23f420a823499e7 0xcec169800f00fa 0x3e417982ef0682 0x84c684434186d6) (w 0x10561a0814f01f2 0xb4c007818f1931 0x53c1b580f905da 0x33cc10c8d0886d7)) (q (w 0x53c1a0841506d6 0x1154435414f81f2 0x9042fe434188b2 0x16021b5c5a10b3a) (w 0x14942b544159c36 0x1414285856a8b3b 0x32fe3328cbe99e7 0x2d12684c4e51b15))))))) (q (q (q (q (q (q (w 0x34d631e8643047a 0x301224bc50b092d 0x136a285c0f31592 0x136a564c04f00a6) (w 0xe3a69fc043008e 0x35c60058557025e 0x167c6f1c5f30e11 0x1a1c1df8a1a9c37)) (q (w 0x1a542a586ca9437 0x39d63bb83b49ce3 0x39de2a5854d0e11 0x101273cc2c305c1) (w 0x1aea23ac47508d2 0x130273dcac50c1e 0x11243844e7d8cfe 0x3a060d78a2c9cff))) (q (q (w 0x3a0e374872d03c5 0x218c43e8d1110fd 0x2e662e98b989a23 0x163c0f785d50b8d) (w 0x21b422a87e29d0b 0x196c22280d09d0f 0x8d2068c60904a6 0x1a6c184825383ce)) (q (w 0x196a744c6710cfa 0x1bc2124c2550492 0x3a3603a8e8b8dba 0x7825becb7d0365) (w 0x190a747c7350e56 0xe941ee4e9188a6 0x19ac2df4e938892 0x3a5e0ec8e9585fe)))) (q (q (q (w 0x1284345813109b9 0x39062078e409d33 0x87274dc1a905c5 0x1aea74ec2230042) (w 0x26dc2e44e9f8cfa 0x3ac28b81669d43 0x4a469f815281d7 0x19d409583068a2f)) (q (w 0x4ac4fa4ea38d06 0x1d1c3c9852693eb 0xe3c1e784da9d4b 0x96412783749d4f) (w 0x3aae0e285b29d53 0x3ab619985231b75 0x187436584210c79 0x3ac61be84aa9d5f))) (q (q (w 0x3ace2a683a50999 0x3ad611782330691 0x1df275bc1af05bd 0x363275cc5450a82) (w 0x13d42614d8d8d12 0x3af61c980f71d77 0x3a12521c1cf1485 0x14942544e858d12)) (q (w 0x3b0602383cc9d7f 0x29a2761c1a9041d 0xbb46748ec58d06 0x394a674c0f91932) (w 0x1dcc1da4ec780e2 0xf2c6944ec98efa 0x3b360ec8a509d97 0x832767c12b0611))))) (q (q (q (q (w 0x3840ad4ed183b2 0x5fc6454ed382b2 0x3b560bf85709917 0x170a76bcb8d08b5) (w 0x17d43844bbd977a 0x3b6e0ec8e6c9db3 0x32ee1828cbb060d 0x39ba76ec06b0419)) (q (w 0x3b860458edf81ee 0x39d2771c32b113d 0xc945c24e758dda 0xc341d186de9dcb) (w 0x3b9e34485cf0dbf 0x3ba617f866d19bd 0x36f42d54eeb821a 0x124c3374dbd8b5a))) (q (q (w 0x3bbe3bf866e9ddb 0x133a778c6c70cdd 0x1bc1064ef3821e 0x3bde09581589deb) (w 0x3be601680e3001d 0x134264fc2cf193d 0x12646844efb800e 0x14d424c8ce69a13)) (q (w 0x1ca411f87309dfb 0x13dc09188c29dff 0xcb475b4f01812a 0xc12781ce8f1d6f) (w 0x9142cf4f05859e 0x4940a84f07847e 0xc9c196873a9e13 0xb0c1628afc9e17)))) (q (q (q (w 0xca419887089e1b 0x3c461be8e329e1f 0x83a08ac6e10229 0x3a2c0394f13834e) (w 0x3c5639087349d17 0x3c5e34885230d51 0x136a78cc12b0605 0x19dc1754f1b824a)) (q (w 0x3c7e038820e9e3b 0xf3a790c4c70cdd 0x1a3c3554f2380a6 0x3c9e1c18e629e4b) (w 0x28b2794c6e90e59 0x67c1724f2b8a42 0x3cbe2a3856a9e5b 0x29241c74f3188a6))) (q (q (w 0x12a2799c191024a 0x1341e74f358912 0x3ce60338b0a9e6f 0x72279dcb0b0e69) (w 0x151c4c84f3d8056 0x3cfe290856a9323 0x32a27a0c52518e9 0xb0c16f4f438a8e)) (q (w 0x152431086ca9e8b 0x1bb43b683889e8f 0x3d2e1be8af89e93 0x3d362ab84e50afd) (w 0x2c261be85231611 0x82a7a7c2c51651 0xa141074f518b76 0x2e3422f4f53834a)))))) (q (q (q (q (q (w 0x3d560838140971b 0x3d5e0d583830b41 0x3d660ed83b1152d 0x27fa7adcb0b027d) (w 0x32fc26649ff89d6 0x1c6c0c54f5d883e 0xcac73c4f5f87fa 0x3d8e03881409ec3)) (q (w 0x190a7b2c06b08b5 0x1c41f14f678c3a 0x3dae132820c9ed3 0x3db639a81d71335) (w 0x36aa7b7c10d1139 0x140c3544f7183b2 0xcac3554f738d22 0x8ec3844f758d26))) (q (q (w 0x190c11e863c9eef 0x1d2c3cc85289ef3 0xe401b8ee89ef7 0xc5c0af4ee9821a) (w 0x1c4437682c901be 0x1cc43944f7d87fa 0x3e061b186429eff 0x78a7c1c13714b5)) (q (w 0x1a2c7c14f7f9efe 0x3e161a787389f07 0xc9444f4f8786aa 0x3e2e33185be9f13) (w 0xcda7c6c617142e 0x1c227c7c6e70e9a 0x15043844f918a42 0x3e56088899a9f27)))) (q (q (q (w 0x3e5e132826b0b7d 0x26227ccc4ef1a15 0x26260d4837d0f46 0x23527cdc2450c89) (w 0x1340b94f9d86fa 0x3e8621386429f3f 0x1b843b88ddf076a 0x227426681070216)) (q (w 0x42c0a04fa38916 0xfc1064fa580b6 0x13447d3c3b50072 0x1d241fe87711982) (w 0x10ac21086429f53 0x3eb666e8fa91f57 0x1b2431f85f31ced 0x3e8a7d7c34f06aa))) (q (q (w 0x2d6a7d1c48b1f5a 0x1a54738866f0c3e 0x1b843a4872f01b6 0xf47d387710eee) (w 0x2d6c7ae8fa096b7 0xe0c44e8fad899a 0x3eba7d8c48b0956 0x3ebe1488fb10522)) (q (w 0x3e827d8c01b041d 0x1bb43bb8fa71bbe 0x122c44e84cd007a 0x203c2da8fae9f43) (w 0x3ebe40983d30ffe 0x3e8644e810f1f41 0x13427d9c1110dd9 0x3ed666086ed0762))))) (q (q (q (q (w 0x3ede1c3876b1f0d 0x3e127dcc3150e6d 0x3d6413d82850dd2 0x3eee283866e9f0b) (w 0x1ba43ce8fb90a52 0x10947bd4fbd9f6a 0x41c44e84d119ba 0xe0c25482db1f7a)) (q (w 0x3d642c5848b0956 0x398c1d78bca9f7b 0x2f2e2458fb507fa 0x80c38485f7178d) (w 0x6945164fb583aa 0x3ed47dfca250412 0x162c347866f0596 0x3d5444e84d1084a))) (q (q (w 0x122c2918bcb020e 0x12a47de8f590b16 0x3ed624584ab0706 0x13347dec42711c5) (w 0x5f403a4fc18a9a 0x10945ce8bc69f87 0x2274268820719ba 0xe0c7c281071eaa)) (q (w 0x19ba7c2c48b0956 0x2f1c56786a30596 0x22742688207084a 0x148c5e581071eaa) (w 0x12a42c58f591f0a 0x9ec24584ab0706 0x3ed67da88109f0b 0x35421f80a707a1)))) (q (q (q (w 0x3e144084fc587e6 0x14a27dacfb50522 0x13346608cdd0f3a 0x3f1e24584a909a2) (w 0xfd41f9847909f5 0x3f2e1fd85289f93 0x3e9e3bb879d1f4e 0x227466e84251f51)) (q (w 0x12a47e38fa71982 0x10947de4fa78916 0x148c7e08fa89f9b 0xe0c1be84a91f4e) (w 0x3e9e2da848b0956 0x1e7429483fb0769 0x5040858cc10eee 0x13141d18fc900ae))) (q (q (w 0x128c7e38fa98276 0xe0c1be84a906f6 0x175c2da848b0956 0x82c2cd86aa9f9f) (w 0x1ca439c81e50d26 0x42c1b286e10dd2 0xe0c7aa8141028a 0x19ba7e8c27b050a)) (q (w 0x1aac2ca8fd3862a 0x1ba439c86930652 0x3f241d184d1020e 0x3f3c7e8805700b6) (w 0x4ec26284a30bae 0x122c255838306f6 0x3ebc13d82850b6a 0x16562c98fb51f4e)))))))) (q (q (q (q (q (q (q (w 0x16542458b9f0955 0x198c2c58de68b2b 0xc3c19c82271e0e 0x133219cc18106ce) (w 0x3ae42b78b9f9bbe 0x14941be83391f0a 0x266c0a2806b0952 0x1ba43a98cc10eee)) (q (w 0x60409f810b020e 0xce624584ab0706 0xa447d1889b1c61 0x60409f8cc10672) (w 0x12ac1c1837d0952 0x10943a343398916 0xb6c19c85949bcf 0x39c42f88f7a8673))) (q (q (w 0x252c30b8a91075e 0xce619c87fe8b2b 0x15b420f851f0ef9 0x3e16245856f099a) (w 0x604085899b1d72 0x3e9e2fb86aa9f47 0x3b240ec8e6712d5 0x33741be83831dd2)) (q (w 0x337c21284ab1ca6 0x3ebe086889d0916 0x2ff219cc3390ffe 0x2f441b7830304f2) (w 0x2c025fec84f10be 0x20145e88fb58da2 0x2ff47e4c80d0b26 0xfca5fec14502f6)))) (q (q (q (w 0xdbc23d82bb0bce 0x217c3f18abf17a2 0x1ac7e4888b1182 0x148c1bd8bfd00ae) (w 0x12a4255851d0a3e 0x227408183390b26 0x122c26685b50746 0x41c2c58f571796)) (q (w 0x3daa2f3c89d0216 0xd6c09e8bfd84c2 0x14a4365856f0d2e 0x12a419c8fc98d42) (w 0x1b843ac8cc10f3a 0x39d4213841f07f6 0x42c255837d0706 0x13342f3889d020e))) (q (q (w 0x2a2c4274fcf8916 0x3f3c4718fd1912a 0xdf41c18e75084e 0x40c24584cd0956) (w 0x179c44e810b020e 0x83c12f81e48bcf 0x109c7e44fcf8416 0x2f6401580fe9f93)) (q (w 0x15947af4fd597a6 0x134409f806b084a 0x33745e581071eaa 0x3d642f383390952) (w 0xce6245858b1eae 0x14a47e38de70f25 0x2f2e24584a919ba 0x151409f8cc11c61))))) (q (q (q (q (w 0x379e24584a90aca 0x1bb47aac05b0281 0x141da4fc79982 0x33047e3877109a2) (w 0xe0c2a683fd0e92 0x122c2558cdd06fa 0x3f6601f820a9faf 0x3f5a7edcbd31005)) (q (w 0x1ffc7d785e70672 0x179e1a18fb48673 0x33741c18ee91ef9 0x337c21284ab1ca6) (w 0x3df6086889d0916 0x3dea7d7c7930a51 0x1b2a7dac6a11ce2 0x16ec7da8e3116f2))) (q (q (w 0x5400d820b03aa 0x41c1d483af193a 0x12a425584cd0216 0x3ed644e810d0916) (w 0x19bc0da82290e6d 0x1ca439185071f9e 0x1e0403883a51986 0x330464e86e10dd2)) (q (w 0x13340858107021a 0x174c0e785ca9faf 0x5400d88510416 0x1a242c78fd706fe) (w 0x122c26683a310b6 0x3f76086883f10b2 0x122c25484ab1f6a 0x1b2a7dac2db113a)))) (q (q (q (w 0x3f863608fdf8d1a 0x16ec7da88e310bd 0x327400a801b0416 0x41c16d8fdd0752) (w 0x12ac266889d0216 0x83a7dac48b0952 0x5400d8bbb06c6 0x38027eec3a9193a)) (q (w 0x1c243d68fe38d26 0x1aaa7f2c5230e8e 0xfec2948fe78d26 0x1dd42fd83b50e62) (w 0xa4414287910f2a 0xd9412f87290e5a 0x82c7e7820f0302 0xdfc00a801b1776))) (q (q (w 0x12ac7da8fdd1fae 0x122c26682db0952 0x22740858107021a 0x83411381e49f6b) (w 0x6d67e78e69036a 0xdba7dac3391f69 0x5ec13c8fdd8686 0x5400d8bbb041e)) (q (w 0x42c08383a9193a 0x122c25584cd113a 0x377c1fd8fc89fd3 0x1e443ba875b076a) (w 0x3f3c394872d0e56 0x3f5c1bf80150036 0x42c08682db1fd2 0x12ac1ae84cd113a)))))) (q (q (q (q (q (w 0x32723adc48b0952 0x42c0838fd70752 0x238c40a4fc9899a 0x3fa6181884e9faf) (w 0x109c1fe872f1f9d 0x3fa42918fd70b76 0x5400d820b039e 0x12a4255875b1f92)) (q (w 0x42c086810305b6 0x3ed424584cd113a 0x10841fe475b8672 0x41c6608c9d17c2) (w 0x3f947d74fb58996 0xa142a68faf8e8e 0x159440283650522 0x6c107820b04be))) (q (q (w 0x3e947da8bbb002a 0x12a419c84ab19ba 0x3eba7ebc75b0916 0xa4c1438709061e) (w 0x15941fe871b0316 0x1534107820b04be 0x6c5dd8fd706ba 0x337419c8fb5002a)) (q (w 0x12a42558fa50eb6 0x19455b42878916 0x13440a0842500e2 0x122c2558cdd050e) (w 0x3f8a143c75b0672 0x3f6c40a43398652 0x3f5e0e3800e8eb7 0x1ba439487230369)))) (q (q (q (w 0x152c1fe4fdb8dc2 0x82c734820c9fc7 0x3f9611f820e9cd3 0x3272143c2870ffd) (w 0x2ada7f5c01507ae 0x504212801507ae 0x540a24fed89a2 0x12a46f385651fdf)) (q (w 0x3fb26f3c48b0956 0x122c255889d19ba 0xb0c78383369fe3 0x3fce41781a905ca) (w 0x39c47fac5bb1301 0x3fcc1a788bd0e6e 0x141c73a858b0cde 0x1ba43a9852907f6))) (q (q (w 0x3fde35382e49fe7 0x3fca7fcc7a50352 0x1e7408584a9021a 0x227408384cd1f8e) (w 0x3f1e24584ab06fa 0x3f1c7f9cff91001 0x20127e3c48b0952 0xea47e781a11f0e)) (q (w 0x3f1c7e48feb193a 0x43437086e90e52 0x133444e810b020e 0x3f1e24584a90956) (w 0x3e3a3a8c22d0ea1 0xb8c17282c30476 0xd8c181883e9ff3 0x2eec105820f039e))))) (q (q (q (q (w 0x12ac7e380150036 0x227408681030916 0xb0c19b4fc7850e 0x6a417182e5048a) (w 0x1d4c1ae88010f4a 0x227408581070dd2 0x83413380c69ff7 0x19bc161873904fa)) (q (w 0x14a404e818b0a0e 0xf543c78fcf0342 0x3fac64e81450752 0xd740868ffb1f92) (w 0x1c54660879d0dd2 0x1b7437c86e10e52 0x227408584cd020e 0x99e24584a90956))) (q (q (w 0x3fcc64e83a51985 0x12a425582670a46 0x133444e810b020e 0x9ac1ad42678916) (w 0xd747fc88008df3 0x3fe62dd8fce9f93 0x3fee47184270e11 0x3fea7fec3af0e11)) (q (w 0xb8c17282c30666 0x97c7e485231002 0x12ac00d820b041e 0x3f1c13380650952) (w 0x99e143848b099a 0x3ed67d28fb51fd9 0x2f2c2458ff30951 0x3ed27e3c28704ce)))) (q (q (q (w 0x3ed624584ab19ba 0x3ed27e4c27f1f55 0x1cda7dac2671f8e 0x15341fe47378dd2) (w 0xa1c4004fc78a96 0x1ca42de8fce9fe7 0x97c38487310856 0x8ec7ffc20b041e)) (q (w 0xb8c172866b0586 0x6c265820f1fe6 0x12ac66e8e530282 0x99c7da800100ca) (w 0x1cbc7fc42678916 0x3ed610583fd1a6a 0x15ba7f9c42716d5 0x370c7e74ff9883e))) (q (q (w 0x38c43948e63083e 0xe0c0d48cc10dc2 0x22740858107021a 0x12a428f84ab099a) (w 0xe941fe4dc38916 0x42c0838cc1193a 0x8ec12f8f8ea003 0xb94105820f0586)) (q (w 0x604800801b05c6 0x14946e18feb028a 0x200425484ab0a3e 0x227426681070216) (w 0x99c1438de70916 0xcb40d782e484cf 0x370e3748f86850f 0x42c0838383050e))))))) (q (q (q (q (q (q (w 0x400613387fe9bcf 0x3fee471826b1ff5 0x50409f80391f85 0x3f0e37b8cc109a2) (w 0xb142c58ce51795 0x50401c86ed076a 0x1df4660877309a2 0xe0c66e854d07fa)) (q (w 0x2f2e24584ab06fa 0xff4801c76106b5 0x189a802c42704d6 0x1dd43df88bd1f5a) (w 0x36c337858b076a 0x39c41a98355000e 0xfec266803d069e 0x40042458507100a))) (q (q (w 0x401e1be8383113a 0x3a7d3c3311f4d 0x64463390099b02 0x402e06c810f107e) (w 0xebc42d8a8b107d 0x822806c48b099a 0xd6439c81a51742 0x1b2c331869705fa)) (q (w 0x1bb41fe8427201a 0x2144477900b0dd2 0x133401e810310ae 0x2e861be83830916) (w 0x64427b8a492011 0xb3c183868910d2 0x402e0d28208a013 0x1cb47c388bd03ca)))) (q (q (q (w 0x1b34481500d869e 0x3eb61488faca01f 0x644427900f1099 0xdf42c99009135e) (w 0x211c5458886a013 0x1c06c8fad2012 0x2e847bd83af06a6 0xf428e81032002)) (q (w 0xe0c44e848b099a 0x2f241da4ba186fa 0x1df4376877301b6 0x238c347842707fa) (w 0x6448074bc9807a 0xebc1a98fad1076 0x269c417883d1ef6 0x1f945e48ba1106a))) (q (q (w 0x12a428e9001200e 0xe0c2c9889d099a 0x2e8624584ab06fa 0x28927d6d0010fc9) (w 0x12a2100cbc70402 0xfba803c48b1ef6 0x3a804c5d708f2 0x3192808c1f701de)) (q (w 0x179c55f84f718ce 0x185c5934c658336 0x4042593c5b5140e 0x2ec4344830915da) (w 0xd5c39c5011859e 0x1ba413082892027 0x4044423810f1f42 0x1b3c4448b27110e))))) (q (q (q (q (w 0x319444583431602 0x122c266803d0206 0xdf41c18593113a 0x185c7d08b5a964f) (w 0x133444e8643084e 0xa4c1be83830916 0x161c223847b0f9e 0x13dc80786d11076)) (q (w 0x20d44d3883d1256 0x164c80087e5164e 0x148c5e44b2786ba 0x22745d08b2716b7) (w 0xe0c254851d099a 0x2c9e24584ab06fa 0x39c41da85b70cdd 0x14a45d0c3fb0a0e))) (q (q (w 0x1d9c3b787971793 0x32741c380db0eca 0x6d23b7c4cd007a 0x1d1c3be871d0e56) (w 0x1bb408781b48f2f 0xea41fe87250e5e 0x6d2632c3a507ae 0x2adc1eb83a91c6e)) (q (w 0xff439787250d1e 0x6c7a88ec89c6f 0x109c71b837f002a 0x39a27d0c52311c6) (w 0x6d280ac66f05f6 0x16343c0871d0e5e 0xf5c1d4866f202f 0xd4c003876f01b6)))) (q (q (q (w 0x1dba80cc4cd007a 0xf480c850718ca 0x122c44e8805099a 0x2a3c17e883e8edf) (w 0x2e847fe4c658206 0x1ca439a873303ca 0x22f43ba83530e62 0x97c632834f050a)) (q (w 0x5400d820f0416 0xf43b7800306fe 0x3e8444e848b099a 0x227424584cd007a) (w 0x19bc28387968edf 0x1e5e7ed80db202e 0x1e0439185072029 0x1cb4375811298cb))) (q (q (w 0x1c241948fae9f43 0xce43984faf8a46 0x3f3c39483398f2a 0xa141488faf075e) (w 0x6c107820b04be 0x6c1054faf802a 0x3fac1d481d9193a 0xdfc1d2896a9fb7)) (q (w 0x12a43b784aa9ffb 0x1dbe8008b270916 0x19bc39285b91cd1 0xe1c06d85070eda) (w 0x405601e8c9d156e 0xd0c4e38a95109d 0x1b4c44b501786f2 0x405e0cd90170da2)))))) (q (q (q (q (q (w 0x22241a186cf1215 0x405e80b88851116 0x83c7da829308b5 0x24ac807883a9f6b) (w 0x405c41a8831107a 0x1d1c3c28fb5201f 0x82c13c85bb1ce2 0x40c80a801b041e)) (q (w 0xd7444e803d0a3a 0x122c26683af0752 0x19bc2db8e708f0b 0x3fac55b80db0a0e) (w 0xea41d78785002a 0x227424584cd007a 0x1c9c39281b48f0b 0x3ed61c387650eda))) (q (q (w 0x403c14485ff0c79 0x1dd41da8ddf084e 0x9e4394872d0f2a 0x3ed400d820f1f9e) (w 0xe943cb479586ba 0x40c245879506fe 0x221a3cac03d0a3a 0x353c1a188472022)) (q (w 0x13dc462500f9fa2 0x1a3480788351062 0x36c3b2858d0cde 0x541eb8feb070e) (w 0x40c3c2879500ae 0x122c266803d0a3a 0x6c5954785913a 0xf40878feb193a)))) (q (q (q (w 0x1bb43748c648f2b 0x3fac245837f1ffa 0x2cae01e810f1fb6 0x122c26687850f2a) (w 0x1b441bc4785913a 0x3d441da4c658686 0x38dc3b9837f0036 0xf447184270efa)) (q (w 0x148c44e848b099a 0x3ef455b4e378f0a 0x148c71b801507ae 0x40043f2876f0f0a) (w 0x122c26684a90956 0xd8c2b7476f964e 0xd3c13d8709083e 0xebc0ea87088f0b))) (q (q (w 0xd546d08734964f 0x1e141068b271b43 0x38de402834f1ea6 0xbf439c81a50415) (w 0x43c374835906ae 0x122c266803d1c6e 0x1e1271bc51f113a 0x36140394785850a)) (q (w 0x38c459386f71e0e 0x147c2c583af1f7e 0x1cc37a900c8def 0x107c2b7818306aa) (w 0xd3c3c286f71d92 0x122c266803d100a 0x1ce71b851f113a 0xd5c17e900b0e69))))) (q (q (q (q (w 0x107c2b780bd06b2 0x3a2c376899b1c62 0xf471b8073021e 0xe0c44e848b099a) (w 0x44a039d00106fa 0x38c455b870b0006 0xf5c59587968def 0x122c44c837f074a)) (q (w 0x147c37b4797807a 0x3ed46f9876c8def 0x547d84b2b870e 0x15bc0c18b2b1b0b) (w 0x1e1437b889b083e 0x147c3cb8795007a 0x201444e848b099a 0x3b22039d00100e6))) (q (q (w 0x6945674785884e 0x16ec3118a2d1f7e 0x7541ad4df38b16 0x19bc34b8df3144a) (w 0x1d84376858b01b6 0xf42458e311d92 0x2a2c4084df38a3e 0x37cc44d8e379006)) (q (w 0xd7424584cd0206 0x1cd413c900a9be7 0xd5c1ac82fd06de 0x38c420f856f02f6) (w 0x37cc08786ed1336 0x122c266803d17a2 0xdf444e88010a4a 0xaf26f9c0730706)))) (q (q (q (w 0xd6c367824f04ba 0xc647f0837306de 0x15bc36580bb02f6 0x109c3ab8b2b1fa2) (w 0x2adc3b2889b083e 0xd7401e8103070e 0x200a18cc4cd0f2a 0x6c10581cf0606)) (q (w 0x40c5e88319002a 0x1e5c40084cd0f2a 0x227480080731be6 0x147c28e848b099a) (w 0x12a4255876f0a4a 0x2a3c7c640738916 0x1dbe0fb85ca8633 0x2d1a3cac671060d))) (q (q (w 0x1bf636186fd0bde 0x3f3a3cbc41f1fe5 0x109c31e4b2b8e52 0x13dc4364df3883e) (w 0x3ec601e80069ea3 0x3ed644e848b099a 0x3ef60d0832d05c9 0x6c172835f041d)) (q (w 0x12ac7de8dc3002a 0x68411d82e49f7f 0x3fce34a83fc9fb7 0x2ada805c23d041d) (w 0xea41d786171ce2 0x16c43078762a01b 0x2174806885b0b1e 0xdec41f88591b12)))))))))) (q (q (q (q (q (w 0xea40f2820ca01f 0x1dac395838707ae 0xd7c1aa8f870e6a 0x403c80ac34f2023) (w 0x67c0d481a1064a 0x3ed416282e305c2 0x2274266803d0206 0x122c25484ab0a3a)) (q (w 0x6841ab88a4a01f 0x133401e810f11ca 0x404280bc48b113a 0xb1417182e10352) (w 0x215c1a78fbd1f7e 0x133401e9017201e 0x403e24584ab113a 0x21743958a171f9d))) (q (q (w 0x8ec12f8d890e6a 0x216433382c3064a 0xb94107820b10ae 0x547df88e505c6) (w 0x403c00181a70706 0xf425484ab0a3a 0x403e44e848b099a 0x1ca808c62b0b9d)) (q (w 0x1012807d001201e 0x9142fe50198a5e 0x406e0d487a505ca 0x405e47281a7202d) (w 0x19c480ec67d060d 0x1b440cd8372a03f 0xb141709021864a 0x408417250239f6a)))) (q (q (q (w 0x408680b9023034e 0x83c064c0c91d15 0x2292121c23b0486 0x40847d64e8b8342) (w 0x3eb6039900f2002 0xe0c17182c51f69 0x403e24584ab0352 0x2032810c60f0b61)) (q (w 0x405442f4fad9f5a 0x12ac44e84cd007a 0x3fea80ac2e10916 0x4054811c5230656) (w 0x6847da82c505c2 0x12a426681a70352 0xccc7fd50158916 0xb0c7df885f0a46))) (q (q (w 0x405417182e5058a 0x12a444e84cd007a 0x3d440ac4ffb8916 0x73c106805707ae) (w 0x23041b7830304f2 0x408c1ae87fd109e 0x40c16282e1064a 0x12a425584cd113a)) (q (w 0xcda7a8cffb0916 0x1d347e785bb11c6 0x3f6c39a86e70e56 0x82c10782c304be) (w 0x69c00a82e305ca 0x12ac44e84cd007a 0x408c4454fdb8916 0xb8c17081a11ea2))))) (w 0xd747ed8fb5058a 0x122c26684a91ff6 0x1ea3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1992356458997280194564),(14,62871669684270893737582734),(57,6198529394965842657321),(67,7969916788280344584325),(82,5476443726140886613743508215889926),(84,8412530502476195242009),(92,67102983830884593691656326),(97,1107986125592780823),(98,4132561619851944771628),(100,108902321440297268943149516860191005523972),(104,42041724001879494541936253008205717640),(117,14161494171),(118,7748474781954932375699),(138,3172948079714691497988),(167,8265100717857529208985),(176,7674633757517434462344),(182,7674638251220450508936),(218,48855051561269917769169213553247305732),(238,495452590638030895),(256,4058770141607484596265),(278,220455974060076),(289,892127819399174433753018773330912479742574596),(292,8892402627796626940069),(297,837770147548962983),(305,3800484168587807080484),(307,756652571858640921),(323,55529699713069),(325,292766964148076561),(343,869298093786661009),(355,549493036112371767),(358,15089697890763104739346),(385,12282282134),(389,135252212621462),(393,15053047628335000698926),(396,824241202765029470),(399,1108009767241474203),(412,118781573967613882012123180),(416,1080973868241920017),(437,13429788193593777471556),(455,8523395679932774531204),(464,125359158239381),(483,74357129229057803783684231),(510,27381153870),(522,9445746396616225054880),(532,4058707082415199346758),(536,62128246087753),(570,123709689569425),(587,14757823148216879308818),(621,999917878962077846),(624,1013428127551529110),(644,68725651497020),(645,7969952816526467080339),(651,67103352950413652806238343),(687,720660062952030343),(710,213861857525859),(712,9224480048822248685746),(714,34155954888308803517472816),(715,4501496501875354517541),(718,563003286044188752),(740,1071984270166769830),(742,1031423831812808851),(755,76472970819353782246613160),(846,9076816018191838306482),(856,74357129233564152391417988),(878,213856219611140),(879,74356280534697630130487383),(880,216055242866692),(881,1787951593732325385),(882,9335097462319832473764),(883,213858904293420),(884,222652312633348),(885,3318039),(886,224851335888900),(887,959366236768223379),(889,3252489),(890,3318025),(891,136129065544298844013302790117086199996422),(892,1432205708694601782),(894,633901772789619494721535385668),(895,3318031),(896,3186967),(898,3252503),(900,405366851309518892),(901,3350807),(903,3318043),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(914,3350821),(915,3186983),(917,3252519),(919,3350823),(920,216057927548972),(921,14646976032994075500562),(922,217707194990636),(923,17531416866987303042596868),(924,222105241501740),(925,224854020571180),(927,77380587498735597255950484),(929,3350833),(930,14351828127814722674706),(931,26106085454),(932,26374520910),(933,26911391822),(936,174276485693484),(938,3350845),(939,3187007),(941,869294243817947190),(944,3350847),(945,127005875339414),(947,3252549),(948,3285317),(949,3318085),(951,74357498236005667501957255),(953,3252551),(954,3318087),(956,27179827278),(957,14647120165776485146642),(958,26575847502),(959,218259904036963),(960,224307217989731),(961,216060880781411),(962,4095636601008367919110),(964,3285329),(965,3318097),(967,222108194734179),(968,3219805),(970,138000991666326),(971,76472675504756586164379719),(973,3318109),(975,23555948622),(976,77380587593325485431103688),(977,6644211748),(978,59380406329385),(979,9335065928324669931654),(980,138542827675701),(981,2213848004917117108228),(983,2213848004917117394950),(985,3285357),(990,8892362091552025682056),(993,8412530547011919970441),(994,8892362091551219982469),(995,8560329705973257527462),(1100,463922444504809545),(1101,463924093772251215),(1102,51682885672982),(1103,4026982453),(1104,463922444504735766),(1105,105559626096665),(1106,2140070034720277184516),(1107,1071984270166614182),(1108,47832447057945),(1109,8560329705973257527465),(1110,15101321420),(1111,51682885394454),(1112,77380587570808037050065044),(1113,6174728277),(1114,8389361724),(1115,84122774159492),(1116,10268893316),(1117,7969952822025367494789),(1118,1819489987478298665),(1119,119859049816219),(1120,1134995625105686592),(1121,1013428673683046536),(1122,972883632652992648),(1123,60480052568134),(1124,8117540287063797440665),(1125,113260906021007),(1126,8302007694811517321352),(1127,977365238222061640),(1128,977365238222078024),(1129,7969682573058013659200),(1130,55530907795492),(1131,8597047484457519939624),(1132,8006751703236677795904),(1133,8707894651363880632489),(1134,74357498236005668642955430),(1135,118209782366358),(1136,8523368657784919367830),(1137,8389509214),(1138,3691421732),(1139,9076811512942943682583),(1140,7382745171),(1141,60479448473670),(1142,8302007727800893153481),(1143,8006751703237483102272),(1144,999917878962102407),(1145,8006706667240404090934),(1146,1139514072368562330),(1147,837769048171552933),(1148,84122639433780),(1149,135802303979668),(1150,106115355779241),(1151,30240126607365),(1152,9445818439364976648352),(1153,77380144799410671112683673),(1154,119307280056392),(1155,626473224678613065226743316512),(1156,6715303975492518330420),(1157,9445872508951536042172),(1158,117110606307475),(1159,1153054008711545001),(1160,968384434159108228),(1161,9445872513898734166197),(1162,12214247460),(1163,990910129817165977),(1164,100616656568455),(1165,5839167556),(1166,55529901023268),(1167,9445872497403912134830),(1168,8560262140434176327816),(1169,15089679859869974413318),(1170,9076770979996205916295),(1171,100617059377302),(1172,135252212367507),(1173,6641553030194527731764),(1174,7822144650911939199040),(1175,1153060607592603709),(1176,8449622213886123122823),(1177,1013428677844189334),(1178,116010759012502),(1179,1139534415481462938),(1180,720658413751787662),(1181,869278850789572744),(1182,77380587521269540660576461),(1183,5704810547),(1184,1040442026653720711),(1185,131407076188334),(1186,8043753310768959438996),(1187,77379554463061318557016224),(1188,62129319985222),(1189,62129320009798),(1190,1153054008711389344),(1191,77380587593332631719485609),(1192,968374537145335958),(1193,100615582834820),(1194,8892235973167320187016),(1195,7969898747490334834833),(1196,7969898751338826875025),(1197,121508719468666),(1198,508942496047562769),(1199,8560320698775009566884),(1200,5570527285),(1201,4132570628150711140398),(1202,4132570628150711140417),(1203,108307264643142),(1204,900803498021822473),(1205,405366848624836612),(1206,2140029502323630850052),(1207,76171182117838041390874820),(1208,139100905971886),(1209,130300517498940),(1210,32989040255012),(1211,508963389318750249),(1212,4612194984565687156772),(1213,53332153090118),(1214,9335097462319832735940),(1215,59380406575172),(1216,454892702644117542),(1217,1107986125325435030),(1218,8389492828),(1219,6644473924),(1220,454910296507981865),(1221,8412616123095850721344),(1222,1153027619291398205),(1223,8855464076159572877366),(1224,436896997308817433),(1225,563017031214440493),(1226,83015275585544),(1227,508960090515308561),(1228,8255144021),(1229,218254266122244),(1230,1153027620096827559),(1231,50583239565348),(1232,9445818460804647608401),(1233,184665178586136593),(1234,328801260268757017),(1235,8412616116498780954676),(1236,68725651284021),(1237,201764276387884),(1238,10133700633),(1239,8412616117598292582454),(1240,109962437271561),(1241,1040432130780618902),(1242,103366375415972),(1243,1040433780048076967),(1244,508960089106333704),(1245,4169401049959085973529),(1246,8254881845),(1247,68726725247061),(1248,8523296573793340145704),(1249,74357830281905344559374511),(1250,10804731912),(1251,106115557138606),(1252,68725651431484),(1253,454910296977907782),(1254,46733808017444),(1255,99517749108884),(1256,900799097895395409),(1257,122602056810528),(1258,247715573369208839),(1259,106115489988753),(1260,1126003273486491802),(1261,68726725288021),(1262,36876370028337545041420332),(1263,30240126844950),(1264,8560320698775009263749),(1265,563017031214735452),(1266,3726571094801937383449),(1267,963862685744357416),(1268,9224480046622218576019),(1269,8523260544995784310824),(1270,131945757810729),(1271,62870046267194771252543621),(1272,4868332964281059952614886513688712),(1273,999887088206897294),(1274,8191327264458348617881),(1275,563017031214342189),(1276,8301940149613870915732),(1277,292766963879641105),(1278,1067478469435760805),(1279,8302025743298780012704),(1280,68010194893611054185111712),(1281,1044961022799282285),(1282,972895731307806868),(1283,824241202765029477),(1284,328789163828887577),(1285,60480052420678),(1286,495452589698629654),(1287,140750441848977),(1288,1153060604975915181),(1289,508946894765105169),(1290,7674638264415596716168),(1291,67077793439838),(1292,74357239914028594649227462),(1293,8523409192380991725769),(1294,972895730301067411),(1295,55531042054180),(1296,15053092659383337893938),(1297,8412616123095850827840),(1298,60480052568102),(1299,1026924081684324520),(1300,1107994922022486151),(1301,131957435981998),(1302,499956189527228460),(1303,56630419439654),(1304,14161469590),(1305,65289669037080275546341511),(1306,7969808689242353901701),(1307,67627347927110),(1308,77380587521266241387438240),(1309,626468994951359375908892221589),(1310,9445746394417134698656),(1311,77380144799408473029337248),(1312,563017031214735420),(1313,9076870067985173766183),(1314,1040432130377367639),(1315,563012082606833700),(1316,972865490711134341),(1317,508946894630821896),(1318,508946894631018513),(1319,127005875388591),(1320,463926292795432998),(1321,16040018014),(1322,14832083004),(1323,109408319979558),(1324,5132068667752713950691749931401348),(1325,9076811516241478590614),(1326,103366240837765),(1327,463922444504735782),(1328,9445872513900143747260),(1329,1080990368634101844),(1330,463918595878494230),(1331,9076843046387410083975),(1332,7969952822025031950489),(1333,68727060881502),(1334,636364051456599911014700556424),(1335,124807187701924),(1336,124806717800596),(1337,968391031027835033),(1338,8302021240249378193558),(1339,8892371100950437871782),(1340,360328106927792145),(1341,1153054008711487648),(1342,508966136420106257),(1343,9076838516396282527879),(1344,495452589698654246),(1345,7674750854956036792455),(1346,1135012671898640556),(1347,1031423832416747653),(1348,138000991690902),(1349,127005875413142),(1350,70126220906302428157116551),(1351,12282150951),(1352,62129655570480),(1353,999899734335553686),(1354,9445602261084432236694),(1355,56631627399206),(1356,9335043396576530505822),(1357,8855121781692070961176),(1358,557139516457718221803860828308),(1359,72846304040972138493558920),(1360,8855337954475728314409),(1361,8855464055267173736489),(1362,140752589430960),(1363,1107986125593698439),(1364,508963388580765734),(1365,9335065929974743187604),(1366,139101174472878),(1367,9076870068535266418886),(1368,7969952822021810364549),(1369,72846304040972138493051015),(1370,7969930299079092404295),(1371,3689754181594159554564),(1372,1130533264211607716),(1373,77380587570812985120686244),(1374,1153060605781254304),(1375,9298185943824139460677),(1376,125355601207437),(1377,12282306695),(1378,77380587633869427754893516),(1379,633901773527669425848832401556),(1380,999917878961823879),(1381,117108257235078),(1382,72846082639502610793832584),(1383,250093509938992619872183500836),(1384,8486403092793753395252),(1385,14647138180724011745284),(1386,1080990366486618164),(1387,824242854582960260),(1388,815249400431542405),(1389,824258248953725061),(1390,824251651749724292),(1391,77380144799411771899838671),(1392,66498890031610683836121220),(1393,42540427933789595742189732397735125202),(1394,454896551270432809),(1395,1153060605781082257),(1396,990909030103941189),(1397,4612194980714644938793),(1398,103366241173637),(1399,1747442839740522500),(1400,7969961829224622252167),(1401,382851603293585412),(1402,508960089106317320),(1403,1080994217999302821),(1404,46733808074805),(1405,68725651243061),(1406,31131979875570177766735876),(1407,131399223705648),(1408,77380587534779238151790760),(1409,9335025395928628043977),(1410,4575067281746565644332),(1411,106115355779217),(1412,563005484866117705),(1413,1787959290313760772),(1414,508963389520142377),(1415,75319768064036),(1416,1837530776884428881),(1417,423388948615282714),(1418,61029472682034),(1419,8191327264457543008388),(1420,34155733477832071730741252),(1421,454903699236519941),(1422,15053052131384536842321),(1423,990910129817329812),(1424,1139540462862303411),(1425,27179884639),(1426,175375997321260),(1427,255042852133782922073446096935),(1428,3173083187703512612868),(1429,118478493701241618152095750),(1430,77380144848943668064821359),(1431,972895730905170070),(1432,508942496047636512),(1433,14610325770565971460142),(1434,1153060607593251003),(1435,10805764121),(1436,972895723387936791),(1437,53332421550148),(1438,1572919),(1439,463901000940683272),(1440,1026926828717899792),(1441,1026932878649893029),(1442,4575283477620974010412),(1443,90716957876292),(1444,869298094659076241),(1445,4501460462632102674469),(1446,2361457992901419450412),(1447,135254360121522),(1448,14429905077),(1449,4501496501875354673202),(1450,140750441906209),(1451,53332421550112),(1452,727939572700668332718904606726),(1453,20771236190270117380108163085859217412),(1454,382848853843427332),(1455,14905473675745324285998),(1456,68725651243067),(1457,118207634522244),(1458,14429642884),(1459,558497487125119054),(1460,1153027620096835617),(1461,76472675504756587238244432),(1462,118210855485512),(1463,15089684372816524361732),(1464,3726625152843020312601),(1465,247725470047715335),(1466,130299712094288),(1467,1432212305764335662),(1468,1842039871855050798),(1469,1153054008711544977),(1470,30224768984008543076139012),(1471,139100905971776),(1472,1139543209829433489),(1473,959366236432547972),(1474,68727060865084),(1475,328785314934104086),(1476,118209782390934),(1477,40134926139417),(1478,4132503067558626836496),(1479,224853819244588),(1480,9076798002144061317270),(1481,4132476041012858912784),(1482,968374535333232772),(1483,1423172670715232300),(1484,9076870067985376272585),(1485,4575296993367658446892),(1486,4575296993367658446897),(1487,807167736690847856388574085126),(1488,6612295815144024137974330971013126),(1489,167679415926828),(1490,33852284393686771224117264),(1491,1040453574143418569),(1492,33852284380175972341948432),(1493,8523395679932775022793),(1494,56631627014151),(1495,981902929958609095),(1496,103366375415956),(1497,22542136057873),(1498,9076798001594171465878),(1499,405366851779280940),(1500,990910129817288852),(1501,22542136057861),(1502,67103352950408152362049574),(1503,109964048269367),(1504,1992482575181888716818),(1505,118209782145156),(1506,56631425687559),(1507,59380540940324),(1508,473727223310031079913923618108677967724550),(1509,30528919148021337955934233),(1510,463924644199129120),(1511,999917878961037335),(1512,106115557138556),(1513,1139516820879220884),(1514,1153060609606778989),(1515,475423685546748194277068603456),(1516,1139516820879220900),(1517,12396716470724299653136),(1518,9482446177196128600118),(1519,118209782366374),(1520,360328107062009881),(1521,563005483322286116),(1522,67076719501344),(1523,68726255132717),(1524,36875816571956193160167456),(1525,37782953708079925550268453),(1526,436892599463755784),(1527,53330676228104),(1528,108312969494662),(1529,436889300592959505),(1530,2029367050631890780169),(1531,454889953395154949),(1532,1040449725718405270),(1533,117110136283270),(1534,3154452488),(1535,490947890895298597),(1536,70126220906306276918108296),(1537,68916741670855888258367620),(1538,8412688192242479177875),(1539,138553499295951),(1540,9445872508951535780027),(1541,9445872513900143411373),(1542,108306794856456),(1543,26575904863),(1544,14967038156),(1545,508967237811044397),(1546,132504104681649),(1547,436900845800652817),(1548,9076798001593969721415),(1549,9076798001593969074199),(1550,609136625549340423124380074134),(1551,549493036112338967),(1552,968391030020956309),(1553,9445687834975312445456),(1554,968391031363379333),(1555,68726725247067),(1556,562985690770808864),(1557,8523395679932774949014),(1558,8560262142083443769477),(1559,574473094970082798742581878982),(1560,7969952822025031950483),(1561,6493974569610130817159),(1562,66801010733996155004666020),(1563,131957436063921),(1564,132503634845865),(1565,1067478469435760772),(1566,12027664488512367419431),(1567,1643868844404023300),(1568,33853944789817235360546820),(1569,8560081976655523119113),(1570,463901001544548359),(1571,2089231806845254059076751080964100),(1572,56631426162767),(1573,109406776270916),(1574,563017030878896181),(1575,1013431426489106636),(1576,123709890928846),(1577,4132561619849797025836),(1578,436900845800595473),(1579,12282282007),(1580,77379554490087314904653984),(1581,9445746394416597770400),(1582,1013430323420283030),(1583,66800826099900788803485832),(1584,1035950524204638342),(1585,905307647540011140),(1586,9335065917328211706016),(1587,7969898762884168753285),(1588,1139534413736353952),(1589,9335178533710866424028),(1590,9335065929974743072916),(1591,9445872513900143747292),(1592,1153054008711528608),(1593,139104395731104),(1594,55531511914569),(1595,1035941177416278153),(1596,4990042282926429514369593045598345),(1597,1108009217821393049),(1598,74356907723996135383269511),(1599,130298906689604),(1600,74357129233564152391721113),(1601,83019436843090),(1602,109413689114759),(1603,508960090515644448),(1604,7969808679346279424133),(1605,508960090381033489),(1606,609136020532996765652469596294),(1607,972865490711019655),(1608,118757524643975),(1609,508963389319012425),(1610,84122774061188),(1611,972895730502000735),(1612,972865490711117959),(1613,8560320682280187363476),(1614,3689673111849440165892),(1615,68916630855267512113897604),(1616,9113515823514512384134),(1617,121506840191070),(1618,9335178527112722612397),(1619,130299712036912),(1620,824215362966577225),(1621,12684599388),(1622,8892375604550803300525),(1623,68725986992188),(1624,508960090515800137),(1625,1062977070912282788),(1626,100615448576132),(1627,12282159236),(1628,9076770979996407218326),(1629,9076834012796655354024),(1630,1107986125593682052),(1631,62128715882575),(1632,1842020078028251140),(1633,28413077566733106758754308),(1634,990910679707459780),(1635,106115490070673),(1636,53198824209243672341971077),(1637,8449622216635707965641),(1638,508946894630887441),(1639,557139516457718226752334266516),(1640,9445872506202488479932),(1641,139103321989265),(1642,7969961830873688367239),(1643,59380406591556),(1644,563003285842878496),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,9224480049372071608498),(1649,4612194980714980483113),(1650,68726054076466),(1651,990910679573217413),(1652,7969952809929397239961),(1653,53330676228118),(1654,66498779337639292866560134),(1655,549493036112338997),(1656,9445746397716005191833),(1657,53332421533776),(1658,8302025742199402438809),(1659,77380144799411771899830473),(1660,76473450434700800018350225),(1661,74357719601440902302261449),(1662,1031427680908943508),(1663,8781695141208057897161),(1664,1085491219885859020),(1665,8523368657784919343254),(1666,70126147096801536703266948),(1667,972883632652992660),(1668,1139534415213011140),(1669,7969898756286629200020),(1670,71637304411861567680061588),(1671,8449581680390569533588),(1672,574468863618817452035002777672),(1673,8707908163812835532964),(1674,77379554490087314904318097),(1675,9076770979996205965462),(1676,436899747228819481),(1677,761192459732680849),(1678,972894631594926228),(1679,8302007727800557535380),(1680,9076798002144061571207),(1681,999917878962151559),(1682,68723839262773),(1683,131957436178606),(1684,9076798001593970114695),(1685,9335137996365948010660),(1686,9445746396616224137297),(1687,9335137999112780685444),(1688,328780366661992465),(1689,391843406298685448),(1690,37480869867665103407153230),(1691,1139528917520589001),(1692,508960090515251217),(1693,70126220906298579530875015),(1694,123709488177287),(1695,999917878961578119),(1696,77380144848956864553558185),(1697,8449599696438547783828),(1698,8449599694788474871961),(1699,9445746396616225063065),(1700,8449581680389965119635),(1701,1044962122512498852),(1702,8302025743848535875744),(1703,9335178524913699397813),(1704,1153060608667254995),(1705,9445872495206566863053),(1706,8781695141207319584934),(1707,77379554490087314971697305),(1708,508967235931734033),(1709,508967235931873297),(1710,1135039063399170237),(1711,9076798003793396162695),(1712,508967236401635369),(1713,562985691106394148),(1714,1040449724912705683),(1715,564565947324798962360032346260),(1716,8892362086054467592393),(1717,1062977070777794597),(1718,77380144848956864486310063),(1719,534855084371945943980223701127),(1720,1040455223477985427),(1721,1031445275377049801),(1722,9076798003793396162710),(1723,1108005919353659542),(1724,1062977070777917636),(1725,72846340934460285912645768),(1726,1031441426146336915),(1727,7969898751338826875015),(1728,7969898763983680381063),(1729,130299711848496),(1730,37936372719621),(1731,9445746397716004733009),(1732,9335137994716412084412),(1733,9335065929974743187652),(1734,1040432131183288470),(1735,959366238378950809),(1736,972885831676248197),(1737,1107986123713904693),(1738,1108010315185176726),(1739,1139548160517439581),(1740,100617461989524),(1741,55529028624425),(1742,7969898756287098986646),(1743,8301940149613870915734),(1744,30830006738141094351265798),(1745,810740302977540228),(1746,1126003273486450835),(1747,1031424932129874068),(1748,586853704731496090487578239174),(1749,423386197419933718),(1750,99516071190662),(1751,131957436039345),(1752,1031427681311695017),(1753,1085494515534733448),(1754,127005875388582),(1755,591805464962424588981524570308),(1756,224306748170318),(1757,49483258191916),(1758,71335183677961894102401192),(1759,88859848212345678522023942),(1760,1040457421293019305),(1761,292758166242902020),(1762,110016271267906838021349413),(1763,123709689569481),(1764,12282282137),(1765,927842138821099663),(1766,792726454291046533),(1767,563017029805056045),(1768,7859218291844841676948),(1769,2545920927288229289990),(1770,8560068465856640852101),(1771,8302034750497363517593),(1772,16617114660564635238629881849370001412),(1773,563000534513369133),(1774,391858251249369095),(1775,12027736547755672788998),(1776,959366238378991749),(1777,34156176249234388490338350),(1778,60479448473622),(1779,250090185208480710356770168855),(1780,9335065929424987136153),(1781,116010624778388),(1782,5192923331761425220963724221186220),(1783,140750441906329),(1784,1031442526463664276),(1785,62129655373895),(1786,1139548160517701693),(1787,1067469673342738564),(1788,122603734704231),(1789,1153045212618424473),(1790,68726859505751),(1791,68725987008597),(1792,110016861820450416187899948),(1793,106115489988761),(1794,1031430430090764457),(1795,40878466961410820634091620507504132230),(1796,6235720156976914792583),(1797,6752269527285920596103),(1798,8449599694789079015572),(1799,74357498236005667703169159),(1800,8560320698774741164228),(1801,135252481073318),(1802,824246703007891592),(1803,554661822953380429376729038996),(1804,2515266400623874900633851196178436),(1805,279804977871408416812245041188),(1806,53332488675360),(1807,77380144799410671918325920),(1808,436896998047211552),(1809,114905475432480),(1810,122609573044256),(1811,1040432130377392215),(1812,954875284611965093),(1813,77380587593332632860598448),(1814,8523364151435908554902),(1815,9334921796642577686697),(1816,1837521980522930254),(1817,463926291520200745),(1818,633901773121805020831254225044),(1819,99515869478966),(1820,55528894382085),(1821,463893304023654407),(1822,77380587593332631719485585),(1823,463901001544704022),(1824,1153060606586691772),(1825,77379554481080115246923921),(1826,47833453633555),(1827,463918595274121235),(1828,279807395833746119963223048196),(1829,761192459464155268),(1830,495452590436966473),(1831,495452590638293065),(1832,544757998046121431976292982854),(1833,47832447000584),(1834,9445872508950931742893),(1835,139103322218702),(1836,77380144799411771899814089),(1837,6644531285),(1838,423386199231766547),(1839,116560313360519),(1840,31133160660862170420002820),(1841,2089320949107548762807279791685636),(1842,121502545084448),(1843,47832447107091),(1844,88255274414892394825711620),(1845,7969961813278951940243),(1846,423386197419933721),(1847,8301994206003069091976),(1848,7382720599),(1849,1153027619962560672),(1850,30830486416546749686530052),(1851,427889797248696364),(1852,4027015221),(1853,77380587633869427217891501),(1854,1022438075987951764),(1855,29319771904419731090030636),(1856,33551491978498188046147621),(1857,30829305680793252013326340),(1858,1071983720276615337),(1859,9298059812248247607377),(1860,9335183005420361162902),(1861,143617669242663352779558404100),(1862,21762140573662811898560516),(1863,17531416839961858464342022),(1864,508967237542551600),(1865,436896997912944708),(1866,495452587550883862),(1867,495452587550908438),(1868,999917878961954963),(1869,55528894382121),(1870,1044931881915957381),(1871,1153060608667254963),(1872,71939646596761015184359593),(1873,118211661455513),(1874,432396697558745166),(1875,549710667369995835210221011076),(1876,1153051809688166560),(1877,8707908163811694452869),(1878,37782363340203725060235317),(1879,67077793480783),(1880,55531042127945),(1881,47834259382345),(1882,105565801316527),(1883,454899300049502253),(1884,217709812637783),(1885,8117526769666905809044),(1886,990909029500002437),(1887,68725986992210),(1888,963883583378350217),(1889,454892702644117512),(1890,7969952814327443906713),(1891,391853303446970393),(1892,3763541157888997777414),(1893,9076838537839242788999),(1894,3800484190580187258921),(1895,9076766458802244731033),(1896,463901001410486280),(1897,972865490711109768),(1898,436899746758729745),(1899,3542180230654153261072),(1900,37783101318059662709833774),(1901,3800452665381587591193),(1902,216195324652494865),(1903,8301994206003068993669),(1904,8301994210403799998597),(1905,68723436609589),(1906,103912238358629),(1907,589329282504676333603024257111),(1908,391843405828792327),(1909,391851654179504153),(1910,549493036447842323),(1911,14647264289761727758386),(1912,53882445774898),(1913,423386199232012307),(1914,328789163828887569),(1915,7969961814378463568008),(1916,108312298430598),(1917,215426352397745645625091866628),(1918,9335065929974877429893),(1919,1328595429071634469),(1920,1013420429359259801),(1921,16782821947026167265237107175562993670),(1922,135252212621478),(1923,55531914371117),(1924,968361891083747464),(1925,1842007985816510510),(1926,31131795439656287464644612),(1927,4612091385279167307822),(1928,3800484189480675614761),(1929,238717171281231877),(1930,161082346160172),(1931,68726725238869),(1932,118209782268057),(1933,999917878962077849),(1934,135802303979684),(1935,328789163828871193),(1936,4501446958981254275122),(1937,1035941177416278183),(1938,8389492796),(1939,17115859201860692109058475289351495686),(1940,162179173105668),(1941,37783027504065619404734508),(1942,11073454133),(1943,53332488675408),(1944,508960090381541449),(1945,8523409194030259167385),(1946,14160724053),(1947,1035941177416278159),(1948,14647043587536429703177),(1949,17531453733450004876681220),(1950,810742502202318997),(1951,563003286044237904),(1952,563005485268770889),(1953,824215363167903817),(1954,32989308690468),(1955,67077122302031),(1956,3689727155044968611844),(1957,454910296508039221),(1958,8302025743299115614368),(1959,25993897608793307228454916),(1960,5111404933020730617095757721051160),(1961,454899299512557576),(1962,22541666271239),(1963,454917444138770437),(1964,463926292795170823),(1965,1787959290783539204),(1966,508958440778506319),(1967,3542180229003945975824),(1968,8389091381),(1969,40134926082070),(1970,831924723608170156129456955401),(1971,62127776325680),(1972,360328106927792153),(1973,26391433519112),(1974,143617668984422448746939432964),(1975,423386199433338905),(1976,3800452665381587591190),(1977,68726725271643),(1978,68726724976693),(1979,3320765247577651552302),(1980,62129789599789),(1981,558499136593936462),(1982,454911396824932377),(1983,30829748429675369062522886),(1984,508967236401635361),(1985,1013431976379195575),(1986,14610258207224705490976),(1987,27112513580),(1988,12684025909),(1989,67627347927078),(1990,62129319952422),(1991,4575080794195117850668),(1992,37782510950185111554211884),(1993,29319956398884814728839212),(1994,14647106637931078631428),(1995,6913015855),(1996,7933005268139210096788),(1997,508950742452011053),(1998,454910297179234340),(1999,8191250673024153862279),(2000,10883822211064196644870),(2001,240186664894179631766821814276),(2002,47831507476487),(2003,563017030409134125),(2004,180358804171428681611154687926090029200691381024268292),(2005,62128782958640),(2006,76470756629031308822749225),(2007,11419096709591488517494840943821032655660850921477),(2008,2619680866042317520900),(2009,15089828495700107870212),(2010,28412966877248267818778628),(2011,3689673111852594593796),(2012,1819483939761709074),(2013,441403896880578610),(2014,35737685041193),(2015,25692699225602073917800454),(2016,68725315878991),(2017,1012661249297608006050383077380),(2018,38552277361872608571644550915801882760),(2019,27381194839),(2020,508958989997170729),(2021,1567320846489067599),(2022,8389255239),(2023,88859811120683203371794438),(2024,9297974247153862492214),(2025,67076786634811),(2026,76472380379407893694447762),(2027,1031423831544316038),(2028,319778115947659271),(2029,232759024658462862462731755525),(2030,1139516820744962208),(2031,16845226078),(2032,9335115471767988977758),(2033,224306748121166),(2034,274745968568901640),(2035,68726724984891),(2036,1134998375629815862),(2037,3689668608249812819974),(2038,247616723166097693942632095766),(2039,37935298846725),(2040,450407797197316118),(2041,27381424206),(2042,33551491978487742350098473),(2043,563009883046584356),(2044,436900846203625504),(2046,222855504344220362007107485702),(2047,133406474241048017019200701168842134585350),(2048,92364815900697),(2049,1842007435859378222),(2050,4095582547366942031926),(2051,4575224925328058785870),(2052,72846304040972138493558980),(2053,490917101146767368),(2054,34155954883800254611234820),(2055,250092300902524063799388217368),(2056,74357830277398994273820838),(2057,222105040175148),(2059,3468379745757912539177),(2060,1139534415615606988),(2061,13429788193593777102889),(2062,138005219565718),(2063,16845824150),(2064,9335083949869669654692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690513,get4 s2690513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d4202ac0a700a9 0x40047d68073202e 0x1fa45e987ea9ea3 0x3ee421387789f5b) (w 0x3f3a7dcc6670d96 0x82c39a8b270e56 0x1d547c383369ff7 0x149428f8e310ef2)) (q (w 0x3edc70c5015861e 0xb841879015074a 0x69c0d08fb5058a 0x149480784ab099a) (w 0x3ed270cc48b0952 0xb8c1628fbf1fb6 0x122c266803d1c32 0x40040399017113a))) (q (q (w 0x9a432040739ea2 0x1012320c27f041a 0x69c0034e1988e6 0x1da41d283869ea3) (w 0x14a43c987990e8e 0x3ed63bc878e8ed3 0x16327dbc3a50752 0xe1c55b8765075e)) (q (w 0x1da4352866f1f6e 0x3f6e27b81549f7f 0x403e144827f0e69 0x16ca80ac5230ef9) (w 0x3d1280bc6010bba 0x3241064f458656 0x91e2fc82468193 0xea41fe872f03c9)))) (q (q (q (w 0x327425545f9874a 0x40960d388e4a047 0x2aea5ebcbd7105d 0x180448583251e5a) (w 0x40a61d58ffca04f 0x82a7ecc0391fb1 0x3f64268803b006a 0x1b3436788569fb3)) (q (w 0x16c40138da2a057 0x3eac2818f7a804f 0x37d66fa82e09b47 0x151c2a5854d200d) (w 0x2c863078b20a00f 0x1bb2803d00700e5 0xe0c6dc902d858a 0x6a425484ab05c6))) (q (q (w 0xb142128efa9b73 0x12ac1718db90706 0x6a47ec81a90916 0x76436485c29b73) (w 0x7643638a20a05f 0x3ff477d4a2185fe 0x327624582c5193a 0x1dfc0ea8a2d0b85)) (q (w 0xf8277dc77d0e12 0x1e041c385c30406 0x7542e14ffd8eda 0x19bc2a68efaa063) (w 0x68419586a51f7e 0x149464e82e305c2 0x122c2558cdd0952 0x9fc13e845e993b))))) (q (q (q (q (w 0x1e1c0e983e1041a 0x1d2438483ab00be 0x403c70041d3956e 0xe1c3b587670f6a) (w 0xd401d83e1041a 0x74c212842109a2 0x68433382c305ba 0x1dac3c7427d9fb2)) (q (w 0xec1f085c3070e 0x1344210842b006a 0x1a947df81d30cde 0x68413e82e10656) (w 0x12a42928c9d1fb2 0x74e24584ab19ba 0xccc12f8ffb1ffd 0x82c107866b0586))) (q (q (w 0x69c00a82e305ca 0x12ac66e81d30002 0x1de47c341d38916 0x74a16ec50304fb) (w 0x36e480380732002 0x74e03990010916 0x108421586ed1ff9 0x19bc2688efb021e)) (q (w 0x68419586a51f7e 0x239466e82e10a4a 0x377481284a90956 0x170a215c48b0582) (w 0x10ac03946a583b2 0x74c6cd81d3200e 0x29941eb81b483a7 0xe1c37680db09a2)))) (q (q (q (w 0x215c5ec8834836b 0x1c8a215c88b108e 0x39a41c38c9d8ed6 0x134401a803b07c2) (w 0x36e600084250842 0x17c734803b09a1 0x1de455b87230756 0x32826dcc0011b72)) (q (w 0x19e42d54ca18096 0x48c0c88fda9f7f 0x211c366884c9fb7 0x3ff62e885aa9ff7) (w 0x1342778c2c91de1 0x5410583b505f6 0x19bc376801b06fe 0x1534245878f1de2))) (q (q (w 0x6c00a820a9de3 0x7227ffce670dda 0xa4432250018c1e 0x3ff62c78ffca067) (w 0x1ca81ac2f70cdd 0x2d6281bc1ff0a8e 0x32540aa4b59847e 0xb1e34982c6a073)) (q (w 0x40ee0c781970fe9 0x204c53dc6d314f5 0x40fe0818a64a07b 0x3bc2547ca8f0415) (w 0x3bc67ff877303b2 0xc0c1838ca102f1 0x200c650c2cf0246 0x410609983029fff)))))) (q (q (q (q (q (w 0x40ec0ff8fff0fc9 0x36e47784fff9002 0x122c7e390150ef2 0x1cc2a6854b03a6) (w 0x3ffc778c68f03fe 0x99c24588b30956 0x151c402853f03a6 0x7fc80381ff00e6)) (q (w 0x44c19c87029fff 0x410e77787348673 0xce2822c18706cd 0x134413d82850522) (w 0x6c00a8faf041e 0x12ac6dc8dff0006 0x74c7ff8cdd0952 0x122c0ff826700e6))) (q (q (w 0xca41988efa84f7 0x83c03781868673 0x1aac142824106ce 0x19bc7db833905ba) (w 0x1cbc38d8767036a 0x3f1c3be8ab70e4a 0x36e413d854d0d1e 0x3374255826703a6)) (q (w 0x122c2548dff00e6 0x1ce20dac1ff1ffe 0x3bc4255427b86a2 0x401c0da848b0952) (w 0x3c1c19a41b583fe 0x98e593826285bb 0xcd613082650411 0x19bc16582630e71)))) (q (q (q (w 0x162c2cf86a30bee 0xce63518b5284c7 0x1344355859b04c5 0x19bc16580db05ba) (w 0xc3c39c42cb8b16 0xcd40f2820917ce 0xce433786ab0b32 0xb2c76484d101b6)) (q (w 0xb2e3bc868f000a 0x19bc35583110599 0x1bb47ec85990b36 0x3f1c39787550596) (w 0xe0c1be854d0d1e 0x122c45985030956 0x6d40ff81d300e6 0x1de41318ec88597))) (q (q (w 0x3c3c3554263800a 0x98c26880db0672 0x3e1a131c68f066a 0x122c1be8263034a) (w 0x140c0da854d0ef2 0x122c25581ff00e6 0x1cca131c2cb1166 0x166c33786ab0652)) (q (w 0xe0c4cd8fd90b32 0x1a3c3be82630956 0x122c45985030a9a 0xb2c0da81d300e6) (w 0x6945f1426383fe 0x1094764837d1b76 0x43c73384d103b2 0x6d4131848b000a))))) (q (q (q (q (w 0xb2e0ff80730a06 0x2e5a166c2f90671 0x266c3a786ab0486 0x624166859f0cc6) (w 0x1094210842d09a2 0x3f644cd8717202a 0x149413180730916 0xb2c0ff826703a6)) (q (w 0x6d41be83831166 0x90e33386aa83a7 0x7440c482610191 0x1cd404e8421085a) (w 0x266c37d8717202a 0x7fc133852500e6 0xdf41c188b30596 0x74c2cc82c7034a))) (q (q (w 0x2762458263036a 0x44426884251b75 0x122c0e981a5013a 0x22cc28181b504c6) (w 0x122c25581ff00e6 0x2741a98262813b 0x222c7ed886c813b 0x3852064c7fd109e)) (q (w 0x3dea0c4c2cf0f86 0x22cc2819037013a 0x1ce0ff80730a9a 0x27640281930f95) (w 0x37720dac0730ffd 0xadc55241d38582 0x177c64d42638da6 0x65c4064267837e)))) (q (q (q (w 0xb2e044800e858f 0x37b2166c03507c1 0x23f448f8e050d36 0x3194480829d1422) (w 0xcf473943118686 0x5e22ccc373066b 0x36fa059c1210166 0x166c0d946a3978a)) (q (w 0x1d3e33382de8df7 0x326a480c73b0f01 0x17546a54b538bc2 0x2f8e2dc81e2972f) (w 0x3196193832d0e71 0x1ab264dc12d001d 0x254566474f8e9e 0x5f43e54acd89ee))) (q (q (w 0x377630684049b73 0x37b6403819113f1 0x38562c08a392031 0x1f2a739c1911019) (w 0xcb43844ef1831a 0x3ebe008800e9df7 0x2e5a7becf7d1fe1 0x13dc0ab4fd9837e)) (q (w 0x4347be4fdb812a 0x3ffe05580cc9efb 0x87a48cc1271231 0x3a803c5e31872) (w 0x201280cc82b1586 0x370442d50378336 0x23bc6ce8850a08f 0x2f8e5f1866ea093))))))) (q (q (q (q (q (q (w 0x36fa825c1bf1369 0x3fbc255504d8b16 0x1f927f7c48b1982 0x5ec70b504f9ede) (w 0x414e0c18996a0a3 0x221282ac2510d85 0x1afa82bc8351b4e 0x6fc5a9505992e2)) (q (w 0x1f742e6800e96a7 0x416e03e808f0112 0xdec4268267135d 0x11e42f1865e84cf) (w 0x417e00d9022a0bb 0x41864438dc11109 0x418e55f8dc11129 0x213a832cd9f10d9))) (q (q (w 0x2a545565063a0c6 0x3fbc718506786e6 0x190a7f7c1810ada 0xb3c6c6461b8c36) (w 0x363434088aaa0d3 0x78a836c5db20d7 0x41c6733906f84ca 0x1ff2839c37f07bd)) (q (w 0x167a7d6c7ed1f5a 0x3c9c44850758bde 0xfc2793c48b1fa2 0x18442058da90432) (w 0x38bc48986c10d9e 0x1e543f28f2717b2 0x2f4440182cf2096 0xdec44e81030946)))) (q (q (q (w 0x158427d8807100a 0xf41d184a3098a 0x37fc2a3889d12f6 0x12a428f851d0956) (w 0x1f9227dc1b50916 0x13ec759837f1986 0x12a428f84ab0a8e 0x151c82788010916)) (q (w 0x20440f78db489f7 0x36a66608fc68f2b 0x29042c5830f05b9 0x369c4098795101e) (w 0x20344018a7b059e 0x1d4c0da82c70d1e 0xb762a5854d0ef2 0xdbc40782790b29))) (q (q (w 0x3840074595a096 0x23f40f383031b9a 0x1e542ca833b138e 0x29ec1678ac31026) (w 0x6d416e880d1006 0x13ec163848b0952 0xb747be87e485bb 0x25ca16ec801100a)) (q (w 0x211a2cac5ad064a 0x1e564548753832e 0x5ec81d88c117a6 0xc46368831092e7) (w 0x222a793c7f50ffa 0x4062827c84717a6 0x213c1678307025a 0xbcc47d81bd18d2))))) (q (q (q (q (w 0x4b456c9018a0ef 0x213c0f382cf1fd2 0x413c83b8343138e 0x1cc4b98f271efa) (w 0xc0c191825292e7 0x178c6db905c84a7 0x3a241294ad9856e 0x38bc7ea80e101c6)) (q (w 0x1e541a184a3059e 0x94e0bd903b1182 0x3c47e80e311e9 0xb3c7ee8343037a) (w 0x211c445842b1586 0x1e56188884e8857 0xdbc45982791b45 0x23061888a7b112e))) (q (q (w 0x3fa46e680e12031 0xcec4e388fd03ce 0x10ac3ca83111182 0xb744b9825300e6) (w 0x3c9c7be81b509f6 0x13ec16e897304a6 0x32dc18148c1836a 0x2ec44b888f583ce)) (q (w 0x23044024adb95b6 0x1b440cb85989183 0x20bc41ec83d0b33 0x13ec0da88c1106a) (w 0xd645f142dd85ba 0x3c9a460c2ff0d8e 0x1e3a5f1cf6f2076 0xc5419c866f0b6e)))) (q (q (q (w 0x1a3c365830f1fce 0x19bc2db8ec88673 0x40143654da3a052 0x368a6dbc48b099a) (w 0xce46db810f05f2 0x1b2c01e84270ef2 0x227429184ab099a 0xbe6245868f1166)) (q (w 0x3f426d1c1cf1f19 0x225c44e81030632 0x10ac3ca8a7b0622 0x6d427d897304a6) (w 0xbe45f182dd05f2 0x94e16e84fb036a 0x2012215c92712e1 0xbe441e425384a6))) (q (q (w 0xb741298835105e 0xc1a129c1b509f6 0xb7616788fb0246 0x203440785f12079) (w 0x369c16e83250d56 0xb763478547031e 0x380c10a88b91275 0x36ea27dc2f3037a)) (q (w 0x203413188130bea 0x1a3c27d83250d56 0xb74401854d0a96 0xc4440a42638a8e) (w 0x13ee7db866e85bb 0x1bb408782c909a2 0x200c482837f06fa 0x48456184ab11a6)))))) (q (q (q (q (q (w 0x3c7e3803300fa 0x1a3c13180ef01ea 0x98e2a585470916 0x38142f088fd0449) (w 0x151c4064795837e 0x98c0c782dc907b 0x98e12981b5107a 0x3a2afc07d0abd)) (q (w 0x98c402483d9232 0x23f455242639002 0x24ee3688def067a 0x1df24b9c18f04a5) (w 0x203c1c1899b0f2e 0x200c27c810f0f2a 0x1f448c881302b2 0xdcc255800f0d9e))) (q (q (w 0x205407780f5007a 0x40c5e88e1712f6 0x37fc44e851d0a3e 0x131425185611166) (w 0xbe416e880d0916 0x98c12981b512e6 0x1bb2129c801100a 0x13dc6c042638022)) (q (w 0xbe61bf84aa85bb 0x3f0a3cac37f12d5 0x1e5e039848b0706 0x122c7e3854b1fda) (w 0x2b6e56d87fc92e7 0xd9a5f1d0691021 0x36fc4254db78472 0x17842d785890b1e)))) (q (q (q (w 0xe0c4208849037e 0x1cbc255837b0f2a 0x1cc2458fc71b52 0x41c265854d0a96) (w 0x369c4074dcd8216 0xbcc53885949bff 0x25cc1eb81408b2b 0x25ce24584ab09a2)) (q (w 0x21a2717c383101d 0x16c42f085891b7e 0xc9435585ef0b66 0x363471781bf2096) (w 0x37346608795059e 0x40c26581070216 0x1cc34787e512e6 0x1de439683fd06f6))) (q (q (w 0x122c255854d0a96 0x289430b87fa92e7 0x9740f381e1200e 0x7c576833f12e2) (w 0x1bb406c80ff037a 0x1fbc3f582cf076a 0x1de439683fd156e 0x412a6e6c7490ee2)) (q (w 0x3fc3fb80e10856 0x3fe25180110706 0x3a263fc8dc10fed 0x22cc2a389731ef5) (w 0x94c1a9854d0a96 0x27e44204973836a 0x48c8344f27908e 0x6fc2ea85949efb))))) (q (q (q (q (w 0x29946ff89af1096 0x165624583d306fa 0x3df444389f910d1 0xb2c0a849f99ce6) (w 0xec437680d90246 0x382c6ff838313f2 0x122c26885951e4e 0x115c13345959ce6)) (q (w 0xdf41f08dff20b6 0x3f6c0a88ded00ae 0x165408184cb1c2e 0x1a3c7e384ab1ce6) (w 0x151c24584c50946 0x3c9a133c973036a 0x2ec22cac8470322 0x2afc0c88a9312e2))) (q (q (w 0xf4c0918da720ae 0x40fc42549f986fa 0x16bc04485d502a2 0x6fc2e68a71001e) (w 0x211c4d781910abe 0xdec24583d313f2 0x25c40f38dc88b9b 0x3242ca89f99762)) (q (w 0x122c13384ab0b9a 0x25cc09d85470a7e 0x20f440140c9836a 0x22544b8904a84cf) (w 0x6448324595911a 0x3d413345cd9116 0x6d4064883d81de 0x3f6c44240c992e6)))) (q (q (q (w 0x24146ce497390ce 0x322482ce73100e 0x13ea064c25306a6 0x13ee245868f0a46) (w 0xb2e0a8855f0595 0xb2a549d057108d 0x40c00380d90322 0xb2e01e8a930276)) (q (w 0xb2c2b090510add 0x12ac1bf837d07aa 0x122c26684c50946 0x6d4064889d0206) (w 0x2102165c1b5107a 0x25cc5498da71fb6 0x211c7ed89ae92e7 0x37b44fc85cc9bdb))) (q (q (w 0x25cc2c9838316b6 0x173624584cd0206 0xd5436281e11449 0x1bdc06d858b0cde) (w 0x1c143958ec90226 0x5ec2b78f85083e 0x17342b0851f1c2e 0x131425188b30956)) (q (w 0x133401e810300e6 0x94c064889d0916 0x20f416581b50276 0x2f8c40142cb836a) (w 0x41a43fc45cd8206 0xea42e646c58fd6 0x6d424584cd113a 0x36c7dc45cd8192)))))))) (q (q (q (q (q (q (q (w 0x148c76485b70cde 0x1a3c47184271166 0x227424584cd007a 0x22542158bb08def) (w 0x20f644e810320d2 0x1cdc73187771741 0x2b6c41e8e2f1f86 0xd3c0da80731b4e)) (q (w 0x227424584cd007a 0x3242e686f70596 0x20f648d82531166 0x21324b9c1bf1a95) (w 0x3ea46ef84271826 0xe0c3bb8dc31cea 0x176c4b988490f2e 0x133401e84a31096))) (q (q (w 0x22cc1bd889d0916 0x1cdc5d049739082 0x1e5c1c1877707fa 0x25cc1d78b531092) (w 0x6d441e87eb1082 0x122c266803d069e 0x1bdc1bd82cb113a 0x94c45980c90b9a)) (q (w 0x249c2ca47979236 0x3fc3fe4595a0d2 0x2f043d6824681ff 0x285c2db866f0e8a) (w 0xd841b186951ce2 0x3fc0a28f7b06aa 0x6c00c8595075e 0xd3c24580150706)))) (q (q (q (w 0x1ddc3ce8bc881ff 0xf41a786ed0e6e 0x200a123c48b099a 0x13340da879701fe) (w 0x91c16581030916 0x22742e686f71166 0x3fe48d82530192 0xebc50b86951ef5)) (q (w 0x19bc34a8dcc848f 0x6fc80b45958b16 0x165480687f70ff6 0x1b143f78adb075e) (w 0x41c06d87eb0ffa 0x1cc25180ff0006 0x133401e8103036a 0xdec165889d0916))) (q (q (w 0x246c06485cd0dee 0x16567d1800681ff 0x165400a8bef0fc9 0x246c07f87e5020e) (w 0x122c266803d0596 0xd4c12980c9113a 0x173a064c80104a6 0x6047fc40ff8b12)) (q (w 0x94e24584cd1fde 0x2252165c18f18e5 0x22222cac85b0b32 0xb7a2e6c88b0596) (w 0x27dc7c346c58482 0x119c2c146f78d1e 0x9040d947458d9a 0x1e5e19782e50d56))))) (q (q (q (q (w 0x19bc15f8d8d1021 0x1b4c4a6483d8f1e 0x2aa4408494d900a 0x204c18181cf03de) (w 0x1cc3478797129a 0xdfc0c881230192 0x1b3442f479786fa 0x37042ca494d8da6)) (q (w 0x3dea2cac3a30752 0xff439285470f2e 0x1e5e48d854d0a96 0x151c3cb81231209) (w 0x1e5e2a3880d1166 0x151c2a6854b1ef5 0x40a416284fa920b 0x1e5c40144fb86fa))) (q (q (w 0x13446d487e48f2f 0x122c2a5837f09f6 0x151c5e580c889f7 0x3ebc1c349738fca) (w 0x1d94099812d12e6 0x13ec2a5854d0e8e 0x6c37d49738192 0xcbc35582e50482)) (q (w 0x27e630f863e8df7 0xb8c3358dbf1079 0x3fc4000801b0996 0x25cc3f28bcb070e) (w 0x1cbc3bc848b0a8e 0x152c2a687470eca 0x1e5c27d868f1f8e 0x12a403980c91236)))) (q (q (q (w 0x200c45989050916 0xd6a27dc0730ffe 0x1c843ac83390df6 0x148c80a87490ef2) (w 0x109c255826b0d1e 0x12a424584cd11c6 0x13ec06480730916 0x1bee0f788108673)) (q (w 0x419a3cbc5d920d5 0x419c824483d8336 0x410a482c56120ca 0x374c003832d058a) (w 0x122c3b483550d2a 0xdf41bf834f007a 0xb145d049738752 0x1bac3ba87790226))) (q (q (w 0xcb44348f87075e 0x39cc6e981ef1b3e 0x4ec2b089730606 0x122c266803d0206) (w 0x1bee37d83029553 0xf4c24585951445 0x1654368883c8b2b 0x40c1e983a920c6)) (q (w 0x1b4482445958746 0x20f62b09065120a 0x217442d8a0711ad 0x254566906d07ea) (w 0x20f40cd885111de 0x13341d18aa90b2a 0x1cc245889d0206 0xdec19c84fb0192)))))) (q (q (q (q (q (w 0x204a2cac5611236 0x18047df483d98e6 0x39c246bcc6f0bbe 0x1da41aa8cc10626) (w 0xea41be837f12e6 0xb9412086448ed3 0x370c1b0836311df 0x25cc3b48107028a)) (q (w 0xdfc1ea8eb307ae 0x227424584cd007a 0xb921ebc0c909f6 0x408c0a2801b06c2) (w 0x122c6f381071fd6 0x15642024769807a 0xf5c3b487e4920b 0x122c26685610192))) (q (q (w 0x288a4b9c4fb113a 0xb1c41e4a07a08e 0x288e2b08805102a 0xe0c7248df31ce9) (w 0x41c42d8dc110b2 0xf41d180c90fda 0x2aa644e848b099a 0x158451182470df5)) (q (w 0x122c266889d0206 0xff41328b78848f 0x2aa41d78f8d142e 0x13ec24584cd1236) (w 0x1cc43ac835a8df7 0x13ec4b982469447 0x91e2ca891b0672 0x73674e81cd0439)))) (q (q (q (w 0xb142cac1b305c5 0x1c392832d12e7 0x1cc1eb8e311ba6 0xdfc44e803d0192) (w 0x122c2668eb306fa 0x15bc44343d789f6 0x31cc3cb817b1553 0x29247258158959b)) (q (w 0x4ec003818f01b2 0x13e41eb8a070206 0x128c1e9837f0752 0x91c48d8339098a) (w 0x133401e83a30276 0xf5e27d889d0916 0x1de47c3832d1ba5 0x2d4e28f880c940f))) (q (q (w 0x281e01e83af140d 0xc0c1b081ef1551 0x109c365866705c2 0x2d4c5038ec9083e) (w 0x2aa601e81030276 0x1e5e435879710d1 0x1e5c5a9d06d1021 0x5ec63988148f2f)) (q (w 0x178c1f984470ade 0x2d6e7bd8813012a 0x20145ad851f0b99 0xdec3cb83af100e) (w 0x201a2e6c1030746 0x173418c83a316a6 0x40c26683d71552 0x13ec064848b113a))))) (q (q (q (q (w 0xf5e123891b0672 0x418428f8cc31d11 0x133475983a30752 0x17361bf837d0916) (w 0x374a3b4c7690fe9 0x3b2420f856f06c2 0x1da428f8253140e 0x227424584cd007a)) (q (w 0x1da6367837084a7 0xc645568889056e 0x21948368887124e 0x1e5e081888b10ae) (w 0x2254449841f1599 0x281e1d18ec910b6 0x19ac1618f9706b5 0x1f94731801b05c6))) (q (q (w 0x281c1d78e310ec2 0x201c01e810320da 0x13341d187970a3e 0xce4129889d0916) (w 0x246c1eb82470b9a 0x1b52503c0c909f6 0x249c1bb836f155a 0x15bc321817b04f2)) (q (w 0xc64764841f084e 0x147c50386370df6 0x40c19c82530f2e 0x122c266803d0746) (w 0xf5c06485cd113a 0x200c27d891b048e 0x6ca0dac1b51166 0x94e1708247847e)))) (q (q (q (w 0x1b1c3378eb10f01 0x132c1d488c10e5e 0x25aa19cc2c10916 0xce426882f9021e) (w 0x6d424581d300e6 0xbe62a6854b0192 0x1dd433785b90769 0x230417f872d0d8e)) (q (w 0x25aa19cc54d0996 0x43c25582e30036 0x153417c833909a2 0x74c16080730a96) (w 0x1ce0da80c90916 0xc3c00d823f1149 0x43c48d8dd305c6 0xb040398f6f113a))) (q (q (w 0x6d4064848b03a6 0x32660a837480e7 0x6d6091819102a9 0xc0a0e9ca2b0b8d) (w 0x9145a642f983de 0x1b921ebc26b0673 0x18ac2e3448b8376 0x17362ac874489f7)) (q (w 0x197237dc16318b9 0x1b3463747978c5a 0x229630b8a36913b 0x8d2459c60f0469) (w 0x25c46d88a6f0dca 0x2306110822504da 0x246e0df80950bc2 0x2b1435d840b1a8d))))))) (q (q (q (q (q (q (w 0x23060df88c0940f 0x37da51bc26113f1 0x2aa62d785ad005a 0xbb417982d111ed) (w 0x2b360288f9e91ef 0x2d4e32284230c7d 0x16ca5adc4471895 0x14ea5bcc603071a)) (q (w 0xef42024ba18a1e 0x2f2e14089f89793 0x171a5f7c05d0281 0x10cc1e84aff95fe) (w 0x1722609c3f507f2 0xea44a54c4b8c2a 0x351e00d8af898bb 0x11726a5c6730b5d))) (q (q (w 0x28a40074d9f8306 0x36c613681fc9b53 0xdba6e6c5230e11 0x384c47e4dd3864a) (w 0x2e7e5cf856a9bcf 0x19826f6c4730b0d 0xe8c1f94df788de 0x3b4c56b4dff80ae)) (q (w 0xec47304ad782b2 0x25b60ef896c9c17 0x6ca625c3a31895 0x384e17082e3065a) (w 0x1d42717cf150365 0xf723a8c33706b2 0xf342e74e49888e 0x9ee1a6827a9cc3)))) (q (q (q (w 0xcd60c783351bdd 0x8d2731c0610289 0xc3434082d509f6 0x417c1724e898d12) (w 0x3efc35d4f1595f2 0x3e3a793c60d071a 0x3df61878f6f847e 0x28327c2c0931f89)) (q (w 0x78a7cfc10b0762 0x69c7454eff9dfe 0x3e8e81784cc9d17 0x3ea626781030631) (w 0x2c027d7c45514f1 0x15de1a18abd0aee 0x2eca4d1c17f1345 0x1cac8074bb382fe))) (q (q (w 0xb927dbcfcf041e 0x64c5734fb9864a 0xc144ce8cba95cf 0xb9449787a49f7f) (w 0x3f0e0f98e88925f 0x5427e2c2510391 0x40042d74fc780fe 0x71c2d74fd18b56)) (q (w 0x118c3304fdb872a 0x1a6460a838d080a 0x23f41114fdd8b56 0x302433c8fdc9fcf) (w 0x204a7eec60114c2 0x48c54a4fe98d9e 0x18044244feb831e 0x74e0e985ca9fdb))))) (q (q (q (q (w 0x5e40b88553117d 0x3f762ee8fdc9fdf 0x408a7f8c663142d 0x91c44f4ff9858a) (w 0x79c0e6500191ca 0x40166048c14839b 0x1fb24bec38d12f9 0x3a48dc81b1236)) (q (w 0x182411a500783ee 0x1a6c4e186c3201b 0x285280ac6bf0cf2 0x18a467d4a15854e) (w 0x9cc136865899f7 0x312e0e78c4aa033 0x408e365834f1459 0x19e434d89c30469))) (q (q (w 0x32ce2e88cb29387 0x15f27efcfdf0d7d 0x40be23090298ab2 0x51281ec12302b1) (w 0x36f281fc06b02fa 0x1eba821c6bb0cf2 0x3a2c16f504786aa 0x413e02d8142a093)) (q (w 0x395c2c08a391159 0xb0c3844a3998b6 0x1aec2058ac4a0a3 0x415e0f9830c958b) (w 0x1b9630790550dc9 0x26e282ac2510b61 0x68416f505b80be 0x54c01585aea0bb)))) (q (q (q (w 0x415a82fc08b072a 0x17c10650578d12 0x2c413a8e60a0c3 0x13ac50d40b1816e) (w 0x286e1678de084eb 0x27d25ccc6871731 0x139477e49f589d2 0x2de62ee8b789dfb)) (q (w 0x33ea715c6cd1c55 0x1a1c60e4cfb8bae 0x3cce2ab8f32983b 0x342058c2710161) (w 0x1483840d18566 0x15de3688576a0c7 0x3d722fcc3ab0bf1 0x13b47994f5d8842))) (q (q (w 0x32860c78ca09e67 0x15f2068c46b01a1 0x297a832c5530a5e 0x10cc2e2506b839e) (w 0x41c6034896aa0db 0x1afc361869b2019 0x41de0368144a01b 0x14bc503507982fa)) (q (w 0x19f41864a078d32 0x185c73a507b8ce2 0x91431f507d8c3a 0x42060eb8ec8a0ff) (w 0xb8a838d07107bd 0xe841f85083834e 0x6043f243a182b6 0x421e2298812a10b)))))) (q (q (q (q (q (w 0x622844c33f144d 0xa0439d508b8322 0x25c447b4281851a 0x423e1b089bca11b) (w 0x1012832d0650809 0x154c2c0509199f6 0x11846a650938a5e 0x425633884fa9a9b)) (q (w 0x425e3398681060d 0x163c65982511b79 0x426e1e1800ea133 0xe8c0818d950b95) (w 0x151c344897b099e 0x25ec7d884cea13b 0x8d27d8c54706a6 0x3a8259ac971166a))) (q (q (w 0x8cc3158db31d82 0x3a8633c86be9b67 0x21aa760c32705c1 0x259284fc7fb012a) (w 0x27724b2c6cb17ca 0x6a449750a19ea6 0x428e16282e2925f 0x3e1a852c107027d)) (q (w 0x6c43d550a7865a 0x1332854c28705ca 0x1dd43bc8ddf0a0a 0x141408584ce9bbf) (w 0x41f2855c7791bbe 0x354c20250ad8926 0x424c2c38415215f 0x42ce01b81e4a163)))) (q (q (q (w 0x31b285ac6990d75 0x257c2788fd10056 0x42de2c785d30722 0x101285cc4690afd) (w 0x15285dc5310a72 0xf0c099805580f6 0x2b9c3e5407b83ee 0x18ae315865ea17b)) (q (w 0x2e065c082bb155a 0x278485fc02b0985 0xa8c48f50c18736 0x430e19282a386ea) (w 0xb92862c51d1a31 0x4052863c367040e 0x1afa864c6890bae 0x431c19290cba03e))) (q (q (w 0x51409f8103218a 0x11f471e8762a18b 0x2ecc09f87cf0206 0x20c4862883b0bae) (w 0x3e4a71ecb8b218a 0x147431f856d04d6 0x1af435f844d0bde 0xc1c11b867d120e)) (q (w 0x4fc18781030ec6 0x38f41488367064a 0x1aea483c8030d12 0x147480f86bf04b2) (w 0x4fc08187631a32 0x2e02483c9071032 0x174c3724b818bae 0x24bc42c87630b1e))))) (q (q (q (q (w 0x20bc428813f0206 0xd1435f4e3d9716 0x4fc0818763203e 0x25ec2488b189f27) (w 0x151c2b7844d1cea 0x14747c98e3c9633 0x2ab27c9c9071c3a 0x175c86483451f86)) (q (w 0x330c248897a9f87 0x4316033844907b2 0x4c0c990c305c9 0x20a422c8b190f9a) (w 0x1474862881d1f86 0x15b42b780350206 0x279c8528145027e 0x13147c988171036))) (q (q (w 0x241e40189070b6a 0x2e063e58b811025 0x241c0bf90bd1145 0x147468c8804920f) (w 0x3f0e3d2880e9f27 0x42f62f7860f1002 0xc941708dc3105d 0xafc33e90bd0d82)) (q (w 0x1d8c11b8689060e 0x5140328fa51f26 0x1ffc09f8103020e 0x41c58c8812a17b) (w 0x3e940a2813f00ca 0x430e36785b51716 0xc3c33386f90d95 0x4c3af82e505c6)))) (q (q (q (w 0xd42268b191bbe 0x51409f856d0ade 0x279c41490a5190e 0xd7436790c3102e) (w 0x241c2da84c5217a 0xc3c7db46f99006 0xe2457a4b1985ca 0x2e7c2488b109f6f)) (q (w 0xc3c3d74b9f8ad6 0x17fc3228641201e 0x1dc43d68b9f0ad2 0x1b8436e86ed1336) (w 0xf0c02a46418a8e 0xafc186405583ee 0x134c83e8de4973f 0x151c26784930a8e))) (q (q (w 0x19043b68fb6a0fb 0x6840d381a91982 0x1a84083813d1632 0x194856464180e6) (w 0x133c2698de500e2 0x20042a386410282 0x228c3678fa51026 0x1ffc37c89070b6a)) (q (w 0xb840f98b9e8c83 0x1be63448325155a 0x241e2f786391fc1 0x3f843a6826b0dcd) (w 0x17bc2f9830f066e 0x1a840d487a505ca 0x190632087e49f6f 0x3f8637490a7218d))))))))) (q (q (q (q (q (q (q (q (w 0x14d440650a590a6 0x1a2480e86bea14f 0x429c71e90c7064a 0x40c0398065214a) (w 0x1ffc0a2810b020e 0x40767f0902a9c7b 0x17bc1c580a10835 0x35343d28553080a)) (q (w 0x11ec0ca88590afe 0x1f4c3b184f1216e 0x407436d8fe110a2 0x19403990a5214e) (w 0x41c0818b8b00d6 0x28671e81450216 0x1e8c85b85a11049 0x19c00a8013103a))) (q (q (w 0x1d8c11b8f870dd2 0x28440f881b1046 0x41c3208073028a 0x370a050c1030216) (w 0x1d8c11b814500ca 0x42c0508817105e 0x4fc4018103020e 0x1e8e29a90ca8143)) (q (w 0x1e8c71ec3251b25 0x1e8e4048689101a 0x73c4078b210611 0xa44107820d0352) (w 0x2c8634487631026 0x1b345908325208d 0x2c867de880d0a6a 0x1b027e7c1a71f9d)))) (q (q (q (w 0x6a442c860f203e 0x2c6471e85350206 0x215c815876310ba 0x19043d188091642) (w 0x4f403985b51f4a 0x200434481030142 0x2c6603988088f47 0x39d2590c4f11c85)) (q (w 0xb1445784d1084a 0x42dc4074e3d8cda 0xb8c0d48e43900e 0x190458c880d1c7a) (w 0x50403280711f4a 0x2c0a7f0c5b50f46 0x14fc45684cf0912 0x14d4278847b0afe))) (q (q (w 0x20cc41a88310f9e 0x504038806b1fc2 0x5ec03986410f46 0x28640187ff0142) (w 0x15643d1c0ad02f1 0x163c2e9895e915b 0x5e421a80d49fc3 0xe5c2d8501d815a)) (q (w 0x7cc83d50a58c1a 0x429e1ba86bf123e 0x429a320c6411019 0x1b4429a81030df2) (w 0x1b4429a82a28df3 0x25a485b87dca15b 0xb840d48325215a 0x1ac0328e3d05c6))))) (q (q (q (q (w 0x16d437c814100e2 0x13c451c46f99f4a 0x1a047f780b11473 0x40c8538aad20ae) (w 0x1b4429a8689098a 0x20c459087ce9c7b 0x38f40a0807100d6 0x1be636885350df2)) (q (w 0x38f612082390c89 0x19040cb86f90ffd 0x28640180a11632 0x1f920c3c719030d) (w 0x36bc10f40a18142 0x22ac82b8a2a8c83 0x1afc750867d0b8e 0xfe237cc1ef0d12))) (q (q (w 0x1a24703446d88da 0xd5477d4e0783de 0x199424882e117ca 0x60484e834f0cda) (w 0x147468c880c9df7 0x42de3449015214f 0x42dc42b8f932029 0x9e46214f938d12)) (q (w 0x2032621c367028a 0x67c62190158302 0x42f60f790b785ca 0x111c4a789ad1d11) (w 0x20d40c085470ade 0x427285ec1ef217a 0x42f4417885712c2 0x3e4e0f78f93064a)))) (q (q (q (w 0x41ec0818361027d 0x42dc0f790a70d7e 0xc9485b50bd83de 0x1be285bc1ef217a) (w 0x60468c851d135a 0x42f61468f868df3 0x114c22683672156 0x16d42a38d190ade)) (q (w 0x20ec37c83250302 0x20147c990b7106a 0x3bee0f78efa8df3 0x2032621cf2d1885) (w 0x12444b24efb9df6 0x6042a3909d0cca 0x16d431b8efb106a 0x7044f0496583de))) (q (q (w 0x259436d4efb8b1e 0x1b7a37cc0a10df2 0x1b2c30a85c9114e 0x1a242a3909d0cca) (w 0x7bc37c88570dbf 0x14d440446f98142 0x7bc83d86be92cb 0x10f43204f2d92ca)) (q (w 0x229c17188ab033e 0x19060f782bf0d02 0x3cb436680571b1a 0x5140818c43064a) (w 0x310e0f78073027e 0x14fc2c083e70b05 0xe8c02884d31c0e 0x3cb475081031156)))))) (q (q (q (q (q (w 0x22ae0398965098a 0x30da796c6890619 0x87c2c185c90c96 0x134402b853f0746) (w 0x192e3368141115e 0x67c32581031b19 0xc9417082e5057e 0x1cc0f789651156)) (q (w 0x381c046800e8c97 0x1a0416b864114ce 0x13146c686418d12 0x11d420c80ce9157) (w 0x1b040b2816f0c22 0x87a0b7c69b0646 0x8d414f80ab1992 0x3bec3e58dd502de))) (q (q (w 0x4b409981ef001e 0x204a0b7c9651012 0x9e42e486150c86 0x109401c8e7507b2) (w 0x67c268821f0746 0xb9433682c5115e 0x440b7832505c2 0x4b40a08057001e)) (q (w 0x1cc45581030266 0x131432081ef0b6a 0x5ec0be864b0d9a 0x28440288011886) (w 0x266c75c416f8df2 0x514083810b00ce 0x21840c08c87027e 0x3a7a191c87110ee)))) (q (q (q (w 0x3cb433e868315c6 0x4fa20cd0a70db6 0x7bc20c8103202a 0x1cc26284fd0646) (w 0x106663290a88647 0x2ac05386331cc1 0x1f2c0ca88ad1fde 0x1a24262880720f2)) (q (w 0x17646c6868103de 0xd8485446418bb6 0x201c02e864b86aa 0x40c09f8141101e) (w 0x2842ea85db0c82 0x1be685e83668c83 0x176419186411001 0x5bc05085d50bb6))) (q (q (w 0x152c2488b1282df 0x190673883fc8647 0x6c471c83811239 0x259616280de9157) (w 0xb920b7c16f1009 0x379c10d819f1ba6 0x4fc0a0817b00ae 0x2b8e0f7868918ae)) (q (w 0x16645718e271069 0x286050816f03de 0x31aa0b7c0150b41 0x2b8e3038b030cf6) (w 0x3e1c37c822718c9 0x2c4c2268dde9627 0x2844014c378a8e 0x310e09990568143))))) (q (q (q (q (w 0x3bfa050c0a10fc9 0x227c1ac83571dd2 0xb0447282ff1ca6 0xd4c4174cc9821a) (w 0x36360ff85b51992 0xc3c132805d1dfd 0x239417f8e53113e 0x2826eac10d0582)) (q (w 0x124c7414d8d9b1a 0x16d46ea88009bcf 0x28e26eac1ff0142 0x312c6f24a398da2) (w 0x39864c88dab1c0f 0x5ec51c88350a8e 0x1cc419810d027e 0x130c24e80fc9ceb))) (q (q (w 0xe4427885351996 0x176c73a8d8c9dff 0x2840ff8cc91062 0x33226c6cdd50b6a) (w 0x43416088e517ea 0x28e483e883497eb 0x3ba473a85d71076 0x20cc086813f02f6)) (q (w 0x2fd4417883100e6 0x1941a985b51ca6 0x394c5fa88171d8e 0x28605085b51b1a) (w 0x36ac26783591bcd 0x36dc1724a39821a 0x4347304bf5865a 0x2843f24d8d8a8e)))) (q (q (q (w 0x1d4618787508143 0xbfc6dbc03f09a5 0x40ec8584dd58222 0x410a6f3c5350ac2) (w 0x10cc20246e58dca 0x350e2788d429cc3 0x19f43468a531dcd 0x18544754a538cf2)) (q (w 0x23ae6e08e850746 0x83a67cc19519f1 0xe5c2024e75851e 0x3b9e0f786de9d0b) (w 0x109c5994f2d8bb2 0x2cce2698de515a6 0x413a595c6e11655 0x12445c94f938216))) (q (q (w 0x268c2678de5084e 0x3b9a4d1c54709a6 0x9ac6f250158bb6 0x6846ec4b339666) (w 0x36dc51c4dd98352 0x2a9251cc10d1b56 0x20326dbc33d182a 0x22f2827c8031dce)) (q (w 0x376283ec367069e 0x12442674dd98582 0x3bca853c54b213b 0x1b246b04ef38926) (w 0x14fc739857f088e 0x42de7de9046a163 0xc343e580a71fdd 0x1b042f78e7314fa))))))) (q (q (q (q (q (q (w 0x42c452990b7064a 0x7dc48c87ff0522 0x3c4098033024e 0x3c429a84f30d12) (w 0x2e7c74d4a5381ee 0x7dc17c87ff1c86 0x1a24050800f024e 0x3c407b880d14a6)) (q (w 0x110c2bf42f98142 0xa423a840513de 0x12f424d84c30732 0x13cc0da444389e6) (w 0xbe617c80a1101a 0x201409386d120cd 0x3c407b9037001e 0x31f24f7c2f90142))) (q (q (w 0x3a529c4f30d12 0x12743418a531b22 0x48c2798c6d1556 0x24a24f7c0a113de) (w 0xa4c3ed4a538d12 0x15c0418a7d841a 0x31f61498ef4973f 0x2e7c0a881990fb6)) (q (w 0x208c0e78a53001e 0xc0c0fb8acb03de 0x66402b8a7c94a7 0x294c467815502ae) (w 0x7bc0fb88231596 0x233e4448303039e 0x133c2488ad30ef9 0x215c09188ce94a7)))) (q (q (q (w 0x28403982f913de 0x28403988f885f3 0x3c01188cc919f 0x13cc6368aab093a) (w 0x2aac3418a7f0142 0x2842798689119e 0x28409182f9106a 0x233605380ce85f3)) (q (w 0xbe44f7c3531005 0x2b4e368837294fb 0x200c44f8325100a 0x28453e82f90322) (w 0x644279815485f3 0x29f417c88ce94fb 0x3dc45b42f98142 0x56a53ec0f1119f))) (q (q (w 0x31b40c8800f0046 0x13cc53e8aab093a 0x10dc2024b9f8142 0x6442bf4407880e) (w 0x173c20384cf0a7e 0x126c5cf8051009e 0x31b433a84890cfe 0x13cc29a8a7d1556)) (q (w 0xbe617c81030142 0x3bcc51082650e75 0x3a2c249810f1cce 0x227c11f82c11b36) (w 0x4445b9440791ca 0xd5c16084071443 0xbe617c880c880f 0x161c20a87a11c31))))) (q (q (q (q (w 0x1b3427985351206 0xbe45b9c19114fb 0x415c11a42f98142 0x19f434d8609173f) (w 0xb926c8c6bf0d86 0x1cec1894e198352 0x1afc34d80c88627 0x390e17c880c8193)) (q (w 0x3fbc36080b11165 0x1a24186907b05aa 0x390c40448b38b1e 0x1a6c5cf4e4380e6) (w 0x1b0c35f860f0cfa 0xeec2e983f49deb 0x201c27a83910122 0x3bd428e90bb1e62))) (q (q (w 0x40ca7f7c7cb0246 0x201c3db84530bfe 0x67c0d08fe10e76 0xd1482150678b26) (w 0x17746bc8d0ea163 0x12ea6bcc6010722 0x3a85bc5310936 0xb0471f50bd81e2)) (q (w 0x18042e890989c7f 0x19d43418304a133 0x1f7c22a8868a187 0x43260ec8a5ea18f) (w 0x4042865c10d1c7d 0x39547508b350ce2 0x16c2750c3431226 0xd0c4874c35986a)))) (q (q (q (w 0x284480281caa023 0x433e0c78abca19b 0xb3c1b88aed2199 0x43361a1901117b2) (w 0x1972868c66d1131 0x1f72869c6090496 0x30ec25d50d588b2 0x435e336897a9877)) (q (w 0x3a1212fc25f1749 0x235e63788d70d32 0x24ba86cc19b14f9 0x437640790db8a6a) (w 0x2b4472789a117c1 0x20dc40b85e91072 0x19ec25d45e99062 0x36dc0cb83729343))) (q (q (w 0x1d14220865c9b6f 0x3cf426050df88ce 0x65c86f50e18b62 0x437c1b485cca1bf) (w 0x2ab460a879686d3 0xda47424797867a 0x2bb40e54369a1c2 0x72e1a182cf17b2)) (q (w 0x173286fc0f905d9 0x244c34c8405032e 0xd0c57486fca1c7 0x438a37ec9130cf6) (w 0x14d41a18cd10c0e 0x31b40178d8e95d3 0x3e427982cf193e 0x333c5a182eea1c7)))))) (q (q (q (q (q (w 0x22c463686830c0e 0x40325a1c5351556 0x35b411a500d955a 0x19e434d848b1872) (w 0x1eea61cc5df0c02 0x37841cf47bb8e56 0x33d407c8c6d0d06 0x1f4a6b6c53509e6)) (q (w 0x30e446b50e5a0ee 0x2c0e27a8b029873 0x3bae0ec83a91dd5 0x66c2c38a07215d) (w 0x1052503c53509e6 0x59a857c4f30336 0x39e0bc817701ce 0x18bc0fa83c90b9d))) (q (q (w 0xf26248896a83eb 0x244c0df867d05d5 0x38407e496b8686 0x14d48578a06a1cf) (w 0x1fe486c885a940f 0x40a62339028a1d3 0x3a146ee8d511b15 0x3c1c5cd4d518a6a)) (q (w 0x162c0d48ae5178e 0x377672a8b349737 0x7641d48a2f1f45 0x297c17e88a0945f) (w 0x43ae6cd87fe9f47 0x2e6a876c19918e5 0x393c33684910c42 0x1d2439450ef9132)))) (q (q (q (w 0x1a8c248862121e3 0xea445088991c9e 0x162c262881d13ce 0x43ce877880693cf) (w 0x279c31b86a10a8e 0x204416580a093cf 0x279e4f3880505b6 0x152c1fe902d1735)) (q (w 0x38cc7ac90ef0702 0x42ec721841d110e 0x279c4118865125e 0xb6c31b86a121d6) (w 0x19b478149e7901e 0x22643118b9b975a 0x20745288e4f1142 0x1a842a390f3069e))) (q (q (w 0xafc5724e438c6e 0xd842b64f59864a 0x200c0918d910a3a 0x20440508e19064a) (w 0x390c3ff854705b6 0x203c40689e706a6 0x214486787ee93cf 0x36467668edb1062)) (q (w 0x1bf4651cca31579 0xa9c00e4e4381f2 0x390c402502d845e 0x19ec07d8c3aa19f) (w 0xd0c48986fd0d86 0x1974304801c8dfb 0x1f2431482bb015a 0x6ac46a4913880a))))) (q (q (q (q (w 0x264459984cf07aa 0x5ec4088913021a 0x15ac2b6844708aa 0x18dc37e851d0a72) (w 0x34ca3d0c7a10a8e 0x1e843f680711146 0x131440090cf09fa 0x279c2a387ff1b22)) (q (w 0xaec3e747a1900e 0x2843f485e918aa 0x1f4a46ac82f0596 0x5ec0c6856f08aa) (w 0x3e4721883f0312 0x201465186fc9227 0x131446a891309fa 0x1bf64f385470f42))) (q (q (w 0x210441890cd10a1 0x20344f387a10dfa 0x1a5444c89dc8dfb 0x6340c447a18922) (w 0x2e2c3f248d581f2 0x115440187cb11aa 0x622489c5470ade 0x6043f2880301f2)) (q (w 0x20043ff891302f6 0x201c4f386fd06a6 0x1bf60378e748313 0x62640781891019) (w 0x12f40a9849d18c5 0x15b428e892e9227 0x13d475e891293cf 0x1e5c5bd87ca9227)))) (q (q (q (w 0x111c3f290bb02fe 0x17bc497851d0ad6 0xb2c0508811178e 0x151c4f381a905b6) (w 0x4344d14bc7900a 0x3af445c89129347 0x403415283769877 0x14744d187e5031e)) (q (w 0xf4c31b856f0ada 0x390c40043778a8e 0x28476d88389347 0x2e044084ca38fd2) (w 0x111c3f28edb02fe 0xd0c064851d0ad6 0xddc0bd89a31946 0x2f1c40285470c6e))) (q (q (w 0x72c40143778ffe 0x15b428e88011caa 0x2af440049a38a8e 0x1ffc5e389a302f6) (w 0x3af464f437786ee 0x6241bb88049347 0x10121bbc80d101e 0xd9470c4b818936)) (q (w 0x83c01b864a978f 0x6a44f38bc71302 0x3d4a4f3c5470ffe 0x2f1e5e0873700ca) (w 0x2044083858b0cde 0x268c16790570fca 0x40c40088031bba 0x25ec2678355007a)))))))) (q (q (q (q (q (q (q (w 0x38845b384910d2a 0x1a842b7856d0a3a 0x1ffc2a3834f00e6 0x1f9264fc35313ce) (w 0x328e40088031346 0x1f92699c8f91875 0x1f2c400880311aa 0x279c64f81810306)) (q (w 0x203c1bb818906a6 0xea47244189901a 0xe44742881d0f2e 0x4264870882706f6) (w 0x19ec34c83450686 0x1804637890b0cf2 0x3bcc1ab904886ef 0x39a4f3c2c11442))) (q (q (w 0x10e421a856f02f6 0x2282073c797088e 0x216c4288a5f0186 0x3a144f380e7107e) (w 0xb6c81390990722 0x1a6c33886011d3e 0x31bc48583250d32 0x2b4472440c38a8e)) (q (w 0x17741bd865d1062 0x426482190e1182a 0x242c3008343068a 0x31bc34d867b0cf2) (w 0x39c5bf882e81cf 0x1a3436586150186 0x30e2a38c6f1216 0x1972073c7972175)))) (q (q (q (w 0x1a343658615200a 0x151c30080e714c2 0x34c12b801c81cf 0x95e18d817081a7) (w 0x1a3411a8b2d0d95 0x201218dca611812 0x14742b5844701ce 0x6243ff85470186)) (q (w 0x111c13c865c8187 0x5e2073c56f06ce 0x10d423587c91172 0x434c1a444398872) (w 0x5ec0c081830872 0x151c365861501ce 0xb6c813839b1d0a 0x1a6c346860106ba))) (q (q (w 0x242c1928c6f0d32 0x2aec17484c08873 0x10e621c88008f2f 0x200c3f288b90615) (w 0xd4c30a80e70302 0x1e5c1cd85470d96 0x19ec34683250872 0x1804637890b0ce2)) (q (w 0xd24091825681cf 0x34c4f382b31006 0x40b418d82db064a 0x42ec3f287cb015a) (w 0x111c0bd81830ffe 0x151c68c856b0ada 0x14e428e835d0c02 0xa9c069425781ce))))) (q (q (q (q (w 0x1f2c4b880b708d6 0x5ec0c188012176 0x2de29c851d1c3a 0x2b40e1902d0469) (w 0x42ec3e58c3508d6 0x38740bd81831002 0x298460486790cfa 0x147429c8257016e)) (q (w 0x62430080c301ce 0x32dc18640b7901a 0x822061c353108e 0x203a069c20f2166) (w 0x185c10040e7925e 0x39c40041899522 0x72073cb7f0ffe 0xcf45568b07015e))) (q (q (w 0x11643e7801d868a 0x4352057c4471076 0x2bc70c888f003a 0x5ec2238805080a) (w 0xc942a3856d0ad6 0x14c429c87ff16fe 0x7605b80e70a3a 0x284057c1990545)) (q (w 0x285c4cb888d0fba 0x1afc3468547111e 0x28405787ce81cf 0x24bc41d8ad5132e) (w 0x1a342a386cb01ce 0x1f22073cb550d7e 0x1f42100c7fb132e 0x80409f8bb3021a)))) (q (q (q (w 0x64c15142018a8e 0x1ffc58080e684af 0x1842073c0b7003a 0x185c40942a39d52) (w 0x15b2153c0a11022 0x1f2a159c54716aa 0x1474159431b82fe 0x76402801d01ce)) (q (w 0x1be431d8e710ef1 0x15bc710881306ce 0x328c41840e78a8e 0xacc70c880e8567) (w 0x23543e542b38302 0x200221cc8030fca 0xd4c21c880f1c32 0x39c0c081830ffe))) (q (q (w 0x11ae05b801d064a 0x377c582872d16b1 0x25ec267803d186e 0x285c5b386f98922) (w 0xd4c1af8813190e 0x147471086bf0d1a 0x39c1aa856d0ade 0xd3c3ff80730d42)) (q (w 0x10e415940e78a8e 0x40cc1a9845306c2 0x60c0c086c30bde 0x54c09189ee8567) (w 0x111c27a809118be 0x15ac40387e5015a 0x14743e590bb1e62 0x6040c188130566)))))) (q (q (q (q (q (w 0x1ffc2a380e702f6 0x7605b801d08d6 0x2002073c0b71025 0x2ddc50b42b396fe) (w 0x28450b88108873 0x7cc713446b8d2a 0x2ab47f5880283e7 0xa9c4de86ca8f93)) (q (w 0xd0c19285470f92 0xa9e192854713ce 0xaca3e4c68d17a9 0xa9e05b87ff054e) (w 0x26f650b86651f51 0x320a153c2a71009 0x199444c49e78912 0x13d47624abb942e))) (q (q (w 0x13d425d4ad5a1be 0x2bc3ea4b2d8722 0x2be35f867b165a 0x80212bc2570fbd) (w 0xdc4583891f149e 0x1a6c50b80af04ae 0x147435f867d0d1a 0x39c643856d132e)) (q (w 0x151c00e80b70ffe 0x17bc2d540af854e 0x95e0fb8db48403 0x25ea4d0c9a10d7d) (w 0x317c1d18d0f0912 0x1f4404880ad07e2 0x15ac202844708b2 0x42dc4d0851d0a72)))) (q (q (q (w 0x1cc47988410722 0x10124d0c17b0a8e 0x2dde0078b5983ea 0x2d525eac0f301f6) (w 0x3e32057c0af054e 0x228c3f642a783b2 0x2be05788049813 0x1e2c3bc87a108b9)) (q (w 0xa3c2b78f871c42 0x11762a38367050a 0x1ffa3d0cbc907e1 0x39c19280af1662) (w 0x30d62ff8a909793 0x1edc61a90671021 0x1a8417281a10e76 0x741aa834f0b26))) (q (q (w 0xc9407387ff0522 0x204261bc801015e 0x48c82b83031b46 0x30dc4018971059e) (w 0x2bc07383530a8e 0x2bc5e481810fca 0x19c434c8bd49793 0x163c35f8e35166a)) (q (w 0x2d9c54886f897ab 0xd4c28e844d120e 0xd54643856d0ade 0xa4403986a11662) (w 0x204237cc547069e 0x114c3f289a11fde 0x17bc30b903306a6 0x151c82986c31fbe))))) (q (q (q (q (w 0x343a483c6f90302 0x24462f815313ce 0x201c23280ad09ea 0x42ec3e58f310fca) (w 0x5ec0c089070a3a 0x151c3ff90530df2 0x740578bc901ce 0x1f24548401d901a)) (q (w 0x39c470d40af942e 0x39e30b858b03aa 0x3a5a37cc6c91cd9 0x13246f247c98c2e) (w 0x241e30b894b1f52 0x72a0f9c1f31559 0x247475b49a1855e 0x24761ea89dd035e))) (q (q (w 0x22645e4ce6317b5 0x31944ee878b0dd2 0xd5434a8181065a 0x30de24884cf020e) (w 0x74641c6cf1009 0x279c4894c9f8ac2 0x331a489c4f5097a 0x14747db49e78462)) (q (w 0xeec1d04d918ada 0x201c3e584f50122 0x15ac798844708b2 0x5ec7db851d2176) (w 0x241c40881f31b22 0x13020f9c4071006 0x3cc428e86c113fa 0x63c67484f5100e)))) (q (q (q (w 0x437c33e868305e6 0x7cc159880111f2 0x1ffc40280731026 0x7ce4078547193e) (w 0x3eca203c0651981 0x22bc6ea49fd9de6 0x27f677986ed13fa 0x25ec33483571c35)) (q (w 0x27f400081ab1d92 0x26824fec3fd161a 0x18744fe49a18686 0x14745b54d918c3e) (w 0xd644fe844d0ad6 0xebc46349fd9b22 0x2e742d14b6b8c32 0x330c1c081ab17ee))) (q (q (w 0x15b42b5817f1726 0x38842b745a396ce 0x330e64f8812973b 0x366c2c58f970871) (w 0x364605088011022 0x27f43e589a11005 0x1d740bd8d9116fe 0x1d2c2b68c8b1e62)) (q (w 0x1f9403986a116ce 0x26863ff81f31986 0xa2434b86e70f25 0x190c365852b04fe) (w 0x2684226861d0ad6 0x330c3ff80730d42 0x43471b846a9343 0x1a542678a170206))))))) (q (w 0x7cc66187e50922 0x151c40788051342 0x1f2c46a880283e7 0x60c1a9901b1002) (w 0x2d9c3a3856d0f5a 0x1ffc0f980730d42 0x46b8c6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1992356458997280194564),(14,9445872499604613038167),(19,71335072983970160288530573),(42,8523301086194295775367),(57,712789),(61,1040442027123286151),(67,7969916788280344584325),(78,10805051408),(80,1139537711398584407),(82,5476443726140886613743508215889926),(84,8412530502476195242009),(87,77380587498691611555774512),(88,74357461319992925010387087),(89,999912927468396679),(91,77380587593328234008477783),(92,67102983830884593691656326),(97,74357202849376718119764033),(98,4132561619851944771628),(100,77380587593326033643208864),(104,626470506219255790949660500104),(105,88859811120687052333850660),(115,2292167331389318576293540262109220),(117,14161494171),(118,7748474781954932375699),(127,9076870067983295496291),(138,3172948079714691497988),(167,8265100717857529208985),(176,7674633757517434462344),(182,7674638251220450508936),(183,454917440850173957),(195,1824010627857973264),(196,508966138433806377),(218,1013428675696337044),(229,76472970675218252400263336),(230,574473093752453557095543177385),(233,74357793388417197140197542),(238,495452590638030895),(249,76472970765281992972623936),(250,9076838540037728886919),(256,1044961022799544429),(278,220455974060076),(289,68726724984883),(291,10773348932546904498180),(292,8892402627796626940069),(297,88255274419400942389862404),(299,127005875388551),(303,33852284393686771089858576),(305,224859053506566),(307,761192459464114230),(314,1040455223679312073),(317,222105711337516),(318,49483258273836),(320,1842034374364053553),(323,55529699713069),(325,292766964148076561),(337,77380107959970117470134432),(339,508963389050380329),(343,869298093786661009),(345,139100905013300),(355,12953329760),(357,139104395731097),(358,360328107061862407),(366,8301940157310452310151),(380,76473081499814375340114007),(385,12282282134),(389,135252212621462),(392,9335065917328211648672),(393,33854018585804027250196524),(396,824241202765029470),(397,79171347030041),(399,1108009767241474203),(401,50583642497050),(410,1153060605781155993),(412,4021678471983831351342),(416,1080973868241920017),(436,12857055419918448220288736967406289609494708248464883996524712),(437,13429788193593777471556),(443,42540427911503349861792079872155901992),(455,8523395679932774531204),(464,4624936624419614004798504805015688),(483,74357129229057803783684231),(484,3210107310476695224324),(491,4095668111911370047540),(510,27381153870),(515,15089828488003660734473),(522,9445746396616225054880),(524,14905424110857367175174),(532,4058707082415199346758),(533,9334903782244068171926),(536,62128246087753),(540,96113772087446120708882478),(545,557139516457533563772435832965),(558,33853502009408822280790048),(565,2821372337703154061192825577337619605885739086),(566,70125999545371894375547016),(570,123709689569425),(581,9335097462319832473769),(587,14757823148216879308818),(621,999917878962077846),(624,1013428127551529110),(637,74357830281905344559308966),(644,68725651497020),(645,7969952816526467080339),(651,67103352950413652806238343),(687,761196308224704647),(699,76472970819352132979171496),(710,213861857525859),(712,9224480048822248685746),(714,88255274419400942658322436),(715,4501496501875354517541),(716,139103321989289),(718,563003286044188752),(721,168798665233490025449572101913409397006361),(740,1071984270166769830),(742,9335137992517053178016),(755,76472970819353782246613160),(756,348489191385932777127897757434936797069337),(764,27204041003599790977957927),(781,508963388110798895),(789,77380144830941916288123055),(800,224307754754126),(805,454899300049362950),(846,9076816018191838306482),(849,88859848212345678522023959),(850,495452588557656105),(856,74357129233564152391417988),(866,490925348289396781),(878,213856219611140),(879,8560329682331609342039),(880,216055242866692),(881,1787951593732325385),(882,5192923327529889708911492072898728),(883,213858904293420),(884,222652312633348),(885,3318039),(886,224851335888900),(887,959366236768223379),(889,3252489),(890,3318025),(891,1819522976518250549),(892,499947391085232153),(893,1013430323420250259),(894,328798509677707281),(895,3318031),(896,3186967),(898,3252503),(900,405366851309518892),(901,3350807),(903,3318043),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(914,3350821),(915,3186983),(917,3252519),(919,3350823),(920,216057927548972),(921,14646976032994075500562),(922,217707194990636),(923,17531416866987303042596868),(924,222105241501740),(925,224854020571180),(927,77380587498735597255950484),(929,3350833),(930,76473450434700800018735264),(931,26106085454),(932,26374520910),(933,26911391822),(935,563000534983155748),(936,558481542260121644),(937,869294794445946934),(938,3350845),(939,3187007),(941,869294243817947190),(944,3350847),(945,127005875339414),(947,3252549),(948,1139543209829433520),(949,3318085),(951,74357498236005667501957255),(953,3252551),(954,3318087),(956,27179827278),(957,14647120165776485146642),(958,26575847502),(959,218259904036963),(960,224307217989731),(961,216060880781411),(962,4095636601008367919110),(964,3285329),(965,3318097),(967,222108194734179),(968,3219805),(970,27203967239142594794635270),(971,42540427899123949468938286470893379765),(973,3318109),(975,23555948622),(976,539807146797449369332682391687),(977,999912927468372113),(978,59380406329385),(979,9335065928324669931654),(980,138542827675701),(981,2213848004917117108228),(983,2213848004917117394950),(985,3285357),(989,3006759),(990,8892362091552025682056),(993,8412530547011919970441),(994,8892362091551219982469),(995,8560329705973257527462),(996,508963386433019926),(1054,139101174235248),(1100,463922444504809545),(1101,463924093772251215),(1102,9335178533710396661980),(1103,4026982453),(1104,463922444504735766),(1105,105559626096665),(1106,67627549253702),(1107,1071984270166614182),(1108,47832447057945),(1109,55530236583941),(1110,1013423726350483601),(1111,51682885394454),(1112,77380587570808037050065044),(1113,2821358726574874240806849203805260363081187478),(1114,8389361724),(1115,84122774159492),(1116,10268893316),(1117,7969952822025367494789),(1118,1819489987478298665),(1119,119859049816219),(1120,9335097462316812542088),(1121,1013428673683046536),(1122,972883632652992648),(1123,60480052568134),(1124,8117540287063797440665),(1125,113260906021007),(1126,7674566190327542120583),(1127,959350843404099730),(1128,977365238222078024),(1129,7969682573058013659200),(1131,633901773564567414846898421929),(1132,8006751703236677795904),(1133,8707894651363880632489),(1134,74357498236005668642955430),(1135,118209782366358),(1136,8523368657784919367830),(1137,8389509214),(1138,3691421732),(1139,9076811512942943682583),(1140,7382745171),(1141,8523427186985136799831),(1142,8302007727800893153481),(1143,4169324481617454301229),(1144,999917878962102407),(1145,8006706667240404090934),(1146,100617059377284),(1147,846776247426293908),(1148,84122639433780),(1149,135802303979668),(1150,106115355779241),(1151,30240126607365),(1152,3763586205429203845164),(1153,77380144799410671112683673),(1154,123710025187532),(1155,6752017294367216353367),(1156,6715303975492518330420),(1157,9445872508951536042172),(1158,117110606307475),(1159,1153054008711545001),(1160,968384434159108228),(1161,544758000001773577653359198295),(1162,12214247460),(1163,990910129817165977),(1164,100616656593031),(1165,626466878298031264889001279512),(1166,166076406318414830865498976588330493812789),(1167,9445872497403912134830),(1168,8560262140434176327816),(1169,15089679859869974413318),(1170,9076770979996205916295),(1171,100617059377302),(1172,135252212367507),(1173,6641553030194527731764),(1174,7822144650911939199040),(1175,9445872497398072647721),(1176,8449622213886123122823),(1177,1013428677844189334),(1178,116010759012502),(1179,1139534415481462938),(1180,720658413751787662),(1181,1139534413736255641),(1182,77380587521269540660576461),(1183,5704810547),(1184,1040442026653720711),(1185,131407076188334),(1186,8043753310768959438996),(1187,77379554463061318557016224),(1188,62129319985222),(1189,62129320009798),(1190,1157557610485874752),(1191,77380587593332631719485609),(1192,968374537145335958),(1193,100615582834820),(1194,8892235973167320187016),(1195,7969898747490334834833),(1196,7969898751338826875025),(1197,121508719468666),(1198,508942496047562769),(1199,8560320698775009566884),(1200,5570527285),(1201,4132570628150711140398),(1202,369324308247527443),(1203,108307264643142),(1204,900803498021822473),(1205,77380587539282838114705577),(1206,255033179546521786635035754500),(1207,76171182117838041390874820),(1208,139100905971886),(1209,88255274419397643854831620),(1210,32989040255012),(1211,508963389318750249),(1212,4612194984565687156772),(1213,53332153090118),(1214,9335097462319832735945),(1215,59380406575172),(1216,454892702644117542),(1217,1107986125325435030),(1218,8389492828),(1219,6644473924),(1220,454910296507981865),(1221,8412616123095850721344),(1222,1153027619291398205),(1223,8855464076159572877366),(1224,436896997308817433),(1225,563017031214440493),(1226,83015275585544),(1227,508960090515308561),(1228,8255144021),(1229,218254266122244),(1230,1153027620096827559),(1231,50583239565348),(1233,564567156693430509501441966233),(1234,328801260268757017),(1235,8412616116498780954676),(1236,68725651284021),(1237,201764276387884),(1238,10133700633),(1239,8412616117598292582454),(1240,109962437271561),(1241,1040432130780618902),(1242,103366375415972),(1243,1040433780048076967),(1244,508960089106333704),(1245,4169401049959085973529),(1246,824220861128753239),(1247,68726725247061),(1248,8523296573793340145704),(1249,626473529050466816413817823404),(1250,10804731912),(1251,106115557138606),(1252,68725651431484),(1253,454910296977907782),(1254,46733808017444),(1255,99517749108884),(1256,900799097895395409),(1257,122602056810528),(1258,247715573369208839),(1259,106115489988753),(1260,1126003273486491802),(1261,68726725288021),(1262,36876370028337545041420332),(1263,30240126844950),(1264,8560320698775009263749),(1265,563017031214735452),(1266,3726571094801937383449),(1267,106115489964177),(1268,9224480046622218576019),(1269,8523260544995784310824),(1270,131945757810729),(1271,1491009),(1272,4868332964281059952614886513688712),(1273,999887088206897294),(1274,999917329071923353),(1275,563017031214342189),(1276,62129655119919),(1277,292766963879641105),(1279,8302025743298780012704),(1280,68010194893611054185111712),(1281,1044961022799282285),(1282,972895731307806868),(1283,633901773527669425848630911129),(1284,328789163828887577),(1285,60480052420678),(1286,495452589698629654),(1287,140750441848977),(1288,1153060604975915181),(1289,508946894765105169),(1290,8892267488468502978696),(1291,67077793439838),(1292,74357239914028594649227462),(1293,959367338091946117),(1294,972895730301067411),(1295,55531042054180),(1296,391843407506776071),(1297,288262265613172780),(1298,60480052568102),(1299,1026924081684324520),(1300,1107994922022486151),(1301,131957435981998),(1302,499956189527228460),(1303,463918595274367017),(1304,14161469590),(1305,65289669037080275546341511),(1306,7969808689242353901701),(1307,7584186415),(1308,30831076779902308186267652),(1309,626468994951359375908892221589),(1310,9445746394417134698656),(1311,77380144799408473029337248),(1312,563017031214735420),(1313,9076870067985173766183),(1314,1040432130377367639),(1315,563012082606833700),(1316,972865490711134341),(1317,508946894630821896),(1318,508946894631018513),(1319,127005875388591),(1320,463926292795432998),(1321,3468379741910829547524),(1322,14832083004),(1323,109408319979558),(1324,5132068667752713950691749931401348),(1325,9076811516241478590614),(1326,103366240837765),(1327,463922444504735782),(1328,9445872513900143747260),(1329,1080990368634101844),(1330,463918595878494230),(1331,9076843046387410083975),(1332,7969952822025031950489),(1333,68727060881502),(1334,636364051456599911014700556424),(1335,124807187701924),(1336,124806717800596),(1337,968391031027835033),(1338,8302021240249378193558),(1339,8892371100950437871782),(1340,360328106927792145),(1341,1085491218207908000),(1342,9335137992516583030937),(1343,9076838516396282527879),(1344,495452589698654246),(1345,7674750854956036792455),(1346,1135012671898640556),(1347,1031423832416747653),(1348,138000991690902),(1349,127005875413142),(1350,70126220906302428157116551),(1351,824241197932642312),(1352,62129655570480),(1353,67706081564503874487107636),(1354,9445602261084432236694),(1355,56631627399206),(1356,9335043396576530505822),(1357,8855121781692070961176),(1358,557139516457718221803860828308),(1359,72846304040972138493558920),(1360,8855337954475728314409),(1361,8855464055267173736489),(1362,140752589430960),(1363,1107986125593698439),(1364,70126147164364328548991125),(1365,9335065929974743187604),(1366,139101174472878),(1367,9076870068535266418886),(1368,7969952822021810364549),(1369,72846304040972138493051015),(1370,7969930299079092404295),(1371,3689754181594159554564),(1372,1130533264211607716),(1373,508963389050642505),(1374,1153060605781254304),(1375,9298185943824139460677),(1376,125355601207437),(1377,12282306695),(1378,77380587633869427754893521),(1379,633901773527669425848832401556),(1380,999917878961823879),(1381,117108257235078),(1382,999908529421893767),(1383,250093509938992619872183500836),(1384,8486403092793753395252),(1385,1139534413736411296),(1386,7859218306690127929497),(1387,7969817686545534091396),(1388,348489191385925354324619846342153684394153),(1389,55315034729915877442945048),(1390,824251651749724292),(1391,77380144799411771899838671),(1392,66498890031610683836121220),(1393,626470505961059944355604308169),(1394,454896551270432809),(1395,140754468479121),(1396,77380587593328783764496565),(1397,4612194980714644938793),(1398,103366241173637),(1399,1747442839740522500),(1400,7969961829224622252167),(1401,382851603293585412),(1402,508960089106317320),(1403,1080994217999302821),(1404,46733808074805),(1405,68725651243061),(1406,31131979875570177766735876),(1407,609136625549358410579149946928),(1408,77380587534779238151790760),(1409,9335011883480142913689),(1410,4575067281746565644332),(1411,106115355779217),(1412,563005484866117705),(1413,1787959290313760772),(1414,508963389520142377),(1415,75319768064036),(1416,1837530776884428881),(1417,1819516376227160096),(1418,61029472682034),(1419,8191327264457543008388),(1420,1736791),(1421,454903699236519941),(1422,15053052131384536842321),(1423,990910129817329812),(1424,77379554481078465979482257),(1425,27179884639),(1426,175375997321260),(1427,255042852133782922073446096935),(1428,3173083187703512612868),(1429,252556090025577527100190015492),(1430,8449599694789079015577),(1431,972895730905170070),(1432,508942496047636512),(1433,33853686508386852268064772),(1434,9445872497403442348204),(1435,10805764121),(1436,972895723387936791),(1437,53332421550148),(1438,1572919),(1439,463901000940683272),(1440,1026926828717899792),(1441,42540427911503047814818138746829209748),(1442,4575283477620974010412),(1443,90716957876292),(1444,869298094659076241),(1445,4501460462632102674469),(1446,2361457992901419450412),(1447,135254360121522),(1448,14429905077),(1449,62129655373872),(1450,140750441906209),(1451,53332421550112),(1452,74357461319995124302078087),(1453,114912320364612),(1454,382848853843427332),(1455,14905473675745324285998),(1456,68725651243067),(1457,118207634522244),(1458,14429642884),(1459,558497487125119054),(1460,1153027620096835617),(1461,508963389520404559),(1462,118210855485512),(1463,15089684372816524361732),(1464,3726625152843020312601),(1465,1139543211977121945),(1466,130299712094288),(1467,609136323133400058282623778948),(1468,1085493418036633764),(1469,1153054008711544977),(1470,30224768984008543076139012),(1471,139100905971776),(1472,117112150016204),(1473,959366236432547972),(1474,68727060865084),(1475,328785314934104086),(1476,118209782390934),(1477,40134926139417),(1478,4132503067558626836496),(1479,224853819244588),(1480,9076798002144061317270),(1481,4132476041012858912784),(1482,968374535333232772),(1483,1040457421158686884),(1484,1071983720276877513),(1485,140213118358474378349418364937538652921879),(1486,436900846740561952),(1487,8523233532201764487318),(1488,1008928926910283980),(1489,167679415926828),(1490,33852284393686771224117264),(1491,1040453574143418569),(1492,33852284380175972341948432),(1493,8523395679932775022793),(1494,56631627014151),(1495,981902929958609095),(1496,103366375415956),(1497,53329065615377),(1498,9076798001594171465878),(1499,405366851779280940),(1500,990910129817288852),(1501,22542136057861),(1502,67103352950408152362049574),(1503,109964048269367),(1504,1992482575181888716818),(1505,118209782145156),(1506,56631425687559),(1507,137484877390038361934627820567250985959430),(1508,831929559680397006918624944133),(1509,62129655259183),(1510,463924644199129120),(1511,999917878961037335),(1512,106115557138556),(1513,1139516820879220884),(1514,42540427886744549076084480422830317740),(1515,475422778704764485921533329460),(1516,1139516820879220900),(1517,12396716470724299653136),(1518,9482446177196128600118),(1519,118209782366374),(1520,360328107062009881),(1521,824258248953741414),(1522,67076719501344),(1523,68726255132717),(1524,36875816571956193160167456),(1525,37782953708079925550268453),(1526,436892599463755784),(1527,40133852315655),(1528,108312969494662),(1529,436889300592959505),(1530,35737685041184),(1531,454889953395154949),(1532,1040449725718405270),(1533,117110136283270),(1534,3154452488),(1535,490947890895298597),(1536,70126220906306276918108296),(1537,68916741670855888258367620),(1538,8412688192242479177875),(1539,138553499295951),(1540,864774697848930337),(1541,9445872513900143411373),(1542,108306794856456),(1543,26575904863),(1544,14967038156),(1545,574473699433001609407595872390),(1546,132504104681649),(1547,436900845800652817),(1548,9076798001593969721415),(1549,9076798001593969074199),(1550,70126220933327874010955926),(1551,549493036112338967),(1552,968391030020956309),(1553,9445687834975312445456),(1554,968391031363379333),(1555,68726725247067),(1556,562985690770808864),(1557,8523395679932774949014),(1558,8560262142083443769477),(1559,574473094970082798742581878982),(1560,7969952822025031950483),(1561,6493974569610130817159),(1562,110016824886424924320038956),(1563,1248973776296355085222568282732511014928195590),(1564,633901773933556344464890044585),(1565,8117526769664489889940),(1566,12027664488512367419431),(1567,1643868844404023300),(1568,33853944789817235360546820),(1569,1040432131183337607),(1570,463901001544548359),(1571,2089231806845254059076751080964100),(1572,56631426162767),(1573,1044962114592628775),(1574,563017030878896181),(1575,1013431426489106636),(1576,123709890928846),(1577,4132561619849797025836),(1578,436900845800595473),(1579,12282282007),(1580,77379554490087314904653984),(1581,9445746394416597770400),(1582,508963389520404553),(1583,66800826099900788803485832),(1584,1035950524204638342),(1585,905307647540011140),(1586,1819489987679658030),(1587,7969898762884168753285),(1588,1139534413736353952),(1589,9335178533710866424028),(1590,9335065929974743072916),(1591,9445872513900143747292),(1592,1153054008711528608),(1593,139104395731104),(1594,55531511914569),(1595,1035941177416278153),(1596,4990042282926429514369593045598345),(1597,1108009217821393049),(1598,508946892819054609),(1599,130298906689604),(1600,74357129233564152391721113),(1601,141304224686144),(1602,109413689114759),(1603,508960090515644448),(1604,7969808679346279424133),(1605,508960090381033489),(1606,609136020532996765652469596294),(1607,972865490711019655),(1608,118757524643975),(1609,508963389319012425),(1610,84122774061188),(1611,972895730502000735),(1612,972865490711117959),(1613,100615448477828),(1614,2662693),(1615,76473450380627909420965952),(1616,8191223664072585445529),(1617,564567156693430501246580981784),(1618,9335178527112722612397),(1619,130299712036912),(1620,824215362966577225),(1621,12684599388),(1622,8892375604550803300525),(1623,68725986992188),(1624,508960090515800137),(1625,1085497268072390820),(1626,100615448576132),(1627,12282159236),(1628,9076770979996407218326),(1629,9076834012796655354024),(1630,1107986125593682052),(1631,62128715882575),(1632,1842020078028251140),(1633,76472417160267012128825408),(1634,990910679707459780),(1635,106115490070673),(1636,3763527634444456624153),(1637,8449622216635707965641),(1638,508946894630887441),(1639,557139516457718226752334266516),(1640,9445872506202488479932),(1641,139103321989265),(1642,7969961830873688367239),(1643,59380406591556),(1644,563003285842878496),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,9224480049372071608498),(1649,4612194980714980483113),(1650,68726054076466),(1651,990910679573217413),(1652,7969952809929397239961),(1653,53330676228118),(1654,66498779337639292866560134),(1655,549493036112338997),(1656,9445746397716005191833),(1657,53332421533776),(1658,8302025742199402438809),(1659,77380144799411771899830473),(1660,9335137992517187502225),(1661,9076883578784056991945),(1662,1031427680908943508),(1663,8781695141208057897161),(1664,1085491219885859020),(1665,8523368657784919343254),(1666,70126147096801536703266948),(1667,972883632652992660),(1668,1139534415213011140),(1669,7969898756286629200020),(1670,71637304411861567680061588),(1671,8449581680390569533588),(1672,574468863618817452035002777672),(1673,8707908163812835532964),(1674,77379554490087314904318097),(1675,9076770979996205965462),(1676,436899747228819481),(1677,761192459732680849),(1678,972894631594926228),(1679,8302007727800557535380),(1680,9076798002144061571207),(1681,999917878962151559),(1682,68723839262773),(1683,131957436178606),(1684,9076798001593970114695),(1685,9335137996365948010660),(1686,9445746396616224137297),(1687,9335137999112780685444),(1688,328780366661992465),(1689,66498779297091501177864244),(1690,37480869867665103407153230),(1691,1139528917520589001),(1692,508960090515251217),(1693,70126220906298579530875015),(1694,123709488177287),(1695,999917878961578119),(1696,77380144848956864553558185),(1697,8449622216635707891860),(1698,8449599694788474871961),(1699,382838957232398341),(1700,8449581680389965119635),(1701,1112516666678870180),(1702,8302025743848468717728),(1703,9335178524913699397813),(1704,633901773121827541580049457358),(1705,9445872495206566863053),(1706,8781695141207319584934),(1707,77379554490087314971697305),(1708,508967235931734033),(1709,508967235931873297),(1710,1135039063399170237),(1711,9076798003793396162695),(1712,508967236401635369),(1713,562985691106394148),(1714,1040449724912705683),(1715,564565947324798962360032346260),(1716,8892362086054467592393),(1717,1062977070777794597),(1718,5132014198391723335806587216666777),(1719,534855084371945943980223701127),(1720,1040455223477985427),(1721,1031445275377049801),(1722,9076798003793396162710),(1723,1108005919353659542),(1724,76473450452711899523522708),(1725,72846340934460285912645768),(1726,1031441426146336915),(1727,7969898751338826875015),(1728,7969898763983680381063),(1729,130299711848496),(1730,37936372719621),(1731,9445746397716004733009),(1732,9335137994716412084412),(1733,9335065929974743187652),(1734,8560329635047307403289),(1735,959366238378950809),(1737,1107986123713904693),(1738,1108010315185176726),(1739,1139548160517439581),(1740,100617461989524),(1741,55529028624425),(1742,7969898756287098986646),(1743,831929559901757939104359129121),(1744,30830006738141094351265798),(1746,1126003273486450835),(1747,1031424932129874068),(1748,9076694401208206639236),(1749,423386197419933718),(1750,99516071190662),(1751,131957436039345),(1752,1035927981732978822),(1753,4888635188481643205678709427503273),(1754,127005875388582),(1755,1153060609002840257),(1756,79169199546393),(1757,49483258191916),(1758,71335183677961894102401192),(1759,88859848212345678522023942),(1760,1040457421293019305),(1761,292758166242902020),(1762,110016271267906838021349413),(1763,123709689569481),(1764,12282282137),(1765,927842138821099663),(1766,37782363340203724858834988),(1767,563017029805056045),(1768,7859218291844841676948),(1769,106114684551229),(1770,423386197420032007),(1771,8302034750497363517593),(1772,1764713253186938012756388855562244),(1773,563000534513369133),(1774,9445872508950931742894),(1775,8214628457660128986473914811613190),(1776,959366238378991749),(1777,34156176249234388490338350),(1778,60479448473622),(1779,77380587521266241924243480),(1780,9335065929424987136153),(1781,116010624778388),(1782,77380144799410672119685280),(1783,140750441906329),(1784,1031442526463664276),(1785,62129655373895),(1786,9335178530961012203570),(1787,77380144848956864352297136),(1788,122603734704231),(1789,1153045212618424473),(1790,68726859505751),(1791,8560226109437797523465),(1792,110016861820450416187899948),(1793,106115489988761),(1794,1031430430090764457),(1795,70126220356796744439488534),(1796,6235720156976914792583),(1797,3800434650984151662596),(1798,8449599694789079015572),(1799,74357498236005667703169159),(1800,8560320698774741164228),(1801,88255274473445787856863236),(1802,633901772974240077091308118176),(1803,554661822953380429376729038996),(1804,55529364168745),(1805,279804977871408416812245041188),(1807,77380144799410671918325920),(1809,114905475432480),(1810,122609573044256),(1811,1040432130377392215),(1812,954875284611965093),(1813,9335137996365679403184),(1814,8523364151435908554902),(1815,30225285519868054475153412),(1816,1837521980522930254),(1817,463926291520200745),(1818,633901773121805020831254225044),(1820,55528894382085),(1821,463893304023654407),(1822,62127776047141),(1823,463901001746030614),(1824,1153060606586691772),(1826,47833453633555),(1827,463918595274121235),(1829,761192459464155268),(1830,495452590436966473),(1831,495452590638293065),(1832,544757998046121431976292982854),(1833,47832447000584),(1834,9445872508950931742893),(1835,139103322218702),(1836,77380144799411771899814089),(1837,6644531285),(1838,423386199231766547),(1839,116560313360519),(1840,119860794851527),(1842,121502545084448),(1843,47832447107091),(1844,88255274414892394825711620),(1845,7969961813278951940243),(1846,423386197419933721),(1847,8301994206003069091976),(1848,7382720599),(1849,10805780576),(1851,427889797248696364),(1852,4027015221),(1853,77380587633869427217891501),(1854,1022438075987951764),(1855,29319771904419731090030636),(1856,33551491978498188046147621),(1857,30829305680793252013326340),(1858,1031444175731146949),(1859,9298059812248247607377),(1860,72846340961463739788607638),(1861,17531453764973553806098438),(1862,21762140573662811898560516),(1863,17531416839961858464342022),(1864,508967237542551600),(1865,436896997912944708),(1866,495452587550883862),(1868,999917878961954963),(1869,55528894382121),(1870,1044931881915957381),(1871,1153060608667254963),(1872,5192923329041010049393839501123750),(1873,118211661455513),(1874,432396697558745166),(1875,549710667369995835210221011076),(1877,8707908163811694452869),(1878,37782363340203725060235317),(1879,67077793480783),(1880,55531042127945),(1881,47834259382345),(1882,105565801316527),(1883,454899300049502253),(1884,217709812637783),(1885,8117526769666905809044),(1886,990909029500002437),(1887,68725986992210),(1888,35738087759922),(1889,454892702644117512),(1891,391853303446970393),(1893,9076838537839242788999),(1894,3800484190580187258921),(1895,9076766458802244731033),(1896,463901001410486280),(1897,972865490711109768),(1898,436899746758729745),(1899,3542180230654153261072),(1900,37783101318059662709833774),(1901,3800452665381587591193),(1902,216195324652494865),(1903,8301994206003068993669),(1904,8301994210403799998597),(1905,68723436609589),(1906,103912238358629),(1907,8560329682331810668631),(1908,391843405828792327),(1909,3800421132487614603289),(1910,549493036447842323),(1911,14647264289761727758386),(1912,10805780496),(1913,51682885427219),(1914,633901773195632533371029479574),(1915,7969961814378463568008),(1916,108312298430598),(1917,8560329707623531487365),(1918,1139534415213011077),(1919,626466879183569567022136361092),(1920,1013420429359259801),(1921,16782821947026167265237107175562993670),(1922,135252212621478),(1923,55531914371117),(1924,968361891083747464),(1925,1842007985816510510),(1926,31131795439656287464644612),(1927,4612091385279167307822),(1928,3800484189480675614761),(1929,238717171281231877),(1930,247613700556333186100230242310),(1931,68726725238869),(1932,118209782268057),(1933,999917878962077849),(1934,135802303979684),(1935,328789163828871193),(1936,4501446958981254275122),(1937,1035941177416278183),(1938,8389492796),(1939,77380587552798586611278025),(1940,162179173105668),(1941,37783027504065619404734508),(1942,8892371075658582597719),(1943,53332488675408),(1945,127008694263961),(1946,14160724053),(1947,1035941177416278159),(1948,14647043587536429703177),(1949,17531453733450004876681220),(1950,810742502202318997),(1951,563003286044237904),(1952,563005485268770889),(1953,824215363167903817),(1954,68723436593188),(1955,67077122302031),(1956,3689727155044968611844),(1957,454910296508039221),(1958,8302025743299115614368),(1959,25993897608793307228454916),(1960,133713544022730623951749398534),(1961,454899299512557576),(1962,22541666271239),(1963,454917444138770437),(1964,851278742642139177),(1965,1787959290783539204),(1966,62128246104143),(1967,3542180229003945975824),(1968,8389091381),(1969,40134926082070),(1970,831924723608170156129456955401),(1971,62127776325680),(1972,360328106927792153),(1973,26391433519112),(1974,143617668984422448746939432964),(1975,4575080794195117850661),(1976,3800452665381587591190),(1977,68726725271643),(1978,68726724976693),(1979,3320765247577651552302),(1980,62129789599789),(1981,558499136593936462),(1982,558481542260047909),(1983,30829748429675369062522886),(1984,508967236401635361),(1985,1013431976379195575),(1986,38552277361872608571644550916405985425),(1987,27112513580),(1988,12684025909),(1989,67627347927078),(1990,62129319952422),(1991,4575080794195117850668),(1992,37782510950185111554211884),(1993,391835709717291015),(1994,14647106637931078631428),(1995,6913015855),(1996,7933005268139210096788),(1997,508950742452011053),(1998,454910297179234340),(1999,495452589698260999),(2000,10883822211064196644870),(2001,463922444504735799),(2002,47831507476487),(2003,563017030409134125),(2005,62128782958640),(2006,45944641940083268456448024),(2007,436889300593090577),(2008,29319661228454488131649540),(2010,459422144217694286),(2012,12684009508),(2013,441403896880578610),(2014,35737685041193),(2015,633899657538392572443447673000),(2016,68725315878991),(2017,125351573757993),(2018,851279296895164548),(2019,7416311777694326096007),(2020,508958989997170729),(2021,1567320846489067599),(2022,8389255239),(2023,727939572700690847966047551493),(2024,626467786025566774630070681732),(2025,67076786634811),(2026,76472380379407893694447762),(2027,1031423831544316038),(2028,1040457421158785193),(2029,8560320698774204096645),(2030,77380587593330981982445756),(2032,1040457422299799716),(2033,224306748121166),(2034,274745968568901640),(2035,8560158547195238596744),(2036,141304224292976),(2037,1153027619761283225),(2038,9335137999111571931190),(2040,62129319993438),(2041,27381424206),(2042,33551491978487742350098473),(2043,563009883046584356),(2044,247613700556333182251805229060),(2045,9482765964655509372982),(2046,1085497268072390852),(2047,6494042131851214160008),(2048,10773348929249242054660),(2049,1842007435859378222),(2050,77380587593330981445533873),(2051,1040432130444902532),(2052,72846304040972138493558980),(2053,490917101146767368),(2054,9445872508950931841198),(2055,1783487578738401321),(2056,9445872508949119803561),(2057,222105040175148),(2058,8523301086195570450519),(2059,9335137994714801275044),(2060,9445818463007429484711),(2061,13429788193593777102889),(2062,7637744768021169315976),(2063,16845824150),(2064,9335083949869669654692),(2065,4501469476429836591148),(2066,30240126869509),(2067,77380587593330983257538613),(2068,9445818456959310561487),(2069,1157564208629153856),(2071,9445746396616225054921),(2072,495452588557590569),(2073,508966136890007593),(2074,549493036112338983),(2075,123705863905344),(2076,7969714099905478312068),(2077,106113677393944),(2078,972878135564640392),(2079,35736879570961),(2080,12282282119),(2082,87046201079882417162092560),(2083,2398346974699895201798),(2085,1031427681043259561),(2086,88859848225856477404135430),(2087,8560329704871798956086),(2088,3320765243179135254572),(2090,8707894651363545030829),(2091,1040432131183337622),(2092,9445872513898734067886),(2093,4169401049959085973511),(2094,270245118056177705),(2095,4706086072897458949499553295024261),(2096,328789163828887559),(2097,10847144930335655264275),(2098,77380587521266241588805836),(2100,1040432131384615062),(2101,752157768928649289),(2102,74357719601440902302277839),(2103,1324114368224616454),(2104,222852783818390858872406556678),(2105,382846105198592005),(2106,130298906689572),(2107,40134322102289),(2108,40136536694801),(2109,138000991568022),(2110,1819489987612450848),(2111,508967235126427693),(2112,252566971723175278944067067943),(2113,29140413915141),(2114,83569393803297),(2115,131947905556553),(2116,1139536062601142440),(2117,68917073577125281143136404),(2118,1139510223205376148),(2119,67624327618593),(2120,74357830277398995616235721),(2121,9445872500154771898528),(2122,75868987556423631027691686),(2123,15235211414),(2125,1040442028197036164),(2126,51683154124822),(2127,8855198339041673674776),(2128,2474731301045638782760325633875976),(2129,3557064723),(2130,9335083949870810767524),(2131,6107619350),(2132,3726535069854014488582),(2133,8214628457660128986473914811613209),(2134,76472860084831300718166161),(2135,77379554481078466382405785),(2136,42540427899124856495375906620619260072),(2137,10847144912193109417993),(2138,1153060608667255003),(2139,1139531116745236676),(2140,68010268698602297288294545),(2141,139103053717710),(2142,959350843269759108),(2143,8117540287062857785477),(2144,70126147164368727669645445),(2145,14161469606),(2146,29319919505398317583638537),(2147,8486403073003550941265),(2148,3800452665382795665449),(2149,3800421122591875735577),(2152,463922444504735795),(2155,53332152991795),(2156,9335137992516583301273),(2157,77380587521264585139462185),(2158,77380587534781988607533097),(2159,959370086871089305),(2160,39216871107069651019518920144064970920),(2161,626466576952114653469305274521),(2162,7084198282787278815257),(2163,810731505945059460),(2164,626470506145549901434118995992),(2166,1139543209829146769),(2167,2515296120555173578516825769418793),(2168,19797852238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f04104872f2165 0x277431381a51ea6 0x6ac39b48d586a6 0x16ec337820901b6) (w 0xd8470c88d50b16 0x133c266803d06c6 0x428239bc35506a6 0x377a46ac89907b2)) (q (w 0x1174632835f1fea 0x11762b7856d06aa 0x11744d0cca3100d 0x15b42b7851d11aa) (w 0x1a5473883530e6e 0x1334267803d069e 0x1ffc0f9846b0922 0x23e2235c6370276))) (q (q (w 0x27f61d28e512036 0x27f41a9901b1341 0x147429587990f66 0x1ffc03986a10ad6) (w 0x11ac1fd86370276 0x23a44bd479983e6 0x11ac3cc841f0846 0xd742b0801d0db6)) (q (w 0x1f92235c54703e6 0x1ffc03986a10b46 0x1cda2d1c63708d6 0x15ac28386cb069e) (w 0x1f923ccc4910ade 0x235426647b388d6 0x162c8558b5e91ab 0xd5422e8bc70cde)))) (q (q (q (w 0x41c46a834f1ce2 0x15b428387b3021a 0x124426684cf007a 0x7cc31b85a30f32) (w 0x1cdc738445d8ffe 0x124422e834f0d2a 0x18dc3ff81f30b46 0x11ac0f99085173a)) (q (w 0x7cc1ae86db0a8e 0x7ce4078561003a 0x2e2a22ec5471739 0x99421c446b8302) (w 0x9ac31344399f1a 0x1cde33285a38d96 0x327c3ccd0870add 0x23562e988108f67))) (q (q (w 0x201c1c884f507de 0x67c58783f291d3 0x26861c88fe10ba6 0x33040f280650419) (w 0x201c4d087f9021a 0xed4396877711d2 0x204c50b863b1bbe 0x9ac1d1803d0f66)) (q (w 0x1a5473884cd099e 0x111c5ce8b670922 0x1cc350856d0ade 0x151c0f987ff193e) (w 0x1ece4f387628c77 0x832474c49116cd 0x1b8439880690512 0x1c5463e81849343))))) (q (q (q (q (w 0x3bcc17e83571342 0x1d5c7e9835a9343 0x61438a87130f06 0x163c2f547578276) (w 0x17bc0cf85b10b66 0x29e4322820f06f6 0x279e1e9829300de 0x114c2b5843116cd)) (q (w 0x1d5a4fec6a100e6 0x1a54738826b1342 0x133c1d589e713fa 0x10c455d88e9099a) (w 0x1a847f484530ad6 0x18ec0f9859300e6 0x7436787ff0276 0x6123abc5470ac2))) (q (q (w 0x20124d0c7470e26 0x3fa400e47578eae 0xc2c40149fd8ac2 0x12ec33a88110142) (w 0x1f947b4810d06f6 0x2aec47484cf0206 0x1a842b5851d0862 0x13f43ff845300e6)) (q (w 0x151c1e98561098a 0x1d5c604875713fa 0x40c4ac47578c76 0x2cb424484cf0f96) (w 0x199450b48e989ea 0x174c1d1881112f6 0x24423283f907e2 0xe4447487cb2176)))) (q (q (q (w 0x2354682409189ea 0x185c75e8b2d1a8a 0xa4c2b586430a3a 0x201c1c8809108b2) (w 0x18ec3ff8cc302f6 0x2462a381f30eae 0x200c46ac1cf18ad 0x185c1538f8d1bca)) (q (w 0x2fec173825691d3 0x2846c6875b1006 0x23a44088fe10ba6 0x27f43ff86a10fca) (w 0x2440f98757100e 0x18ec0488c090a8e 0x95e0cf8cb28123 0xea433486a309a5))) (q (q (w 0x318c1f842e79132 0x2cb424484cd0746 0x15bc28e84471d7a 0x35f427a83910ada) (w 0xa147f283668c77 0x22641ec87ff13ba 0x2d9c2488507099a 0x15b403986a10892)) (q (w 0x151c403856f0122 0x1d5c64388068eaf 0x114c5b385708eb7 0x150440380730d42) (w 0x1d5e3ab875b0a8a 0x7cc3ab85470c75 0x1a845ce8b668c77 0x11ac403475780e6)))))) (q (q (q (q (q (w 0xb943f4475b8fca 0x1b0419282e9028a 0x67c33c8e7d00ae 0x177480b85ab07e6) (w 0x13341d1875b0722 0x147430087570922 0x204c2b784470ada 0x24431d81f30ffe)) (q (w 0x1d5e31b86da8c77 0xd742b0801d0c76 0x1b7231dc5470122 0xf8400a849300be) (w 0xe947498793099a 0x1b7a3adcb670a56 0x200c1cd80d9200e 0x13241a985ab1f62))) (q (q (w 0x204459985d10b1e 0x1d6c2b548e98752 0x1d6e3ff80730d42 0xf644088257041d) (w 0x2f1408942578752 0x19a4249873706a6 0x22f412b84cd09a6 0x1d2c38387bf069e)) (q (w 0x6043ad84490ef2 0x18043ff80910c76 0x68c107425783e6 0x23a44ee806906c6) (w 0x226426683fb0302 0x95c34a86010922 0x1ffc048863b03e6 0x3442024257900e)))) (q (q (q (w 0x7243e58b0300fe 0x3e407b867f001e 0x405c6bc90b70b56 0xe4427a8d7d0bba) (w 0x60c0f9860104ae 0x34640980910c76 0x3420f9c3911d75 0xd742b0801d0eae)) (q (w 0x18ec0c087e50122 0x2a22048c5470122 0x3461678671154e 0x95e04886cf0669) (w 0x1d4231dc3350121 0x203c472889f035e 0x39c23a5c35d0d42 0x233c0ac47578c2e))) (q (q (w 0x1d6e04a8dd11da6 0x15840a7874b1001 0x3cb4446474b8122 0x241c3ef48cf9092) (w 0x1f443ea87dd202a 0x48c46248e9932e 0x427c43584f513fb 0x29e61ae813b17ba)) (q (w 0x3b4c0ac8049001d 0x12642088f31d7a 0x219c27a8ebd15ad 0x201c80a8810954f) (w 0x1245538907920e 0xad4047819901aa 0x14743cc8a7911d2 0x1262b7856d088e))))) (q (q (q (q (w 0x200c40881ef1c4d 0x23cc3ad48e99576 0x203a3adc17b1082 0x204c474875b120e) (w 0x1cc350863b0092 0x1263a582570122 0x124c7d0463b967a 0x226417388a10076)) (q (w 0x1e44295474b94be 0x226417384910e52 0x3cb4654885a8eb7 0x24742664791907e) (w 0x1d6c2488695119e 0x2e742b7856d16ce 0x1df2474c63703fe 0x1994248872b1e8e))) (q (q (w 0x2772479c89905ce 0x192a483c695050e 0x1cdc26784cd007a 0x241e48387490f72) (w 0xe042498035000d 0x3a4c75984d307c2 0x233c4838449074a 0x23a431b81ff11e6)) (q (w 0x346a003c13b0f22 0x431a467c7d11212 0x40c68d88cf1e5a 0x23e45b38491099e) (w 0x15bc2b6845511e6 0x23a60ff83d3173a 0x346c4678f2d0fbd 0x22e40088b32919f)))) (q (q (q (w 0x1d2c31b88cf0206 0x1e44474818311f2 0x7fc03986a1000e 0x18ec024813b0122) (w 0x16842488e80800f 0xdec2c584cd118e 0xfdc1fc885b0746 0x20fc04a85e3202a)) (q (w 0x111c42c885111b2 0xc3c73c474b8ade 0x2f6a3a5c74b0f23 0x1cc43c48c650516) (w 0xa2e38187070dd6 0x2fd433785b713b9 0xf4145811301b6 0x39c426784cd06aa))) (q (q (w 0xd3c5b384910d2a 0x2e7431b813b0e96 0x249a089c56d0ade 0x423426788030206) (w 0x23e45b388010922 0x1a845ce856d0226 0x18ec024809100e6 0x13d46ce4113800e)) (q (w 0x5ec4018123100e 0x24431d80070226 0x2012089c799000f 0x1ba413d428b8092) (w 0xcb4472880f0362 0x3bcc1608dd5113e 0x584846427b8516 0x244c3ea8831011e))))))) (q (q (q (q (q (q (w 0x23e440984591de2 0x244039811304f6 0x14742b78447000e 0x13d4685427b8ada) (w 0x12442678103100e 0x3c4133428b96ce 0x1134145826781ee 0xa2e2b6856f1026)) (q (w 0xa2a381c1231a35 0x1cc350827b0226 0x1f2a003c0070122 0x60c089c8030e06) (w 0x18ec40282670122 0x1e00380490122 0x3502024c361113d 0x95c59e42678d9e))) (q (q (w 0x9ee643881304af 0x227c472823f0ea1 0x200231dc6a10517 0x18ec47c82b319fa) (w 0x18ee048800700e6 0x19142f786db0d85 0x227c28e832506ca 0x158440984530ad6)) (q (w 0x9ec31d835d04ae 0x23c2ea88c08e07 0xea43e588011022 0x114c2b5851d1ca2) (w 0x60c38188f91026 0x1cc13d82570c76 0x204212bc0070122 0x200c8278dc920d6)))) (q (q (q (w 0x1c04885df0ac2 0x204213dc81304ae 0x9ec4018abb11d6 0x95e0488257000e) (w 0x13d404a85e107f1 0x111c403827b8722 0x1c0e048856f0c77 0x25475e88b71189)) (q (w 0x1c1e40384f51afa 0x18ee28e863b0ad5 0x11c485b84650809 0x1f2c1c884f504f6) (w 0x1c1c4028183100e 0x1c04887030c76 0x399446b400784ae 0x99c32c8447086e))) (q (q (w 0x18042ef86cf056e 0x43e0878f9484af 0xf841ee80150711 0x11c43b38eb888e3) (w 0x1c0e33f897c8c77 0x2ab2003c547000d 0x19c729416182c2 0x1c1e01f83a91d06)) (q (w 0x40423a5c0070fc9 0x1eec0f147998d9e 0x379421385bb0e6e 0xfc267809103fe) (w 0x1cb23ddc10d09a6 0x78c1da88b78eea 0x1c1c3dd8cbf142e 0x133c132803f0cca))))) (q (q (q (q (w 0x7fc6d58ef309a6 0x151c3a5810d0122 0x40344a781cc83c7 0x95c36782b70bc6) (w 0x17841c883f2839b 0x7b45c1908c84af 0x1c1e50d8303124e 0x286c3838ac31935)) (q (w 0x19a426385bc8e0f 0x2440ff88f2898f 0x1e245e447bb83c6 0xd6c3ac875d0dc2) (w 0x42c083866f0586 0x133c266826b0b6e 0x2d9c24885071ce2 0x15bc2b687bb173a))) (q (q (w 0x78c3a586a100e6 0x1d6473887488f13 0x11343acc4390c2e 0x1e260f1856f0f12) (w 0x147447981cd1061 0x7fc2b7856d088e 0x1eee0f1882d0122 0x20bc3dd89bd1075)) (q (w 0x1e260f18789105a 0x21a449390c51329 0x216c36781cd201a 0x111c0f1884b0122) (w 0x1d2c2b6851d0ade 0x7363c480070142 0x24c0c9816106dd 0x265c43487df056a)))) (q (q (q (w 0x111c0e68893190e 0x2443c4885b0ade 0x2d9a0b0c0070142 0x7363348491179a) (w 0x196a3c4c1e31005 0xd9c13c90a91fda 0x39c461b83550c2a 0x210422e85e316ce)) (q (w 0x4fc0858447109a 0x1cc2b7856d0eb6 0x196a22ec6a103fe 0x42a443385df0c02) (w 0xd5430a836704f2 0x42c2238e71186e 0xebc2b7813f16ce 0x1eee2b686a100e6))) (q (q (w 0x5be0a281b102dd 0x1db43db838506d5 0xdae2c5816f0dda 0x16ac10986731b29) (w 0x18041c882570b66 0x111c3dd85e3101e 0x42c1b5845d0206 0x1d6c09f81070746)) (q (w 0x15bc04881ff03c6 0x1a84039874b0ada 0x141c50b436b9026 0x226c266836b16ce) (w 0x15b403986a1039a 0x28440881611002 0x21320b0c547000e 0x78c048883f0f32)))))) (q (q (q (q (q (w 0x1e6440241cd82c2 0x1b020f1c09102c2 0x3c2c580d120ea 0x412c079819f111e) (w 0x21741a18bd317b2 0x286c2b6851d03c6 0x26f40b081cd0122 0x2b7411140d18f12)) (q (w 0x15c36d864d0ca2 0x2a240a286bf0d82 0x286c2158bb101e6 0x40c3c4835d0ac2) (w 0x3442b6813f0a3a 0x3460b0874b0122 0x3420e6c5e112bd 0x40c5f140d18a8e))) (q (q (w 0x1e24068874b027e 0x20f2068c09102c2 0x3440c0880502f6 0x20443c489bd0e96) (w 0x1e00380a10a8e 0x2ec40b0cac317f5 0x6043c4800716fe 0x1e048874b01a2)) (q (w 0x35f41c8909b07e9 0x24677d84f5012a 0x10cc20287031605 0x25413d90b707ea) (w 0x120a068c39109ea 0x196421b88d70a72 0xadc367826721da 0xa8431541e38c02)))) (q (q (q (w 0x3ee4360436b9bba 0x32d4834442b8cf2 0x10ae0cf842a88bb 0x3f8404881bf0141) (w 0x206c86d88588123 0x40ac53e90d91256 0x1fdc86d87e88907 0x120e81584830fce)) (q (w 0x120c5b98ae90fd9 0x141e003902b016e 0x1c8158db7016d 0x216486d882e8c57) (w 0x2dc315881b0c9b 0x2142315c0072056 0x206c41f885b1dd6 0x2dc283862b15d2))) (q (q (w 0x1fda315c0072056 0x194636687e721b6 0x1b3440e90db10cd 0x1c1a988468cb3) (w 0x18ae4f7862a8e07 0x216c76d81910fd9 0x14fc0cb881b107e 0x2dc29a8e1f1cb2)) (q (w 0x2de31580072056 0x40aa315c6510fd1 0x76003801d0e06 0x214205bc9ef016d) (w 0x4364874881b145e 0x31ac33d8ccb0276 0x7405b85350c02 0x43a451787e68ca3))))) (q (q (q (q (w 0x19ec66586510fde 0x14d405b860118d6 0xddc40d4651803a 0x216c71f882e86ef) (w 0x43842e68e848e07 0x1c0c3a5c345032e 0x3344328810d06ee 0x31ac33d86990cf2)) (q (w 0x1b3405b85350c02 0xd141b44651803a 0x1b346688651107e 0x31ac33d86990cf2) (w 0x7429a80b70c02 0x214477587ec8ca3 0x33d440d883f10b6 0x1b3466886510686))) (q (q (w 0x1804635867b1996 0x194600e8535016e 0x1fac381c37b1349 0x20b41d48b73204e) (w 0xd4c40c884b1082 0x31ac33d8ccb0d9a 0x7429a80b70c02 0xea44d2475b8ca2)) (q (w 0x212c42087eb0f13 0x1e5c1bd83531032 0x332c328875b19ea 0x1b346688c6b0cf6) (w 0x2dc300801d0a6a 0x2de003880c803b 0xb7a328c0d9001d 0x19a42498bc51ea2)))) (q (q (q (w 0x1d6e44c88a10cda 0x117c1c4828f1e25 0x1d243be87870ece 0x152c3ddc3df07c2) (w 0x1a641b4482d8a9a 0x22741a286790cf6 0x120c3f686011b12 0xda63668535000e)) (q (w 0x120e86e8c150bd1 0x19322f4c6cd067a 0x1a6c241464d8d9a 0x14d432685e90d7e) (w 0x2dcc1b487ff0d9a 0x18043a54483816e 0x1a6433d86791b12 0x409a2f4c535113a))) (q (q (w 0x20bc1d48071181a 0x1ffc24185e910a2 0x1b3429a8b7306d2 0x16a44584369816e) (w 0x13cc6c78c6d1686 0xb3c366853501f2 0x39540e588048c9b 0x741b485350d9a)) (q (w 0xea438141cb816e 0x19ec42887ed0f2e 0x362444e83770686 0xda432681cb0c02) (w 0x2dc3668535003a 0x216c2f484828397 0xdc21b4c0b70396 0x403415283690686)))))))) (q (q (q (q (q (q (q (w 0x1b3429a81cb10b6 0x31243dd41cb816e 0x20b444c86690922 0x19641d4807117c2) (w 0x18dc003807321b6 0xd3c57e43698d9a 0x3d4c4d283778702 0x20dc0388e47152e)) (q (w 0x1ffc1b4883115a2 0x2dc0e58b730c56 0x20e486d888c86d3 0x2dc3ff83690d9a) (w 0x1b40ca87cc86d3 0xdec74283df0b9a 0x1f9c40b83a9204e 0x1a643668827103a))) (q (q (w 0x25a2241c535113a 0x20b47428745032a 0x1d6c81383a90a7e 0x1cc3f487ef0ff2) (w 0x164c3668637000e 0x227434c8d89064a 0xa3c3ea45e98a6a 0x17340bd819506ce)) (q (w 0xc941bd8e850f12 0x14d444e86991b12 0x173682a90e0851f 0x17a42e6828f1021) (w 0x227433c867b0906 0x2dcc1b486011b12 0x2dc29a801d05ea 0x19343f2428f8396)))) (q (q (q (w 0xda605b801d051e 0xdde5288f5306ed 0x1c47238789101e 0xda440888070907) (w 0x19720e5c1cb0ffe 0x377483d862d04da 0xe6c7428467196e 0x227433d86990f2e)) (q (w 0xa3c0e586011b12 0x2dc3668535003a 0x72e0cb881a803b 0x9b6278853515c5) (w 0x11e4136902920c9 0x1b3400e826d89e2 0x209200ec0b70a6a 0x1b92147c82918ba))) (q (q (w 0x160c2c4844716ea 0x14fc72681cb06d3 0x1b441478abb0c2e 0x209c40e881b1052) (w 0x2dc29a801d0bd6 0x1fec62e87f6851f 0x317442c45cd940e 0x2d042c145e990ba)) (q (w 0x115c55d8c5d0a7e 0x17345f084471026 0x201c29a83a90bd2 0xa3c05b801d1022) (w 0xdec2448d8a8b9b 0x111c29f83dd1132 0x66c27985870b02 0xda22f4c3a90a6a))))) (q (q (q (q (w 0x185c29f8e4d2076 0x1c2f487fb1576 0x17bc85a43698a6a 0x111c6a9863d080a) (w 0x66c85784f30b0e 0xda443587ef0c2e 0x98c7e843698a6a 0x170c2c481db07fa)) (q (w 0x391c1bd84311c9a 0x185c73883a90f12 0x1a5c1448b2484c7 0x285c057843903aa) (w 0x42c466844399f1a 0x160c223863d0bde 0x432c0cb84390a7e 0x204c30b82631062))) (q (q (w 0x33c21b4c53506d2 0x14d42798abb0a7e 0x18ac13187ec8c57 0x20441b4885d10a2) (w 0x2dc00e85eb0b9a 0x259c7e84369851e 0x6442bf90c1088e 0x162413187ed09e6)) (q (w 0x14fc62e8e4d10b2 0x214430b83a91576 0xda4368885b10ba 0x14d400e85eb051e) (w 0xd0c5804263816e 0x5da147c0b70a6a 0x2aec05a853f0396 0x20742028bfb166a)))) (q (q (q (w 0x6741ba40b58a6a 0x72e54882791536 0xda61a18b551715 0x2a44550819d2159) (w 0x59c05a81cb06d2 0x1834307881301e6 0x1a6434d828f1c6a 0x33d41a18cd10bde)) (q (w 0x98c29a8d4f0cf6 0xc2a05ac01d016e 0x3b1c0a0884b0206 0x209c43487f900e2) (w 0x19c433d8cf5016a 0x98c05b85351a9e 0x14fc0ca8582816b 0x111c22b87d31576))) (q (q (w 0xea431587ed17c2 0x206c42d885d10a2 0x2dc29a801d016a 0x283446a85c2816b) (w 0xea4352883f0397 0x216c42e88510c2e 0x7405a86d11036 0x13cc56340b5816e)) (q (w 0x252c412426381f2 0x1b24877428f9052 0xda641d888f1c9e 0x64422384f30afd) (w 0x2aec6b087f70a7e 0x1a841b4861718ba 0xea414784830a6a 0xda605b801d016a)))))) (q (q (q (q (q (w 0x6a45b5834f01cd 0x20c443382911302 0x741b4881d10d6 0x3e484540e7816a) (w 0x1c41bb878886d3 0x21341b487fb1c8e 0xea4147888f1d9a 0x90478f87f686d3)) (q (w 0x39c44248b4521c6 0x185c62e84311522 0xa3c1b4829106a6 0x2d400e86a10752) (w 0x2c9a073c0e7016e 0x252c2df8e71069e 0x162c30b81890be6 0x20744358867051f))) (q (q (w 0x39e05a801d01ce 0xd4c1b4d0f103c1 0x170c738803b06aa 0x20a42188617141a) (w 0x6c7a443778752 0x1e24504820f03b6 0x3412241ce4700e2 0x91482245cd81ee)) (q (w 0x39c41fe8b450e36 0x185c54884831ab6 0xddc40982910862 0x164c00380730d42) (w 0xd9c05f820e86ef 0x1e1c122824108b6 0x35847ae8749168a 0x185c1488e711522)))) (q (q (q (w 0xddc40e886b017f 0x1c35080e70b26 0x2d640880b5003a 0x1d6434b83151e41) (w 0x289473885f3164e 0x185c0c4894b161a 0x83a073cb6b0b16 0x1d2412087871eca)) (q (w 0x2a443218f5d168a 0x281a18ac6171ce2 0xdde42e87fb0da2 0x120e42c8a070fed) (w 0x379c3f68263105d 0x13c429a8483125e 0xc3c70c882e84c7 0x39c441f8b2721c6))) (q (q (w 0x17cc4a58b0d144a 0x1fb442c86170312 0x98e1bb82630da2 0x204c407828f0ffd) (w 0x2d405b87ff04c6 0x40bc2024263803a 0x2bc69686428907 0x132c21c40af8c2e)) (q (w 0x289405782050282 0x1ffc30b894b161a 0x204c05a84f10a6a 0x2be00e80b704c6) (w 0xc5455181971641 0x1a8440980af10b2 0x1ffc05a83d3000e 0x7405b82630a6a))))) (q (q (q (q (w 0x21740738858815f 0x1ffc00e80af0da2 0x11c1f740af816e 0x7440940e787f2) (w 0x1ffc057828f04c7 0x1a840578263017e 0x1ffc05a83d3000e 0x14fc1538438815f)) (q (w 0x185c31e84470afa 0x19ec27886bb0bde 0x2fe40985351996 0x2fc131c6d11009) (w 0x1b041288f3c817f 0xb6c54885ef0b62 0x1b02128c2910722 0x101430690a51f8a))) (q (q (w 0x1fc6e383f1077a 0x42dc75e8d45001e 0x19fc33d84f10722 0xa3e29a8ccb093a) (w 0xa3c3f48ca71475 0x350c409829104a2 0x332c33f867b0722 0xc32128c0bf0a6a)) (q (w 0xa4418a428f8266 0x164c05f82511026 0x1a843ff80b7015e 0x2d41e9801d000e) (w 0x16643f6401d9022 0x2d60cb8e1e815f 0x228205fc53504d9 0x2132128ce4f0d92)))) (q (q (q (w 0x2da136c84118ba 0x1b1c81a43158b32 0x201418a801c8873 0x18b60e78a568c57) (w 0x942326c3530c55 0x19662c583a90d46 0x1f9205fc6cd017d 0x55232ec0b716e6)) (q (w 0x2464372ca49217a 0x1d160c887038246 0x2a42136c4f304da 0x378c70d8e8f0472) (w 0x2dac5128e710762 0x162c42686171296 0xd541368f010e97 0x2122136c1ff069e))) (q (q (w 0x9b6279826d0e8a 0x3a3c70d81af0fd1 0x7fc1a783550e0e 0x289473883b10fd6) (w 0x185c2c5894b16d6 0x378c1468a908e0f 0x289473883b11d1e 0xd3c30b894b16d6)) (q (w 0x1c1c3fd474586aa 0x193432e826d0fee 0x9b605b862b003a 0x1b2c1d886671e05) (w 0xd541a78a25118e 0x134c5cd84cc8c9b 0xa1c747465d8b76 0x1b2451288c70762))))))) (q (q (q (q (q (q (w 0x1012383c355069e 0x370a3acc46308de 0x133c45784931d6e 0x41c37484188eb7) (w 0x19742e083b10eb6 0xd3c2c583530c9a 0x192c0b7441986aa 0xd4c38384190002)) (q (w 0x2eb479444198b16 0x94672382510cb2 0x210450d88f51669 0x9440338b1a8c97) (w 0x395432542518752 0x7fc12880bf1062 0x7fc20c85350d9a 0x9b41a9801d016e))) (q (q (w 0x134a05fc80f0c56 0x3972085c10b0762 0x7fc20c43b18926 0x3c07987a68833) (w 0x20ec4358a1b1586 0x9443a587451112 0x7fc003834f06aa 0x74407841906a6)) (q (w 0x2fe13680bf0c56 0x94629a8c391139 0x170a136c5e101a1 0x185c20cca0d05fa) (w 0xcd436788890c57 0x78e2ef81e2866b 0x22240e5c6170395 0x1c43283a903c6)))) (q (q (q (w 0x78c19a884683c7 0x1fd413688650752 0x2fc00e800710ae 0xcd6815825083c7) (w 0x2142325c93b10b9 0x18ac325464d9276 0xcd4136864d0752 0x18ae003801d017e)) (q (w 0x13c420c83a90fdd 0x1fec36886171bce 0x78c19a862b0fda 0x18ae003801d017e) (w 0x37222f4c6d10bd1 0x20fc30b85c3039e 0x19341d485e910ba 0x7405f833504da))) (q (q (w 0x78c31580af000e 0x1b3412840af803a 0x111c146864283c7 0x14fc01d857f1d1e) (w 0x185c55d8a0d0b86 0xea41aa834f109a 0x6d452490bc84a3 0x94448c84f30246)) (q (w 0x2102128c4f303fe 0x64427982510e06 0x2bc136853506a6 0x7405f80b703c6) (w 0x170c01d836884a3 0x39c41d48431141a 0x3f2136c3550c2e 0x350c33f849d2182))))) (q (q (q (q (w 0x14d427885e11996 0xcd413687ee866b 0x78c12887fb06a6 0x740ff80af016e) (w 0x2a4a057c2db017e 0x53c07c885706a6 0x2bc2c987f5106a 0xcd6003801d017e)) (q (w 0x7322f4c6d112d5 0x369a0e6cccb0cfe 0x1fb41a987eb02c2 0x14d412887e90bd2) (w 0x2fc00e80af066a 0x22843648a0c815f 0x21720b0c3a9021a 0x9941b442518b32))) (q (q (w 0x10c47cf8e710b86 0xea40b082510c2e 0x94605b81e303fe 0xcd677f81c10399) (w 0x178479390930905 0x21ac368819709e2 0x120e0f1853510ba 0x37942dc84c70871)) (q (w 0xbfc24186170832 0x2dc128810d0582 0x3c0f6828e8873 0x19d4341849d0382) (w 0x214441f8ccb039a 0x14d412884390b32 0x1b242694439816e 0x732241c10d141a)))) (q (q (q (w 0x131e4178851037e 0x131c2f483351061 0x14d409d843904a2 0x7405f80af016e) (w 0xcd61618ec084a3 0xb843d6835f1869 0x2a4221cc3350dce 0xa36146832d0d8a)) (q (w 0xda42df866b0872 0x2d145e544398c2e 0xebc21c84c7844e 0xda221cc6171ce2) (w 0x16f47f8854d06aa 0x39c421c862b8b86 0xd4c40986171f3e 0x78c2c981ff0d42))) (q (q (w 0x94400e80bf016e 0x11ec12b4439815e 0x201a23dc8310f9e 0x5f423d81bf039a) (w 0x50409f83a300ae 0xda47c641cd941a 0x39c41d784cb098e 0x39c40e6862b0c2e)) (q (w 0x204c30b826d1f3e 0x7fc350843906a6 0x2dc0f185350b26 0x2bc128801d017e) (w 0x5da057c811003b 0x73c2e784450882 0xb4c16882ff02ce 0x2fe33b82bf0d02)))))) (q (q (q (q (q (w 0x1a0c1bd8b4705e1 0x1b0446484c30bde 0x1c17c41cd81f2 0x383a0f1c0b7015e) (w 0x94633f86750bb6 0x2b8445c8a6702a5 0x29343e981910886 0x214428383770bda)) (q (w 0x19fc33a813b015e 0x13cc07c8c6d06f6 0x33d433d8d4f1036 0x9b605b81e30a6a) (w 0x9b41c58b590f4d 0x2bc42c81cd12e2 0x19d427980f918da 0x19ec6a7849b0cfe))) (q (q (w 0x2dc0f1853519ea 0xbe65b980b684db 0x5c2136c35304d9 0x3ac05884431172) (w 0xcfc4b887d10322 0x212442081cd149a 0xbe4136884d1032 0x19d487180af098a)) (q (w 0x14d467a867f0cf6 0x78c07c8c6d06f6 0xbc20e6c0b709e6 0x25c2136c6c115ee) (w 0x9b613687a716b2 0x126c0e6838b16e6 0x19d433d86830cfe 0x13cc07c8cf518da)))) (q (q (q (w 0x2dc0f18535015e 0x394a17cc7e5039b 0xda60e687e51362 0x293a1bbccb720ad) (w 0x200c6ee8439859e 0x14d405786cd06d2 0x13021b4c0b703c6 0x95433d86111c82)) (q (w 0xd0c39f8d4f0d86 0x110640285350da2 0x78c29a85e71009 0x27b41074443816e) (w 0x3b1c403447b80e2 0x190413481e4898f 0x282437486ed0e5a 0x204c148843117ee))) (q (q (w 0x1c40a08107101e 0x1ffc26388071f4a 0x16d41b484430fca 0x9b20f2c1cd015e) (w 0x1a0c33f849b0716 0x2aac63686750cf6 0x2d0a136c4f10a6a 0x2fea1b4c6cd09e2)) (q (w 0xda40a280571566 0x1b3470f817b05f2 0x13c40f18535015e 0xa3a17cc0b703ca) (w 0x1543e5428f83ee 0x1ac0818bfb1006 0x1f2a02ac145027e 0x5f45fd880300f6))))) (q (q (q (q (w 0x9b41a987ff00aa 0x78c05782f90fca 0x110c05b81e5039a 0x3c0c88c9880ab) (w 0x35b46028c6d0732 0x2dc27980f900f7 0xc420e6c05503c6 0x1c0e687ed2076)) (q (w 0x1e02a81e3016e 0x2620e6c2331bb9 0x3a840ce8e9d008e 0x201418882b71fce) (w 0x1b3472a81cd136e 0x2dc29a80af0bb2 0x1c09d805503c6 0x2dc0f18441039b))) (q (q (w 0x1cbc83186ec83cb 0x19c51c86c90c82 0x43421881411dd2 0xbe618a80548467) (w 0x20fc188c13320d1 0x214442e800f0466 0x79407980fb05f2 0x2bc2da8007039a)) (q (w 0x1e02a81ff03c6 0x176c366847906d5 0x11846d78940839b 0x7c404085c907ee) (w 0x3ec00781e58786 0x13c40e6826d01e6 0x14d405780070bb6 0x1e02a81e3016e)))) (q (q (q (w 0x37741b584671b65 0x1b3429a8e550bb2 0x78c05b80af098a 0xd4c003426d80aa) (w 0x1ee279807a800f 0x1a8403d8adb0fd5 0x1c02a81e3016e 0x3ec22e87ea80f7)) (q (w 0x1c03d80f901e6 0x1ee02a81e3015e 0x26dc40186891e09 0x200a17cc347067e) (w 0x2bc00382f91762 0x201a003c05503c6 0x8ce2da88130466 0x8cc5fd83111005))) (q (q (w 0x2bc136807b000e 0x1e02a81ff03c6 0x13c455582510f4d 0x3c0e681e480f7) (w 0x14d403d80f301f6 0x15400384f10bb6 0x1e05b80af03c6 0x19f43418d0d0d81)) (q (w 0x1561a190df05e6 0x1ee36085a905e1 0x25c45eb85a90d81 0xe6c007840503ea) (w 0x1a0c24e849b072e 0x15463686750cf6 0x1a8427980f919ea 0x15616d85350b1e))))))))) (q (q (q (q (q (q (q (q (w 0x73640d8ec70fd9 0x1b0c306860f17a9 0x14d40e686d10686 0x1c05b81e300aa) (w 0x14fc0bb41cd815e 0x130424480eb099e 0x50c007817b0736 0x415c081812d0266)) (q (w 0x1c434482cf0162 0xcfc4b8881b107e 0x163c2628e350686 0x1c02a8fad0a6a) (w 0xb6c0e686a1015e 0x16c20f2c0b703c6 0x98c0f242338736 0xb3c65e41e5816e))) (q (q (w 0x8d2128c8190d12 0x1a64306860f16ee 0x353c36186710d36 0x3bd2131c58f0686) (w 0x504081905712e2 0x1fb441f8071059e 0xa3a128c25104c6 0x3c131c689059e)) (q (w 0x944368883f04db 0x14d40f280f301f6 0x1c05b81e300aa 0x2cd202ac1cd015e) (w 0x183c007840503ea 0x1a6407980fb0c1a 0x353c71a86c30ce2 0x15442886d10686)))) (q (q (q (w 0x2bc003858f03c6 0x25c202ac0b70a6a 0x3a1403d800f03ea 0x1a0c24e849b0736) (w 0x33d463686750cf6 0x14d42c784f301f2 0x180480c909480f7 0x7362c7889d0ba2)) (q (w 0x5da0f2c35300a9 0x294c260853f01d6 0x4cc00780110736 0x2c482b8103025a) (w 0x1a24167836702f6 0x1fec3f582910862 0x1ec3ff858f098a 0x2dc29a81cd03c6))) (q (q (w 0x2c602a80af000e 0xb3c82b81030281 0x1ffc05880711006 0xcfc19281e5015e) (w 0x8ca058c1e312e2 0xb3c1bb40eb838e 0x310c00741779032 0x1a2416789e9039b)) (q (w 0x1adc35980eb1006 0x78c2c789710162 0x2c60f280af000e 0x32dc4f48a7f001d) (w 0x1a2416782350d36 0x1c2c7881902ee 0x3640e64177815e 0x97485987290dc2))))) (q (q (q (q (w 0x2bfa0e6c7eb0b6a 0x1a6c36085ef0b4e 0x17c0e781cd046a 0xb3c107820900d2) (w 0x1fec3f582910d12 0x14d46c480af0b1e 0x70c0e38177033e 0x5dc23d81e3000e)) (q (w 0xbcc0cf81c3038e 0x14d40f280b11b12 0x2dc02a81e300f6 0x200a02ac0af000e) (w 0x78c05789710872 0x3cc13687ea8163 0x1ec02a81e501f6 0x2dc00380af03c6))) (q (q (w 0x200c0fb88b280f7 0x5040bd810317f6 0x1ec3ff80711716 0x131402a81e50162) (w 0x1c05b81e30a6a 0x87a02ac807015e 0x8d453388a704de 0xb4c168800f136e)) (q (w 0x17a4402407b8cee 0x2dc02a81e30a6a 0x369c4f740b1800e 0x1c02a81e30162) (w 0x27bc344868482ef 0x6fc03d85ad0d6a 0x1ee2c785d50916 0x12cc03d904b13dd)))) (q (q (q (w 0x17547ec8efb02ee 0x2bc003805503c6 0xf0c1f740558162 0x42dc079800f1b8e) (w 0x2dc29a84f1153a 0x24430781e3038e 0x3f841c885d30b56 0x2bc003858f00aa)) (q (w 0x1560ca8d86800f 0x1f2a03dc183182d 0x3c8c18140918306 0x2c607d8a86815f) (w 0x136205bc5250d59 0x27ea0bbc49909ca 0x128463c41cd8306 0x7963148aae83c7))) (q (q (w 0x138a0facc2d001d 0x258425442338912 0x11bc31a824884a3 0x3db2136c22f07fe) (w 0x17bc626428f83a2 0x154c296857e85f3 0x130c2e684ba8623 0xcfe2ac90b8862b)) (q (w 0x21e444887bd10d9 0x19a426643699116 0x18fa1b5cc490842 0x1c40443778be2) (w 0x22021e1c0730733 0x3f5c6a5443992ba 0x136c1f283e91aea 0x10e43ec43e59a7a)))))) (q (q (q (q (q (w 0x11e456283e510aa 0x15f40ca817b0786 0xd240b48163064a 0x9642c0819702ca) (w 0x1a6429786bf0d76 0x3c8c13b82348693 0x100c6ba84db0d0e 0x121432986491016)) (q (w 0x5940b4816b0692 0x6541e184010806 0x1afc12c857d0b02 0x5a634c852f0d76) (w 0xf0c0b489371015 0x214c003885482d3 0x50c60d83e082d7 0x19c1608f4e84b3))) (q (q (w 0x4fc0a282e1006a 0xd261cc880a84ef 0x5a41a484e51011 0x5a4276880a87cb) (w 0x202a1f4c3e500e6 0xd40a2443980e6 0x110e21c83e48883 0x1f4a151c1970545)) (q (w 0x111c22b8583032a 0x21444c5885d07ba 0x2be2151c6090546 0xc941a2882f1316) (w 0xf72151c2a30d86 0x15657c87cf00aa 0x41e402a837d101d 0x1fa47a587f680ab)))) (q (q (q (w 0x1561d1880700aa 0x2f2c4e5844b0e11 0x11761938813101e 0x11ee4d38cd7106d) (w 0x182423d845d100d 0x15419286c30bde 0x14bc20085010546 0x138c1d1816909d6)) (q (w 0xf94345849f026e 0x39ea02ac23707d2 0x416411a805518de 0x59429786990802) (w 0x3c5202ac443126e 0x202a0b2c66d058a 0xc2c151c073026e 0x65c54a43e987ca))) (q (q (w 0xa8c35f83e91d6a 0x1a6429783e500aa 0x154345880a80ab 0x1b442a883e500e6) (w 0xa8e2a983e480ab 0xa8a02ac0551015 0x156368805500e6 0xc0c33880e114b1)) (q (w 0x401415e899d060a 0xd0c36881c306e2 0x2f4c5ec802b059e 0x3a647ea42a399a6) (w 0x15dc29a857310de 0x1b441518abd0bce 0x4c418342a38732 0x202c15ec2d70d16))))) (q (q (q (q (w 0x4dc54743e58732 0x21cc419806b0352 0x21bc3f887d7103e 0xfa666982a30732) (w 0x139477e80fd1555 0xf941f4880b0932 0x1ac2151c2a30732 0x3bf46a885551d32)) (q (w 0x202c345849909ca 0xa8c40486d100aa 0x2ab2151c5990732 0x10e41514399924e) (w 0xf960d4899e8547 0x1b0c25585ef12fd 0xfa61be8af9064a 0x4dc0ba88bf060d))) (q (q (w 0x1a2c02a8557032e 0x155462c40558546 0x3fac55642a389d6 0x1540cd86d106e6) (w 0x136433f85ce80ab 0x398478d44018d0e 0x14bc0cd86d10b0a 0x1012221c4ed0a6e)) (q (w 0x14bc29b84430aaa 0x11762ab85808887 0x1b44276819b0886 0x11ee2aa8d148887) (w 0x5a2242ca750809 0x13ac20281698aa2 0x2cdc270448b8da2 0xca473b44b38546)))) (q (q (q (w 0x1a2c5a744c78662 0x1a6c19e8da48a03 0x15ce199905c8a0f 0x15de0e38a7113c1) (w 0x133a2bec5ef0d5d 0x1cd4282877f183e 0xd5c30e826b1db2 0x17d434788e3142e)) (q (w 0x15342818dba8b33 0xff22ccc5f50b32 0x5457945a78a42 0x51425684a9006a) (w 0xe42e045a9827e 0x17365d68143006e 0x173e42280731085 0x279a2f3c07310a9))) (q (q (w 0x1edc2ff45e988ae 0x23e417646118e76 0x2aea315c2db064a 0xb5460a46418a8e) (w 0x12442a588988c97 0x199c17c85b28c9b 0xcbc17282e1033e 0x1cc003887085f3)) (q (w 0x19764e388f68cb3 0xe7a34dc6011965 0x1e7c2a7439f9d0a 0x1abe1978cae8a9f) (w 0x170a358c4250e11 0x12a20efc1df075a 0x1d5419b46b3891e 0x5e235dce310d6b))))))) (q (q (q (q (q (q (w 0x315c50646ed887e 0x272425447038c2e 0x4fc79c81448e0f 0x1cfe5d182968e5b) (w 0x1d162df8c3d0b79 0x28f23a5c521184d 0x14b42c0475b832e 0x26123cbc5510f0f)) (q (w 0xdc0a0479f8bde 0x13b409289328f4f 0x171413986328f77 0x1a3c4f145c58b96) (w 0x1df43b987448f9b 0x1f562f887a48f9f 0x130628e8bfb0981 0x15aa3f3c6171c99))) (q (q (w 0x1fee22987e98a82 0x205e2ac81910165 0x2a1a40ec66509a1 0x127418f4825859e) (w 0x38444b748278dde 0x3eac30e88e29053 0x20be07b84be905b 0x20e0418077001d)) (q (w 0x792253cf9d094d 0xbc85f41e5878a 0x343c1c88d049063 0x20d63338a409067) (w 0x137c287843b1d09 0x20de3438499071e 0x101241cc071167d 0xec0a1483b8ab6)))) (q (q (q (w 0x1c412c483d80ba 0xf1450c489d8a7e 0x314441848a18d0e 0x22c62998dec914f) (w 0x28fc45887970809 0x91411e83668f2f 0x22fe02e89d49167 0x30c2460c58f0f8d)) (q (w 0xcac14748c9893a 0x235660a86d4919f 0x35d246bc44b1ef5 0x156c74248e98aa2) (w 0x20be1c9882e91d7 0xf22479c37b1c65 0x168433781ab0926 0x127407984bc8793))) (q (q (w 0x23de1a18d5c91eb 0x241e11d823905c9 0x242601580e5001d 0x37da489c5571d4d) (w 0x47c26f49198c16 0x24ae1cb8d1e923b 0x1d246078695142d 0x1f3a499c7710ee6)) (q (w 0x2ebc26f47cf979a 0x126469b8bb50ab6 0x2d941c74937826e 0x24ee00480fc871f) (w 0x33523cbc4e50f2d 0x192c1b849418796 0x253e1498edc8c97 0x25761ab83591699))))) (q (q (q (q (w 0x40124b0c2890c89 0x1a124b3c2a5155a 0x38407284dd0a2a 0x20dc074868481cb) (w 0x39425e84bf0a22 0x3962c786870932 0x3ff2074c68703c9 0x2c07241e58c06)) (q (w 0x39613c865a8017 0x145609b868b09c5 0x1a16033805d1335 0x14f241bc68b1901) (w 0x118429e49698812 0x5ca230c409080a 0xd4c4ae496b814e 0x25be3028ffc92bb))) (q (q (w 0x3112238c76708e1 0x191c35f498b978a 0x19fc67f867b0d82 0x19ee36789668c8f) (w 0x16f235fc12512ad 0x122433484d90746 0x174c13985ca92cf 0x18cc34383bf0b1e)) (q (w 0x22c63142738c62 0x1f3e5ab87ce8c63 0x3a2157c2af0ec5 0x109c1ee40e98ba2) (w 0x26562a484490d96 0xeda466c0771199 0xede1ee83e30072 0x265e2a484490ad5)))) (q (q (q (w 0xc3c35483d711c5 0x2bca1ebc68f116a 0x340a4cec013132a 0x6041eb49a78796) (w 0xb5c09883089363 0xef412b43098d16 0xc3c70042578102 0x2ac24dbc68f0452)) (q (w 0x14cc20240f781ee 0x26c64d8856c9393 0xc3c384833106b5 0x1de43af88e304d6) (w 0x24ee006893a93ab 0x146e25d8ef90a35 0xf1a4f1c17f1a61 0x1bc0c243c7826a))) (q (q (w 0x27ee0c78e1693db 0xa601484130739 0xdf42f8897f1d61 0x25fe09288c48827) (w 0x31da1b5c41f06d5 0xfae68b84df07d6 0x107e248849320e1 0x106a503c8ff0289)) (q (w 0x9ac4d54027804e 0x152c73885a3061e 0x541c2441b8d1e 0x133433486a29357) (w 0xda444b46a389a6 0x71c4f0800e86d3 0xf2c3b74a0d801e 0xc24007476f8d12)))))) (q (q (q (q (q (w 0x4e40fb89509433 0x70c1a382f0945f 0x28e61678b9e868f 0x146451c83470d3d) (w 0x3cc16786ef104e 0x4b42c7868913d2 0x3c07d8824868f 0x1ffa131c34704c6)) (q (w 0x10e440443478baa 0x2a2c13181370a33 0x70e0e1902084c7 0x16aa2eac7a91009) (w 0x24ec25f469f9d0a 0xe444b746ef8936 0x209e0c88310904b 0xe2c4b7c46f07f1))) (q (q (w 0xce618783388717 0x22dc83749e98d5a 0x67423d48b7876a 0x28e60cb8c6888f7) (w 0x15b42b785211cfd 0x28fe83782fe9477 0x28b2528c8e908e9 0x226636488990922)) (q (w 0xe041ee4a5386ae 0x1de421884230bf6 0x108c166899a8703 0x124424987090702) (w 0x1edc47184d3099a 0x1ce439d87351cee 0xe0613588e2859b 0x3e0a00ec5b50039)))) (q (q (q (w 0x6544564a578aae 0x157e0c7855e915b 0x23b22bbc0fb0aed 0x128448e48ed89e2) (w 0x29663678fdc923b 0x268a52fc6cf2019 0xfc45b49a39a8a 0x270e33889c2916f)) (q (w 0x129a3d9c1230f65 0x100c05f44a786fa 0x17a60ff85e8817f 0xc8a0f2c38d03c9) (w 0x3ed4337415d82ba 0x1f047f185a28647 0x9044ba4a759fe6 0x261253cc3331e4a))) (q (q (w 0x1d1c3c98ed90a4e 0x29fe1178a8494fb 0x140e34885030d59 0x214a348c07310e5) (w 0xe542d745e78bce 0x4a40074a858ba6 0x163c2e988dc9513 0x3d417948dd8d0e)) (q (w 0x180455c8a609527 0x1b346684a618d9e 0x5640238912952b 0x1eec27681911492) (w 0x1c43a4913824a 0x1a2c4254a9b80e6 0x2a8666e854e953b 0x238a54dca9b10fd))))) (q (q (q (q (w 0x2052210c4230842 0x207a00ec809003a 0x170a211c82b000e 0xf7a40fc26504d6) (w 0x154c3c3482b8712 0x160420485848f0f 0x251e4a38d7a9547 0x2a9e24d852d1995)) (q (w 0x3792555c17f0fc5 0x43424185470b76 0x2abe2778c2a8907 0x3dc235fc4ef0d7d) (w 0x2d12558c10d0a8e 0x1a0c51a4ab39f7a 0x14b467a4a3581ee 0x846f54ab98936))) (q (q (w 0x36a207bc0f901ee 0x2af616780f501de 0x12a4246848f0f29 0x155c69f4ac5895a) (w 0x35fa563c4ed02b2 0x2542568c12909de 0x155c1c74ad7859e 0x2b44735800e95b7)) (q (w 0x2b762778ad198ce 0x2e32570caf31d61 0x17741d04ae38a46 0x2ba62468dba8743) (w 0x101e09f84070289 0x1d6a57bc2851851 0x1d6e369847909d6 0x2bf62fb8f071e49)))) (q (q (q (w 0x256257fc5470701 0x1d1c57749598332 0x101c3b689aa95df 0x14744c24407828a) (w 0xf561ea84cc9603 0x257a581c3a517d9 0x2c3633f8d050042 0x3c5a587c4490add)) (q (w 0x2c6e3db83fd0bf6 0x2612459c8b31e49 0x2d24f4c68f13d2 0x15546eb40b58da6) (w 0x14743cf4b21878a 0xaec23e8a828f3f 0x25862fa89608577 0x120c6d54a839b76))) (q (q (w 0x25fe277897e8907 0x15aa592c5431db1 0x2c0a593c44d0a8a 0x134c081815100ae) (w 0xe8c1194b33874a 0x7f2119c9cb1d62 0x19c1f149cb808a 0x2cde0848bee966b)) (q (w 0x1cfa200c1cf0801 0x2cfe31e8643047a 0x1bb609286ed1cad 0x271a5a0c43f1e6d) (w 0x10d40594a6d94da 0x354066840d0902 0x3052066c0a700ee 0xadc1a1867b144e)))))))) (q (q (q (q (q (q (q (w 0xfd42058e60881b 0x2002205c5e111b6 0x38144004435938e 0x236e23c8ad88903) (w 0x340256cc3431001 0x1c40a4b438a5a 0x2d360828c46968f 0x32b22d0c4070b41)) (q (w 0x24f25a7c58f0ba2 0x19d4185493d8d9a 0x1a46003869096ab 0x16725acccbf1b75) (w 0x269c007459d88a6 0x22964528a1696bf 0x28d25b2c129134d 0x363a0a4c14b0292))) (q (q (w 0x339c0074a35859e 0x2dce03f8c8e96d7 0x10341bc4b75992a 0x2c2c6074b778686) (w 0x42474588e496ff 0x2e0e71f8357020a 0x2c2a5cdcd3d001d 0xcac5b04b9d940e)) (q (w 0x138c2448ebe96c3 0xc3c1328f6e973f 0x166c6204ba385fe 0x23944df84ad0036) (w 0x238609288e09763 0xb0417f826512d9 0x2ed609784e092db 0x32525e3c3bd07dd)))) (q (q (q (w 0xbcc0de89fb0abe 0x13bc0c78ad08abf 0x3bc08f8f9893f7 0x24de2738936823f) (w 0xfc2568c2c51dd9 0x14025e4c053008a 0x192c7df4b919722 0xac615889188c97)) (q (w 0x29ea5e9c75b0a31 0x2d25eac801032e 0x40225e9cbd30a66 0xdec6b54bd98776) (w 0x13c43698c5a97b7 0x114021830297bb 0x10140cb8bdc97c7 0x14b405a4bdd8a32))) (q (q (w 0x2d6409851917ba 0x2d25eec8e90809 0x204c5e988130eb6 0x123406240b5900e) (w 0x9140d484a917a7 0x1a3c4df86ad133e 0x2fbe5a8880097db 0x1372604cf750e11)) (q (w 0x9041724c0d9e6a 0x202a60bc3331e4a 0xf5a60dc54716a2 0x306c4d84c1f86ba) (w 0x2ecc3e54c1b9002 0x2fda613ca27198e 0x2bbc3a0817f0536 0x3d1c1e48779080e))))) (q (q (q (q (w 0x20445e0858b0216 0x271c3558a4f0bee 0xec457f8c27064a 0xd7440587ff101e) (w 0x149434782cf05ea 0x20045a88c1b0a42 0x197409689268537 0x20246f08bfb001e)) (q (w 0xd6a1e4c2cf1586 0x1de43af87b5136e 0x202c4088aff1e8e 0xd7414d859304c6) (w 0x2d44290868f05ea 0x200460d85250792 0xf262a3880a8537 0x20544008b510536))) (q (q (w 0x101e29288088537 0x101a32ecdd31169 0x63c28e85251a66 0xf2440387e5183e) (w 0x22d21e4c80116a2 0xf2440a4741880e 0xa6e05a880d0536 0x1b3c1a1840d06e1)) (q (w 0xa6e40988010536 0x21ea1a1c01f001d 0x2ecc3ec43c98cb2 0x1682206c8210fe6) (w 0x1f5c2c581a902fe 0x1cc34884230fe2 0x2a6c1e4840d000e 0x1a2c49b440d8d42)))) (q (q (q (w 0x1d7e60582348b43 0x2dec206868b0c95 0x1b3c487829b016a 0xb2c409880714b2) (w 0x1b3c6f7440d9026 0x181c289853a8c97 0x202c36785a10d7a 0x192c05089d914be)) (q (w 0x14ee367875f05b6 0x270c67d82b10809 0x1a2429d86790d32 0xa6c05a840d0bae) (w 0xac640988070d9e 0x1b3c15882a506e1 0x38643ff42b19026 0x21f2206c325101e))) (q (q (w 0x1034158453b8d22 0xf0c405440d8536 0x40643408bdf0c0f 0x10342ee86011b7a) (w 0x1b3c14d82db100e 0x204c1588aad068a 0x3a740408c9a881b 0x178c1cc81e71fce)) (q (w 0x2ab419e82a5081a 0xa9640988070562 0x41f2158cd4d0809 0x313219ec35518ca) (w 0x2c8c58943998cce 0x192e09a89a6881b 0xb82348c3310e75 0x29442bf43998732)))))) (q (q (q (q (q (w 0x201234cc557026e 0x21423afc80f19c6 0x243e42c88531312 0x203a49bcbc316bd) (w 0x7dc49a49a79312 0x200249ac937001e 0x17c44bc40a98152 0x251e23c8946926f)) (q (w 0xb3241ec83d1655 0x1722166c9dd074a 0x28fa1d2c629078a 0x3cc17846298206) (w 0x150484e497985a6 0x4441d584d2936f 0xeae4fb8c088223 0x2cba467c333119d))) (q (q (w 0x63446649c3824a 0x271e5338a8c919b 0x6346488c892071 0x33c12680a293b3) (w 0xd043f040cf81aa 0xd062a08f3e849b 0x3d6a2a0c61d1db1 0x395c2c34a599776)) (q (w 0x11ee0ce847b08ea 0x5ec0a2806d0139 0x1aaa2c3c36f06ba 0x21f2362c3330d8a) (w 0x20d41704a5f8aae 0x128409784dc906b 0x2bbe1c98c12951b 0x12ea589c24f1d55)))) (q (q (q (w 0x2b341e84b2f9d0a 0x2d466748800959b 0x20025afc1251a0d 0x2bb440044c18982) (w 0x2f06033814095db 0x30261dc84ef1385 0x2752605cb6309b5 0x15242b54c139b76)) (q (w 0xd6453e4c1b8842 0x39c447183570a9a 0xee61dc8d6e983f 0x309e30f82610c85) (w 0x108a459c8b31f0d 0xe4418a442380e6 0x11cc49e431589ea 0x30a67428ffc927b))) (q (q (w 0x2002587c545161d 0x414417042d385a6 0x30ae1b3826117ea 0x1b12618c5210ad9) (w 0x90454846c58cda 0x30de2298960986b 0x134261cc70914fa 0x207c20f832301b6)) (q (w 0xddc1ec83db1336 0x187c1308c270efa 0x1a402f84310d1e 0x1dfa20fc4311872) (w 0xd6c33790330be2 0x1ba4087875d01b6 0x258439c8735045a 0x2aec1c084cf07b2))))) (q (q (q (q (w 0x107c248854b099a 0x43e034805f0d1e 0x200220fc12917f1 0xbac40041b7836e) (w 0xbbe177880085d7 0x2002185c30b1001 0xcec40042ed85da 0x3e607c88008677)) (q (w 0x2002178c2f11001 0xb6c07e42f385e6 0x40616d810081fb 0x2002077c0ef1001) (w 0x3d440040f381e6 0x3ee07d880081eb 0x20020dec1bd1001 0xb4440042cf859e))) (q (q (w 0x6fe0df880085a3 0x7220e3c1c71001 0xba440041c985b6 0x1d764da880085d3) (w 0x20024daca5d1001 0x29cc4004a5d94d2 0x2846508880094d3 0x20024e7c9cf1001)) (q (w 0x2a1c400497192e2 0x29be537880094e7 0x2002538ca711001 0x1f0c4004a27944e) (w 0x2a1e5c488008f87 0x200255dcc051001 0x2f4440048bb9176 0x2f465fd88009713)))) (q (q (q (w 0x20025fdcc231001 0x319c4004a0f941e 0x30866108800980b 0x2002611cd451001) (w 0x333c4004c3999da 0x310e67a8800987b 0x2002622cde91001 0x363c4004c519b5a)) (q (w 0x31666b3880098af 0x200262dc2db1a09 0x369c4004c25984a 0x31a66cc880098cf) (w 0x200248bc9171001 0x39ac400414f829e 0x142e285880098d7 0x2002636c2db1cbd))) (q (q (w 0x3c744004a1b9436 0x2a2e545880098ef 0x200263ccca11001 0x29ec4004c7d9fb2) (w 0x23ee47d880094f7 0x3f4248dc91b1001 0x42244004c8185b6 0x323e7ed88009913)) (q (w 0x20024d1c9a31001 0x2fc40047998f32 0x2b5656a8800817f 0x2002075c0eb1001) (w 0x15dc400462b8c56 0x28616d80a08aef 0x2002648c2db21cd 0x23d44004c95a1be))))))) (q (q (q (q (w 0x23de47b880091eb 0x2002464c8c91001 0x28e4400490d921a 0x283650688009473) (w 0x9a64dccad1001 0xb6c377402785b6 0x24ee16d893a8ddf 0x2002058c0b11001)) (q (w 0x98c40041c38386 0x2ae655c880084c7 0x2c3256bcad71001 0x37ac4004b0d85b6) (w 0x2a4e5498800993f 0x200255ecabd1001 0x28d440040f781ee 0x157e2af8800946b))) (q (q (w 0x200256ecadd1001 0x27ec4004b7796ee 0x29b6536880093f7 0x20025aacb551001) (w 0x524400497992f2 0x20ce16d88328293 0x200208fc11f1001 0x27644004b4f969e)) (q (w 0xb6e16d83149003 0x5600a80131399 0x1b4c48183a107ed 0x3d5218ac19b08f2) (w 0x163c54243a18212 0x2e5c2c785d31902 0x162c30b87449207 0x3c5c51b83aa8e8b)))) (q (q (w 0x276634785f11d5e 0x2a162108fcd07c1 0xb925cbcb0b0281 0x18dc2f44c819a8e) (w 0x83452183e08bd3 0x32860d082e49487 0xb0417f83591e75 0x328e0d381a106ae)) (q (w 0x3dcc18782611eed 0x238c7928eaf0c7e 0x13ac6004ca78d1e 0x139424c8b2e9803) (w 0x283433f8d0e965f 0xfbc1fc804717a2 0xca99192 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16980287575),(5,69823915677937673894011027),(10,46732801024005),(14,68176633847892),(19,4787215711312213236697871265628213),(20,116561655931021),(36,35737819324449),(42,139103321989303),(57,712789),(61,436900845800923153),(65,84122438606985),(67,7969916788280344584325),(72,79171347292193),(78,10805051408),(80,1139537709519003701),(82,5476443726140886613743508215889926),(84,8412152194057900466201),(87,8486430125394151006358),(88,1031441424602669108),(89,999912927468396679),(90,123708011053128),(91,563017030140862524),(92,67102983830884593691656326),(95,571990867366727629550089830422),(97,74357202849376718119764033),(98,4132561619851944771628),(100,77380587593326033643208864),(102,594278926082371302174800093319),(103,62871669612198455084646532),(104,76473118411316922678583449),(105,88859811120687052333850660),(114,8892402629997261094961),(115,8560262142083443753095),(116,1085494519158989007),(117,8707894651364685422644),(118,7748474781954932375699),(119,84122639949876),(121,117107988783156),(122,84122639835188),(123,7969952790684990742580),(124,117108257234996),(125,117107988668468),(126,684629066775560245),(127,9076870067983295496291),(128,954845044417790005),(133,463922444504342535),(135,309519165185860993329194672137),(136,423386198628032519),(137,761192459597692944),(138,3172948079714691497988),(143,7933005268139210072116),(164,7859002109165579575348),(167,8265100717856723771444),(174,10404378038771523207186),(176,463918595274367001),(178,30226281761150422068125702),(180,9445872500154771898583),(181,1139528366354497600),(182,7674638251220450508936),(183,3726683684792017559557),(187,9076811516241478590662),(195,1824010627857973264),(196,508966138433806377),(218,1013428675696337044),(219,95119098552372),(222,92919806599220),(223,125905424130100),(225,9335083949869669654580),(227,125905155432500),(228,774711505958502453),(229,824220861128695878),(230,436884902009708561),(233,74357793388417197140197542),(238,495452590638030895),(239,495452588758982663),(241,4990042282926429514364092131991689),(242,1085494519158907081),(249,8449599694788474642580),(250,70125667467947571359662214),(256,1044961022799544429),(278,220455974060076),(281,609133602644171254339820191817),(289,68726724984883),(291,10773348932546904498180),(292,8892402627796626940069),(294,8855337954478413062225),(296,50583239622709),(297,88255274419400942389862404),(299,69218862422775455957721223),(300,4990022472863264430258459691393032),(303,33852284393686771089858576),(305,127008962437172),(307,76473450484245892672528553),(310,72846340956972236735357093),(313,8855513641600037798089),(314,1040455223679312073),(315,3173168776439746789401),(317,8449568166842304110745),(318,49483258273836),(320,1842034374364053553),(323,55529699713069),(325,68174016340021),(326,4169428067157662908461),(327,17531453724441157293981700),(333,869295340913229876),(337,9445746393866841956512),(338,1139516820878655560),(339,508963389050380329),(343,69822587372734632724447377),(344,68010194902618802994356384),(345,139100905013300),(349,8892235973166716035207),(350,14429905043),(355,12953329760),(357,139104395731097),(358,1393962651314624340519953752619245592633524268),(359,12282388532),(360,12550823988),(361,12013690932),(365,574473397349116154738472329269),(366,8301940157310452310151),(371,88859848194340627136561192),(372,103914923008052),(373,103366039732276),(374,103366039601204),(375,97867541938228),(376,846774597487591476),(377,103365100077108),(380,8560320682276428455989),(385,12282282134),(388,118209782268051),(389,135252212367412),(392,8302021240249244057760),(393,33854018585804027250196524),(394,596755108982805387624687280264),(396,824241202765029470),(397,79171347030041),(399,1108009767241474203),(401,36876001084446672840933426),(410,4362559541),(412,490927547849539630),(413,106115557187636),(414,1819489987142688800),(415,8302025743848468381841),(416,563003285842878544),(417,81923415285894),(419,128108608659496),(420,16980295764),(436,623962887852995544361357443144),(437,56630687965263),(443,563012083211083824),(448,8389378095),(453,72846340893926240267346056),(455,1040453574210543748),(460,563009331411779637),(463,65894316409826377138217092),(464,30239321432071),(466,8892375605649576943782),(469,309521886228293913815982448686),(472,51682885181459),(475,98531217821736868141146180),(476,65289927291497307480203399),(481,2072663),(483,9076798001593970188423),(484,139103255052384),(490,3468379744110390091845),(491,563001636642357300),(498,454914145603985449),(500,77380587498685013277876277),(501,609136927743874817037295599753),(510,27381153870),(512,71939609662750368669941799),(515,116556621946973),(517,4645231414028416622768143690178696),(518,4169401062053378433056),(521,563012082606973001),(522,9445746396616225054880),(524,495452589698629687),(525,309518863507839944778502873132),(527,8523364153085175996551),(528,8389271631),(529,92367298945064),(532,4058707082415199346758),(533,9335115475618427609141),(536,62128246087753),(538,106115557081140),(540,1753173),(544,17593863954439),(545,1139534415212847257),(558,9445746396616225120416),(560,1135028616763678921),(565,436889300391763993),(566,70125999545371894375547016),(568,14647165200672978706502),(570,123709689569425),(573,633901772974222062693402550417),(576,1031430430090666036),(577,31133418946813198321524758),(578,68010047315149916877668502),(581,76472860093845647872565441),(587,14757823148216879308818),(595,454914145604149284),(601,9445746393866841956377),(608,7859258839083149664308),(611,4612113908225106485294),(621,999917878962077846),(624,1013428127551529110),(637,74357830281905344559308966),(640,14429905074),(641,68725852823612),(643,1139516821147631763),(644,68725651497020),(645,7969952816525661593652),(650,999917328870719671),(651,67103352950413652806238343),(652,1753300),(653,5071152112789361040432389019574406),(669,139103523487844),(672,37783101327077308130345006),(679,432397797070389326),(687,4543789653634978047279288206655540),(697,562979093835259945),(699,1044961021926613044),(702,130300517253180),(707,869298093987274777),(710,213861857525859),(712,9224480048822248685746),(714,88255274419400942658322436),(715,4501496501875354517541),(716,37783101318065161274843191),(718,4612194978517903646793),(720,1139528917520556215),(721,13503566162689428013134),(723,1837537373954220110),(724,414377900197019673),(738,74357793388417197140459718),(740,1071984270166769830),(742,3800484196624749502471),(743,117661972742198),(746,138551350501429),(755,117661972824128),(756,1031386441974095889),(764,27204041003599790977957927),(771,2072790),(776,4575283477618826264620),(781,508963388110798895),(788,88861619117782906542817286),(789,801724851949117492),(790,109412614987874),(792,110511187443849),(797,247617327813474943094565183558),(800,508963389251969097),(803,5132046386949029094871831582154940),(805,1040450275608510599),(806,56630956449865),(808,8993669139),(812,139103254085719),(814,869291495844192348),(829,1139543212245393585),(834,1787969185918369801),(840,15089999637986056552494),(844,609134509523300706302943297681),(845,1139543212379906212),(846,9076816018191838306482),(847,71335183677961896652873934),(849,88859848194340626935234600),(850,495452588557656105),(855,563003285440045109),(856,3505286737007833628716),(857,6174711827),(858,15089995133836673368108),(861,2515258979331090100191407926362156),(863,968384431072116881),(866,563017029201076269),(878,213856219611140),(879,8560329682331609342039),(880,216055242866692),(881,1787951593732325385),(882,7969952794534355320966),(883,213858904293420),(884,222652312633348),(885,3318039),(886,626465670147105524445579837593),(887,66196658576715272812552245),(889,3252489),(890,3318025),(891,1819522976518250549),(892,499947391085232153),(893,1013430323420250259),(894,328798509677707281),(895,3318031),(896,3186967),(897,6752255990645159288902),(898,3252503),(899,68725651447868),(900,405366851309518892),(901,3350807),(903,3318043),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(914,3350821),(915,3186983),(917,3252519),(918,1787969187931750425),(919,3350823),(920,216057927548972),(921,14646976032994075500562),(922,217707194990636),(923,13503521121195059208270),(924,222105241501740),(925,224854020571180),(927,19344953156848290564997136),(928,116556621946940),(929,3350833),(930,98531623726679228825583688),(931,26106085454),(932,26374520910),(933,68726725288027),(935,563000534983155748),(936,558481542260121644),(937,869294794445946934),(938,3350845),(939,62129319927895),(940,132505782591689),(941,1085491219684466881),(942,103366375276596),(943,8412580057467071143977),(944,3350847),(945,127005875339414),(947,3252549),(948,1139543209829433520),(949,3318085),(951,8560329705974398378119),(953,3252551),(954,3318087),(956,27179827278),(957,14647120165776485146642),(958,26575847502),(959,218259904036963),(960,224307217989731),(961,216060880781411),(962,4095636601008367919110),(963,9445746396066469290144),(964,3800421132488487018521),(965,3318097),(967,222108194734179),(968,483381),(970,27203967239142594794635270),(971,9445818456958974992544),(972,1139543209829277748),(973,3318109),(975,15906611325),(976,539807146797449369332682391687),(977,999912927468372113),(978,59380406329385),(979,21442154643463),(980,138542827675701),(981,2213848004917117108228),(983,2213848004917117394950),(985,8523265060148270538897),(989,123709488152729),(990,8892362091552025682056),(993,8412517030714137452596),(994,8892362091551219982469),(995,8560329705973257527462),(996,508963386433019926),(998,68727060865116),(999,272377942098637472074687905824),(1002,563012082606710825),(1011,508963389319077961),(1012,436899747497435216),(1021,4169401060405856100425),(1024,972861642084851764),(1035,123708950913159),(1038,67625804152854),(1039,6912786479),(1042,8892371100950303678637),(1043,8302021240249244057753),(1044,76171182117838041390915780),(1045,97926681115942210632744964),(1046,68727060684848),(1047,7969952822025367265413),(1048,990910679572848773),(1049,4706086069875033720002935811768373),(1050,563012082606768181),(1051,8191327264458147291289),(1052,3800358072196287201305),(1053,122609976590540),(1054,138847336004556071919163742092154506379268),(1100,4095641102958794850348),(1101,463924093772251215),(1102,4990005140187314409279372042436633),(1103,4026982453),(1104,8523409190731657134287),(1105,105559626096665),(1106,62129319952454),(1107,8302007727800624390277),(1108,47832447057945),(1109,55530236583941),(1110,123708950888593),(1111,51682885394454),(1112,77380144799408472895103136),(1113,1819522973296984096),(1114,8389361724),(1115,3763487111394867085351),(1116,10268893316),(1117,7969952822025367101492),(1118,1819489987478298665),(1119,328793011515498503),(1120,8560329707622524969126),(1121,1013428673683046536),(1122,972883632652992648),(1123,60480052568134),(1124,972894630654926900),(1125,113260906021007),(1126,936832844864520327),(1127,309503447969474753250602401796),(1128,977365238222078024),(1129,7969682573058013659200),(1130,9482761484151062741169),(1131,37480869804610860333277257),(1132,8006751703236677795904),(1133,42540184495352216104079567238062416041),(1134,1040457422434017446),(1135,118209782366358),(1136,8523368657784919367833),(1137,8389509214),(1138,3691421732),(1139,9076811512942943682583),(1140,9076811514592278274198),(1141,8449613206687674122437),(1142,1013427028241260745),(1143,4169324481617454301229),(1144,999917878962102407),(1145,887265758219247657),(1146,990910679572701236),(1147,8855504620655411175476),(1148,84122639433780),(1149,135802303709236),(1150,106115355779241),(1151,30240126607365),(1152,3763586205429203845164),(1153,76473081517822177854128181),(1154,123710025187532),(1155,3557171245),(1156,98417364869254),(1157,9445872508951536042172),(1158,117110606028852),(1159,68916594038346598693904425),(1160,968384434159108228),(1161,1013428127484412057),(1162,12214247460),(1163,990910129816936500),(1164,77380144830927622167199917),(1165,626466878298031200566765748248),(1166,9076770979995400216723),(1167,9445872497403912134830),(1168,8560262140434176327816),(1169,15089679859869974413318),(1170,9076770979996205916295),(1171,100617059377302),(1172,135252212367507),(1173,8449622214436684669076),(1174,7822144650911939199040),(1175,9445872497398072647721),(1176,8449622213886123122823),(1177,1472739207470129230),(1178,69823436044559212631703684),(1179,563012082606768164),(1180,720658413751787662),(1181,83572884037685),(1182,9335137992517187469517),(1183,5704810547),(1184,8523368657785120546951),(1185,131407076188334),(1186,8043753310768959438996),(1187,5192893615759762727192692924874888),(1188,62129319985222),(1189,62129320009798),(1190,1157557610485874752),(1191,508929300431577105),(1192,968374537145335958),(1193,100615582834820),(1194,8892235973167320187016),(1195,7969898747490334834833),(1196,7969898769480768733329),(1197,121508719468666),(1198,33538796060716),(1199,8560320698775009566884),(1200,563012081197359145),(1201,4132570628150711140398),(1202,369324308247527443),(1203,74357129233564145680179283),(1204,1135030266232520913),(1205,8191075029339883053191),(1206,255033179546553311831286497284),(1207,72846340893921841952358536),(1208,139100905914420),(1209,88255274419397643854831620),(1210,32989040255012),(1211,508963389318750249),(1212,959370085729984564),(1213,53332153090118),(1214,9335097462319832735945),(1215,968384433756512392),(1216,454892702644117542),(1217,1107986125325435030),(1218,8389492828),(1219,6644473924),(1220,454910296507981865),(1221,463924641380319239),(1222,1153027619291398205),(1223,8855464076159572877366),(1224,436896997308817433),(1225,563017031214440493),(1226,549492486155345988),(1227,53332488609865),(1228,8255144021),(1229,218254266122244),(1230,2474694157705861310622159511560198),(1231,50583239565348),(1232,3320765249225241067536),(1233,66498779297104146568781876),(1234,328801260268757017),(1235,1026867449184034857),(1236,68725651284021),(1237,1459212463588810761),(1238,10133700633),(1239,8412616117598292582454),(1240,4612122919274463789081),(1241,1040432130780618902),(1242,103363288014900),(1243,53332421566486),(1244,508960089106333704),(1245,4169401049959085973529),(1246,824220861128753239),(1247,68726725247061),(1248,8523296573793340145704),(1249,972895730905170073),(1250,10804731912),(1251,609136625549358438073316745351),(1252,1013431426824708302),(1253,1035927981531652233),(1254,46733808017444),(1255,97868145918004),(1256,900799097895395409),(1257,122602056810528),(1258,4612109406275618971702),(1259,106115489988753),(1260,563012082606972981),(1261,68726725288021),(1262,36876370028337545041420332),(1263,30240126844950),(1264,8560320698775009263749),(1265,436889297707253777),(1266,3726571094801937383449),(1267,594280436058770428981498159121),(1268,563000535251583022),(1269,8523260544995784310824),(1270,87045352525140980528250889),(1271,1491009),(1272,4868332964281059952614886513688712),(1273,999887088206897294),(1274,999917329071923353),(1275,563017031214342189),(1276,62129655119919),(1277,968384433756512308),(1278,972883634666283144),(1279,8302025743298780012704),(1280,68010194893611054185111712),(1281,1044961022799282285),(1282,972895731307806868),(1283,247727118711201797),(1284,328789163828887577),(1285,60480052420678),(1286,70126147164364874680680500),(1287,140750441553972),(1288,1153060604707446836),(1289,508946894765105169),(1290,8892267488468502978696),(1291,67077793439838),(1292,968374536339767428),(1293,959367337286344756),(1294,972895730301067411),(1295,55531042054180),(1296,391843407506776071),(1297,288262265613172780),(1298,60480052568102),(1299,1026924081684217908),(1300,1107994922022486151),(1301,131957435981998),(1302,499956189527228460),(1303,1040449723704950919),(1304,14161469590),(1305,65289669037080275546341511),(1306,959367336950964276),(1307,7584186415),(1308,139103321989172),(1309,309514329740787404001386004512),(1310,9445746394417134698656),(1311,88859811125191751070040070),(1312,563017031214735420),(1313,4990062091780815136696132941717512),(1314,1040432130377367639),(1315,563012082606833700),(1316,972865490711134341),(1317,508946894630821896),(1318,508946894631018513),(1319,127005875388591),(1320,74357239914028594581651601),(1321,4095641102958794825772),(1322,14832083004),(1323,123709488275639),(1324,1787959291387576345),(1325,9076811516241478590614),(1326,7969952822025031721012),(1327,1026944425064693846),(1328,76473450452700903064961188),(1329,1080990368634101844),(1330,463918595878494230),(1331,9076843046387410083975),(1332,968391031027605556),(1333,68727060881502),(1334,636364051456599902767356641332),(1335,124807187562548),(1336,124805576818740),(1337,1031422181135917108),(1338,1837530227464134734),(1339,8892371100950437871782),(1340,68723168157741),(1341,1085491218207735860),(1342,309519165517929414302387093550),(1343,138551351550127),(1344,495452589698654246),(1345,37783101232485772231630889),(1346,68724778934280),(1347,118209782136884),(1348,968358042658816132),(1349,127005875159092),(1350,1108007568621101203),(1351,824241197932642312),(1352,62129655570480),(1353,846766900167876660),(1354,9335137998564702724284),(1355,56631627399206),(1356,9335043396576530505822),(1357,139103657705574),(1358,1112515566226948150),(1359,72846304040972138493558920),(1360,432397796801945678),(1361,9445746397715736666272),(1362,140752589430960),(1363,1031448024424554697),(1364,70126147164364328548991125),(1365,9297807599672186118169),(1366,139101174472878),(1367,8523395679382079217814),(1368,3800466176180469702681),(1369,307042076661112988413683212329),(1370,7969930299079092404295),(1371,3689754181594159554564),(1372,1013430326977044532),(1373,8412688192242478899252),(1374,9076694401206528942132),(1375,9298185943824139460677),(1376,125355601207437),(1377,12282306695),(1378,414377900197355526),(1379,8302003195060381991047),(1380,999917878961823879),(1381,117108257235078),(1382,69521425946093487897444506),(1383,250093509938992619872183500836),(1384,549493036447866899),(1385,1139534413736411296),(1386,7859218306690127700020),(1387,968374536339898420),(1388,139101174472756),(1389,1040455223477985412),(1390,968384431541919796),(1391,77380144799411771899838671),(1392,3726625151743508398084),(1393,309518863286488021993932832784),(1394,454896551270432809),(1395,140754468479121),(1396,382851603293986860),(1397,4612194980714644938793),(1398,103366039478324),(1399,4706088545755149238312969694134405),(1400,7969961829224622252167),(1401,382851603293585412),(1402,508960089106317320),(1403,562985690569449504),(1404,46733808074805),(1405,68725651243061),(1406,68726255534125),(1407,68725987008559),(1408,14832083052),(1409,436896997912944648),(1410,4575067281746565644332),(1411,106115355779217),(1412,563005484866117705),(1413,1787959290313760772),(1414,4706086068968265568331063597539381),(1415,436896997912944672),(1416,1837530776884428881),(1417,8560320682279919001733),(1418,61029472682034),(1419,8191327264457543008388),(1420,1736791),(1421,123315045791168742759710764),(1422,15053052131384536842321),(1423,990910129817329812),(1424,8523409190181364228249),(1425,27179884639),(1426,309519165997576291463540981806),(1427,508960090381541455),(1428,3173083187703512612868),(1429,252556090025577527100190015492),(1430,8449599694789079015577),(1431,69219305198682468769243342),(1432,508942496047636512),(1433,396187059444595094198420103241),(1434,360328106927661061),(1435,40135865606151),(1436,972895723387936791),(1437,53332421550148),(1438,1572919),(1439,279807697290302658488111005712),(1440,126457260597391),(1441,8892344074954493010124),(1442,4575283477620974010412),(1443,14295203927),(1444,869298094659076241),(1445,4501460462632102674469),(1446,2089231806845254059076751081005060),(1447,1085494519158644788),(1448,7969952809927987896372),(1449,62129655373872),(1450,116010758881332),(1451,53332421550112),(1452,4169387548506925228076),(1453,114912320364612),(1454,382848853843427332),(1455,972895729965277332),(1456,68725651234869),(1457,118207634522244),(1458,8523368657784918974599),(1459,558497487125119054),(1460,1153027620096835617),(1461,8117540287063797153926),(1462,118210855485512),(1463,15089684372816524361732),(1464,3726625152843020312601),(1465,972888031169290375),(1466,7969898751338826883204),(1467,9445872508949119631412),(1468,1085493418036633764),(1469,1153054008711544977),(1470,30224768984008543076139012),(1471,3579096222502500884484),(1472,117112150016204),(1473,463901001746030617),(1474,68727060865084),(1475,328785314934104086),(1476,106115556671540),(1477,40134926139417),(1478,4132503067558626836496),(1479,224853819244588),(1480,9076798002144061350038),(1481,4132476041012858912784),(1482,968374535333232772),(1483,1787959290313637892),(1484,1071983720276877513),(1485,1013428127148425348),(1486,14646962521644095184919),(1487,609133602644387454062653349973),(1488,1008928926910283980),(1489,37479061866044756433608726),(1490,33852284393686771224117264),(1491,1040453574143418569),(1492,33852284380175972341948432),(1493,8523395679932775022793),(1494,56631627014151),(1495,981902929958609095),(1496,309518863138878033458666840108),(1497,53329065615377),(1498,1013428127551529107),(1499,405366851779280940),(1500,990910129817288852),(1501,22542136057861),(1502,67103352950408152362049574),(1503,109964048269367),(1504,40133852315653),(1505,118209782145156),(1506,56631425687559),(1507,70125667467950870096281735),(1508,7969930299079092658311),(1509,62129655259183),(1510,463924644199129120),(1511,999917878961037335),(1512,117107988676660),(1513,33853944789824383125930028),(1514,132506252222516),(1515,475422778704764485921533329460),(1516,72846304040972138896236740),(1517,1062977070776754213),(1518,74357239914028594380767382),(1519,118209782366374),(1520,360328107062009881),(1521,12282044551),(1522,67076719501344),(1523,68726255132717),(1524,36875816571956193160167456),(1525,37782953708079925550268453),(1526,37783064348007572846321705),(1527,14429904948),(1528,108312969494662),(1529,436889300592959505),(1530,35737685041184),(1531,454889953395154949),(1532,1040449725718405270),(1533,9445687834968802623504),(1534,3154452488),(1535,490947890895298597),(1536,70126220946838673564442760),(1537,68916741670855888258367620),(1538,7969898751338826735668),(1539,138553499295951),(1540,118211393167513),(1541,8191327264457341583492),(1542,74357129233564148364443733),(1543,26575904863),(1544,14967038156),(1545,4612109406275618971692),(1546,132504104681649),(1547,8389042221),(1548,9076798001593969721415),(1549,68725987049551),(1550,70126220933327874010955926),(1551,37783101322566561476280375),(1552,968391028007673908),(1553,8449599694788474642484),(1554,968391031362986036),(1555,7583957039),(1556,72846488535441621319852238),(1557,3320765249776809058336),(1558,8560262142083443769477),(1559,574473094970082798742581878982),(1560,563003286044237856),(1561,6493974569610130817159),(1562,508963385963290661),(1563,4612194978516494032937),(1564,66498779337639290651852852),(1565,8117526769664489889940),(1566,557139516457718225102395572276),(1567,1643868844404023300),(1568,33853944789817235360546820),(1569,8302025742199402209332),(1570,9335065929424986906676),(1571,2089231806845254059076751080964100),(1572,56631426162767),(1573,1044962114592628775),(1574,563017030878896181),(1575,1013431426489106636),(1576,84122639843380),(1577,4132561619849797025836),(1578,436900845800595473),(1579,959364588171894836),(1580,564565947324785437817053544500),(1581,70126147096801535897665589),(1582,508963389520404553),(1583,66800826099900788803485832),(1584,1035950524204638342),(1585,905307647540011140),(1586,1819489987679658030),(1587,1031424931324395572),(1588,100616321007668),(1589,7969961801733610037300),(1590,116558232870965),(1591,9445872513900143747292),(1592,1153054008711528608),(1593,139104395731104),(1594,55531511914569),(1595,135802303840308),(1596,8191223664071712907316),(1597,1108009217821393049),(1598,1040457421158686772),(1599,130298906689604),(1600,46733271146501),(1601,141304224686144),(1602,109413689114759),(1603,508960090515644448),(1604,1139536062601035828),(1605,508960090381033489),(1606,609136020532996765652469596294),(1607,8560320698774203703348),(1608,684630166488514613),(1609,508963389319012425),(1610,959370086669557812),(1611,972895730502000735),(1612,972865490711117959),(1613,8892375604550803234868),(1614,2662693),(1615,116009483796532),(1616,32988905971753),(1617,2029380561430840123417),(1618,9335178527112722612397),(1619,68727060938860),(1620,574473397201542205999301558324),(1621,12684599388),(1624,508960090515800137),(1625,1085497268072390820),(1627,12282159236),(1628,9076770979996407218326),(1629,9076834012796655354024),(1631,62128715882575),(1634,990910679707459780),(1635,106115490070673),(1636,3763527634444456624153),(1638,508946894630887441),(1644,563003285842878496),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,9224480049372071608498),(1650,68726054076466),(1651,990910679573217413),(1653,53330676228118),(1655,549493036112338997),(1657,53332421533776),(1659,77380144799411771899830473),(1660,9335137992517187502225),(1661,9076883578784056991945),(1668,1139534415213011140),(1671,8449581680390569533588),(1672,574468863618817452035002777672),(1673,8707908163812835532964),(1675,9076770979996205965462),(1676,436899747228819481),(1678,972894631594926228),(1680,9076798002144061571207),(1681,999917878962151559),(1682,68723839262773),(1683,131957436178606),(1684,9076798001593970114695),(1685,9335137996365948010660),(1687,9335137999112780685444),(1690,37480869867665103407153230),(1691,1139528917520589001),(1692,508960090515251217),(1693,70126220906298579530875015),(1694,123709488177287),(1695,999917878961578119),(1700,8449581680389965119635),(1701,1112516666678870180),(1706,8781695141207319584934),(1707,77379554490087314971697305),(1708,508967235931734033),(1710,1135039063399170237),(1711,9076798003793396162695),(1712,508967236401635369),(1713,562985691106394148),(1714,1040449724912705683),(1716,8892362086054467592393),(1720,1040455223477985427),(1721,1031445275377049801),(1722,9076798003793396162710),(1723,1108005919353659542),(1724,76473450452711899523522708),(1726,1031441426146336915),(1728,7969898763983680381063),(1729,130299711848496),(1730,37936372719621),(1734,8560329635047307403289),(1737,1107986123713904693),(1739,1139548160517439581),(1741,55529028624425),(1743,831929559901757939104359129121),(1744,30830006738141094351265798),(1749,423386197419933718),(1751,131957436039345),(1752,1035927981732978822),(1754,127005875388582),(1756,79169199546393),(1757,49483258191916),(1759,88859848212345678522023942),(1760,1040457421293019305),(1762,110016271267906838021349413),(1763,123709689569481),(1765,927842138821099663),(1766,37782363340203724858834988),(1767,563017029805056045),(1769,106114684551229),(1772,1764713253186938012756388855562244),(1773,563000534513369133),(1778,60479448473622),(1783,140750441906329),(1784,1031442526463664276),(1785,62129655373895),(1786,9335178530961012203570),(1788,122603734704231),(1789,1153045212618424473),(1790,68726859505751),(1791,8560226109437797523465),(1793,106115489988761),(1795,70126220356796744439488534),(1796,6235720156976914792583),(1797,3800434650984151662596),(1798,8449599694789079015572),(1801,88255274473445787856863236),(1802,633901772974240077091308118176),(1804,55529364168745),(1809,114905475432480),(1810,122609573044256),(1812,954875284611965093),(1813,9335137996365679403184),(1814,8523364151435908554902),(1815,30225285519868054475153412),(1816,1837521980522930254),(1820,55528894382085),(1821,463893304023654407),(1822,62127776047141),(1823,463901001746030614),(1824,1153060606586691772),(1826,47833453633555),(1829,761192459464155268),(1831,495452590638293065),(1832,544757998046121431976292982854),(1833,47832447000584),(1835,139103322218702),(1837,6644531285),(1843,47832447107091),(1844,88255274414892394825711620),(1846,423386197419933721),(1847,8301994206003069091976),(1848,7382720599),(1849,10805780576),(1851,427889797248696364),(1852,4027015221),(1854,1022438075987951764),(1858,1031444175731146949),(1859,9298059812248247607377),(1860,72846340961463739788607638),(1862,21762140573662811898560516),(1863,17531416839961858464342022),(1864,508967237542551600),(1866,495452587550883862),(1868,999917878961954963),(1869,55528894382121),(1871,1153060608667254963),(1873,118211661455513),(1874,432396697558745166),(1878,37782363340203725060235317),(1879,67077793480783),(1880,55531042127945),(1886,990909029500002437),(1887,68725986992210),(1889,454892702644117512),(1891,391853303446970393),(1893,9076838537839242788999),(1895,9076766458802244731033),(1896,463901001410486280),(1898,436899746758729745),(1899,3542180230654153261072),(1900,37783101318059662709833774),(1903,8301994206003068993669),(1904,8301994210403799998597),(1905,68723436609589),(1906,103912238358629),(1907,8560329682331810668631),(1911,14647264289761727758386),(1912,10805780496),(1913,51682885427219),(1915,7969961814378463568008),(1918,1139534415213011077),(1923,55531914371117),(1924,968361891083747464),(1925,1842007985816510510),(1926,31131795439656287464644612),(1927,4612091385279167307822),(1928,3800484189480675614761),(1931,68726725238869),(1932,118209782268057),(1935,328789163828871193),(1937,1035941177416278183),(1938,8389492796),(1940,162179173105668),(1941,37783027504065619404734508),(1943,53332488675408),(1945,127008694263961),(1951,563003286044237904),(1952,563005485268770889),(1953,824215363167903817),(1954,68723436593188),(1955,67077122302031),(1957,454910296508039221),(1958,8302025743299115614368),(1963,454917444138770437),(1964,851278742642139177),(1965,1787959290783539204),(1967,3542180229003945975824),(1968,8389091381),(1969,40134926082070),(1971,62127776325680),(1972,360328106927792153),(1973,26391433519112),(1975,4575080794195117850661),(1977,68726725271643),(1978,68726724976693),(1980,62129789599789),(1982,558481542260047909),(1983,30829748429675369062522886),(1984,508967236401635361),(1986,38552277361872608571644550916405985425),(1987,27112513580),(1988,12684025909),(1989,67627347927078),(1990,62129319952422),(1991,4575080794195117850668),(1992,37782510950185111554211884),(1993,391835709717291015),(1995,6913015855),(1996,7933005268139210096788),(1997,508950742452011053),(1999,495452589698260999),(2001,463922444504735799),(2002,47831507476487),(2003,563017030409134125),(2005,62128782958640),(2007,436889300593090577),(2013,441403896880578610),(2014,35737685041193),(2016,68725315878991),(2017,125351573757993),(2019,7416311777694326096007),(2020,508958989997170729),(2021,1567320846489067599),(2022,8389255239),(2023,727939572700690847966047551493),(2032,1040457422299799716),(2043,563009883046584356),(2044,247613700556333182251805229060),(2045,9482765964655509372982),(2046,1085497268072390852),(2047,6494042131851214160008),(2048,10773348929249242054660),(2049,1842007435859378222),(2053,490917101146767368),(2055,1783487578738401321),(2057,222105040175148),(2059,9335137994714801275044),(2062,7637744768021169315976),(2063,16845824150),(2065,4501469476429836591148),(2066,30240126869509),(2067,77380587593330983257538613),(2069,1157564208629153856),(2072,495452588557590569),(2073,508966136890007593),(2075,123705863905344),(2078,972878135564640392),(2079,35736879570961),(2080,12282282119),(2083,2398346974699895201798),(2086,88859848225856477404135430),(2091,1040432131183337622),(2093,4169401049959085973511),(2095,4706086072897458949499553295024261),(2096,328789163828887559),(2097,10847144930335655264275),(2102,74357719601440902302277839),(2104,222852783818390858872406556678),(2105,382846105198592005),(2107,40134322102289),(2108,40136536694801),(2111,508967235126427693),(2112,252566971723175278944067067943),(2113,29140413915141),(2114,83569393803297),(2119,67624327618593),(2120,74357830277398995616235721),(2123,15235211414),(2129,3557064723),(2130,9335083949870810767524),(2131,6107619350),(2132,3726535069854014488582),(2141,139103053717710),(2142,959350843269759108),(2144,70126147164368727669645445),(2145,14161469606),(2148,3800452665382795665449),(2152,463922444504735795),(2155,53332152991795),(2162,7084198282787278815257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a42656c5471f19 0x66c60246918652 0x32d62f88ca6995f 0x101265ec49911d9) (w 0x339c64884e10a36 0x32f424c84eb0ce2 0x13ac27084848a37 0x146c6ba44858782)) (q (w 0x38427084050aa2 0x32f4275800d11ea 0x12642758b6a801b 0x1212006c00d1a7a) (w 0x3af4078800f0252 0x13ac25e800d197a 0x2ed4202400d8932 0x121600685330a5a))) (q (q (w 0x12e41f88d3f0685 0x12fc1c98b9a8687 0x371c5d785550686 0x14b424c84eb080a) (w 0x36242800d0a66 0xd0e6d58e0709a5 0x12160ec86f91d29 0xd0e08686c90685)) (q (w 0x2dda269cdfd183d 0x8f4792451b831e 0x14b60d083330412 0x2a5477e8d2f1a11) (w 0x1540b54671801a 0x131432c80070b9e 0x220c52b884e8cb3 0x5aa47ac8791116)))) (q (q (q (w 0x5ae02a885314ae 0x5a420a8e41073d 0x3bf40cb8aad0da2 0x1394684800d0a6a) (w 0x5ac4218845107e 0x20520b5c8f5101a 0x21020b5c16b0cb2 0x14dc20282a31412)) (q (w 0x2ab41ba891f0a5e 0x110c3a988190fd6 0x128c28c80550da2 0x331c1188982873f) (w 0x14be106806f0fb6 0x1b7229bc4ef13f9 0x1fd402d84ab091e 0x1ed43b583870a6e))) (q (q (w 0x15c0d385ff0f5a 0x260410682090c7e 0x2a1c29782a510ca 0x208c556868b026e) (w 0x1cc1cf887b108e 0xaa4163836e873f 0x2ab434581371306 0x3852297c87b108e)) (q (w 0x2102151c4eb0546 0x21343e882a31ab2 0x2ab41ba82b7056a 0x15436887530aae) (w 0x128c1cf852f0a32 0xe7e0b5881500e6 0x160c3e988ad1cad 0x2174321844708ae))))) (q (q (q (q (w 0x4dc34589828a5f 0x237c41f45378bce 0x138c21f8e568b07 0x18242c186831d3e) (w 0x2144345852f0a6e 0x179c09b855702f2 0x19f46fa452f907e 0x2a847c64537857e)) (q (w 0x14dc4a889eb10b6 0x115c3e988ad1cae 0x18fc32185ef0896 0x1cc297894d10ba) (w 0xc2c0ff885110ae 0x20542f381370d16 0x1fb2297c83f0946 0x5ec0c8819521ca))) (q (q (w 0x14be42888570a5e 0x1eec27686ed0d31 0x1bc3f687d30322 0x14bc40d820d00e2) (w 0x1a2c42b855710a2 0x20fc25188150bce 0x14bc2758b908a5f 0x215c2ab868b026e)) (q (w 0x128c1cf883f0bce 0x984132826b02d6 0x974113835506b2 0x345c4748e8482d7) (w 0xe7e24c84e51a12 0xbba297c2731731 0x14945d845378cee 0x18260d0900a8b07)))) (q (q (q (w 0x16aa219c4331479 0x180e1c686030bba 0x17f419b87550f6d 0x19de2fd8c4c8cb3) (w 0x16ca376c05b041d 0x2c923a9c5e1037e 0x127460147ad984e 0x9fc13586429033)) (q (w 0x1ae635c86129047 0x17ea456c2d305d9 0x8a47a28f750352 0x16c412d80308bf7) (w 0x1c4054031838a 0x206c4d48422838b 0x19ac4a4425b9042 0x1d3c16f8369112a))) (q (q (w 0x25ec30985b1033e 0xda62518593000e 0x2a441aa828d0c21 0xa4445a834f0cd6) (w 0x220442a86170b7a 0xa362c9836910fe 0xa3440580070ba9 0xf4c28e825b0a3a)) (q (w 0xffc1d185dd0912 0x3c33f803103e6 0xfe42e983bd1596 0x18c413d839107e2) (w 0x96e27a84991afa 0x202c7708007180d 0x3c0f9849904b6 0x13d41f883bd1596)))))) (q (q (q (q (q (w 0x96e1c88d7d0c62 0x71c07586b905e1 0x3c0f9803104b6 0x1a0c1ff83bd1596) (w 0xfe42ee83f10cfe 0xe446be863109ea 0x14407c81568063 0x174c24c803107a2)) (q (w 0x13d41c883f107f2 0x55a075cd7d0c62 0x12641e880510962 0xe441f883f90ba6) (w 0x35f4018863109ea 0xb84121884e83e7 0x207c6ec4243913e 0xcac40881d91cce))) (q (q (w 0x23940d388151016 0x90c24c88030ffe 0x18343418675061a 0x3ac0f980270bde) (w 0x10141e88bc900a2 0xfc42e983a30062 0x13d41c8827b07f2 0x18c424c849b0cfe)) (q (w 0x126c23080279afa 0x19ac4bb87aa8063 0xb9417081a1034e 0x7ce13f861a81d7) (w 0x90e35387e91db1 0x226c0f983410e11 0x3ac19583331016 0x1ffc40984470912)))) (q (q (q (w 0xcc40a880d1022 0xb6c00785dd0ba6 0x371c24c80311d7a 0xc66be849b004e) (w 0x19fc27a83910815 0x9c6be86310936 0xc424c81c481d7 0x1c4b4403181d6)) (q (w 0x371c0188c231016 0x9e24d8499004e 0x102424381c5180d 0x7cc12186448063) (w 0x1f2c59384590526 0xcac40887ff1026 0x202c406881515f6 0xc41f883bd2176))) (q (q (w 0x371c3d040318a3a 0x2cb41c88aa70a66 0x20bc6be800f00fe 0x28ca075c4f5004e) (w 0x13462f424388ca 0x4844b5425b87e2 0x96c4b4850f0a26 0xc412190bb031a)) (q (w 0x34ea018c07f09ea 0x143c4b442438ba6 0xee426d83f12176 0x1fc27a81290782) (w 0x32c11140318062 0x144029848702b2 0x9ec1fa8c070812 0x297401885e101a2))))) (q (q (q (q (w 0x3ac03f82431a1e 0x13d44178d7d001e 0xc61c88027165a 0x2b32029cc6307f1) (w 0x32e406857102f6 0xfd428785130782 0x147403f84050486 0x11e45968409088e)) (q (w 0x20bc2ee805308c6 0x13d401380311afa 0x9c417800f0722 0x1f2a013cd7d09ea) (w 0x11f440687e51daa 0xe441f7844708f2 0xc628e85dd004e 0x242467086891229))) (q (q (w 0x14f424d85111a1e 0xf447f081e5033e 0xc42628007180e 0x140440140538ac2) (w 0x16cc340819f11ca 0x14744c285ef0b56 0x35a485d88150bba 0x14e029880b0722)) (q (w 0x203203fc5350791 0x15e40b940d180a6 0x10fc21e865f01d7 0x38c20282150876) (w 0x95407e8c910392 0x352c2d58d0f0042 0x9c1c886730cea 0x14cc55384790bba)))) (q (q (q (w 0x1b4c46d42438f7a 0x343c00f809684ab 0x9542c28b0d033a 0x1774013839118c2) (w 0x25e36987bd08f2 0x161212ac58f2121 0x15c23c80eb138a 0x3c6a480e301c2)) (q (w 0x9541e8843f18c2 0x1ef455385330486 0x343a071c03101a2 0xe44046801f161a) (w 0x25c17c87ec81d7 0x38c20287fd17b2 0x1ef4553853301d6 0x9c1c8807f01a2))) (q (q (w 0xc602980310bba 0xc403fc00d1019 0x7941e8403180a6 0x1ef429e405387fe) (w 0x20cc33f80810c06 0x24ec3778d0f1af2 0x9c1c880310012 0x430407e40318bba)) (q (w 0x12ec261867f093a 0x177401383910062 0x3c23182568063 0xe4424e840518b6) (w 0x118c5e340978bba 0x232400740d1880a 0x39a071c3910062 0x22ea068c0d108de))))))) (q (q (q (q (q (q (w 0x38a075cc8f0cfe 0xc4075839101a2 0x111c06540d18bba 0x144c28e8aa70806) (w 0x19cc690858f01ce 0x23242ee80eb001e 0xe4401884bb0a1e 0x5ca065c0d10936)) (q (w 0x9c3f2814502f6 0x126c25d850f0a26 0xfd4020804300ae 0x3ac068800f0196) (w 0xe4401888c90bba 0x5ec1bc88a28083 0x193c3f2880d0ae2 0x257c2d582e90ca6))) (q (q (w 0x147407384470082 0x126c0078d0f0976 0x232407580d1154e 0x177401383910062) (w 0xc6c01387e48063 0x1ac3e5404188fa 0x1043f287ff028a 0x27aa020c02708fa)) (q (w 0x3134192837911ca 0x3f840cf868f1e4a 0x1ff46c6884e8197 0x239442240d19106) (w 0x32c0bd856f0a8e 0x192432785c901a2 0x67c2f786010ca6 0x31f47f08ffd1b82)))) (q (q (q (w 0x139c2ee80270722 0x7fc01883e7088e 0x305c79540cb8082 0x37f42b7817f0fbe) (w 0x3d144058f2f0a8e 0x111c27380270fca 0x67c01880cb08fa 0xbe2065c041037e)) (q (w 0x194c11240d18722 0xfb42ee80cb0b66 0x32e01883910082 0x1f62071caab0ff9) (w 0x1c3f980e782fe 0x10ac2d540eb81c6 0xe4430090170ea6 0x15c428e88150bba))) (q (q (w 0x32c0758041088e 0x9c01884e708fa 0x10601884f1101a 0x32e01884f11019) (w 0xc32075c32f05c9 0x3f61f980450086 0x37947e685bb12c5 0xd642908e6d1322)) (q (w 0x5ce0868547130a 0x79601884e71015 0x18dc01381730fc9 0x5ce06581e50bde) (w 0x26446f285bb1129 0x1ff40868d8d1cda 0x18040f2854702e6 0x5ce06585dd004e))))) (q (q (q (q (w 0x16cc0cf88e50ea5 0x90e2ee839102e6 0x7641058dff0b81 0x121212ac82110fe) (w 0x75c3c24257821a 0x36ac4c889b71bca 0x1ffc086854704ae 0x90c12a87e507a6)) (q (w 0x3ff42d98589033e 0x9c1c881730b56 0x10401884e70bba 0x126c04b41738196) (w 0x67c2be85b2812f 0x17741c880eb065e 0x1fcc00387fd0a3a 0x3ae013803109ce))) (q (q (w 0x151c2b6817b0cb9 0x1ff407587ed056e 0x139c01387f3000e 0x3ae28e80cb0062) (w 0x196c30a8dfd1015 0x90e15b89850bde 0x15b40bd8f8501c5 0x220c42785471dce)) (q (w 0x177401382b70486 0x32c020803109ce 0x38e28e839102e6 0x1774071860104cd) (w 0x139c0e240e38082 0x250c1f942438062 0x198432b82150542 0x17747fe85b30db2)))) (q (q (q (w 0x90c1c8804109e2 0x217a10ac03101c6 0x261412ac8831a32 0x3ac018851d09ce) (w 0x17bc07180cb0486 0x2c0440a40e3842a 0xe4480b85b30bde 0x13c460340eb8bba)) (q (w 0xc044d942158062 0x202c36f868919c2 0x85420283d10a22 0xfcc02984af0196) (w 0x1042ee83910042 0x724004803109ce 0x18d2029c0e301d6 0x209412480e3980e))) (q (q (w 0x13c42ee8053045e 0x71407580310082 0x5cc401803109ce 0x151c4d8884e80a7) (w 0x9c42287eb000e 0x14740b980cb09ce 0x38a075c0530062 0x17bc330865704de)) (q (w 0x1ff2071c51d130a 0x1b6428e80e304aa 0x82430a80e481c7 0x32dc18181cf0b7e) (w 0x67c0e388210b12 0x405c0038a9b0b56 0xa6c63380e30c02 0x9c1e980eb04c6)))))) (q (q (q (q (q (w 0x10427884e70c6e 0x14c01884b50196 0x200a029c3910bba 0x28a407e40e382e6) (w 0x3ae86b82e281cb 0xc0a07ec80b0746 0x38407e83f30426 0x67c01884e70082)) (q (w 0x16ac30281c90196 0x38c4af802b0722 0x257c015800f0bba 0x255442a40e18bba) (w 0xe8c075888301a2 0x3840f6808107e6 0xac30086050392 0xe444af85ab033e))) (q (q (w 0x38c06580410bba 0x425a015c03109ce 0x7942a388af0206 0x67c01580e305c6) (w 0x3cac6fe40d18196 0x3dd44088985182e 0x3a070c80b102a 0x17bc07040eb81ca)) (q (w 0x163c06890170b66 0x139c2ee83910056 0x1cea015c0cb0062 0xccc1fe8f2b2062) (w 0x3dd44c28f250a42 0x25ec441887f1042 0x33ec01083f30746 0x7042f78601083a)))) (q (q (q (w 0x19d42448b81012e 0x38344af85ab0c06 0x17741c8802b1cfa 0x32c020803109ce) (w 0x1274075402b80a6 0x39f47068c8f0cea 0xe442ee80530082 0x14e071802b059e)) (q (w 0x51402b8c8507e5 0xe442ee80410266 0x18dc14d80cb1146 0x2f4401580e307a6) (w 0x14c01580270ffa 0x2bfc7a38f0e812f 0x14844058811100a 0x17bc34789851e4a))) (q (q (w 0x2f42068c6730b56 0x177402080d101ca 0x139c13182cf0722 0xac14d80cb00a6) (w 0xc407183d30c6e 0x29aa015c243012e 0x3cc00740318a8e 0x1332020cdf1184a)) (q (w 0x151430c83af1416 0x25e2a38de480a7 0x32e2a386171bc9 0xd6a068c5210e91) (w 0x12443b084cf021a 0x2fa2070c96314ea 0xd541b38521047a 0xcbc45a8c4d0302))))) (q (q (q (q (w 0x150c61840e38d1e 0xfe01f8e8e81cb 0x3ae3848dcd0a11 0x18f207ecf250bea) (w 0x13b441b41e588a6 0x8567fb899e8427 0x16b41bd819f1399 0x4a40a8423d8b56)) (q (w 0x1b3467b424380ee 0x16ac5f885ac8493 0x96e0e382f084ab 0x1a2c250813109c5) (w 0x19946fc896684cf 0x185c3e7426f8c2e 0xa3622988d684f7 0x1b0216dc9950ef9))) (q (q (w 0xba6346866318fe 0xa8a17cc3a30f75 0x170a151c5570da2 0xc945694301979e) (w 0x28e40cb82c105c2 0xc6e21b906c861b 0x2d521a0c1bd05e5 0x28d4621883112a6)) (q (w 0x3e41678c5886b7 0x2eec374833c86d3 0xef60ff89e68773 0x29ac1a783551ced) (w 0x11c21e0c68f1326 0x10a21e8c77d171a 0xf9e21086210a9a 0x1b721f6c32f1069)))) (q (q (q (w 0x28fa1f7c1050212 0xfbc4ef8141006e 0xfe6800871d0e4e 0xffe1ac8a792025) (w 0xfe2201c4071029 0x38ec1dc440b8582 0xc3402a88448847 0x46400180748853)) (q (w 0x10ee0c687a28857 0xff445983550d21 0x11860c180e50ef2 0x143c47d8ad90a79) (w 0x66c0238d3f1972 0x3e40948c9902ae 0x245c534840f09d2 0x89611287fe881f))) (q (q (w 0x3d440684ed16bd 0x31ac00744639016 0xbb2232c4ed0336 0x1194406448595b2) (w 0x1ffa231c80b08c6 0x66c56341bf837e 0x202c2318129101a 0x103c203865c88c7)) (q (w 0x31445af446584f2 0xc943a0446588ca 0x9e432e4487936a 0x63c23284e9080e) (w 0xbba232c4631016 0x1276077849b85a6 0x29a424344af833e 0x32ac17944878046)))))))) (q (q (q (q (q (q (q (w 0x136c29f83d68963 0x11c20384b1029a 0x4941ae809b081e 0x12bc007414d890e) (w 0x27ec243814d00ee 0x202c232820f033e 0x5363ff805708c6 0x136a1ebcd65001d)) (q (w 0x202a232c91113a6 0x2b12243c14d12fe 0x21d443480330892 0x91460944af801e) (w 0x19a424686a91892 0x15ac38384a90cca 0x15ac25788f90a7e 0x101c24380ef01ea))) (q (q (w 0x12be29f846301f2 0x914254842115d1 0x1c1c29f856b137e 0x4a40fb8ad68963) (w 0x3bc07a800f1082 0x2b14019800e896b 0x15ac25884b50892 0x202c29f84af11f2)) (q (w 0x101c24380ef01ea 0x2e7a243c46301f2 0x200c094868b157a 0x12be62884631016) (w 0x914258cc1b15d1 0x26fc25486650d5a 0x3e420384af08c6 0x29c0bc44af88c6)))) (q (q (q (w 0x121c25788f8896b 0x9364e8824c890f 0x121c257c18f1e11 0x1f2a0a6c80b029a) (w 0x201c407837d1f5e 0x204a243c4630ffe 0x1ffc40387cb077a 0xef6231824d090e)) (q (w 0x20541de86cf0a35 0x1b3c5bb43bd829a 0x12d60cc84b4890f 0x121607782d30909) (w 0x2e82261c1c71525 0x29c25a8c5f0812 0x1dc2518561024a 0x2b64261800f0486))) (q (q (w 0x20541de8199090a 0x90e4058463029a 0xc7c17585a50d81 0x135426b82d10642) (w 0x29c25a8b0702e2 0x4a403b8159019a 0x121456c84c3001e 0x15841218199090e)) (q (w 0x202c0a6881508c6 0x32245a44077877a 0xef40cc8ad900ee 0x12ba03bc14d102a) (w 0x103c4044243936a 0x3a03bc80b00ee 0x202c03b8c510486 0x53440a848515b2))))) (q (q (q (q (w 0x15c203bc80b13f6 0x51c232414d849a 0x13bc08f817b01ea 0x22d41928e02828f) (w 0x15840a782b7080e 0x2052121c46300ee 0x90e03b82430f32 0xd0400781291c11)) (q (w 0x2672190c48515b2 0x287c7588af505d2 0x23f470142e986fa 0x203a1decad90902) (w 0x1474404881305d2 0x3c0198807077a 0x2b6456e832101ea 0x15840a78403090a))) (q (q (w 0xd045448f9885d3 0xba60c782e88683 0x5321dec09512fd 0xba40a6c17b0332) (w 0xad40664199877a 0x103e56c8e02819b 0x119643b8a631d21 0x201c23289971589)) (q (w 0x5e4319804d0b92 0x85c2b5853f0166 0xa7416882eb0422 0x934207827911fa) (w 0x3c0198129019a 0xef40cc832101ea 0x15840a78ad9090a 0xcec6f7403385d2)))) (q (q (q (w 0x158401986d511fa 0x32ac0a68378809b 0x158436a82e9009a 0xd02026c033102a) (w 0x47c56e81471956 0xba40198815009a 0x118c40580770486 0x13607788ac8067)) (q (w 0x3f1a03bc12b0615 0x53c2af40b38242 0x3262066c033098a 0x1b54007800709f2) (w 0x380c1b982d1182a 0xcc262818f05da 0x47c059800e823f 0xca026c04d031e))) (q (q (w 0x2b5458c40b39632 0x289c46a411f8066 0xdcc08f84f9000e 0x26d40178e0302b6) (w 0x13140c7804d0986 0xbe17980cd0066 0x63c05984f316a1 0x2dd40aa402f805e)) (q (w 0x13627b819b195e 0x13cc05d807317f5 0x26a05dc0331002 0x39bc27980f71932) (w 0x2ec04dc5190336 0x2ee01984c5009a 0x13401984c50135 0x5e40a58a6c8137)))))) (q (q (q (q (q (w 0x2004055857b0aea 0x26c01784350336 0x3dc725409b8176 0x146473784f30a16) (w 0x26c0268033098a 0x26e0398032809b 0xd5c79f85411e49 0x200c2a3845911c6)) (q (w 0x205419280330f96 0x2ee21a825d15b2 0x3c942f885990d59 0xcc05d88470d1e) (w 0x13456c8815064a 0x204a05dca0f005e 0x2ec017833b18e2 0x5cc43240bb831e))) (q (q (w 0x1d02066c84710e2 0x20540268325029e 0x258a07bc02f15b2 0x201c86488e31666) (w 0x200c21a8c3b04ba 0x32ac28e8521080e 0x1b5431b80f70ffe 0xdb40268ad9102a)) (q (w 0xcc2a3802f0176 0x15342108e508177 0x13405d880c81ef 0xea4238877c809b) (w 0x24dc02984530177 0x268c4088813100e 0xc9445a851d0a42 0xcc51a819f0946)))) (q (q (q (w 0x293c0a78ad9102a 0xb3c01780b3086a 0x14fc63c411f809a 0x51e1d481ca8243) (w 0x24dc442802710ca 0xcc51a819f064a 0x2cc21a8a4f110e 0x47c444804d059e)) (q (w 0x2ce0178ad9102a 0x203408fcf431021 0xcc05986370536 0xb3c0178435149e) (w 0x52473740b3809a 0x13408e8127001e 0x48c026414b8166 0x249c3e18150829b))) (q (q (w 0x10d40cd82cf029a 0x536026802f0166 0x5346338121142d 0x2b6440a868f009a) (w 0x52c0aa4121805e 0x52e059819b09e6 0x52c43a812110ed 0x1cc21a8a7b149e)) (q (w 0x13416780b30336 0x2dca017c033005e 0x1f43ff4033831e 0xbc04d88f8809b) (w 0x21240138840805f 0x26e11087fe80fb 0x112c1c484c920e1 0x233c411876513be))))) (q (q (q (q (w 0x69c0d48dd90dba 0x124424982c11442 0x2ce44f88e50656 0xb0439a877f19c9) (w 0x19ac78341218352 0x52e7b78f8f05c6 0xd9c1a782850e75 0x32ea0a6c3551e16)) (q (w 0x53e1678aed14fe 0x14620b9d0851019 0x244c5f1815101f2 0x48c0bd881705ba) (w 0x31a40cf8a8e8333 0x13cc27685188397 0x20340cc8c51036a 0x23e454384388333))) (q (q (w 0x72c3ff42118246 0x15c0c182f50226 0x664108817b02a2 0xd8c50441138246) (w 0x146420288ed100e 0x1f940bc85590aa6 0x1a2c0e7804b0ffe 0xc2c1818ac30cea)) (q (w 0x44c0b9817b0266 0x29fc5e88c388267 0x28c434581fb0a32 0x3c7a0c1c30b0606) (w 0x53c29b8807033e 0x14640078bd1187a 0x14740c18137025a 0xd7416781ff116a)))) (q (q (q (w 0x286c00741838d42 0x66609b812d0a32 0x23ec00780ed0695 0x14645e88a1b139e) (w 0x66418586750d16 0x2f4447d40ed859e 0x1a2c0fd851914fe 0x60a0ccc30b0606)) (q (w 0xc9423f816d04f2 0x53c29b87c31582 0x2f445398aed1026 0x202c28c800f0782) (w 0x20440cc8137025a 0x1a8407687ff059e 0xd8c104412d86ba 0x14645e882ef033e))) (q (q (w 0x2a2c6da8137039e 0x1a8407687ff025a 0x44c0b9835d059e 0x181a076cdb90266) (w 0x1f94076881517de 0x155c28a40ed8226 0x211400385ce8227 0x1a145e28140825b)) (q (w 0x324c247877d158a 0x4ce72d84a919ba 0x2eda0a7c5031861 0x1ffa072cbe501ca) (w 0xbc3f2416d8bc6 0x66616c85068307 0x348a0e5cbd11011 0x1cc00e42118aba))))))) (q (q (q (q (q (q (w 0x85e0c982ba803b 0xc12110c195067d 0xcbc3154243859e 0x77631181dc849b) (w 0x1502142c16908f5 0xcbc1cc42bb8c3e 0xb76122865885b3 0x2b8a174c02706d1)) (q (w 0x2f0c49a430b8a4a 0xcee34586988643 0x376219fc3af07cd 0x162c2e64341834e) (w 0xdb61fd841a86d3 0x1ffa154c2a90ffd 0xab43ff42ab8556 0x6e60dc87fe855b))) (q (q (w 0x1ffa0dbc1b70ffd 0xad43ff429d853a 0xade15b87fe856b 0x1ffa1bcc5df0ffd) (w 0x17643ff43998bc2 0xef62ed87fe875f 0x1ffa15cc2b90ffd 0xa7c3ff42a18542)) (q (w 0x23e04787fe853f 0x1ffa049c0930ffd 0x2243ff4095812a 0x21604287fe8113) (w 0x1ffa03cc0790ffd 0x6f43ff40818102 0x79e0f387fe837b 0x1ffa0f4c1e90ffd)))) (q (q (q (w 0x7c43ff41eb83d6 0x7be0f787fe83e3 0x1ffa0ddc1bb0ffd 0x2343ff41c18382) (w 0x86610c87fe811b 0x1ffa0f6c1ed0ffd 0x86c3ff421d843a 0x88e11187fe8437)) (q (w 0x7e210fc21f0ffd 0x7fc0fd41f983fe 0x7260ff81c883f7 0x17aa1f3c1ff0bd9) (w 0x1cc26941ff83fe 0xccc3048f24881f 0x10e60df85ae8837 0x172a231c2b70445))) (q (q (w 0x2541fa446583de 0x9c42943f589de 0x3252238c85910a2 0xde421c447b859e) (w 0x119634484648903 0x97a242c1ef0605 0x97e107820b17ce 0xee2243cc171445)) (q (w 0x109c07044af9f26 0x2bfc6fe899106ae 0xb8a070c54706a6 0x87a25ac1410026) (w 0x2862261c1ef075e 0x22450c40218042 0x134e3368ff8899b 0x88a26ac3870955))))) (q (q (q (q (w 0x11e460044d7812a 0x141e5d687a689f3 0x2b82284c68b1d9d 0xfbc5d1450b874e) (w 0xaac04280d68a23 0x1acc374409f813e 0x15bc2a48e308557 0xa8411a45138ae2)) (q (w 0x79c18142a1855a 0x2427a8aee8a37 0x14f62ab886e8a67 0x11941e680510ec5) (w 0x337c2dc89de80a3 0x5522a0c669021a 0x22476f40f181e2 0x3c608e80f08aa7))) (q (q (w 0x157e81e8be3001d 0x15d626280a11535 0x3a2bcc1ef1489 0x1cc22bdd03d009a) (w 0x70410e457d9ec2 0x7b409c83028b33 0x32e468b80ae8b4b 0x12f2057c68b0932)) (q (w 0x7d22d8cce7217a 0x163c1398437138e 0xefc3438b990ba6 0x3c3401d8b2a83eb) (w 0x3a6c4558141058a 0x9ce4f280710352 0xe601c803d0281 0x2ba2dcc32f1c31)))) (q (q (q (w 0x6f451a40af8256 0x163c0e089e08b77 0xe6c50245cb868e 0x12f44ad82ec8b9b) (w 0x175602688d285db 0x2ef22ecc09511a5 0xc64181853f039e 0x2d040bc45db8c2e)) (q (w 0x9b40e445df89b6 0x8d416a8db48393 0x7bc11182a9053a 0x2b2c0ab426d877a) (w 0x88c16a82a08bc3 0x17744b745098a12 0xe6c534438d871a 0x3d40de82f28bc7))) (q (q (w 0x13360f784cc81eb 0x2aec16981bf05dd 0x17b60268aca8bd7 0x26a0acc15502b2) (w 0x892301c2251b62 0x294c20c4609855a 0x6fc634460d8752 0x18ae14e82348c37)) (q (w 0x19260f783af0445 0x9fc1bb82691301 0x193e00d88e486ef 0x239444f832b0681) (w 0x134421284ce8683 0x86424e800e899f 0x230210cc04d0112 0x2cc2268c1ef068e)))))) (q (q (q (q (q (w 0x93607682cf049a 0x1eaa329c0791865 0x3e5c3584657800a 0x162c51688c711c6) (w 0x17dc0d7859e8cb3 0x10d40f382428cbf 0x6e60dc821e8487 0x118a332c37f16f9)) (q (w 0x19d6040816d03da 0x11411a81b70449 0x2544bf469983d2 0xebc0f584fa8d63) (w 0x1ae656c86bc89f7 0x16ac6958e2b1c51 0x31bc18e86790542 0xa861bc86011216))) (q (q (w 0x210218ec55515bd 0x210a35ec30d00aa 0x1bbe429830d00aa 0x409c192837b15f1) (w 0x6fc2d947079216 0x3474627472786f2 0x1a6634c821c8e83 0x16023a7c4f31aad)) (q (w 0x66c3a788b11686 0x154c2bd474f89e6 0x15ee279819b01e2 0x1d3c45887871209) (w 0x32ca3a7c19b09e6 0x262302c1bb0c0a 0x89410e802303e2 0xebc2c781bf0902)))) (q (q (q (w 0x183c0dd85ac8133 0x134044800e8377 0x7b409c8ad68c1f 0x1d863358e128ea7) (w 0x3e6a140c28107f9 0xa341f147658476 0x12b42558013091a 0x17923c2c64f11ca)) (q (w 0x179610d8223037e 0x1e6680085110e39 0x1e860d987210f61 0x3eea3d8cbf51699) (w 0x1cb439a47bd8a0a 0x19da396c35106c2 0xb043cc46778f42 0x1e143ccc8e5113e))) (q (q (w 0x1f0e154862a8f43 0x2bd2031c0631495 0x3a3e7c64f11fe 0x376c5d847d9923a) (w 0x2e7409f47e98582 0x20063d4889e8fff 0x37a40bcdc713fd 0x314c16c481b891e)) (q (w 0xecc6df48219ec2 0x1822412c58b06d2 0xdec25641b7836e 0x20be2c48a028c13) (w 0x20ce15a80930449 0x23947b083331c5d 0x251c18a4835913e 0x5b404a84f70336))))) (q (q (q (q (w 0x12b4246828c862b 0x7bc78c428d9d62 0xfd41ca83d69137 0x23740f883bf077a) (w 0x17c432783f89157 0xb0429289db095a 0x56c08d860e87f3 0xfe43f9411b82aa)) (q (w 0x18a411943f99102 0x2bcc370844b0e52 0x22442558e39091e 0x8ce43682c1157e) (w 0x2cdc11985930f41 0x8ce3fe889710da 0x2aa42088d5d05e5 0xd1c0df85ad0b5e))) (q (q (w 0xb4417546298b1e 0x3a370c971046a 0xbca040c081011a 0x16bc554841111ee) (w 0x163c1a381bf0b5a 0x1cac831899a8f43 0x22b62088d5c8ffb 0x12b2458c1db20c1)) (q (w 0x416a459c2e317b6 0x9c40fd48bb875a 0x9c610188e483f7 0x1a4e1958693016d) (w 0x1acc4cd8b610e69 0x3d8c082828e9183 0x414467428f9412 0x403a463cf631412)))) (q (q (q (w 0x231e7b188c71616 0x233e2c785d312f9 0x2cea46acb5308b5 0x9145a285ff187e) (w 0x190c748863f089a 0x3c4888d288bff 0x29342f489ae91af 0x29bc55448db9082)) (q (w 0x1a76168869c91bf 0x2f8432183e71895 0xa4c22b85e91412 0x23b65c5880687cf) (w 0x112c1f084271ac1 0x72c12d48f780e2 0x4e616781391786 0x7ea12dca490abd))) (q (q (w 0x3a94354404b8096 0x2ffc4ed41fb9be6 0xb042b9455f8a4a 0x1ab412286a891f3) (w 0x1fde01787f691f7 0x216247ecd9b1121 0x2e5c39a47f78fee 0xd443d88cea91ff)) (q (w 0xc9c50381810582 0x3a1a8c89f0302 0x2ba042c079010a 0x11c2f240af89d2) (w 0x892023c3cf1e46 0x179604683990382 0x86a3d8c17f20ed 0x3494402490580ae))))))))) (q (q (q (q (q (q (q (q (w 0x244658589de9213 0x245611480c51ee9 0x347248ec0ed1715 0x247e24c84e901f2) (w 0xe2e0b680950715 0x312493c32f1009 0x201249ac9851b9e 0x142a49bcc87081a)) (q (w 0xdf44a58063075a 0x3a447bc8d35052e 0x20443a18617184e 0x152440484531c62) (w 0x321c2b8893706ba 0xe8c133429788a6 0x99e02b860f07c2 0x91a3a1cbf51f0d))) (q (q (w 0x239444f8eb106fe 0x2b844b94937876e 0x5402e87650d0a 0x51413b8c0f0e4a) (w 0x321c2a484530a26 0x1a1412390a28a27 0x15246078ae10e42 0x2d72123c05d002a)) (q (w 0x15bc22483db87b6 0x24dc44d88028e4b 0xedc2b884a50fca 0x152426284530b6a) (w 0x1dcc14b8809190e 0x303c2a184070e42 0x204c2298c870ae2 0x13142898808852f)))) (q (q (q (w 0xa5e4038813052e 0x31d45fa81b3133d 0x54609581508a27 0x15bc2248bf504f9) (w 0x3dbc44f493796ae 0x91c13b493b91ca 0x91e3928145098a 0x100c40282cb0fc9)) (q (w 0x15243bc85710e86 0x1c8c28947258a86 0x2b1400085430ef2 0x31cc40245138a92) (w 0x3d0449a47439de2 0x24d62a185490d1e 0x1d0e3f287431029 0x11542b18513126a))) (q (q (w 0x144e14b86370e4a 0x1154224830b0e85 0x144c2b7856d126e 0x91a14bc2970c6e) (w 0xa5c0a2806700ba 0x1b0a123c8071012 0xa5e19283651b06 0xa5c14088ef1f0d)) (q (w 0x99c0a842818ef2 0xa5e7bc8dba84cf 0x309c3c890031c61 0xdfc1be87988617) (w 0x14945d1813d07c6 0x227c16081810ad2 0x31d4332444991ca 0xa2a289c6b3095a))))) (q (q (q (q (w 0x79c55646658a4a 0x1c961b082508d87 0x18747c047438aca 0x158436d88130502) (w 0x1b2a140c34f06ba 0xcb46c946dba11e 0x204415c86488f33 0x15a428f8a2d0502)) (q (w 0x23c35788150a3a 0xd3c2b081730122 0x1d0c3cc87250db6 0x5cc40181250d16) (w 0x10ec1e741738ac2 0xdc2e0889b0fbe 0x14541d183e100b2 0x396c2548ac50912))) (q (q (w 0x16609b826718da 0x4dc02c84ff1819 0x152429f817b0ac2 0x15942b388030d16) (w 0x204202cc807048e 0x31cc40983191136 0x100c3f288050256 0x94494810084cf)) (q (w 0x4ac047815101ae 0x1f4c42e82b90d16 0xdbc5568e86804b 0x8d4154809f0cba) (w 0xb5c16a81e7001e 0x9428085a51e32 0x15ac2298455088e 0x164401817b04ce)))) (q (q (q (w 0x201c3f2824702e6 0x1a0c0f78c8c804b 0x169434581370606 0x4ec27f88030a02) (w 0xd4c012c561004a 0x23e012866500b3 0x27e40982cb1029 0x15242b38297126a)) (q (w 0x201440386c90a86 0x91c0128059011e 0xadc32e809e81af 0x15ac40384531026) (w 0x23c402817b01ae 0x1663f2824700b2 0x112459b823f0a25 0x16444f82e3100e))) (q (q (w 0x202412380250582 0xe9c0348b5c804b 0x16ac1bd83dd07c6 0x150c28f850c80b3) (w 0x2d145798697062e 0x8141f1837f0c22 0x1642c48c930b7e 0x3a440f28f790bde)) (q (w 0x164c45d861703e6 0x1eb42ce405988a6 0x26144cb8bed08a6 0x3e3a034c5250d26) (w 0x1a8402c408f861e 0x164034881480b3 0x201c40981ff1022 0x3c444074059804a)))))) (q (q (q (q (q (w 0x9402c8811100e 0x27e54c81e480b3 0x290a06bc2bf12a1 0x1c4c02f81850522) (w 0x34d43a38ac50c2a 0x265c2b8856b0a86 0x546229858f0b26 0x18740a8851f1565)) (q (w 0x164c22990331ac2 0x228c5c541518bd2 0x2014034815102e7 0xd143d941518d0e) (w 0x6160958763102a 0x1e4417081a11f1d 0x2ca416290a3184e 0x26ec7b4803906fe))) (q (q (w 0xd740c287e51ec6 0x200c2f487cb02a2 0x131402c845300d2 0x204c01289a7004a) (w 0x5347184059900e 0x28b2034c5490aca 0xd3c36d851f1f7a 0x22c20a8c069126e)) (q (w 0x15c41288ac506ca 0x159c0a683fc830b 0x6164cb81850a86 0x24dc1b188b11589) (w 0x6160a88997030a 0x37a102c1a9094d 0x199c8308795022e 0x1cdc1db870904d2)))) (q (q (q (w 0x57c7de86db0b46 0x1c2c3df88bd0ee2 0x38c43bc87490e22 0x24dc2b4834f0a3e) (w 0x57c4b240df80d2 0x1bac387899b022e 0x1cd41bf84a500be 0x18941ee83e10e72)) (q (w 0x37c7de86db084e 0x1a449b834f0ad2 0x68419b405f8a3e 0x17a06fc2e105c6) (w 0x1c1a02fc15108d6 0x203c02f88050d9e 0x9428e84031312 0x17e02c8637098a))) (q (q (w 0x61440886091ff9 0x1abc40a880f0c02 0x9402f8059040a 0x203c5308804822f) (w 0xdec0cf8325102a 0x12b44cf825117da 0x17c1028997022e 0x201c01280590c6e)) (q (w 0x227c187893a80b3 0x12c202fc4531046 0xd64254893b182e 0xd4c332411786a6) (w 0xd5c08b415180b2 0x314a02cc05902a2 0x3a4208bc57315ca 0xb8a0a8c61f04fe))))) (q (q (q (q (w 0x121a0c2c2e11efa 0xe244ca42059ec2 0x1ed40d380c50ed6 0xcac2fd8f4515ca) (w 0x1a3c11482c31eea 0xd1c2d642298a42 0x99e2ae88ea848f 0x163c2e886010479)) (q (w 0xa062eb864684d3 0x19da14bc7bd0a51 0x11e44ff42b986fe 0x5a418e84048597) (w 0x3ffa0b4c6cd127a 0xccc650429f853e 0xa0e1418642862f 0x3a18cc01b0711))) (q (q (w 0x12643438ecb0b96 0xf3e3438eca863b 0x2cba213c31905c5 0x1662224c5510aaa) (w 0x171c1e2800f1b5e 0x7bc232876f0612 0x2cd2243c68b0b1e 0xd1c243437f86fe)) (q (w 0x12963698796890f 0x407411a80ab13e1 0x172c0dd800f0332 0x129e15a83470b1e) (w 0x4dc18186c306e1 0x6e604681b88963 0x143619583330e69 0x31022a8cd770809)))) (q (q (q (w 0x12b4354866d2106 0x25422ccc9990952 0x2d0428a86830096 0x13ac2708bdc8097) (w 0x16cc589861289c3 0x5a228ac3990bca 0x5a627285350892 0x5e22cec6171d21)) (q (w 0x17b45af404b8096 0x12a2d1c125118a 0x196a025c12b0322 0x260c31a860b055a) (w 0x5b404a850903ce 0x14263458c09024a 0xe345bc808b0391 0xa4c2ce41c98bba))) (q (q (w 0xe361958ed88527 0x8322cec357167d 0x11222d5c1d504c2 0x345a224c5551392) (w 0xeca094c00f0252 0x4942ed41098212 0x8744e582248aab 0x221c52b884a8ba3)) (q (w 0x8bc31780508baf 0x1a240f781d30b8e 0x288a028c58f068e 0x91a0e9c54b0702) (w 0x91e2f7822f8b1e 0x163c0f783470b8d 0x176e5688c468b8f 0xae22fdcea51169))))))) (q (q (q (q (q (q (w 0x2be47a582e50482 0x3a22120c32f05b2 0x2f439f42b983de 0x166c31e86450c3e) (w 0x1d947c740bd835e 0x1826565815a835f 0x40f22eac5d50dc9 0x13cc0c881b50bda)) (q (w 0x47608e860e836b 0xe540e0846d0a29 0x1b4c18a41c18732 0x372c49c825a862b) (w 0x184a236c12302aa 0xaa611285ad0552 0x217442d864110a1 0x1d5c5a28a908a2b))) (q (q (w 0x1a543bc45ed8522 0xeac1c6889e8c17 0x1a3c1ac85430a92 0x7b4820438d94d6) (w 0x26dc7054625801e 0xb040868991096a 0x1eba31ac5470762 0x114c0f9868f13ee)) (q (w 0x1f43f54641875a 0x120e2a384828c8f 0x7f610f8a1503f9 0x3a10fc5630c75) (w 0x367c2b5463b9032 0x15c09784a68c93 0xc741e7809d0f96 0xdec1338bf315ea)))) (q (q (q (w 0x20441a3858f0b5e 0x12641e98813100a 0x196e1ac8e2e894f 0xb6a123c2471e49) (w 0x14845f5859b0ef6 0xb0445a8f250d1e 0xd5c32d42db92ea 0x2ac11a465b8f9e)) (q (w 0x4bc0cc819302f2 0x99c5f9831d0fc2 0x163c2d781bb06f6 0x224c440885d068e) (w 0xb8c11f819f0cb6 0x196c17140ab8582 0x225c0ccc4530eca 0x1cda055c2c10156))) (q (q (w 0x193c3378995092e 0x196c3bf87c10006 0x1cd4116873b106a 0x1a3c1ac8a791992) (w 0xcac25182c105c6 0x223a055ccc90156 0x203416080ab0332 0x1d3418783368157)) (q (w 0x66611f8ba307de 0x143419bcf7f1221 0x8fc0cc832b06b2 0xb0459b82e31c72) (w 0x1cd2055c0ab0333 0x3abc3bc4337866e 0x1f342f887390a42 0x1f9232dc68f0656))))) (q (q (q (q (w 0x612055c89f0156 0x332443783f906b2 0x2ac1e980250582 0x14fc2468b5887f3) (w 0x44327838f0956 0x66443d823f0816 0x221c039889f05c6 0xb041fc888910e2)) (q (w 0x461e980ab09fe 0x1fc403980590fe5 0xf4c05580110fea 0xd3445f83368023) (w 0xd9c4ba823904c2 0xd4c00840ab940e 0x114c1ab81ae8023 0x227c4098359071a))) (q (q (w 0x4cc21341af86a2 0x62c2f886a7199a 0x1ffc1458a6b194e 0x1c6439a8767113e) (w 0xd6430b83570e72 0x8ec83f42398582 0x440d7880c8477 0x6be5918a6a8023)) (q (w 0x288a008c0110fc9 0x1524365434d9cf2 0x309c1a6438d8c3a 0x171a213c45307f3) (w 0x203c401848d8d12 0x17cc2cf45c79022 0x38f416f866b0b8e 0x114c2138f790c2a)))) (q (q (q (w 0x19c00d8af485bf 0x17401c83e0884f 0x19761958a228be7 0x1d941878c271445) (w 0x121216fc45305be 0x24140a24665826e 0x204a33bc2e3033e 0x14216fc01105be)) (q (w 0x10346434487890e 0x14fc12c46a78302 0x1a9c409425998aa 0xfe216fc2df0d4f) (w 0xfe622986171ef2 0x3de41fc830f1445 0x204c2298617184e 0x203400882df0d4e))) (q (q (w 0x2dfc64340118fca 0x17c00842df970e 0x227c19588c680bf 0x17e00887cf00be) (w 0xfe6229889d190d 0x202202fc05f1005 0xd1415746a780b2 0x20443e581370ec6)) (q (w 0x202c5c5817f02f6 0x17c00888150aea 0xd167b08a22855f 0xabc229896102a2) (w 0x2014008805f05ea 0x54602c887680bf 0x44235805f1025 0xc2c34a8b6680bf)))))) (q (q (q (q (q (w 0xe9c2298a171962 0x2e0c5c581811376 0xb0c1878ae4855f 0xabc2a18709168a) (w 0x7cc30b81e51ef2 0xabe4dd83a708a6 0x38c511830f0c81 0x25840f989bb1706)) (q (w 0x4402f82af08a6 0x144447240119026 0x17e1609025113e 0x1eba008c0111019) (w 0x3daa0f9ca090076 0xcbc07e42af84fe 0x1cc438a818b11ee 0x1a3c15789f71ec2))) (q (q (w 0x443f240fd80e2 0x3d142f883188023 0x1dcc39c83ab076e 0x150c2a385250ece) (w 0x321c2b88c0f1646 0x2252185c68f08a6 0x71440a43ab9536 0xc08c8bc0838b)) (q (w 0x12444fb8dba876f 0x150466f881d1926 0x1fea288c3a9021a 0x26b452d46418a42) (w 0xc3444a86870aae 0x1b263438a9c8d87 0x1b9627289ad1971 0xc2419088a70435)))) (q (q (q (w 0x1f8c45081ef056a 0xdec6848895109e 0x284c1f083dd00ae 0x1b0c36486e50746) (w 0x2722361c49909ca 0x22840ce8f4d0622 0x139418688950fc6 0xa143e843118932)) (q (w 0xa1627286d100aa 0xc4436488e7027d 0x1394361844708ae 0xf2c32846c38932) (w 0x17403385d71652 0x158477e8145027e 0x2cf436486e511ea 0xf2e36184a30ac2))) (q (q (w 0xf841ab80bd11c9 0x5dc44883a307ba 0x1a1c6b88557063a 0x2014272830d112a) (w 0xa141bd8ccc817b 0x158447a82859a12 0x115c188431d8946 0x201418e80bd088e)) (q (w 0xe8c2ab8176817b 0x23d4684837b07ba 0x128c2b080490d92 0x14d47a641778022) (w 0x2f40bb8447102a 0x441e5817b0022 0x102c0cc889e817b 0x9da188ca0702ef))))) (q (q (q (q (w 0x1f440ce82b5131a 0x67683b86d100aa 0x4218ec44b07b5 0xad433b419d833a) (w 0x41dc25587e30cda 0x21e40f78487157e 0x20140ce8895109e 0x67605e83d30622)) (q (w 0x2ac193832d0e59 0x16343cd82968157 0x3ac40d9871d0e46 0xb14851848f0d66) (w 0xa5e1bf85f31652 0xa5c02e80670639 0x202409f814517ea 0x442b0819d0156))) (q (q (w 0x1e140bb40ab817a 0x155c11941778dde 0x5dc44a88790d0e 0x200a0bbc01107a6) (w 0x1994427419d80aa 0x5dc402819d112a 0x12440141778022 0x18f42f7823c833b)) (q (w 0x203c30a858f068e 0x8ce408837d0b8e 0xf7424483a30225 0x67402482330956) (w 0x171c30a86da8227 0x6741be828c833b 0x124089844b1542 0x2ac0bb85611012)))) (q (q (q (w 0x1264058011017a 0x2ae402830d0509 0x243c38985e90315 0xf4c2b0830d00be) (w 0x2b9c3e8405f9716 0x201402a86d111b6 0x4405586ef00be 0x10a442a405f87a6)) (q (w 0x44024805f0157 0x40c1d18cb880bf 0x34241bd8141134a 0x368205ec07109ca) (w 0x3d8c19a803b051e 0x3c7c0d381a11412 0x1a1c05e403b8522 0x12401d805e817b))) (q (q (w 0x3d8419b403b902a 0x27dc45f8a0706b2 0x17c42e340498d1e 0x97413089f90c66) (w 0x44e52b880280bf 0x18c0c541778092 0x1ce419b87190c9e 0xd6453c8f61166e)) (q (w 0xd120cec56100c7 0x228434789f700be 0x15840bb819d0bae 0xcda02fc4e50932) (w 0x67644f8b370666 0x1b5c45a851d08b9 0x1a8402f835d065e 0x202c0bb817b09ca)))))))) (q (q (q (q (q (q (w 0x18e1a9806280bf 0x5de40886651005 0x2302024c03b0092 0x309c2f98fcd1b9a) (w 0x27dc22b8a1306fe 0x5da119cf610d1e 0x442b0804900c6 0x4402f85190076)) (q (w 0x3d8447f40498076 0x18e160908300bf 0x1a3c15789f70226 0xec024801100e2) (w 0x202411980fc850b 0x2e2c14280110ac2 0x7ca01dc0490076 0x1c640c58291065e))) (q (q (w 0x1c47b081410e72 0xee01d880a8093 0x7841628a251c25 0x1c8439587ff0d0a) (w 0x19c18787351f1e 0x185c0a2827700ba 0x3f411d827681fb 0x3f630b856102d6)) (q (w 0x51402e80670f55 0x241c61a82e483c3 0x8ce30b81f38476 0x3f601d80fd0021) (w 0xb9211dc6ef10f1 0xd32142ce791c5e 0xa3e11c828d811e 0xfe2de803f0b7d)))) (q (q (q (w 0xfc335836105c1 0xa3c14bc34f06a6 0x7cc2b0816b0c2e 0x185c14b41f38c2e) (w 0xec0f98010851f 0xb0c01f40fd81fa 0x7ce04782e10cd6 0x207a055c0ab1105)) (q (w 0x8e45118c2707b2 0x3d840a28277065e 0x6ca13bc68f13ee 0x1c4c38f8701076e) (w 0xeb40c582e30e2a 0x3e5c40f84570cd6 0x27dc11c8a23184e 0x185c65385f10d1e))) (q (q (w 0xa3a11ccf6104ee 0x9dc34789f706aa 0x4407e85610472 0x76c2e140fd8076) (w 0x23c3d741db875a 0x5ac30b81db0473 0x2a4213bc2330ac2 0x428c13b82911b8a)) (q (w 0x1cec37587b70232 0x8cc3d7830f0e72 0x76c5c180710282 0x442b0816b0c2e) (w 0x288a13bc0fd0076 0x2e2c7b0804902fa 0x2e0c34789f7055e 0x158407e827700e2))))) (q (q (q (q (w 0x205201dc03b0022 0x3f601d80498aea 0x9de3958fcf1335 0xc3c51185ed1d1d) (w 0x3e7c33582e102d6 0x10c43f382331502 0x3f40b0861718ba 0x3f601d80110ac2)) (q (w 0xa3e21880730bf5 0x284c6138ed903f5 0x1f0a0fdc68f08ae 0xa5e182836f05aa) (w 0x27434481ef100a 0xa3c19281fb1006 0x15842188c1703a6 0x33244088f6100e6))) (q (q (w 0x1a1431c83e283f7 0x1cd418c85271ce2 0x1bdc1aa876b0f36 0xb142f885f500e6) (w 0xb644d482e105ca 0x3d842b081fb065e 0x403c1328a0883f7 0x50408382770e6a)) (q (w 0x1c418b8ec71f4a 0x288a0fdcf6103f6 0x9de7b08c17103e 0xa3e0fd85110752) (w 0xcbc170866b0fcd 0x4407e81fb051e 0x8bc42440118076 0x8bc407403b9096)))) (q (q (q (w 0x290435585ef1022 0xb841728667033e 0x4440940fd924e 0x7ee1e7800e8023) (w 0x1c22147c35900c5 0xcfc3268c17103e 0x1f9216acf610752 0x13241ef40118022)) (q (w 0x193c009866f147e 0xb0441a877f0002 0x227c286872b11ca 0x3bf45e1839e8623) (w 0x2cc09043178d16 0xd6447c88e51ec2 0x43c1578a228167 0x1bda087c68f13ee))) (q (q (w 0x115412c4121830e 0xd4c3a8418782fe 0x96644f88e5047e 0xc66438802510dd) (w 0x28ba18ec2591005 0x874010876f0d02 0x7bc1d782b708c6 0xae21a6c8050043)) (q (w 0xdf60cf84c3055a 0x19c0818b292146 0x51409f805700ba 0x20340c083af05ea) (w 0xc740088811069a 0xfa4407439f9016 0x1b3415086cd1012 0x7bc1d28e5707a6)))))) (q (q (q (q (q (w 0x295c40a8011075e 0x202c18e839f1022 0xc760f786de8543 0x21d2150c0490541) (w 0xe8c53b439f80b2 0xdec10589a5039e 0x180434d8ffd033e 0x366c42c420b80e2)) (q (w 0x2e2c235817b18e6 0xa84008880d1006 0x1c45dd883c876f 0xf2e0d490a313ca) (w 0x1f2c5ef8f5916f5 0xf2c0bf88a30d9e 0x82c40789e5039e 0xedc40682f50022))) (q (q (w 0x204415080110416 0x262440443b79016 0x202c05e820b101e 0xa840088811076e) (w 0x1cda05ec049102a 0x82e3bd849707f6 0x19bc10580030339 0xcac286822d0efe)) (q (w 0xb042be87b9113e 0xa86347835914f2 0x666082819905b5 0x6645e083570339) (w 0x66425182a08333 0x6661ac83530946 0x23942928b370a25 0x29e41e981990632)))) (q (q (q (w 0x4431b80bd101a 0xccc2fb8f248333 0x6660cc8802833b 0xa86408834d1015) (w 0x166c5ad42db81c6 0x358c2328c530cc2 0xafc3408237055a 0x17bc09b8bdf0572)) (q (w 0x215c1aa834f189a 0xebc0f780210db2 0x66416d888710f6 0x1a3c35080110c6e) (w 0x106c1474199817a 0x66405e880300e2 0x2d843498228851f 0x2ff420d80e31446))) (q (q (w 0x106c1a242db80e2 0x45a18cc07117fa 0xd3c6268307057e 0x1a3c09b8319065e) (w 0x221c344807117fa 0x18dc05e82f505b6 0xbd416d887b0022 0x4431b8199051e)) (q (w 0xb1c4c64199817a 0x227c36982b7051f 0xd4c2b08011100a 0x4215fc8030332) (w 0x902150c2bf0542 0x295c40442418d1e 0xf7a16dc6370482 0x166c34290a90072))))) (q (q (q (q (w 0xb9439a8c53058a 0x31341aa8c1705c2 0xae2183c32f0d1e 0xebc30285cb196e) (w 0xfec28189dc8657 0x3e9c39d879d0a4e 0x21fc1a7832b10fa 0xd5412082db10de)) (q (w 0xafc150832f116a 0x2f434780110c6e 0xd120ccc1990ac2 0x2f45fe841b00c6) (w 0x200a031c19900e2 0x90605e80631a4a 0x314c76183630795 0xbd40318c4d069e))) (q (q (w 0x1c420d8bfd0482 0x1a3c00886370332 0x33244014063817a 0x151c2bc419980c6) (w 0x2032120c80d1022 0x90403142a195fe 0xadc55241998332 0x440cc88050da6)) (q (w 0x66476383188333 0xc1a031c063017a 0x18c31b81999ec2 0x61a031c0bd0022) (w 0x12c4401406d80da 0x202c40a82b70d9e 0x2f614588050022 0x162c33784950cb1)))) (q (q (q (w 0x1a3c5e0896d106a 0x61e160835914f2 0x1ef2120cc531309 0x3dcc4c288e30b6e) (w 0xf7c1d3877918a6 0x2c2c09e864f1c72 0x1ce439a81870ffe 0x29e416083591ec2)) (q (w 0x19ac6e982e0827b 0xadc04e82051f2e 0x1ec40088637027a 0x61e40680bd00c6) (w 0xb8209ec6370279 0x288c7cb866b051e 0x305c7b086d30ac2 0x440c3813d056e))) (q (w 0x2f640280bd00c6 0x384c2c58b151449 0x37439a8e8f0e42 0x7845948327058a) (w 0x1745fa813f06a6 0xd540c0814500ce 0xbb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,16980287575),(5,69823915677937673894011027),(6,123709488275657),(8,131951596478517),(10,46732801024005),(14,8322342999),(16,8892371093252379959336),(18,7933054824773782511656),(19,125908377215129),(20,116561655931021),(21,132506520821961),(23,12953264180),(24,563012082741289047),(25,972888033383882887),(28,4764934151),(29,71333338710752372277559336),(31,272377942098461814094416937000),(32,8449577176790337634356),(35,594280739692569760836153147432),(36,684615319927054389),(37,569520428339951001955044892713),(38,84121834545192),(40,72544072604081780130504744),(41,508963389251969103),(42,139103321989303),(44,7933054824773782773813),(46,255044967717082770575232139289),(47,309501634506926831462938378244),(49,684603223352713241),(52,29319956425910261253578793),(54,74356870952060642312527889),(57,712789),(59,1108003718115303476),(60,79723788034088),(61,436900845800923153),(62,7859132714651801419830),(63,118211795820640),(64,110510717607976),(65,84122438606985),(66,80274080735272),(67,7969916788280344584325),(68,84121834528808),(70,110510113595432),(71,558481542260047916),(72,79171347292193),(73,110510650499112),(74,110511187370024),(75,60479649800214),(76,4888632711996585081142401992917032),(77,1044926384022028328),(78,10805051408),(79,626464157734965962655899828297),(80,1139537709519003701),(82,5476443726140886613743508215889926),(84,8412152194057900466201),(85,1013427572224737344),(87,8486470664937690030233),(88,1031441424602669108),(89,2535581005736155810919907594772521),(90,123708011053128),(91,563017030140862524),(92,67102983830884593691656326),(93,255045874559084494978745483337),(94,45942354314134547408945177),(95,571990867366727629550089830422),(97,74357202849376718119764033),(98,4132561619851944771628),(100,77380587593326033643208864),(101,508963389251969046),(102,72846230249473545282945096),(103,62871669612198455084646532),(104,1769983379543662670),(105,88859811120687052333850660),(107,968374536339898419),(111,95509714830348250316685353),(112,37783064393050166793789465),(113,563003284097769497),(114,37783433305396047910371360),(115,7895855035226115022873),(116,1085494519158989007),(117,37782068160763452509765676),(118,100609676443681),(119,84122639949876),(120,7969952807179208827027),(121,117107988783156),(122,846760851511083048),(123,544757998046261043564674359366),(124,117108257234996),(125,117107988668468),(126,7084112736387141640232),(127,9076870067983295496291),(128,954845044417790005),(132,807162900397206027469699883031),(133,463922444504342535),(135,20771479561851480124260863428599914537),(136,423386198628032519),(137,123709488275510),(138,3172948079714691497988),(139,2535578531970701183200392772960297),(141,972865490711117864),(142,824242854582886440),(143,1035928526119428169),(144,309519165517816807266252423184),(148,609131789255712106652380577924),(150,139102583701558),(153,34155954861285006193008665),(156,69218936119666560752844852),(163,824220861128695881),(164,7859002109165579575348),(165,37480426938620308894425134),(166,1842007985279541280),(167,563003285842657312),(168,72543482231702525271875637),(172,7969952794534355320872),(174,10404378038771523207186),(176,463918595274367001),(178,30226281761150422068125702),(180,9335137994716412043477),(181,8322285615),(182,132506789158952),(183,3726683684792017559557),(185,864744459668365337),(187,118204345532456),(193,12952436760),(194,558481541723209774),(196,508966138433806377),(204,4612190461722190323737),(206,68726255165485),(215,1824026576145932385),(218,1013427026428895272),(219,8892375573758436868136),(220,70125113921494776686878760),(221,9335097462319832473640),(222,90718635196456),(223,125905154768936),(224,5111761500558383110025378012373032),(225,9335083949869669654580),(226,14363041916),(227,125905155432500),(228,4888630236117096936823538732933161),(229,81922609545268),(230,436884902009708561),(233,37782289562226932694040620),(237,495452588758867975),(238,56631627276335),(239,495452588758982663),(241,4990042282926429514364092131991689),(242,508967238280945737),(243,100617059360808),(244,96218475716648),(245,127005338427432),(246,100616522227752),(247,127005875298344),(248,127004801294376),(249,2515291168793651197771593061597224),(250,72544072604082880648913042),(252,819750800901324841),(253,8523395679382683140228),(254,2687555616678966790126412044116633841499684904),(255,1080992019110232105),(256,1044961022799544429),(258,562985141417713710),(261,8113946876472705786342697473826834),(264,118761685901447),(265,8302034750498168823961),(266,563009882509713444),(267,1085478024068079751),(268,1049422835011190824),(269,792724804889280552),(270,1044931881714614312),(271,247617327813501966341865283654),(272,1013430876934627473),(273,1044931881714384936),(274,1044931881580167208),(276,2535578528345141326569956111196201),(278,220455974060076),(279,1062976521021718568),(281,62129319616557),(284,37479061830011011209699334),(285,1013426472713093184),(286,8707908163813706997813),(288,37783064384040216813748268),(289,9076667382909312073768),(291,8523427176536823267368),(292,76473450434700800018800841),(294,453132300403244411548143616041),(296,50583239622709),(297,88255274419400942389862404),(298,8707908163813707497606),(299,463918594066292761),(300,8321949749),(301,7969817686545534206098),(303,2535578529552997117917126090424328),(305,127008962437172),(307,1031446924644491461),(308,9335137995816191041589),(310,8523301091694068432936),(311,9076770979989695553619),(312,247727119315296265),(313,30528070413127668145135641),(314,1040455223679312073),(315,4612149927676209446965),(317,279805582334349753724082651168),(318,49483258273836),(320,626470506182420872690228863164),(321,508967236401487889),(322,30225359338370646485041156),(323,55529699713069),(325,68174016340021),(326,4575080790346491609132),(329,4169428084751191056401),(331,74356059196289492532330536),(333,869295340913229876),(334,106114751782952),(335,6457081081462711713832),(336,123153691631663),(337,9335065929424181928096),(338,1139516820878655560),(339,508963389050380329),(340,41875550220003123967808216567165026344),(341,1824008432324231172),(342,132503030833192),(343,62125561421832),(344,68010194902618802994356384),(345,139100905013300),(346,106114751537192),(347,132504104607784),(348,72846340961463739788476456),(349,4612194986215491715130),(350,14429905043),(355,12953329760),(357,8892344074404871348384),(358,1393962651314624340519953752619245592633524268),(359,12282388532),(360,12550823988),(361,12013690932),(362,563006584109211701),(364,68726725025845),(366,4575296993365913477178),(367,279803768023093952167924670468),(371,88859848194340627136561192),(372,65289853477489516387418164),(373,103366039732276),(374,534854480019612990823908458548),(375,97867541938228),(376,846774597487591476),(377,103365100077108),(380,123709487784007),(384,67103352950386161659199511),(385,12282282134),(388,118209782268051),(389,20771479598993610496243989604817272864),(390,139103321989175),(392,20771662140680950387683910528713211944),(393,33854018585804027250196524),(394,8892344063958034096168),(395,9335083949321189236919),(397,9076843046387410673871),(398,8560329682326978748456),(399,1108009767241474203),(400,8523368657783106977924),(401,36876001084446672840933426),(410,4362559541),(411,16948833462204113462208488191410880516),(412,490927547849539630),(413,68010194893611052574179473),(414,1819489987142688800),(415,68726389661775),(416,37782141844153106822406162),(417,8560329642743888797721),(418,4611974278493910712364),(419,128108608659496),(420,16980295764),(424,3800466164085841895449),(429,68010194893609953062494260),(436,463926289104052231),(437,56630687965263),(438,37783064393046868258955308),(443,4612194980714175127593),(444,132506789388328),(446,596757225156310944251631697957),(447,382849953690755077),(448,8389378095),(453,72845750584600684364242984),(454,67077793390671),(455,1040453574210543748),(460,128108474212392),(463,69521167682665951664021557),(464,30239321432071),(466,8892375605649576943782),(469,126458199507046),(471,132506789404712),(472,51682885181459),(476,19647000108274715887550470),(478,128108608430120),(480,563012082741207105),(481,2072663),(483,9076798001593970188423),(484,139103255052384),(487,1040453574143393927),(488,2271877492634384626566694433243152),(490,3468379744110390091845),(491,8523364146484884848772),(498,454914145603985449),(499,594281041702271853163058503697),(501,609136927743874817037295599753),(502,563012082606809141),(503,1751930493294796804),(506,70125630542932577147363368),(508,4990005140187978568627219251593241),(510,27381153870),(511,222109737869365),(512,71939609662750368669941799),(513,138552692973661),(515,116556621946973),(517,30831297996714905113403396),(518,4169401062053378433056),(519,563012083210969143),(521,563012082606973001),(522,9445746396616225054880),(524,495452589698629687),(525,562979093499682824),(527,8523364153085175996551),(528,8389271631),(529,255035295092896613544600215570),(531,4169401049956871249925),(533,46196027622608640038666204618059489286),(537,77379554463065167384600736),(538,106115557081140),(540,8560320698773867495464),(541,999912926998610065),(544,17593863954439),(545,1139534415212847257),(548,8449622218285310992597),(560,563003284970283025),(561,8892375584755567099944),(562,8560329705973257527336),(566,7969921281981817233552),(568,7084238830028674629696),(570,123709689569425),(573,959370087005102132),(576,8892362092100639424552),(577,3800466176180469571606),(578,127005875159080),(579,8855477612802012012584),(581,76472860093845647872565441),(582,1071983720276615208),(587,14757823148216879308818),(589,90169886793780),(590,90170222338100),(594,8892344071655957995680),(595,23112671041454596913579837691978280082776971870233),(599,26296534892061089178263570),(601,9445746393866841956377),(602,238718269719232517),(608,7859258839083149664308),(611,4612113908225106485294),(614,69823399006939383589814312),(615,47834259382294),(616,1040457421293019176),(617,30226281761146573642842116),(618,11953940566461274193924),(619,8560194570494497988648),(621,999917878962077846),(624,9076811512392449597590),(636,72846340961486832418758792),(637,9076883578784056729640),(640,14429905074),(641,68725852823612),(643,463926289573814279),(644,4888630231885561420267159282720808),(645,31133566480225695843794948),(646,1783494176009527342),(650,72544035579977141976752192),(651,67103352950413652806238343),(652,1753300),(653,100617059221544),(662,562979093499682854),(663,8855477612803018834121),(665,574473699359210129510244614277),(667,135800693096500),(669,139103523487844),(670,1013432525932642388),(672,3800475183379724541977),(679,432397797070389326),(680,9076770979995937505430),(681,8301994206003068969000),(682,7969961814377993478247),(687,563005485268770853),(697,562979093835259945),(699,1044961021926613044),(700,1040432125545472040),(701,8301994206005082398760),(705,309518863323345474195762356268),(707,869298093987274777),(712,9224480048822248685746),(714,88255274419400942658322436),(715,4501496501875354517541),(716,2535578529251798802295830041952297),(718,279807697290302656838843564048),(720,1139528917520556215),(721,7969961830873352577064),(722,118209782013992),(723,1837537373954220110),(724,414377900197019673),(725,56628003282952),(728,8117540287063797211270),(732,563005483121025065),(733,7859137218253643218984),(738,74357793388417197140459718),(739,1071912793118523432),(740,1071984270166769830),(741,1040457422299242536),(742,8449581681490282053765),(743,117661972742198),(744,70126183859674299409661992),(746,534854478174825994559834030120),(748,65289410539440819476627496),(749,1360485669730347099899032106072221965416079364),(751,69521425955105635021619350),(752,7969952790685863182470),(753,8449577176787116400692),(754,1031434827398684712),(755,117661972824128),(756,1031386441974095889),(757,65289853472966674903105576),(764,27204041003599790977957927),(765,4612118413475276505148),(767,2515298598550835453624527769436164),(769,70126183859667699789512744),(771,2072790),(772,7969952794534355206278),(773,27180097614),(774,463918595274367020),(775,84122438541352),(776,4575283477618826264620),(781,1031424929914322984),(786,100615112917032),(788,623994323872435739229776412712),(789,869296994543566888),(790,109412614987874),(792,110511187443849),(794,3800466176180469800985),(797,68916741670850387210453124),(800,4612194978517702336585),(803,7859132685512864088088),(804,6815166954715680715542520222195745),(805,1040450275608510599),(806,56630956449865),(807,37936842579973),(809,6493974569610130808872),(811,2213848004917117214724),(812,4612149944720384540716),(813,309519165702428367590812663852),(814,37781293320947864172871724),(815,563005485335617581),(824,9335137992516717682876),(826,8892235973168259457064),(829,1139543212245393585),(834,1787969185918369801),(840,1842040971433844782),(844,70124560519167615516966952),(846,9076816018191838306356),(847,71335183677961896652873934),(849,88859848194340626935234600),(850,495452588557656105),(851,968390481539768373),(855,563003285440045109),(856,968384433756512296),(857,6174711827),(858,15089995133836673368108),(860,9445872513899807907892),(861,2515258979331090100191407926362156),(862,1139534414206214216),(863,968384431072116881),(866,563017029201076269),(868,135804115271734),(877,495447640419770401),(878,213856219611140),(880,1139506374780420148),(881,1787951593732325385),(883,213858904293420),(884,222652312633348),(885,3318039),(886,216195324518277127),(887,1139534415010627648),(889,3252489),(890,3318025),(892,499947391085232153),(893,1013430323420250259),(894,328798509677707281),(895,3318031),(897,6752255990645159288902),(898,3252503),(899,77380587593330983256629301),(900,405366851309518892),(901,3350807),(903,3318043),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(915,8892393618947298459688),(917,3252519),(919,3350823),(920,216057927548972),(921,14646976032994075500562),(922,217707194990636),(924,222105241501740),(925,224854020571180),(928,68010231787098102293971092),(930,98531623726679228825583688),(932,26374520910),(933,68726725288027),(935,9445818456958840610969),(937,968374534258720808),(938,3350845),(939,62129319927895),(940,132505782591689),(941,1085491219684466881),(942,103366375276596),(943,8412580057467071143977),(944,88255274626574772458553348),(948,1139543209829433520),(949,3318085),(953,3252551),(954,3318087),(956,27179827278),(957,14647120165776485146642),(958,26575847502),(959,218259904036963),(960,224307217989731),(961,216060880781411),(963,9445746396066469290144),(964,3800421132488487018521),(965,3318097),(967,222108194734179),(968,483381),(970,27203967239142594794635270),(973,3318109),(975,15906611325),(976,594281042772628935630511308840),(977,999912927468372113),(978,59380406329385),(979,21442154643463),(980,138542827675701),(981,2213848004917117108228),(983,2213848004917117394950),(984,53331213099025),(989,123709488152729),(994,8892362091551219982469),(995,8560329705973257527462),(996,508963386433019926),(998,68727060865116),(999,4169401049958079438853),(1002,563012082606710825),(1004,74356907868122318575288452),(1011,508963389319077961),(1012,37783064348007572443684917),(1019,1026875694917255192),(1022,119989651124386389173518340),(1023,1787959292192882713),(1024,138542827626549),(1035,8302025744948517216416),(1037,382833457862197267),(1038,67625804152854),(1039,6912786479),(1040,37783064384025373071228972),(1042,443777057683087131073410541561476171431961),(1043,8302021240249244057753),(1044,76171182117838041390915780),(1045,97926681115942210632744964),(1046,68727060684848),(1047,1044961018638082147),(1048,990910679572848773),(1049,8560194579840212541480),(1050,37782621459499023270739972),(1051,8191327264458147291289),(1052,3800358072196287201305),(1053,122609976590540),(1100,4095641102958794850348),(1103,4026982453),(1104,8523409190731657134287),(1105,105559626096665),(1106,62129319952454),(1108,47832447057945),(1109,8523427204579470811176),(1110,1135039063399112893),(1111,51682885394454),(1112,463910897015136263),(1113,71335183677888220447023154),(1114,8389361724),(1115,3763487111394867085351),(1116,10268893316),(1117,4169428084751191056391),(1121,1013428673683046536),(1124,972894630654926900),(1125,113260906021007),(1126,936832844864520327),(1127,1139537714687353033),(1128,977365238222078024),(1129,7969682573058013659200),(1130,831929862539108768026940801040),(1131,74357129229057803380998276),(1132,8006751703236677795904),(1134,1040457422434017446),(1135,574473397053909695616869638196),(1136,8523368657784919367833),(1137,8389509214),(1138,3691421732),(1140,9076811514592278274198),(1142,109953914503193),(1144,999917878962102407),(1145,887265758219247657),(1146,9297717512285738139702),(1148,562980193548214313),(1149,68727664771117),(1150,9298185902038066831401),(1152,3763586205429203845164),(1153,76473081517822177854128181),(1155,3557171245),(1156,105561505325109),(1157,9445872508951536042172),(1158,117110606028852),(1161,1013428127484412057),(1162,37783064384039118644404277),(1163,990910129816936500),(1164,77380144830927622167199917),(1165,626466878298031200566765748248),(1166,6751837129488111837209),(1167,968391031631585332),(1168,8560262140434176327816),(1169,15089679859869974413318),(1170,9076770979996205916295),(1171,105561505374261),(1172,135252212367507),(1173,8449622214436684669076),(1174,7822144650911939199040),(1175,9445872497398072647721),(1176,8449622213886123122823),(1177,1472739207470129230),(1182,9335137992517187469517),(1183,5704810547),(1184,8523368657785120546951),(1186,8043753310768959438996),(1191,508929300431577105),(1193,100615582834820),(1195,7969898747490334834833),(1196,7969898769480768733329),(1198,33538796060716),(1200,563012081197359145),(1201,4132570628150711140398),(1208,139100905914420),(1212,959370085729984564),(1213,53332153090118),(1216,454892702644117542),(1217,1107986125325435030),(1218,8389492828),(1219,6644473924),(1221,463924641380319239),(1223,8855464076159572877366),(1224,436896997308817433),(1225,563017031214440493),(1226,549492486155345988),(1227,53332488609865),(1229,218254266122244),(1231,50583239565348),(1232,3320765249225241067536),(1234,328801260268757017),(1236,68725651284021),(1237,1459212463588810761),(1238,10133700633),(1239,8412616117598292582454),(1240,4612122919274463789081),(1244,508960089106333704),(1245,4169401049959085973529),(1246,824220861128753239),(1248,8523296573793340145704),(1249,972895730905170073),(1258,4612109406275618971702),(1259,106115489988753),(1260,563012082606972981),(1261,68726725288021),(1262,36876370028337545041420332),(1263,30240126844950),(1265,436889297707253777),(1268,563000535251583022),(1270,87045352525140980528250889),(1271,1491009),(1273,999887088206897294),(1274,999917329071923353),(1275,563017031214342189),(1280,68010194893611054185111712),(1282,972895731307806868),(1283,247727118711201797),(1284,328789163828887577),(1286,70126147164364874680680500),(1287,140750441553972),(1288,1153060604707446836),(1291,67077793439838),(1294,972895730301067411),(1297,288262265613172780),(1298,60480052568102),(1300,1107994922022486151),(1301,131957435981998),(1302,499956189527228460),(1306,959367336950964276),(1307,7584186415),(1308,139103321989172),(1309,309514329740787404001386004512),(1310,9445746394417134698656),(1315,563012082606833700),(1320,74357239914028594581651601),(1321,4095641102958794825772),(1322,14832083004),(1323,123709488275639),(1324,1787959291387576345),(1325,9076811516241478590614),(1326,7969952822025031721012),(1327,1026944425064693846),(1329,1080990368634101844),(1330,463918595878494230),(1331,9076843046387410083975),(1332,968391031027605556),(1333,68727060881502),(1335,124807187562548),(1336,124805576818740),(1340,68723168157741),(1341,1085491218207735860),(1342,309519165517929414302387093550),(1345,37783101232485772231630889),(1346,68724778934280),(1347,118209782136884),(1350,1108007568621101203),(1355,56631627399206),(1359,72846304040972138493558920),(1360,432397796801945678),(1361,9445746397715736666272),(1363,1031448024424554697),(1364,70126147164364328548991125),(1367,8523395679382079217814),(1368,3800466176180469702681),(1370,7969930299079092404295),(1371,3689754181594159554564),(1372,1013430326977044532),(1373,8412688192242478899252),(1378,414377900197355526),(1380,999917878961823879),(1381,117108257235078),(1383,250093509938992619872183500836),(1388,139101174472756),(1389,1040455223477985412),(1397,4612194980714644938793),(1398,103366039478324),(1400,7969961829224622252167),(1401,382851603293585412),(1402,508960089106317320),(1403,562985690569449504),(1404,46733808074805),(1405,68725651243061),(1406,68726255534125),(1407,68725987008559),(1408,14832083052),(1409,436896997912944648),(1410,4575067281746565644332),(1412,563005484866117705),(1413,1787959290313760772),(1415,436896997912944672),(1416,1837530776884428881),(1419,8191327264457543008388),(1420,1736791),(1421,123315045791168742759710764),(1422,15053052131384536842321),(1423,990910129817329812),(1424,8523409190181364228249),(1425,27179884639),(1426,309519165997576291463540981806),(1428,3173083187703512612868),(1432,508942496047636512),(1436,972895723387936791),(1437,53332421550148),(1438,1572919),(1439,279807697290302658488111005712),(1440,126457260597391),(1443,14295203927),(1445,4501460462632102674469),(1447,1085494519158644788),(1448,7969952809927987896372),(1451,53332421550112),(1452,4169387548506925228076),(1455,972895729965277332),(1456,68725651234869),(1457,118207634522244),(1458,8523368657784918974599),(1460,1153027620096835617),(1462,118210855485512),(1463,15089684372816524361732),(1464,3726625152843020312601),(1465,972888031169290375),(1466,7969898751338826883204),(1471,3579096222502500884484),(1473,463901001746030617),(1474,68727060865084),(1476,106115556671540),(1477,40134926139417),(1479,224853819244588),(1481,4132476041012858912784),(1482,968374535333232772),(1484,1071983720276877513),(1490,33852284393686771224117264),(1491,1040453574143418569),(1492,33852284380175972341948432),(1493,8523395679932775022793),(1494,56631627014151),(1495,981902929958609095),(1497,53329065615377),(1500,990910129817288852),(1501,22542136057861),(1503,109964048269367),(1506,56631425687559),(1508,7969930299079092658311),(1509,62129655259183),(1510,463924644199129120),(1511,999917878961037335),(1512,117107988676660),(1513,33853944789824383125930028),(1514,132506252222516),(1515,475422778704764485921533329460),(1519,118209782366374),(1520,360328107062009881),(1521,12282044551),(1522,67076719501344),(1526,37783064348007572846321705),(1527,14429904948),(1530,35737685041184),(1531,454889953395154949),(1532,1040449725718405270),(1534,3154452488),(1538,7969898751338826735668),(1539,138553499295951),(1540,118211393167513),(1541,8191327264457341583492),(1543,26575904863),(1544,14967038156),(1545,4612109406275618971692),(1547,8389042221),(1548,9076798001593969721415),(1550,70126220933327874010955926),(1552,968391028007673908),(1554,968391031362986036),(1555,7583957039),(1556,72846488535441621319852238),(1557,3320765249776809058336),(1558,8560262142083443769477),(1559,574473094970082798742581878982),(1563,4612194978516494032937),(1570,9335065929424986906676),(1574,563017030878896181),(1577,4132561619849797025836),(1579,959364588171894836),(1583,66800826099900788803485832),(1586,1819489987679658030),(1595,135802303840308),(1597,1108009217821393049),(1600,46733271146501),(1601,141304224686144),(1603,508960090515644448),(1605,508960090381033489),(1607,8560320698774203703348),(1611,972895730502000735),(1612,972865490711117959),(1613,8892375604550803234868),(1614,2662693),(1615,116009483796532),(1617,2029380561430840123417),(1618,9335178527112722612397),(1619,68727060938860),(1620,574473397201542205999301558324),(1622,508963389251969062),(1624,508960090515800137),(1626,68727060938853),(1627,12282159236),(1628,9076770979996407218326),(1631,62128715882575),(1634,990910679707459780),(1636,3763527634444456624153),(1638,508946894630887441),(1644,563003285842878496),(1645,77380144799411771564171424),(1646,6376087637),(1651,990910679573217413),(1655,549493036112338997),(1657,53332421533776),(1660,9335137992517187502225),(1668,1139534415213011140),(1672,574468863618817452035002777672),(1673,8707908163812835532964),(1675,9076770979996205965462),(1676,436899747228819481),(1680,9076798002144061571207),(1682,68723839262773),(1683,131957436178606),(1685,9335137996365948010660),(1690,37480869867665103407153230),(1691,1139528917520589001),(1692,508960090515251217),(1694,123709488177287),(1695,999917878961578119),(1701,1112516666678870180),(1706,8781695141207319584934),(1710,1135039063399170237),(1711,9076798003793396162695),(1714,1040449724912705683),(1720,1040455223477985427),(1721,1031445275377049801),(1723,1108005919353659542),(1728,7969898763983680381063),(1730,37936372719621),(1739,1139548160517439581),(1741,55529028624425),(1751,131957436039345),(1754,127005875388582),(1756,79169199546393),(1757,49483258191916),(1759,88859848212345678522023942),(1763,123709689569481),(1766,37782363340203724858834988),(1767,563017029805056045),(1789,1153045212618424473),(1790,68726859505751),(1801,88255274473445787856863236),(1804,55529364168745),(1809,114905475432480),(1810,122609573044256),(1814,8523364151435908554902),(1820,55528894382085),(1823,463901001746030614),(1826,47833453633555),(1831,495452590638293065),(1833,47832447000584),(1835,139103322218702),(1837,6644531285),(1844,88255274414892394825711620),(1846,423386197419933721),(1849,10805780576),(1851,427889797248696364),(1852,4027015221),(1858,1031444175731146949),(1859,9298059812248247607377),(1862,21762140573662811898560516),(1866,495452587550883862),(1868,999917878961954963),(1869,55528894382121),(1873,118211661455513),(1874,432396697558745166),(1878,37782363340203725060235317),(1879,67077793480783),(1887,68725986992210),(1891,391853303446970393),(1896,463901001410486280),(1899,3542180230654153261072),(1905,68723436609589),(1906,103912238358629),(1911,14647264289761727758386),(1912,10805780496),(1913,51682885427219),(1915,7969961814378463568008),(1931,68726725238869),(1935,328789163828871193),(1937,1035941177416278183),(1938,8389492796),(1940,162179173105668),(1941,37783027504065619404734508),(1945,127008694263961),(1952,563005485268770889),(1953,824215363167903817),(1954,68723436593188),(1955,67077122302031),(1963,454917444138770437),(1965,1787959290783539204),(1967,3542180229003945975824),(1968,8389091381),(1971,62127776325680),(1972,360328106927792153),(1975,4575080794195117850661),(1987,27112513580),(1988,12684025909),(1989,67627347927078),(1990,62129319952422),(1991,4575080794195117850668),(1992,37782510950185111554211884),(1993,391835709717291015),(1995,6913015855),(2001,463922444504735799),(2002,47831507476487),(2003,563017030409134125),(2005,62128782958640),(2007,436889300593090577),(2014,35737685041193),(2016,68725315878991),(2017,125351573757993),(2020,508958989997170729),(2021,1567320846489067599),(2022,8389255239),(2045,9482765964655509372982),(2046,1085497268072390852),(2059,9335137994714801275044),(2063,16845824150),(2065,4501469476429836591148),(2066,30240126869509),(2069,1157564208629153856),(2075,123705863905344),(2078,972878135564640392),(2079,35736879570961),(2083,2398346974699895201798),(2086,88859848225856477404135430),(2091,1040432131183337622),(2095,4706086072897458949499553295024261),(2105,382846105198592005),(2108,40136536694801),(2112,252566971723175278944067067943),(2113,29140413915141),(2129,3557064723),(2130,9335083949870810767524),(2131,6107619350),(2141,139103053717710),(2145,14161469606),(2148,3800452665382795665449),(2152,463922444504735795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690513 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45d687611789 0x1c8434281410232 0x2034338880880cf 0xc94826850b11ea) (w 0x1416286571c26 0x1c8439580670006 0x4439c87350dd6 0x5aa002c0bd00c6)) (q (w 0x1405e806300ba 0x2f419a805d06a6 0x33e2002c80b00c6 0x14746dc88150aae) (w 0x203408988090952 0xb8433680bd0022 0x141968bf51016 0x18c05e805d06a6))) (q (q (w 0x4431b80bd0332 0x176096884e800b 0x18c00282d50039 0x19ac18782e0800b) (w 0x8e44588bc5174a 0x6844838f1e80cf 0x6041a28066817b 0x2f40a08b8b0f62)) (q (w 0x19e03885ab1706 0x16ac05e83ad0471 0xeb43d7836100e2 0x1c42d580bd1716) (w 0xb843358bc4825b 0x16ac047813d8f5e 0x61e0388141017a 0x20ac22f8fcb0d65)))) (q (q (q (w 0x1e6c4588d851336 0xd9439a876b0f16 0x61c83c833518ca 0x2e2c0968be1134a) (w 0x16ac09e806704e6 0x1c40a080bd1706 0x19c197865c80cf 0x5045c185ab027a)) (q (w 0x4431b80bd00e2 0x163f2800500c6 0x4644f823f11c9 0x1ff4088854d1b75) (w 0xc440d8873506da 0xd644728f61113e 0x39dc16640638d1e 0x188458d40678d1e))) (q (q (w 0x4460988928817b 0x4342096c58b0cbd 0xea457d82e1043e 0x1b144bd413d80e6) (w 0x19342fd41878d1e 0x6661978073067e 0x78613082651301 0x27b210fc22916c1)) (q (w 0xc4c3988b030e2a 0x151c6fe821f1476 0x19a114c07315fe 0x19e7928355069e) (w 0x1cc57f821f0e71 0x1bc2d58708843f 0x196211cc3d1122a 0x87c11c81a91e8a))))) (q (q (q (q (w 0x1cc326833f0ef2 0x1bc1e8421f8752 0x87c096841b030e 0xea4039864d067e) (w 0x288c7c7889e80df 0x4b40478e78825b 0x184446a8644825b 0x200c268880e843f)) (q (w 0xd6440885c71456 0x8e6096825d0c6e 0xb8a12ec1190969 0x110409f42738b2e) (w 0xafe1de8d54851f 0xb360f78689052d 0x21c216ac0ab10f5 0x116414142db8476))) (q (q (w 0xc1e00181188507 0x19ac365856702dd 0x1d20b7ce390cce 0x159c3798145051e) (w 0x1ad45884313981e 0x1b2c333869505c2 0x984321816f0626 0x5ac30f82830456)) (q (w 0x4b60028239025a 0x13641fb84a10101 0x13ac13a8dc70aae 0x5be1df83bd0d0e) (w 0x4fc0a2828f0855 0x8e634a8b108457 0x18442068b1d0c79 0x200a130c34f0e76)))) (q (q (q (w 0xafc403431983de 0x185440883191016 0x1b2c11c856e857f 0xafc1a7873b081a) (w 0x182a11cc18106a6 0x190c709827308a2 0x18416280dd0c7e 0x1bd41158119052a)) (q (w 0xa3c0a2813f0dd6 0x2e9c40342738e42 0x94214ac8091016 0x1de42948fab06ca) (w 0x1b6c29f829519ba 0x1e741a982bf04e6 0xcd439d87390e6a 0x97211cc2391022))) (q (q (w 0xd5411c425d8006 0x2102096c005025a 0x201211cc8510042 0xa2c139c803054a) (w 0x217c010884e852b 0x204414582951106 0xa5609680051026 0x21a442d875b110d)) (q (w 0x2e9c69b8c10857f 0x215c01088468633 0x415c693402182de 0x4dc2e48c1d0d02) (w 0xef41df81ef0f8e 0x21ac4498881109a 0xcae4d68bf8864f 0xa041f98e2509c5)))))) (q (q (q (q (q (w 0x12ac28e832506f6 0xb1406e86b305c2 0x15c00a81031652 0x20240a2813f051e) (w 0xa061df83af0656 0x307415689191075 0x7bc09b82b9074a 0xefc14086d9109e)) (q (w 0xebc2b086c9100e 0xd4c19388111016 0x2222140c35d0302 0xc9e435888102de) (w 0x13e4851837d108d 0x40c02b80151652 0xebc09f8145051e 0xcce2ab8cda8657))) (q (q (w 0x30a1a2c8471ff6 0x1a0415681b90aae 0x119409b82b9183a 0xcac0bd834503de) (w 0x20241df8687075e 0xc9c40388150632 0xa0440883531016 0x30e14a812d000a)) (q (w 0x12ac256856516b1 0x102c3278a071676 0x6e62688842825b 0xa0642982a51085) (w 0x21ca14ac6670309 0x12406141b98372 0x30e00288068093 0x2012024c0110091)))) (q (q (q (w 0x5da02ac80d00aa 0x28440540498092 0x205402480a18756 0xab62ae87a28093) (w 0x200a15cc05910c1 0xdec48143278b42 0x267c2568849033e 0xe3435d432b87ca)) (q (w 0xd1617286670586 0x203c0d48e9b07ca 0x4dc0c982ad0a5e 0x2ecc31b88090f96) (w 0x11142ae8178869b 0xa921b0cb990a5e 0x200c4028005069a 0x233c4978848869b))) (q (q (w 0x1b4428e84b30916 0x15441f88470656 0x15618c834d05b6 0x1b1c2b684d50a55) (w 0x3a6c3c0866f0d2a 0xd41dc82c501ba 0x5345dd813f028a 0x60419e879b0ed6)) (q (w 0x30c0248055000a 0x13820a6c2591022 0x28741908087026e 0x20343e583bf09d6) (w 0x53440186c9207e 0x12440880c300aa 0x194794405584b2 0xa2410780d30dda))))) (q (q (q (q (w 0x2162069c1a1044e 0x1e940a6c849054a 0xa0413482e5048a 0x428c18c80d31026) (w 0x20440618fbd0342 0x15412c8049000a 0x267a024c0a1102a 0x205202ac2e3068a)) (q (w 0x9c472940498092 0x12ba050c10d13be 0x30e2a381810762 0x7ca069c327100d) (w 0xeca0f9c6170466 0x1134499881f0072 0x12400281f3184e 0x22cc1928d96844f))) (q (q (w 0x91611e867905c2 0x2adc36083251901 0x12ac254851d0a3e 0x914333866d1e8e) (w 0x534300823d0cf2 0x89c139423d9026 0x89e1e1828b000a 0x1241138b8301a5)) (q (w 0x966003880b000a 0x227c3a6830f01bd 0xb0471f908307de 0x9c612c880884d3) (w 0x19ac10385ff05c1 0x6a430b827b028a 0x9fc2ff4207834e 0x285a047c617011e)))) (q (q (q (w 0xb8412886670aca 0x6a40d38207011e 0x9c402ac23300aa 0x140248227098a) (w 0x8f42ee814c811f 0xb0c16e414d9026 0x6a474d87a505ca 0xae40478281029a)) (q (w 0x124113825904d2 0x154437408f800a 0x285c0ea829480ab 0xa9402a8547195a) (w 0x9a404785e700ba 0x124002822704b2 0x162c5e6882480ab 0x46403082c51c26))) (q (q (w 0x1dd4390872b0456 0x1ce439a86f50dd6 0x2fd409f8145051e 0x13141aa8181066a) (w 0x14024805506a2 0x1d14130408f8c0e 0x2cc4321832d089a 0xcf43ba82910c2e)) (q (w 0x34e00280d2829b 0x9120d3d0a30845 0x1774300828f09a6 0x144048813101e) (w 0x69c0d480d30572 0xd545dd8005029a 0x15402483530302 0x912069c4c5011e))))))) (q (q (q (q (q (q (w 0x1804437837b127e 0x14ec01590170bba 0x218c440819f0352 0xd54061814d034e) (w 0x12400280d30302 0x219202ac08f00aa 0x1fc047c8510d7a 0x134c12982e280ff)) (q (w 0x20fc151884681a7 0x40ac1998856829b 0x23c0a68813054a 0x1dac06e84d4829b) (w 0x34c38e87230dba 0x1a5c0b58f6e81a7 0x37485182e10cde 0x34c594858b058a))) (q (q (w 0x4fc0a2828f002a 0x5340b581f2834f 0xe42838a9683e7 0x69c0bd81f2840f) (w 0x1fc16d84c50516 0x1cc003823a80ff 0x1fc0d3c3c905aa 0x2e0c2d0884680ff)) (q (w 0x37a047c08f001a 0xe1c3b687550f22 0x134c59480dd0956 0x2e0c09f828f1776) (w 0x8cc0b5828c81bf 0x37c0bd8b83029a 0x131403f808f05b6 0xb0c0a5408f834e)))) (q (q (q (w 0x23c0d48e9b05ca 0xd4c03fc07f02d6 0x36fc31083b2811f 0x12d4335803f807e) (w 0x1bac00180010232 0x1cc439487390eea 0x1e9c2e040df866a 0x1ba408cc039178a)) (q (w 0x37c709866b058a 0xcd439c86e70e3a 0x2ca4746814081bf 0x19ac16281ad0232) (w 0xcb40be82e105ca 0xfa06fc0df17ea 0x1cc439487390eea 0x131404780de807f))) (q (q (w 0x81c01f411980fe 0x1fc2628335050e 0x15404781190b16 0xfa047c0050092) (w 0xd54047403f850e 0x124002805500fe 0x162c19a803e811f 0xd4c1aa80df040e)) (q (w 0x1fc047834900e6 0xfe002804900aa 0x51400a803501a5 0xc5c4334015827e) (w 0x202201ac8611082 0x23cc684408f801a 0x20340478861006a 0x87a01ac07f06a6))))) (q (q (q (q (w 0x1c1c52f40d38522 0x1b342598e570492 0x131440380d31026 0x3ef440687390f16) (w 0x5ac01a903f066a 0x428c37440d380fe 0x6a42c58f57040e 0xcd47de873901a6)) (q (w 0x181c03f816b006a 0x140248055007e 0x3e2c3654035902a 0x261201fc62303aa) (w 0x148467988e30c72 0xc337877b092e 0x196c39081b30efe 0x305c7b0850d045a))) (q (q (w 0xd6444f88e50582 0xdc4ef40498d1e 0x3d8419b805f1616 0x3bba01bc89f0a1a) (w 0xdc0018e390416 0x1cc411680490f72 0xb0460b8f610a1a 0x1263478359113e)) (q (w 0x305c024865b0259 0x1242c18359113e 0x12601a8005182e 0xa3c09f8705060d) (w 0xa0c2b38c0f0626 0x288c30f8c2711c6 0x202a02acc171ec2 0x126024807f82ee)))) (q (q (q (w 0x1246648aff0409 0x12601a80e3006a 0x38e44c5807500bd 0x29e416083590b16) (w 0x85c23e81fc80eb 0x214c3eb82b70126 0x5b403a880f0056 0x5ec0bf88130b06)) (q (w 0x1bc43ff81af033e 0x1b9c39a873911ca 0x29e41ac82f50b6a 0x344a03ac8071dc6) (w 0x1d402a40938732 0xc0c3168cb880ab 0x4dc273868b0b16 0xac4058803101e))) (q (q (w 0x201c03a80551026 0x1d600280350092 0x276c10a855f17a5 0x305c02a88091d7e) (w 0xd43478f47000a 0xd4071804900ea 0x38c31a820480ab 0xdac2b7407595fe)) (q (w 0x1d402a40d38a8a 0xda024c0350092 0x1fc01bcc1706b2 0x281c03f4055806a) (w 0xd84407405580aa 0x40c408880b100e 0xb0401b8e39096a 0xd403f863702f6)))))) (q (q (q (q (q (w 0x21a203ac055000a 0x21fa03fc8630472 0x10bc47140df857e 0x3ab421080c7085a) (w 0x62c14c820b0fd2 0x1e0438c873d0cde 0xc00980170f82 0x1ce439a86e7045a)) (q (w 0xd6401b8e390e76 0x1a3c160889f11ca 0x1fa001cf61182e 0x37c40580030042) (w 0xd402a80751026 0x7d2001c0050092 0x1d6c42940179ae2 0x170c7e683b28043))) (q (q (w 0x425a877505fa 0xb041ac883507fe 0x1c2c12e81b2806f 0x1dc43bb82e30e3e) (w 0xe47cb83b30cd6 0xdc13b82051f9a 0x185c65385f1182e 0x201c0068020806f)) (q (w 0x1b4c1ba4021901a 0xb2c4284039856e 0x1ffc0bd880d0072 0x1fa439a83250a3a) (w 0x3d8460b8359113e 0xdc409880b0042 0x336c36988048073 0x540bd880d100e)))) (q (q (q (w 0x238c132853f144a 0x8401c8a230c46 0x204c4058c171ec2 0xd40028003006e) (w 0x23465b40038092 0x215c423848504da 0x219a00ac88710ca 0x1a2424382971dca)) (q (w 0x21444e08841032e 0x2232010c63710d2 0xde01d8093090a 0xdc43a84850b9d) (w 0x6cc00981410206 0x17bc0cf877d0e42 0xb94792866d1f82 0x305c66484c505c2))) (q (q (w 0xc9416688028027 0x204416380730026 0x3abc75240139992 0x4c34785f10f9a) (w 0x305c7b08cc903a6 0x54010880500e6 0x2d442840139992 0x8605a8804802b)) (q (w 0x4c66482050542 0x1401a80490006 0x86010880c8027 0x29e41ab84b50bb5) (w 0xb04086854106b2 0x12d42ca40378d1e 0x9dc7cb84cb0cd6 0xff47b087210e76))))) (q (q (q (q (w 0x27dc65385f10efa 0x1a3c3ab861714d6 0x860108037067e 0x4a00ac01510c9) (w 0xd400280030042 0xd7407e40038092 0x3f044ee40138782 0x305c1708e770cda)) (q (w 0xcbc1aa868f069e 0x8601a80030026 0x1c242a5810b0f55 0x305c1728c530362) (w 0x3c9419f8355066a 0xc0108013065e 0x344054013806a 0xa1201bc8090043))) (q (q (w 0x2be4172859b06aa 0xcbc6408c1705b2 0x295c44f88408073 0xcbc01b886310c2) (w 0xc00280130072 0xe024880d006a 0x4e0028021100d 0x20846e682911059)) (q (w 0xcd417283550352 0x8619789a9182e 0x2ff451140399012 0xb840d4816500b6) (w 0xee7b08c1705ca 0xd400280b5124d 0xefc13b88108093 0x155c09b84db0746)))) (q (q (q (w 0x3f24550405589d6 0x3d8460b8a6b1446 0x212400b884a80eb 0x18dc4ec807500aa) (w 0x13ac2b0803b0092 0x4c40480390a32 0xe600280350006 0x239402f82031945)) (q (w 0xe401dd02506b2 0xe601a8003182e 0x187c4168aa111c5 0x305c00a8a2304fe) (w 0x305c01d40159ec2 0x218401080150077 0x142b080130072 0x2032009c0350006))) (q (q (w 0x1b8c286401581c6 0x78470c90a304be 0x20345d9880f0352 0x3d8400a88130056) (w 0x37413b83228043 0x266c09f83b3058a 0x150c60785670ee6 0x309c032805b11c6)) (q (w 0x305c5118bfd0c3e 0x1a3c1c687d51ec2 0x54010880d0073 0x2bac1bb865a802b) (w 0x52010c68f13ee 0x3d1451140158076 0x6a4024c1e1033a 0x149460b859880ab)))))))) (q (q (q (q (q (q (q (w 0xe407180551012 0xc00a880d01c6 0xec0098035000a 0x1440380350006) (w 0x6a42dc80488027 0xe61979046802b 0x204c01580b510b1 0xd5460b88208093)) (q (w 0x5600a804900ab 0x27dc7d280390409 0x1ac76b40498d1e 0xe041578c270a9a) (w 0x3d8401c81d30092 0x5434789f71f4a 0x3f0200ac0a10ac2 0x2c6201cc54d197e))) (q (q (w 0xc0098807002a 0x812002c005006a 0x203457f80c30076 0xc01a8013000a) (w 0x15cc33389f68007 0xe00187e4800b 0x2ebc2ae82111815 0x12fc29890bb0726)) (q (w 0x4e24c84e7163e 0x5609b868b09c1 0x19fc616831b0b89 0xefc3438bab071e) (w 0x5e2758016806b 0xa9c71f8b390d49 0x4e69b80128077 0x254c09387c50799)))) (q (q (q (w 0x1b4c6fd4049890a 0x48c242405f856e 0x1d6369874e80cb 0xf7203fcf330005) (w 0x2042046cfcd0842 0x1fe406880b00fe 0x2112050c6b10005 0xc1a980b580ca)) (q (w 0x254c24240c390fe 0x13cc41340c78006 0xe2c1dd840501bb 0x13cc04a8479153e) (w 0x49c2d840df8006 0xc0f784852186 0x21040ce806681c7 0x22d428e80e31092))) (q (q (w 0x2034279832f01be 0x213a071c07f0006 0x203407180fd836a 0x38e03f80070006) (w 0x203407181b51099 0x1942e740e38006 0x1fc00184c501c6 0x20c44938a5480cb)) (q (w 0x254c42f80890136 0x1c0f784850af6 0xebc001880d09e6 0x38c03a883e81c7) (w 0x2172071c003101a 0x2034071884d0af6 0x47423140e38006 0x179c1d781ef090a))))) (q (q (q (q (w 0x19407188770b9e 0x1fc0018073098a 0x1fc003880080cb 0x29e4031885081c7) (w 0xa031c06500fe 0x37c031410b80ea 0x2034071810b10be 0x204c03f800700ca)) (q (w 0xd4c02f85e680c7 0x1314032806310ee 0x1fc001880d00e6 0x3c940da898e80bf) (w 0x18dc001880d065e 0x1fc406800701fa 0x1752031c3530006 0x37e2a980659172))) (q (q (w 0x2012071cb750bb1 0x2034279819101be 0x146402f80630006 0x212202fc07f098a) (w 0x18e262805d07da 0x172063c5cb018d 0x18dc2c984c500aa 0x1fc00380c71002)) (q (w 0x105434f405580be 0x14742f781910f0e 0x17419788b51e4a 0x1b5c00184f3098a) (w 0x144400835d000e 0x163c1a384c500aa 0x203402f8027000e 0x19202ac00300fe)))) (q (q (q (w 0x17c2e580550322 0x156001880d09e6 0x22e4032c1590005 0x10f40248002818f) (w 0x36bc26b4049891a 0x123421e804900a2 0xc2e781b903de 0xd4c024c3470b26)) (q (w 0x2034039805f00aa 0x38a028c07f098a 0x25418a84f70382 0x21841ac831081bf) (w 0x24b42f3868f01be 0x12402886ef05b6 0x131402f859300aa 0x1fc001880d00e6))) (q (q (w 0x154c06340499022 0x15605a800280a3 0x107c1fa839307ad 0xc02a83bd077e) (w 0x4ac266815680ab 0x1f440c6815480bf 0x49426e853f00f6 0x2d94565805f1082)) (q (w 0x202c34384e90932 0x16d402480550006 0xd1c18e880280ab 0x17e02a85b50092) (w 0xcbc0ce83ed00cd 0x15e4424884100ba 0x124262805f0a8e 0xd9a02fc0550b6a)))))) (q (q (q (q (q (w 0x88c0bd82790f52 0x1c40181ef207a 0xc04a84f500aa 0x1561a9805f077a) (w 0xadc36a405f900a 0x63c192836f06e6 0x1ee0018561113e 0x15440280070092)) (q (w 0xcc30440558b6a 0x151c2bc88028067 0x15602a85b50092 0x202c03fc4e90b45) (w 0x156001805f00aa 0xce27a818f0065 0x17e1a9807310a5 0x16d402f80c310a9))) (q (q (w 0x127c470405f80aa 0x2544908c2f0eb2 0xc1df88ab09de 0x15402f8025077a) (w 0xd205ac5b50092 0x2d400184ef1822 0x2541de83bf1242 0xc02f802509de)) (q (w 0xd602a85b50092 0x9202fc0550a31 0xc01a805f0d62 0xd602a85b50092) (w 0x13bc0928c090aa1 0xef41df8921016b 0x1b2401284ef012a 0x12402a803500be)))) (q (q (q (w 0x216a01ac0030b6a 0xd440840559a4a 0x146279805080bf 0x2252061c80d0336) (w 0x19202ac03500aa 0x196001903d023a 0x30aa063c1b51019 0x113c77840df865e)) (q (w 0x336406f85450ade 0xc27a806502f6 0x214453c8a5280cb 0x37e6fe885b107e) (w 0xcfc2fb864d0e11 0x31341a78841027a 0x37c1a9832f00be 0x37e347803515fe))) (q (q (w 0x20fc42880110c19 0x38e02483530023 0x4407181991081 0x217a008c0df0092) (w 0x1c008805d1002 0x1ca432687488023 0x238c1d486210d46 0x151c03d884b1082)) (q (w 0x4400380c3006a 0x151c7d140498006 0x1ec028880c80f7 0xeac02e886d031e) (w 0xd400180110092 0x1c3c0ae4011800e 0xffc7a38f2b1826 0x29e4779889f06ae))))) (q (q (q (q (w 0x151c3478dfd00aa 0x67479588b48093 0x20fc03e832f069e 0xc6fe80491096) (w 0xac2024c007006a 0x11e428e819101ba 0xcbc42688b50716 0x203459e883f00c6)) (q (w 0x9c27a83d30092 0x25401980030022 0x465a380030022 0x31c019cf43100d) (w 0x126001801100be 0x12406380651009 0x17a024c0030022 0x254c2f040338066))) (q (q (w 0x204c0b686750a66 0x13d404a8811137a 0x15ec40685470066 0xc00880350092) (w 0x2052008c80b168e 0x4428c40338786 0x12659e88028023 0x42028c027101d)) (q (w 0x1fc01240558142 0xc024801100aa 0x2034221881480bf 0x2032032c00300c7) (w 0x27cc080407b89da 0x155c4618b41003e 0x1eec5af85a3024a 0x63c0088035101a)))) (q (q (q (w 0xc02a807b0006 0x156024805f0022 0x2d4409846f0a11 0x1a2c01a88110aaa) (w 0x4402a800309de 0xd4057802480bf 0x96008800300aa 0x1a2c01a81e30c1d)) (q (w 0x4400180550256 0x17c012880c806b 0xd47398ef680fb 0x44001805500fa) (w 0x9403d805f004a 0x46008800300be 0x96423835310ad 0xd627484ef0d4d))) (q (q (w 0x7343ee85b90fc5 0x2b2c2d086bf0f52 0x1264008802715e2 0x42ec25d40558006) (w 0xb8440787a904ce 0x4479180d71d36 0x4ac24c8d171972 0x15400189f50d16)) (q (w 0x2b2c6bb894480ab 0x126468b80551282 0x12434580030256 0x113c3e54055900a) (w 0x20245ab856f0ef2 0x255c048833d1646 0x17e00180110256 0x1edc0e485fd1f85))))))) (q (q (q (q (q (q (w 0xfc452873b1026 0xe8c40486af1022 0x1a2c41b84df0a7e 0x3ef419a80030256) (w 0x1b6c5e6407b8022 0x408c51687090cc6 0x2044034851f007e 0x1ec24488090952)) (q (w 0xc05a83351f7a 0x15400880490d16 0xfc40488e22807f 0x17c080802d010e) (w 0x2abc318853f016a 0x1a2c01f8d65077e 0x15400180490256 0x203402a86a7100a))) (q (q (w 0xb401a8002805b 0x11cc36b402d901a 0x28042c0857f080a 0x155c00187bb09da) (w 0x147445a8814806b 0x12434588e9006a 0x64409284ed0f52 0x2e201ac003005a)) (q (w 0x18c40258b2120ae 0x440a985170106 0x13b40928e990322 0xc2ab82130d06) (w 0x2f7c21f88ca807f 0x2b472b404b82f2 0x12c19d847518be 0x1a0c01f8101003e)))) (q (q (q (w 0x295c74c821311d2 0x13b401a80490d16 0xc0c881250f76 0x7e402802d0aae) (w 0xb630b803b0021 0x203a01ac8fd0021 0x5d201dc0111b36 0x417c478800f02c6)) (q (w 0x2d420286730ab6 0x13bc00881c90bba 0x302400f818f024a 0xee401803b0006) (w 0xc277802d1021 0xec01fc8031026 0xd6475f81848077 0xb046cd888510e6))) (q (q (w 0x12245fc835d0022 0x18c449085d3003e 0x13bc6b281251c5a 0xc34380b5077e) (w 0xfa01dc03b1006 0xec3dd875b077e 0x11b201dc01f0006 0x63c604803b12b2)) (q (w 0x7c00184ef024a 0x15ac4668e868077 0x147420b84091596 0x222c20284bb140a) (w 0x155c2ae855b04ce 0xec01a85df0a7e 0x7c001818f024a 0x3e2406440358932))))) (q (q (q (q (w 0xfe3678003031e 0xfc85d855d0bbd 0x63c092803b006a 0x1a9a01ac01f0006) (w 0x12e031803f8076 0xd600f80350006 0x12a02ac39f110d 0x7c001803509d2)) (q (w 0x1cec2d38240806b 0x23e46cd8f4706ae 0x12e347801106b2 0x314c580405f9022) (w 0x156c4428e850976 0xd5c2ef85570aba 0xd6447c803b1b36 0xc0c781250022))) (q (q (w 0x17e02f8499003e 0x12c1cf40698c6e 0x2f4438407b8076 0x1cec29f855711c6) (w 0xec6cd83570bbe 0x494008835911f2 0x1f600f8003031e 0x18dc034807b1022)) (q (w 0x3f3431086a480d3 0x37345f6407f8022 0x21c4443835700fe 0x1a427684e900f6) (w 0x23e431b800306b2 0x331201ac011006a 0x10140a88539072e 0x110c2ae855b1112)))) (q (q (q (w 0xb444788970bbe 0x494008803b1b36 0x204400f8003031e 0x17c03e4069806a) (w 0x1a4408802d0096 0x29c06c8254805b 0x4540bc85ef0b12 0x14fc0f285bf0fae)) (q (w 0xa4c45d87cf10e6 0xae402c8f8d0c2e 0xec262813b02a2 0x7c001818f024a) (w 0x440ec8d9b1c7e 0x7c00184e900c6 0x13b401d80548097 0x285a02ac00309d2))) (q (q (w 0x1a3c1ff807b1646 0x185c0ed8ac480b3 0x234443888891b9a 0xd5c47c807f00b2) (w 0x13b427480550096 0x13140018359005a 0xec008803503fe 0x345c4a2402d9006)) (q (w 0x2b2c34381251aee 0x13a4016849916ca 0xf144e140358006 0xfe01a803e8097) (w 0x15601f8065003d 0x1a1c6bb804b0809 0x2032025c003024a 0x1b4c409403f807e)))))) (q (q (q (q (q (w 0x13b42ab804b1546 0xc0c7802d007e 0xd5c480404b803e 0x27641ac868f19de) (w 0x202401f8c7b0912 0xd402a88f90096 0x1a1c2da80110006 0x1a9a016c803005a)) (q (w 0x140416b825b09d2 0xc00f812b031e 0x31ec406803b005a 0xc016868b1d46) (w 0x202a016c1c5003f 0x24240164035803e 0xf449185a68077 0xb14457897b1f82))) (q (q (w 0x148415d81170cda 0x151c45a8f25069e 0xc09d8aff1bfa 0x200a01ec32f0022) (w 0x3bcc1a0403b8076 0xd400883590a8e 0x12e03a8812807f 0xfe01f880d0006)) (q (w 0x2ca028c051100d 0x23e425180510c1a 0xfc00180110faa 0xee016803b006a) (w 0x14b46e785210bf1 0x4ec0378229030e 0x2bfc34780110006 0xee01d8802807f)))) (q (q (q (w 0xc41c689a10615 0xc09d868f15fe 0x160088641000a 0xee01d801f0a31) (w 0xbd4406803d0059 0x19a01ec0350076 0x4437e81a100de 0x201c016832f006a)) (q (w 0x30a2028c003004e 0x17bc408822101ba 0x22d4792806f0a3a 0x201c02887cb08fe) (w 0xd400880271026 0xf4279802d065e 0x442dc880f0006 0x17a40904051805a))) (q (q (w 0x2cc43af8027100e 0xcbc01e856100a2 0xc09d835d005a 0xbd401f402d8022) (w 0x4201ec0350076 0x22c00740218042 0x13d4078903d1b02 0xec403818f007f)) (q (w 0x14601688050006 0x15600885e90079 0x15401e80050069 0x7c4068051038a) (w 0x8401e4005805a 0x7140288005101e 0x16016801f101a 0xb4002804b1009))))) (q (q (q (q (w 0x3d8408740218006 0x71401f88070042 0xc0168005206e 0x1cc01d82f5003e) (w 0x393a001c011006a 0xc40440059132 0x34aa001c03500e6 0xc0df837914e2)) (q (w 0x494133843a8023 0x27bc4288faf0fa6 0x9c01780f90022 0xdec40a89172176) (w 0x4a2008c00314d2 0x3e40df85eb0a6e 0x178c24c84e9004e 0x44012401f8006))) (q (q (w 0xc0178815188a 0x2d941e287d88023 0x5ec2ef40218d0e 0x15ac2b881030a7e) (w 0x217442d84530f92 0x13a44f7883f10a2 0xc01789170a3a 0x9c0178011004a)) (q (w 0x42ec010801f188a 0x12642f18815122e 0x1da008c00309d2 0xc00880258d16) (w 0xc34e4011838a 0x13ec2408e85046a 0x1a1c2c78b4f01d2 0x20a4654402d8006)))) (q (q (q (w 0x163c1c884f10ba6 0x126c00740358006 0xe646a589248077 0x12641c8804109ce) (w 0x3a01ec003037e 0x3574154890d14ce 0x8bc2e584390822 0x6fc343858f068e)) (q (w 0x301c297403f8006 0x1f92006c00d1ae6 0x2f4430d40118022 0x12e4178404b8ea6) (w 0x15601e880680a3 0x14600180510d81 0x1a0402883530565 0x1c9c1bc8d2b0cf2))) (q (q (w 0x14600181bf0c02 0x185c1ac84530b39 0x31dc03684a71026 0x6fc2b0880515b2) (w 0x18aa02cc0030932 0x138c25b80470386 0x304409a8d21078e 0x429463b803d0932)) (q (w 0x3c17582d114de 0x2b644bc82f301f6 0x26a023c003037e 0x11c1a381f114ce) (w 0x31dc17980fb001e 0x215c56c897914de 0x2012023c003037e 0x14402c8047061a))))))))) (q (q (q (q (q (q (q (q (w 0xd4c0088055102a 0x12e001804a808f 0x1c40580471006 0x352c1824007902a) (w 0xb3c0df83910732 0x84485d40478006 0x1466b9804109ce 0x14202ac02b100d)) (q (w 0xa9a028c8070006 0x7ea02cc7c916fe 0x17e24c839b04ce 0x157415683cf16c5) (w 0x146028881480c7 0x5c42ad831f02cd 0x19ec56c837080cb 0x440b980030d9e))) (q (q (w 0x19e40a8051000e 0x204c02cc42700b1 0x2fc17840699072 0x18c15681c70206) (w 0xc24c8bb92176 0x196053806480c7 0x3cc61081cb09c6 0x64c1d1837b00c6)) (q (w 0x204c3e589bb15ea 0x2044343858f00da 0xd4c40282b300d2 0xc03884990946) (w 0x1a2c1fc881280d3 0x1a424c88030302 0x1a2c45183f880db 0x1be24c885d107e)))) (q (q (q (w 0xc4018139150d 0x1a4036806f15b2 0x205403380030946 0x19e00380510022) (w 0x205403381691019 0x5e40538a0c80d3 0x40c29f858912f2 0xa9c0ff85bf033e)) (q (w 0x185c0ec88390f92 0x1b600183d30b6a 0x17c4d2812f1831 0x1a1c24c837b04ce) (w 0x40c03283ce80df 0x3cc07d8141001e 0x19600186870932 0x18c5dc83c52175))) (q (q (w 0x221c2c7806f00ca 0x17a43ed819300da 0x20141868ad91112 0x44038881506a6) (w 0x1a4033800700a2 0xc5c40140078006 0x20540338007101a 0x3ec2e64007838a)) (q (w 0x3c2878d5e8023 0x178c29b849d080a 0x7c274891700a3 0x247c028406381f2) (w 0x3e400f84e9122e 0x7e00181bf0fca 0x247c00181bf00c5 0x7c40540518006))))) (q (q (q (q (w 0xde464d834a803f 0x91c28a40638006 0xc94168806306a6 0x9c53882f305de) (w 0x6fc00386a101f2 0xd4c3f640678006 0x7e00f806700d3 0x13410d804f02ad)) (q (w 0xd2c1cd824b001e 0xbbc24e8a5d05a2 0x3e427982f3193e 0xc0df80070d42) (w 0x7c40687e5009f 0x19e0018bd4803f 0x2a9c2788dc71951 0x1b600183910732))) (q (q (w 0x7e0018183003d 0x30440c6838f0bbd 0xdec7d781250fa6 0x13a4534891f0bc6) (w 0x164c1a9847110aa 0xc013801f0946 0x2c0108e8480eb 0x13a424c8b65001e)) (q (w 0x2e00185e314d2 0x112409281910bbd 0x215c274800b1572 0x9c03a835310aa) (w 0x3f3407b400b8006 0x1c2461b89628043 0x27a428e85210042 0x238c864835706b2)))) (q (q (q (w 0x164c2a3835308e2 0xc07c80070946 0x22d41928b5080eb 0x1c233857f0a3a) (w 0x2ae420285590322 0xc27980f91256 0x17a423487d280ef 0x1dc36b885d0b0a)) (q (w 0xd4c23881910ab2 0x13cc55c892b080a 0x3e40058075101a 0x1c35084a30b26) (w 0x2e3f28003003e 0x258a00fc0030305 0x7c00540218042 0x8bc45685ae8017))) (q (q (w 0x6fc00386a1068e 0x2f4401d40758006 0x86c14e84348077 0x348469f8ac918ee) (w 0xbc40240778006 0xf4435407b8006 0x2c9203ec0551102 0x1a3c4328ca7071a)) (q (w 0x24c2f78ca680ff 0x29ac1ab835900fe 0xc0df80070c2e 0xd4c01f885080ff) (w 0x1c350803d10d2 0x218c1cc8d10807b 0x6fc2c9807f007a 0xf6001807d0c6e)))))) (q (q (q (q (q (w 0x1d421c897900bd 0xb4c07982ee80bf 0x17440f4803a80fb 0x2cf415b8577043a) (w 0xc0df82f506f2 0x204201dc5b51026 0x2172016c03b005a 0xb44498353007e)) (q (w 0x202c01d80070d42 0xd5c3d88b3e805b 0x114c613861706a6 0x163c1a3805e8077) (w 0x18dc0df803b1022 0x202c01e880d0006 0x382016c00b005a 0x26201dc10d0906))) (q (q (w 0x3c9415b832513ae 0x8bc1a985ef10ae 0xac0668161110e 0xbd4251803b1112) (w 0xc00381bf0276 0x15602a8812807b 0xadc11280571ca5 0x17e00181bf06f2)) (q (w 0xf6016803d0015 0x32c4c888b71cd9 0x1fe08680390a8e 0x20cc3e5817f1151) (w 0xc0df88070732 0x1b545074083967a 0x20c4f188050f96 0x43400386a106a6)))) (q (q (q (w 0xf431b800b005a 0x14da016c80d0006 0xf60018a5b17a2 0x3c008c0030021) (w 0x155c03b803d025e 0x2cf4405849909ca 0xf6001802d037e 0xf4409805f1679)) (q (w 0x72c25e403d8016 0x1264272851d00ee 0x128c402880b13d2 0x29ac1ac853f0006) (w 0xc1a98007037e 0x204401f880a80bf 0x17c00386a1100a 0x23ea01fc3530c6e))) (q (q (w 0x124430c8dbb1d4a 0xea45328419103a 0x8c4127869880bf 0x10444bc8613141a) (w 0xd1c11780750872 0x6fc00386a10b1e 0x204203bc0030c6e 0x201c03b84a300be)) (q (w 0xf4036803f021a 0x2c003802d0ac2 0xf6001807c805b 0x20e476885ab1751) (w 0x32741c4403f80e2 0x3047b4801b1cd2 0x76441c8ed1007e 0x2e2c408800300e2))))) (q (q (q (q (w 0x6e2c984a300aa 0x2ee201fcb8b00a9 0x1bc0328ffd0f3e 0x163c03880070f96) (w 0x17e405817f02f6 0x202c40284a51019 0x6c01f817b00be 0x4456d401b80aa)) (q (w 0x6c409401189ca 0x139c64b8a6a8037 0x1dc4084403f8082 0x3f34335873105fe) (w 0x329c2e185bf0bea 0x76430b835706b2 0xfc408404190fe 0x1040018007100e))) (q (q (w 0x201a01fc0070036 0xfc00d8637001a 0xd4c40580070d42 0x20e2006c00b005a) (w 0x20bc2df403f80b2 0x20e430b819f194e 0x6c408804183b2 0xf4c31b81ff000e)) (q (w 0xb41a9801b001a 0xc4f440598016 0x17c5c785a680bf 0xabc542845312c2) (w 0x44406406580e2 0x202c003801b00ca 0xb41a9800d00b2 0x23ec062400d8016)))) (q (q (q (w 0xec752868f130a 0x164c02a8071150a 0x1c08690a70946 0x264484086f88023) (w 0x103a00dc10d012e 0x16643285d30686 0x204402c8035100d 0xe400d86370d42)) (q (w 0x95c08690a70022 0x114c5414035800e 0x1c42f481431ebe 0x429c0088039006a) (w 0x340868353005a 0x1faa005c0070016 0x11a006c04b00a2 0x186c3f78bd103da))) (q (q (w 0x6fc2c98647146a 0xb9c4b140118006 0x2bfc2d385210e5e 0x151c6fe856d161e) (w 0x14c32080ba805b 0x1d4426884b08a6 0x29c440682d100c6 0x13c51a8c5705e6)) (q (w 0x128c2c980f9005e 0xc0df80070d42 0x3440580110fca 0x460018024801b) (w 0x2c40588030fca 0xd60058802804b 0x2bdc069814f04f9 0x11ec43480ed064a))))))) (q (q (q (q (q (q (w 0x164c017802708e2 0xc00382630946 0x82013c00d0fca 0x216c28e8521049a) (w 0x37f457f8f43116a 0xc9401780f90946 0x98c003800308f6 0x203401387e50006)) (q (w 0x940058035001a 0xc9452a835a8017 0x1f94001847b09e6 0x2e00380350016) (w 0x362a38c870059 0xdec65385890401 0x1e2430b87e703fe 0x26a010c3d30b6a))) (q (q (w 0x202a012c1ed17c6 0x51c40840278096 0x11c40380271026 0x941bc826303da) (w 0xb3c058803d001e 0x2472012c003037e 0x2c45ca40278006 0xb3c4058a87057a)) (q (w 0x2042016c0350006 0x1c13180550782 0xa6c42840398006 0xae00186370056) (w 0x98c00380311021 0xe4001802b1026 0x2f8c55a87028063 0x371c058800f1792)))) (q (q (q (w 0xe442788aa71192 0x98c4038811101a 0x204c0188003059e 0xd401680390056) (w 0x98c016811f0057 0x29ea018c003006a 0x20144098b8b02f6 0x204201cc003101a)) (q (w 0xc31b82630042 0xac01380310072 0x2c01a8025005a 0x2243014007800e) (w 0x7a4370400b801e 0x134112809b1422 0x7ac4b840218006 0x2c04480f50136))) (q (q (w 0xc24e8021001e 0x9600388088043 0x26a015c9ef00f5 0xac3f2402d83d2) (w 0x15242b18d348057 0x16fa018c617054e 0xd630b81d91cb6 0x258a01cc0071631)) (q (w 0x1c201403d950a 0xacc641890a808f 0xc4f7851d008e 0x12e47d895c808f) (w 0x9440a868f016e 0x16a2027c003008e 0x2b645b4405197ca 0x1a3402880030d9e))))) (q (q (q (q (w 0x12433d86cf0d72 0x94023804f0c02 0x11e40180030056 0x101c347804b1169) (w 0x12e0018007102a 0x10c1f580e70289 0x86c27f8057010a 0x1a640f483470732)) (q (w 0x6fc003813b0ac2 0x161c40340438006 0xa74021800f0bca 0xb4c1688ca5046a) (w 0xbac63b867d0d06 0x1cc28e82b3100a 0x2042021c003037e 0x13fc409880b04de))) (q (q (w 0xdec21c83470732 0x31dc53784ad0952 0x1584021880515b2 0x6fc03980070276) (w 0x29643be40438006 0x185420e8d34809f 0x1462c98b990a5e 0x41404f861d0f29)) (q (w 0xb7c1d081410aca 0x1c42298f6906fe 0x13a029c51f0a3a 0x14bc028841d0ad2) (w 0x14c40380311022 0x147c15988131016 0xc03986a10b26 0x33c02281f88063)))) (q (q (q (w 0x111421b862f191e 0x14bc46e88cf0ba6 0x201c408858f1732 0xc039880b006a) (w 0x18542008e68806b 0xfc69a87211022 0x14fc2a18c0f0746 0x26e44cb84ff06fe)) (q (w 0xf4c03884531962 0x202c3e5809d006a 0x1cc35085610b26 0xc44098c8b0276) (w 0x94003804b0086 0xc01589ef008e 0x237c17940259006 0xbba015c003000e))) (q (q (w 0xc17940318006 0xfe00180ee806b 0x3ea021c00301e5 0xc16940458006) (w 0x12e00182ce808f 0x2b62027c00305a1 0xc3ae40518006 0x156001897080a7)) (q (w 0x1cca02bc00314dd 0xc55d40598006 0x1960018b0480c7 0x2a2036c0031711) (w 0xc602406f8006 0x1de0018aec80eb 0x2f5a03ec0031849 0xc48d40838006)))))) (q (q (q (q (q (w 0x21e001895c810b 0x2432044c0030981 0xc51c408b8006 0x24e00183388123) (w 0x2f4204ac0031361 0xc14d40978006 0x26e00181488133 0x2fba04fc0030395)) (q (w 0xc50740a18006 0x2b600180f88153 0x6fa057c0030871 0xc01740b18006) (w 0x2ce00181bc805f 0xba205ac00301d9 0xc24e40b98006 0x2f600182188177))) (q (q (w 0xbb205fc003036d 0xc12140c18006 0x31600185ba8187 0x1e82063c0030c51) (w 0xc3fb40c98006 0xe64498800a8007 0xb2065c0b10176 0xac0058055009a)) (q (w 0x2032005c0b10176 0xfc0aa402d804a 0x2dcc03a88b9001e 0x1360038518807f) (w 0xd1c01086b70055 0x41ca010c0b1045e 0x1cd41d386e90d0a 0x2012015cdcd0e72)))) (q (q (q (w 0xb41a9806780ce 0x2ee186881480eb 0x1d640180751025 0x1a9466e84250a9d) (w 0x212066c617054e 0x216016830d06a6 0x2c05e812511a5 0xc341a987ed09da)) (q (w 0x9440a8085005a 0x5c01080688017 0xc3403a86370016 0x235a005c02d102a) (w 0x19cc33f8395151a 0x17bc2d685b30aae 0xb42758075194e 0xc9402b85ac8043))) (q (q (w 0x15e35486ad0bde 0x2c1cc80b10041 0xb406587f90c2e 0x10cc489402180ea) (w 0x13b436b87bb0322 0x18dc350802d005e 0x8400587e500ea 0x8400b80c68043)) (q (w 0x18dc003800b0d42 0x2012005c02d00ea 0x8601683530176 0x205c040812f0df5) (w 0x147469e81970c06 0x1a3c016880500ae 0x2c41cc802106a6 0x1e4c281852680af))))) (q (q (q (q (w 0x17d4373808700be 0x238c1ab8025194e 0x1a603a83590c2e 0x57c08282c91035) (w 0x77c66e81330056 0x17d4403822d0e1a 0x185c4718357194e 0xd4c010806906b2)) (q (w 0x2044005805700ea 0x8d402780828057 0x1f4c0ca81bb053e 0x2efc666835310be) (w 0xdec0648aa90016 0x10441ce80230052 0x5c00380b10b5a 0x2bc03a8637005a))) (q (q (w 0x2e015858f068e 0x214c2918eaf1b75 0x1a3c0038353130a 0x1a84309823700ea) (w 0x2bc2f784110016 0x5c1a380c90b5a 0x1c058802b0b1e 0x2e01680750c6e)) (q (w 0x216c30b82f90d49 0x5e00b88068047 0x2e2a014c44b1ecd 0x1ce2015c7190316) (w 0x50a027c28904fe 0x1a540c5866f05f6 0x266c579877d0e2e 0x75c0e887390346)))) (q (q (q (w 0x13c0148f1f1412 0x502014c02b00e2 0xbc0114057820a 0x13ac5e78e948047) (w 0x218429e81d90d4a 0x1a6262887514c6 0x2042041c3011d29 0x940038069019a)) (q (w 0xb400584c50c6e 0x10443a406980ea 0xf4c0ff80070fe2 0x3343fc40418c6e) (w 0xac3c78028810b 0xa6038805706ae 0x17a40208085019a 0x942c9802300d2))) (q (q (w 0x8403a8353098a 0x5c011c02d0016 0x5e03a8637005a 0x13c33782f70419) (w 0x141438a87190f06 0x1a3c157805f0316 0x2a141ab8a7d06ae 0x17a40388b8b055e)) (q (w 0x164c429802f0fe2 0x841a98025000e 0x1d401185b50016 0x4945284007802e) (w 0x64436b87d3147a 0x1a1c3f2802f09da 0x17a401486370d42 0x8c2da8017000e)))))))) (q (q (q (q (q (w 0xb400580250b26 0x1341a980750042 0xd3c03240079006 0x2f7c0e78209047e) (w 0x1c050880a8017 0x139c58b40078072 0x84441d401780fa 0x34dc0218097002e)) (q (w 0x3a009c01309ce 0xc200bc08b00ee 0x122010c0450166 0x3a011c80b0142) (w 0x12c2d280210222 0x1c40740258d16 0xb647d80868057 0x123c06d8b4b0955))) (q (q (w 0x82402d899b027e 0xadc3b44031841a 0x2cc01a403980a2 0x30c00b4035801e) (w 0x106025868b0b4a 0xdba009c0131029 0x10e04e87cb056a 0x1b4403835d0f62)) (q (w 0x2024011801f0026 0x25457e8f908027 0xd5c2c581dd1e8e 0x23c4325853f1022) (w 0x116003880f0d1e 0x27c00780470181 0x1a3c03e84e7008a 0x2fc05140458932)))) (q (q (q (w 0x1b5406a865508ee 0xad405380790ca6 0x1ec404e87cb0152 0xd2004c35d0012) (w 0x26546dd40358116 0x148404485f706f6 0xd419286ad1e4a 0x1144038009013e)) (q (w 0x1264347880f1006 0x202400386a10082 0x2034011801f0026 0x4e037801e8013) (w 0x203400480070046 0xd600f80228013 0x1a3c292802d016d 0x1847ad402d902a))) (q (q (w 0x5fc69c8c0f028a 0xe4409835d0086 0xd4011802d00a2 0x28440140098012) (w 0x4a004c80d0012 0x2dba009c80d000e 0x62c035894f00ae 0xff43be871b14b2)) (q (w 0xe0c4c38f56805b 0x2400980228073 0x4e01980099016 0x143c586490ad9) (w 0x188457e8f871e56 0x151c2c588e3069e 0x36d2002c007101e 0x10e025804183de))))) (q (q (q (q (w 0x1600288031022 0x236406289530171 0x3d0c03985e710a2 0x15e442d4045898a) (w 0x143f6883f008a 0x2cf400480130a8e 0x11842908b92800b 0x2f9468c856f001a)) (q (w 0x1a3c00485470302 0x4c0028b3d100a 0x365a38008800b 0x1a3c57f8af701c9) (w 0x11405a8802808b 0x14402800906a6 0xec00f40058026 0x116002800d0012))) (q (q (w 0x11e1e980991005 0x200c02580210c49 0x11402384fd00c6 0x24002802f098a) (w 0x1c401e4021800e 0x11c40188071e86 0x37f457f805f0a42 0x11400f802106ba)) (q (w 0x860048005001a 0x1c02580411119 0x3d042bc8874805f 0xbe7a18547005e) (w 0x189c04a80d10f71 0x1c44718a8504d6 0x173c04c8f43005e 0x7c01d8547098a)))) (q (q (q (w 0x1400480210026 0x2e143a589d4800b 0x17c434785471d5e 0x2459e80218056) (w 0x1f2a009c013000a 0x43403f89e30152 0x7c31b86a10daa 0x240028013001a)) (q (w 0x148430e801a805f 0x151c7638095081e 0x3400f802f1562 0x8400480050026) (w 0x2c6400680050012 0x2b3a002c80d0012 0x6ac5fb866f0922 0xed2004c6e900b2))) (q (w 0x39140a184cf00e2 0x367c981070926 0x202c1a980111005 0x5440140118fca) (w 0x20542ab84eb127a 0x13800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(1,125351036977176),(2,224),(3,229),(4,303093244386795249618785797751792921459034862909538310),(5,4361171204641261648478064454516777),(6,98531217826219024204374035),(8,5771894808),(9,1085485721186172982),(11,117110606282886),(14,8322342999),(17,1572950),(18,118211795673128),(19,824198868345626649),(20,153824579533689113707901861212930596610064),(21,100),(22,2292149996903890472584090621255684),(24,65965413994887675077028872884362354692),(25,1015895),(26,704536),(27,123708547711060),(28,55531041792005),(31,118760745992345),(33,15503646760),(37,1499315),(41,12617965732),(42,16980091054),(44,1787960941527588882),(46,117659959001142),(51,16175079488),(57,712789),(59,12617924741),(61,1253440),(64,110510717607976),(65,67103352950386161659338790),(67,4094091308),(70,68724778934340),(71,123709488177236),(72,16980385985),(73,59927679180846),(75,14295408774),(77,959350843404001413),(80,1761463),(82,5476443726140886613743508215889926),(85,1013427572224737344),(86,14295441557),(90,12281454625),(93,123708011151415),(95,1085495065156059176),(102,34155954865785307285348393),(117,37782068160763452509765676),(127,9076870067983295496291),(137,123709488275510),(141,972865490711117864),(182,132506789158952),(183,1040455223410761768),(196,508966138433806377),(243,100617059360808),(246,100616522227752),(247,127005875298344),(314,1040455223679312073),(318,49483258273836),(339,508963389050380329),(341,1824008432324231172),(388,118209782268051),(415,68726389661775),(436,463926289104052231),(455,1040453574210543748),(469,126458199507046),(472,51682885181459),(487,1040453574143393927),(490,3468379744110390091845),(499,594281041702271853163058503697),(521,563012082606973001),(528,8389271631),(611,4612113908225106485294),(621,999917878962077846),(652,1753300),(653,100617059221544),(712,9224480048822248685746),(722,118209782013992),(797,68916741670850387210453124),(812,4612149944720384540716),(840,1842040971433844782),(895,3318031),(900,405366851309518892),(922,217707194990636),(924,222105241501740),(925,224854020571180),(928,68010231787098102293971092),(998,68727060865116),(1035,8302025744948517216416),(1104,8523409190731657134287),(1114,8389361724),(1142,109953914503193),(1217,1107986125325435030),(1218,8389492828),(1225,563017031214440493),(1229,218254266122244),(1237,1459212463588810761),(1239,8412616117598292582454),(1271,1491009),(1300,1107994922022486151),(1307,7584186415),(1315,563012082606833700),(1323,123709488275639),(1342,309519165517929414302387093550),(1350,1108007568621101203),(1412,563005484866117705),(1432,508942496047636512),(1462,118210855485512),(1464,3726625152843020312601),(1474,68727060865084),(1501,22542136057861),(1509,62129655259183),(1519,118209782366374),(1612,972865490711117959),(1619,68727060938860),(1626,68727060938853),(1651,990910679573217413),(1754,127005875388582),(1766,37782363340203724858834988),(1851,427889797248696364),(1879,67077793480783),(1931,68726725238869),(1938,8389492796),(1993,391835709717291015),(2003,563017030409134125),(2063,16845824150),(2131,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2690513 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0xc2480f81ef0b21 0x1dc00784a10262 0x1c025868b0b4a 0x2f7c0f38054801f) (w 0x200c007c04b001e 0x23b200ac353102a 0x54401801b816a 0x4e1a980350026)) (q (w 0x260a00ac08f0009 0x2a3428d8081017e 0x200c3458557026e 0x7e00284eb02da) (w 0x8600281131085 0xbe01080251011 0x26bc584808d04f9 0x1c3478fa71082))) (q (q (w 0x7c01780a10077 0x7e1a980130056 0xda432c85230555 0x155c09b84db16da) (w 0xd3c1aa8bbb0e72 0x13ac00a8803016a 0x1a3c7d3800507a6 0x295c0138860805f)) (q (w 0x8601a80050042 0x3ac2108b71100d 0x2f7c0e7803106be 0xd3c1aa8bbb0e6a) (w 0x8401d804b016a 0xd47d3801f005e 0x4c34783530056 0x7e03380048027)))) (q (q (q (w 0x4e409880b0026 0x228404b874119cd 0x12642ab83cf071e 0x2b408d402189ca) (w 0x131428c819109e6 0x9e3f28013000a 0xbe262835300b9 0xbc021801d0755)) (q (w 0x19ba00ec013098a 0x1cd424883b100b2 0xd5419f87091cee 0x1a3c7d383530b16) (w 0x20440158013069e 0x7c00e89ef0086 0xcc009401d804e 0x55404d863a804f))) (q (q (w 0x6440ad8c99007e 0x1f9400384f3015a 0x4c2628519000a 0x39dc1d88008805f) (w 0x1a3c015858b067e 0x2639c87350026 0x1ddc0068bbb1335 0x247c9873b0e6a)) (q (w 0x2d47c98355069e 0x4c015868f1f4e 0xbc1a9880306a6 0x1f92004c01d004e) (w 0x2400f400d80f6 0x3c40a40099026 0xd540058b30801f 0x12c004800f0522))))) (q (q (q (q (w 0xda005c9ef016a 0x1f347578bcb1b9a 0xd3c4c9802b0be2 0x2c3478009000a) (w 0x2f2c6e68808801f 0xac2f887cd1d5e 0x24012834f1326 0x2e005868f13de)) (q (w 0x44005800f0035 0x213a005c80b13de 0x8a007c83f0122 0x2c00780050176) (w 0x1405580a1000a 0x32d4015400f8016 0x4600780090c2e 0x4e408816f0009))) (q (q (w 0x204400280211011 0x104c403401b8022 0xac00480130036 0x20a008c00f0022) (w 0x76429f887309ca 0x158430b82a7019a 0x4e00380050012 0x22d44c283590125)) (q (w 0x9d40cb88170a3a 0x140058859001e 0x6e0038013111a 0x1c002802110e5) (w 0x6c43383e70052 0xc4248013111a 0x2431b80050ac2 0xe00380110016)))) (q (q (q (w 0x158478b80390059 0x17c4757800b000a 0x1e004800f0d1e 0x21c0d28289041d) (w 0x1c00a880700e2 0x440018035170a 0x2844018009001e 0x1e01980039016)) (q (w 0x26ac00080190149 0x19141ea845b070a 0x1db43c686ff06be 0x1a4439c8669098e) (w 0x1cc2b08a470b3e 0x28dc1988329000a 0x2400180070be2 0x40cf80528003))) (q (q (w 0x17c47928eaf064a 0x1c34780090056 0x29f2000c9ef016a 0x3abc00280730ac2) (w 0x1c2f8868f146e 0x429c18780090006 0x242f88f25021a 0xac0068003000e)) (q (w 0x2042000c8030002 0x12c00b81ed1b6a 0xc9465386170a32 0x2401585f11e4a) (w 0x40038003098a 0x28a407f859e800b 0x1a2400b819f03ee 0x1464025881100a6)))))) (q (w 0x42628ca70c2a 0x2e1419285f10312 0x1c00180050056 0x12) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h31 h38 h44 h52 h58 h59 h60 h63 h64 h78 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3944 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u101 Z1891 101),Z2790⟩,⟨⟨Z177,Z4129,Z177,Z177⟩,Z1191,Z2058,(R u121 Z2943 121)⟩,⟨(R Z510 u78 78),Z1381,Z2276,Z3422⟩,⟨Z796,Z1728,Z2484,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u92 92),(R u37 Z1960 37),(R u63 Z2823 63)⟩,⟨Z289,Z1215,(R u121 Z2106 121),Z3158⟩,⟨(R u79 Z543 79),(R u85 Z1493 85),Z2332,Z3491⟩,⟨Z894,(R Z1763 u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4053,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z373,(R u57 Z1239 57),(R Z2168 u122 122),(R Z3209 u122 122)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1537,Z2383,Z3550⟩,⟨Z925,Z1800,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨Z152,Z4103,Z152,Z152⟩,(R u31 (R u21 Z1131 21) 31),Z2042,Z2911⟩,⟨(R u65 Z434 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2221,Z3319⟩,⟨(R u79 Z656 79),(R u31 Z1609 31),Z2435,Z3612⟩,⟨(R Z957 u17 17),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3950 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1933 101),Z2794⟩,⟨⟨Z181,Z4137,Z181,Z181⟩,Z1195,Z2064,(R u121 Z3040 121)⟩,⟨Z520,(R Z1391 u92 92),(R u37 Z2285 37),Z3428⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1737 u33 33) u38 38),Z2488,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1046 21),(R u37 Z1971 37),Z2838⟩,⟨Z333,Z1219,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z547,Z1504,(R (R Z2353 u14 14) u38 38),Z3500⟩,⟨Z898,Z1773,Z2586,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),Z2016,Z2888⟩,⟨(R Z377 u136 136),(R u57 Z1251 57),Z2185,(R u63 (R u31 Z3231 31) 63)⟩,⟨Z596,(R Z1547 u78 78),(R u63 Z2390 63),Z3560⟩,⟨(R Z930 u81 81),Z1810,Z2643,Z3895⟩⟩,⟨⟨⟨Z157,Z4107,Z157,Z157⟩,(R u21 Z1142 21),Z2046,(R u57 Z2926 57)⟩,⟨(R u65 Z446 65),Z1331,Z2253,Z3325⟩,⟨(R u79 Z751 79),Z1646,Z2450,Z3637⟩,⟨Z968,Z1850,(R Z2697 u124 124),Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3954 u14 14) u78 78),Z35,Z35⟩,Z1016,(R u101 Z1937 101),(R Z2802 u117 117)⟩,⟨⟨Z185,Z4146,Z185,Z185⟩,Z1200,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨Z532,(R u21 Z1452 21),(R u101 Z2310 101),Z3449⟩,⟨(R u79 Z810 79),Z1752,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3703⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,(R u85 Z1062 85),(R Z1983 u167 167),(R (R Z2853 u117 117) u127 127)⟩,⟨(R u79 Z343 79),Z1223,Z2150,Z3187⟩,⟨Z554,Z1515,Z2361,Z3517⟩,⟨Z903,Z1785,(R Z2592 u122 122),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),Z2021,Z2900⟩,⟨Z402,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3306⟩,⟨(R Z612 u92 92),(R u31 Z1558 31),Z2409,Z3602⟩,⟨Z941,(R Z1817 u97 97),Z2674,Z3902⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,(R u85 Z1167 85),Z2050,(R u121 Z2935 121)⟩,⟨Z489,(R Z1339 u122 122),Z2260,Z3351⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z1654 u92 92) u95 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨Z972,Z1866,Z2764,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4018,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1031,(R u101 Z1941 101),Z2812⟩,⟨Z189,Z1204,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨(R Z538 u15 15),(R u31 (R u21 Z1462 21) 31),(R u101 Z2322 101),Z3473⟩,⟨Z820,Z1756,Z2551,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z2862⟩,⟨(R Z349 u69 69),Z1227,Z2161,Z3204⟩,⟨Z558,(R Z1525 u14 14),Z2372,Z3524⟩,⟨Z921,Z1796,Z2610,Z3820⟩⟩,⟨⟨⟨Z148,Z4071,Z148,Z148⟩,(R u85 Z1111 85),Z2031,Z2907⟩,⟨Z406,(R u121 Z1280 121),Z2217,(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z616 u92 92),(R u63 (R u31 Z1571 31) 63),(R u79 Z2417 79),Z3608⟩,⟨Z945,Z1825,Z2680,Z3908⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,Z1182,Z2054,(R u121 Z2939 121)⟩,⟨Z501,(R u31 Z1353 31),(R Z2270 u124 124),Z3372⟩,⟨(R (R u79 Z775 79) u95 95),(R Z1658 u92 92),Z2477,Z3661⟩,⟨(R Z983 u81 81),Z1870,(R (R Z2774 u38 38) u53 53),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3945 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,(R u101 Z1895 101),Z2791⟩,⟨⟨Z178,Z4131,Z178,Z178⟩,Z1192,Z2059,(R u121 Z2944 121)⟩,⟨Z512,(R (R Z1388 u92 92) u95 95),(R u37 Z2278 37),Z3424⟩,⟨Z797,Z1732,Z2485,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u92 92),(R u37 Z1961 37),(R u63 Z2824 63)⟩,⟨(R (R Z298 u69 69) u78 78),Z1216,Z2117,Z3166⟩,⟨(R u79 Z544 79),(R Z1496 u95 95),Z2335,Z3495⟩,⟨Z895,Z1765,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1084 21),(R u101 Z1999 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z374 u136 136),(R u57 Z1242 57),(R Z2169 u122 122),(R Z3210 u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1539,(R u63 Z2385 63),Z3551⟩,⟨Z927,Z1801,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨Z154,Z4104,Z154,Z154⟩,(R u21 Z1133 21),Z2043,(R u57 Z2923 57)⟩,⟨(R u65 Z437 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2222,Z3321⟩,⟨(R u79 Z657 79),(R u31 Z1614 31),Z2437,Z3613⟩,⟨(R Z959 u17 17),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2692,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3951 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2795⟩,⟨⟨Z182,Z4139,Z182,Z182⟩,Z1196,(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨Z521,(R (R Z1392 u92 92) u95 95),(R u37 Z2287 37),Z3430⟩,⟨(R (R Z801 u14 14) u15 15),Z1749,(R u57 Z2490 57),Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1050 21),(R u37 Z1972 37),Z2839⟩,⟨(R u79 Z334 79),Z1220,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z548,Z1507,(R (R Z2354 u14 14) u38 38),Z3501⟩,⟨Z899,Z1774,(R Z2588 u122 122),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),Z2017,Z2895⟩,⟨Z399,(R u57 Z1254 57),Z2188,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z600,(R Z1550 u78 78),(R u63 Z2394 63),Z3561⟩,⟨(R Z932 u81 81),Z1811,Z2644,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,Z4110,Z158,Z158⟩,(R u31 (R u21 Z1144 21) 31),Z2047,(R u57 Z2927 57)⟩,⟨(R u65 Z450 65),(R (R Z1336 u92 92) u122 122),Z2254,Z3326⟩,⟨(R u79 Z752 79),Z1647,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨Z969,Z1854,(R Z2698 u124 124),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3957 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u101 Z1938 101),(R Z2803 u117 117)⟩,⟨⟨Z186,Z4150,Z186,Z186⟩,Z1201,(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R Z533 u15 15),(R u21 Z1456 21),(R u101 Z2311 101),Z3469⟩,⟨(R u79 Z811 79),Z1753,Z2541,Z3742⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R (R Z2856 u117 117) u127 127)⟩,⟨(R u79 Z344 79),Z1224,Z2152,Z3188⟩,⟨(R u79 Z555 79),Z1518,Z2366,Z3519⟩,⟨(R Z906 u17 17),(R Z1787 u33 33),(R Z2593 u122 122),Z3814⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2028,Z2901⟩,⟨Z403,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3310⟩,⟨Z613,(R u63 (R u31 Z1560 31) 63),(R u79 Z2412 79),Z3603⟩,⟨Z942,Z1818,Z2676,Z3903⟩⟩,⟨⟨⟨Z163,Z4116,Z163,Z163⟩,(R u85 Z1168 85),Z2051,(R u121 Z2936 121)⟩,⟨Z495,(R (R Z1340 u92 92) u122 122),Z2262,Z3353⟩,⟨(R u79 Z772 79),(R (R Z1655 u92 92) u95 95),Z2465,Z3645⟩,⟨Z980,Z1867,Z2766,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4019,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1036 u92 92),Z1957,Z2813⟩,⟨Z190,Z1206,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨(R u79 Z539 79),(R u85 Z1481 85),Z2325,Z3475⟩,⟨Z822,Z1758,Z2560,Z3747⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z2869⟩,⟨Z353,Z1228,(R Z2164 u122 122),(R Z3205 u122 122)⟩,⟨Z565,Z1527,(R Z2377 u78 78),Z3525⟩,⟨Z922,Z1797,Z2613,Z3821⟩⟩,⟨⟨⟨Z149,Z4072,Z149,Z149⟩,(R u85 Z1112 85),(R Z2033 u38 38),Z2908⟩,⟨(R u1 Z420 1),Z1288,Z2218,(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z617 u92 92),(R u31 (R Z1574 u15 15) 31),(R u79 Z2421 79),Z3609⟩,⟨Z946,Z1831,Z2683,Z3909⟩⟩,⟨⟨⟨Z174,Z4124,Z174,Z174⟩,Z1187,Z2055,(R u121 Z2940 121)⟩,⟨Z505,Z1355,(R Z2272 u124 124),Z3375⟩,⟨Z777,Z1712,Z2478,Z3663⟩,⟨(R Z985 u81 81),(R u37 Z1879 37),(R (R Z2776 u38 38) u53 53),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3946 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2792⟩,⟨⟨Z179,Z4133,Z179,Z179⟩,Z1193,Z2060,(R (R u121 Z2945 121) u122 122)⟩,⟨Z515,(R (R Z1389 u92 92) u95 95),(R u37 Z2281 37),Z3425⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1734 u33 33) u38 38),Z2486,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4026,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1041 u92 92),(R u37 Z1969 37),(R u63 Z2826 63)⟩,⟨(R (R Z326 u5 5) u15 15),Z1217,Z2122,Z3168⟩,⟨(R u79 Z545 79),Z1500,Z2341,Z3496⟩,⟨Z896,Z1770,Z2574,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z375 u136 136),(R u57 Z1245 57),Z2170,(R u63 (R u31 Z3226 31) 63)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1541,Z2387,Z3553⟩,⟨Z928,Z1808,Z2641,Z3866⟩⟩,⟨⟨⟨Z155,Z4105,Z155,Z155⟩,(R u31 (R u21 Z1140 21) 31),Z2044,(R u57 Z2924 57)⟩,⟨(R u65 Z440 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2250,Z3322⟩,⟨(R u79 Z660 79),Z1620,Z2439,Z3632⟩,⟨(R Z962 u17 17),Z1845,(R Z2694 u124 124),(R (R Z3918 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3952 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1935 101),Z2796⟩,⟨⟨Z183,Z4141,Z183,Z183⟩,Z1197,(R u57 Z2070 57),Z3105⟩,⟨Z522,(R Z1393 u95 95),(R Z2299 u173 173),Z3446⟩,⟨(R u79 Z808 79),Z1750,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1973 37),Z2842⟩,⟨(R u79 Z335 79),Z1221,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z550 79),Z1511,Z2356,Z3505⟩,⟨Z900,Z1775,(R Z2589 u122 122),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),Z2019,Z2896⟩,⟨Z400,(R Z1256 u17 17),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3304⟩,⟨Z606,(R u31 Z1554 31),(R u63 Z2399 63),Z3598⟩,⟨(R Z934 u81 81),(R Z1813 u97 97),Z2645,Z3900⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,(R u85 Z1156 85),Z2048,(R u57 Z2928 57)⟩,⟨Z455,(R (R Z1337 u92 92) u122 122),Z2256,Z3327⟩,⟨(R u79 Z755 79),Z1648,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨Z970,Z1862,(R Z2699 u124 124),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3959 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1027,(R u101 Z1939 101),Z2806⟩,⟨⟨Z187,Z4152,Z187,Z187⟩,Z1202,(R u57 Z2083 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z534 u15 15),(R u31 (R u21 Z1458 21) 31),(R u101 Z2316 101),Z3470⟩,⟨(R u79 Z812 79),Z1754,Z2547,Z3743⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1986 101),(R (R Z2858 u117 117) u127 127)⟩,⟨Z345,Z1225,Z2156,Z3193⟩,⟨(R u79 Z556 79),(R Z1521 u14 14),Z2367,Z3521⟩,⟨(R Z908 u17 17),(R Z1788 u33 33),Z2594,Z3816⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,(R u85 Z1109 85),Z2029,Z2902⟩,⟨Z404,(R u121 Z1274 121),Z2197,(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z614 u92 92),(R u63 (R u31 Z1562 31) 63),Z2413,Z3604⟩,⟨Z943,Z1819,Z2677,Z3906⟩⟩,⟨⟨⟨Z164,Z4117,Z164,Z164⟩,(R u85 Z1171 85),Z2052,(R u121 Z2937 121)⟩,⟨Z499,Z1341,Z2264,Z3357⟩,⟨(R (R u79 Z773 79) u95 95),(R Z1656 u95 95),Z2467,Z3649⟩,⟨Z981,Z1868,Z2768,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4022,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u92 92),Z1958,(R u63 Z2814 63)⟩,⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z1213,(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨Z541,(R u85 Z1482 85),Z2329,Z3488⟩,⟨Z823,(R Z1760 u97 97),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z370,Z1231,(R Z2166 u122 122),(R Z3206 u122 122)⟩,⟨Z570,Z1530,(R Z2379 u78 78),Z3545⟩,⟨Z923,Z1798,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z150,Z4075,Z150,Z150⟩,Z1129,(R Z2034 u38 38),Z2909⟩,⟨(R u1 Z421 1),Z1293,Z2219,Z3317⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1606,(R u79 Z2426 79),Z3610⟩,⟨Z954,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2685,Z3910⟩⟩,⟨⟨⟨Z175,Z4125,Z175,Z175⟩,Z1188,Z2056,(R u121 Z2941 121)⟩,⟨(R Z506 u78 78),(R u31 Z1358 31),(R Z2274 u124 124),Z3384⟩,⟨Z794,Z1726,Z2482,Z3665⟩,⟨(R Z988 u81 81),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R Z2777 u38 38) u53 53),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3949 u14 14) u78 78),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1001,(R u101 Z1932 101),Z2793⟩,⟨⟨Z180,Z4134,Z180,Z180⟩,Z1194,Z2061,(R u121 Z3039 121)⟩,⟨Z516,(R (R Z1390 u92 92) u95 95),(R u37 Z2284 37),Z3427⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1735 u33 33) u38 38),Z2487,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u37 Z1970 37),(R Z2829 u53 53)⟩,⟨(R u79 Z331 79),Z1218,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3178⟩,⟨Z546,Z1501,(R (R Z2351 u14 14) u38 38),Z3498⟩,⟨Z897,Z1771,Z2580,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1102 u150 150),Z2011,Z2887⟩,⟨(R Z376 u136 136),(R u57 Z1248 57),Z2181,(R u63 (R u31 Z3227 31) 63)⟩,⟨Z592,Z1544,(R u63 Z2388 63),Z3557⟩,⟨Z929,Z1809,Z2642,Z3868⟩⟩,⟨⟨⟨Z156,Z4106,Z156,Z156⟩,(R u21 Z1141 21),Z2045,(R u57 Z2925 57)⟩,⟨(R u65 Z443 65),Z1322,Z2251,Z3323⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2444,Z3635⟩,⟨Z967,Z1849,(R Z2695 u124 124),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3953 u14 14) u78 78),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2797⟩,⟨⟨Z184,Z4144,Z184,Z184⟩,Z1199,(R u57 Z2074 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z528,(R u31 (R u21 Z1449 21) 31),(R u101 Z2304 101),Z3447⟩,⟨(R u79 Z809 79),Z1751,(R u121 Z2516 121),Z3701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),Z2851⟩,⟨Z336,Z1222,Z2144,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),Z1513,Z2358,Z3506⟩,⟨Z901,Z1782,(R Z2591 u122 122),Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),Z2020,Z2899⟩,⟨Z401,(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3305⟩,⟨Z609,(R u63 (R u31 Z1557 31) 63),(R Z2404 u15 15),Z3601⟩,⟨Z936,(R Z1814 u97 97),Z2646,Z3901⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,(R u85 Z1159 85),Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z488,(R (R Z1338 u92 92) u122 122),Z2258,Z3328⟩,⟨(R u79 Z761 79),(R (R Z1653 u92 92) u95 95),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩,⟨Z971,Z1865,Z2753,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4017,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1028,(R u101 Z1940 101),(R u63 Z2811 63)⟩,⟨⟨Z188,Z4163,Z188,Z188⟩,Z1203,(R Z2086 u33 33),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z537 u15 15),(R u31 (R u21 Z1461 21) 31),(R u101 Z2320 101),Z3471⟩,⟨(R u79 Z813 79),Z1755,Z2548,Z3745⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u101 Z1987 101),Z2859⟩,⟨(R u79 Z346 79),Z1226,Z2158,Z3199⟩,⟨(R u79 Z557 79),(R Z1524 u14 14),Z2369,Z3522⟩,⟨Z920,(R Z1791 u33 33),Z2606,Z3817⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R u85 Z1110 85),Z2030,Z2906⟩,⟨Z405,(R u121 Z1277 121),Z2202,(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z615 u92 92),(R u63 (R u31 Z1566 31) 63),(R u79 Z2415 79),Z3606⟩,⟨Z944,Z1822,Z2679,Z3907⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,(R Z1180 u95 95),Z2053,(R u121 Z2938 121)⟩,⟨Z500,(R u31 Z1352 31),Z2267,Z3359⟩,⟨(R (R u79 Z774 79) u95 95),(R (R Z1657 u92 92) u95 95),Z2474,Z3651⟩,⟨Z982,Z1869,Z2771,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,(R u37 Z1959 37),(R u63 Z2815 63)⟩,⟨Z285,Z1214,(R u121 Z2102 121),(R (R Z3155 u117 117) u127 127)⟩,⟨Z542,(R u85 Z1490 85),Z2330,Z3489⟩,⟨Z883,(R Z1761 u97 97),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z371,Z1235,(R Z2167 u122 122),(R Z3207 u122 122)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1533,Z2382,Z3546⟩,⟨Z924,Z1799,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z151,Z4077,Z151,Z151⟩,(R u21 Z1130 21),(R Z2035 u38 38),Z2910⟩,⟨(R (R Z429 u10 10) u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2220,Z3318⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u31 Z1608 31),(R Z2429 u127 127),Z3611⟩,⟨Z956,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2686,Z3911⟩⟩,⟨⟨⟨Z176,Z4126,Z176,Z176⟩,Z1189,Z2057,(R u121 Z2942 121)⟩,⟨(R Z507 u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2275 u124 124),Z3388⟩,⟨Z795,Z1727,Z2483,Z3666⟩,⟨Z989,(R u101 Z1889 101),(R (R Z2778 u38 38) u53 53),(R (R Z3943 u14 14) u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
