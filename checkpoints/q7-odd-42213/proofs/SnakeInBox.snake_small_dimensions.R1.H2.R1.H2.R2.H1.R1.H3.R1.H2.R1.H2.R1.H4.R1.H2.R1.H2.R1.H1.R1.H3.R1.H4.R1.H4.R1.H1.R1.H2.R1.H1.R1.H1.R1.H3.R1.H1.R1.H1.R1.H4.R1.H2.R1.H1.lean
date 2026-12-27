import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530176596) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 6375989263) (lf 17114783975)) (node (lf 112709673787525) (lf 11879686289) (lf 123709622509781) (lf 3187075)) (node (lf 14429642899) (lf 16845873339) (lf 140202699579599) (lf 3162431)) (node (lf 55528894308389) (lf 117111747289221) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 139653278580836) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 5436448785) (lf 16980599003)) (node (lf 114910844559497) (lf 12282388627) (lf 16846135515) (lf 3195157)) (node (lf 119309428007063) (lf 106115557187765) (lf 141302345441489) (lf 3162443)) (node (lf 125905692565637) (lf 127008023109831) (lf 69826438291503) (lf 123155503644696))) (node (node (lf 13355786375) (lf 401455) (lf 5839151123) (lf 141304224768189)) (node (lf 945853788618670227) (lf 3691307031) (lf 12839492372788973043788) (lf 3178789)) (node (lf 10805797007) (lf 1432179869768663086) (lf 55531981545509) (lf 3342685)) (node (lf 10847144907794660253702) (lf 745549) (lf 17248936169) (lf 98967321215016))) (node (node (lf 1677860873) (lf 26941055115281) (lf 120960574963908) (lf 1153061709118619870)) (node (lf 47832447000599) (lf 106115288703129) (lf 69825364418639) (lf 3309867)) (node (lf 10805780625) (lf 1153027620096901296) (lf 60480052543558) (lf 3162479)) (node (lf 26940786663433) (lf 14832771277) (lf 1007667) (lf 105565330604086)))) (node (node (node (node (lf 1106053) (lf 139652204838996) (lf 1106053) (lf 1106053)) (lf 385069) (lf 14966989007) (lf 16577781943)) (node (lf 9731956871) (lf 12953460881) (lf 123159866687700) (lf 3260675)) (node (lf 14429905047) (lf 1548349) (lf 9371954918371161194702) (lf 3309887)) (node (lf 55528894275589) (lf 116561924366468) (lf 1639378441399271468) (lf 123154966773776))) (node (node (lf 13221798021) (lf 3984766962290204639244) (lf 15101206735) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 3557187621) (lf 14698569883) (lf 3326229)) (node (lf 828750302635278472) (lf 139101174472885) (lf 9445746397716005191840) (lf 3293515)) (node (lf 1026919682631049348) (lf 126457663250566) (lf 16040911055) (lf 139648178307096))) (node (node (lf 13355901063) (lf 385039) (lf 14295916691) (lf 1153060609606910140)) (node (lf 3556974597) (lf 1107986675685277862) (lf 123709890928845) (lf 3309861)) (node (lf 122056529363094) (lf 1432213955031777326) (lf 55531914428452) (lf 3293535)) (node (lf 127005338443943) (lf 1794253) (lf 15906709681) (lf 123156577386536))) (node (node (lf 84122371432583) (lf 11215908654132681342992) (lf 52232641372183) (lf 17249067261)) (node (lf 10256777027746147745798) (lf 864792845495992472) (lf 123710025195735) (lf 3244337)) (node (lf 15100813457) (lf 9445602263833815416992) (lf 131407143297191) (lf 3285391)) (node (lf 26391030841352) (lf 13758931085) (lf 67076786634802) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 16040714439) (lf 8523849851)) (node (lf 13892968591) (lf 3557187603) (lf 6376104027) (lf 3350935)) (node (lf 1677910025) (lf 35738221977645) (lf 53332689952801) (lf 3227973)) (node (lf 99517413531813) (lf 6912860231) (lf 16980484301) (lf 139647641436176))) (node (node (lf 2617319431) (lf 12684992677) (lf 123709085556881) (lf 68727731888189)) (node (lf 188435) (lf 846777897163571364) (lf 68725987057755) (lf 3277079)) (node (lf 7969822190145161576584) (lf 1135012671898730668) (lf 1859683) (lf 3293521)) (node (lf 56628003282983) (lf 5436399625) (lf 16040714415) (lf 1572928))) (node (node (lf 22541666164743) (lf 11745419407) (lf 1744981) (lf 2089087)) (node (lf 1243022086067339268) (lf 1107986125593821334) (lf 1135030266232520908) (lf 3227943)) (node (lf 1318945) (lf 4362575905) (lf 1062977070778040516) (lf 3228003)) (node (lf 127005875364007) (lf 5436448837) (lf 1153052362330144976) (lf 139649252048936))) (node (node (lf 92918464454789) (lf 106114751783057) (lf 51682885550102) (lf 17249067201)) (node (lf 118207768879251) (lf 1531963) (lf 140202833862871) (lf 3162419)) (node (lf 123708011454617) (lf 5167947781) (lf 9076843046387410583718) (lf 3187075)) (node (lf 101716705222823) (lf 1695823) (lf 2023603) (lf 116561118134336)))) (node (node (node (node (lf 303109) (lf 138553498501216) (lf 303109) (lf 303109)) (lf 1417261) (lf 1712209) (lf 8523833403)) (node (lf 2951623176328392572936) (lf 12282405043) (lf 8255168603) (lf 3260685)) (node (lf 88520954929289) (lf 11658630518499585720364) (lf 53332622835744) (lf 3211591)) (node (lf 125906229469349) (lf 6912794631) (lf 130307497500845) (lf 100065759117336))) (node (node (lf 4764917767) (lf 15906218125) (lf 5839167571) (lf 68727664771132)) (node (lf 10403111059) (lf 103366442524836) (lf 68725987057741) (lf 3178785)) (node (lf 14698111123) (lf 8523358263) (lf 15436906723) (lf 3178845)) (node (lf 56628540203047) (lf 4698177544) (lf 1144045712428351662) (lf 1867876))) (node (node (lf 22541666164741) (lf 1450033) (lf 50583239802948) (lf 141304358985967)) (node (lf 30238247673875) (lf 106115288719529) (lf 53332690001999) (lf 3162411)) (node (lf 53330676293649) (lf 106115557105825) (lf 1062977070777794724) (lf 3195245)) (node (lf 1035927981531652230) (lf 7315497029) (lf 1153052362061512880) (lf 125356405981236))) (node (node (lf 756683911430455428) (lf 97318390276241) (lf 9076798002144061571222) (lf 141304224555201)) (node (lf 100615582834823) (lf 483379) (lf 17114603743) (lf 3178813)) (node (lf 29140078370853) (lf 55531042086981) (lf 128108608659625) (lf 83572547584016)) (node (lf 101716168319113) (lf 6375989319) (lf 1859795) (lf 126456722931776))))) (node (node (node (node (node (lf 155653) (lf 125358553464916) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 7449731087) (lf 17114783959)) (node (lf 112161729937549) (lf 106114751733905) (lf 119311441764505) (lf 3195139)) (node (lf 118209782145171) (lf 12550824091) (lf 14967038159) (lf 3211583)) (node (lf 55528088969221) (lf 125907840311429) (lf 68726792429645) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 53331750395921) (lf 16980598971)) (node (lf 6493974569610265067656) (lf 837769598330101906) (lf 14832853147) (lf 3227925)) (node (lf 119307817394313) (lf 139101174472891) (lf 123709622460577) (lf 3195211)) (node (lf 125906229436549) (lf 118211393151111) (lf 1648378493358686254) (lf 125354526933016))) (node (node (lf 11208351879) (lf 7449485359) (lf 12470404365078758055954) (lf 141304224653501)) (node (lf 3556974611) (lf 30239925518358) (lf 123709890978005) (lf 3195173)) (node (lf 10805764239) (lf 11732696719620588355630) (lf 59930162274341) (lf 3211615)) (node (lf 10847144912193109417990) (lf 745551) (lf 16040927409) (lf 100066832859176))) (node (node (lf 2751602697) (lf 35737416605713) (lf 120960776315076) (lf 1153061709118554334)) (node (lf 47832446984211) (lf 101716973658265) (lf 12913153249393756520526) (lf 3326251)) (node (lf 12953329817) (lf 1153027620096901280) (lf 60480052543526) (lf 3211631)) (node (lf 26940786647049) (lf 15906513101) (lf 811091) (lf 116560447045686)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 483373) (lf 16040730831) (lf 16577650871)) (node (lf 11745239183) (lf 1466419) (lf 119311374647448) (lf 3293443)) (node (lf 118209782145159) (lf 35738222026805) (lf 1843297) (lf 3326271)) (node (lf 10773132750418941878276) (lf 125358017388676) (lf 16980484325) (lf 125353990062096))) (node (node (lf 882795696314450053) (lf 12685025453) (lf 123709085573265) (lf 2072701)) (node (lf 7674638256168252850312) (lf 4094074917) (lf 9224371956933029675162) (lf 3162391)) (node (lf 972865490711134344) (lf 139101174472877) (lf 9445746397716005126304) (lf 3342667)) (node (lf 1368103) (lf 126458200121478) (lf 16040911023) (lf 1376296))) (node (node (lf 13356032135) (lf 909359) (lf 14698602707) (lf 1153060609606779068)) (node (lf 5704458245) (lf 1107986675685277846) (lf 139103322218709) (lf 3326245)) (node (lf 122056529363086) (lf 1432213954629124142) (lf 59380406452260) (lf 3318163)) (node (lf 100616656707719) (lf 1794255) (lf 15906513073) (lf 125355600674856))) (node (node (lf 92918464454791) (lf 106114751783081) (lf 51682885648454) (lf 141304359002337)) (node (lf 10256777044238822162438) (lf 833265998702641304) (lf 140202833862875) (lf 3260721)) (node (lf 15101075617) (lf 1613893) (lf 9076870068535266394310) (lf 3309935)) (node (lf 26391030824968) (lf 15906611405) (lf 2056439) (lf 126456051843126)))) (node (node (node (node (lf 73733) (lf 139652339056726) (lf 73733) (lf 73733)) (lf 1532077) (lf 13893165199) (lf 8389615707)) (node (lf 927837190414786694) (lf 3959873587) (lf 6241869907) (lf 3178761)) (node (lf 18143619768329) (lf 68723839311925) (lf 53332555735073) (lf 3293509)) (node (lf 95119098552453) (lf 5302181895) (lf 16980484269) (lf 1245208))) (node (node (lf 4764803079) (lf 11611185293) (lf 14027432081) (lf 68726792364093)) (node (lf 417811) (lf 103366442524850) (lf 68725718605909) (lf 3293463)) (node (lf 972878685320454280) (lf 4362559543) (lf 6913040483) (lf 3342673)) (node (lf 30239321546759) (lf 5436383241) (lf 140203773452495) (lf 1736788))) (node (node (lf 1677795335) (lf 16040452263) (lf 6241820755) (lf 8523833439)) (node (lf 1243039678253383684) (lf 106115288719541) (lf 1826911) (lf 3260711)) (node (lf 35736342700049) (lf 4362477601) (lf 1062977070778040484) (lf 3309923)) (node (lf 127005875298439) (lf 6241787981) (lf 1153052362330144944) (lf 100067638165556))) (node (node (lf 92919001325701) (lf 12953460911) (lf 119311441649815) (lf 141304358772929)) (node (lf 10268893319) (lf 499771) (lf 15101321431) (lf 3227955)) (node (lf 123708011454609) (lf 6778691653) (lf 9076870068535266164902) (lf 3219847)) (node (lf 101716168335497) (lf 5436465223) (lf 2056419) (lf 117660629778496)))) (node (node (node (node (lf 565253) (lf 139653010145376) (lf 565253) (lf 565253)) (lf 3288703013) (lf 6510223439) (lf 8255135803)) (node (lf 2951695233922430500872) (lf 12550840499) (lf 4501428942933745877018) (lf 3211535)) (node (lf 119307817394327) (lf 11658900736126696767540) (lf 53332488618016) (lf 3227975)) (node (lf 125905424130181) (lf 56630687948871) (lf 1135037413527748780) (lf 105563317338136))) (node (node (lf 4765048839) (lf 8707709976289488437388) (lf 6107603027) (lf 563017030879117372)) (node (lf 12013723795) (lf 1499191) (lf 68725718556749) (lf 3211553)) (node (lf 14698373275) (lf 8523358255) (lf 1876069) (lf 3195229)) (node (lf 56628003266567) (lf 5369282568) (lf 17248936173) (lf 1884262))) (node (node (lf 1677795333) (lf 35737416622121) (lf 990910679573217476) (lf 141304358953199)) (node (lf 47830433718291) (lf 106115288719513) (lf 69825498701911) (lf 3195179)) (node (lf 1297071879269580816) (lf 141300197728433) (lf 1892455) (lf 3244397)) (node (lf 1384489) (lf 7315628109) (lf 1153051262549885104) (lf 126455917625396))) (node (node (lf 756688309476966532) (lf 11879686313) (lf 9076770979996205891734) (lf 17248821441)) (node (lf 118207768879239) (lf 1007675) (lf 140202699612375) (lf 3244349)) (node (lf 24741763391493) (lf 55531042021381) (lf 15638257833) (lf 1179664)) (node (lf 128104447385737) (lf 7449731143) (lf 1859763) (lf 138551351017536))))) (node (node (node (node (node (lf 155655) (lf 126458065109076) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 4058707078566841466894) (lf 17114783927)) (node (lf 112161729912964) (lf 12953460905) (lf 123709622509721) (lf 3227907)) (node (lf 12282159239) (lf 16845856923) (lf 17114587351) (lf 3244351)) (node (lf 29140078338053) (lf 125908377182341) (lf 68726792429613) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 6510223377) (lf 17114816731)) (node (lf 7674566190327676371080) (lf 1482805) (lf 14967070931) (lf 3277077)) (node (lf 119309428072601) (lf 139100906021045) (lf 9445746397716005191888) (lf 3244363)) (node (lf 810742502202318980) (lf 127008023044231) (lf 1648386740299874350) (lf 126454038577176))) (node (node (lf 13355835527) (lf 385063) (lf 14430150867) (lf 139104127525053)) (node (lf 5704458259) (lf 101717107859607) (lf 139103322218715) (lf 3227941)) (node (lf 14966513807) (lf 1432213955031810102) (lf 59380406698052) (lf 3244383)) (node (lf 100617059377319) (lf 181425459019852) (lf 16040730801) (lf 105564391079976))) (node (node (lf 2751668233) (lf 35737416572945) (lf 1761367) (lf 1153061708850118878)) (node (lf 47832446984199) (lf 106115288604825) (lf 12913288357932669026382) (lf 3178801)) (node (lf 15100813465) (lf 1153027620096835744) (lf 56631426072614) (lf 3244399)) (node (lf 26391030841380) (lf 14832738501) (lf 811059) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 483375) (lf 14027448463) (lf 1144050110474928310)) (node (lf 13892722831) (lf 3691421747) (lf 123159866687640) (lf 3318163)) (node (lf 1253401) (lf 68723839311931) (lf 53332690051153) (lf 3350935)) (node (lf 10773348923201055662084) (lf 1630279) (lf 15906676941) (lf 126453501706256))) (node (node (lf 1105927) (lf 11879686285) (lf 14027448465) (lf 68727732019293)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 1810525) (lf 3211543)) (node (lf 972878685320454294) (lf 139100905971885) (lf 9445746397715736690848) (lf 3178833)) (node (lf 30239724216359) (lf 5436399685) (lf 17114718415) (lf 1474612))) (node (node (lf 1122313) (lf 11879702695) (lf 14430134419) (lf 1139548160517701820)) (node (lf 5704687641) (lf 9076626847213796245654) (lf 139103322218701) (lf 3162407)) (node (lf 122056529330318) (lf 1581121) (lf 128108474179749) (lf 3342687)) (node (lf 127005875314855) (lf 14631420108) (lf 17248886993) (lf 126455112319016))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 51682885648406) (lf 141304359002305)) (node (lf 10268893331) (lf 864792845495894168) (lf 15101321435) (lf 3309873)) (node (lf 106113677861009) (lf 5704884293) (lf 9076870068535266394278) (lf 3342703)) (node (lf 101716168335525) (lf 14832738445) (lf 2023651) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 16040845519) (lf 8389615675)) (node (lf 1187857) (lf 3691405331) (lf 8255152219) (lf 3211529)) (node (lf 2214797321) (lf 68723839311917) (lf 53332622934096) (lf 3342661)) (node (lf 125905692598437) (lf 6912925767) (lf 15906480301) (lf 92369177608216))) (node (node (lf 1543626759) (lf 12684992653) (lf 15101206673) (lf 68727664902236)) (node (lf 679955) (lf 101167217918116) (lf 53332555767885) (lf 3326231)) (node (lf 155035032051730) (lf 8523358267) (lf 194620404039779) (lf 3162451)) (node (lf 56628540153895) (lf 5369282628) (lf 140203773452463) (lf 1753174))) (node (node (lf 2751537159) (lf 16040452239) (lf 5704933445) (lf 8523735135)) (node (lf 1243039680132431876) (lf 101717107974313) (lf 53332690034775) (lf 3309863)) (node (lf 53328528744465) (lf 35738221944865) (lf 1044961022799544484) (lf 3342691)) (node (lf 819750800968704134) (lf 7315529805) (lf 1071986469257216176) (lf 105565196386356))) (node (node (lf 92919001391241) (lf 11879702673) (lf 9076798002144061571270) (lf 17249050849)) (node (lf 12282175639) (lf 4094124083) (lf 140202833862863) (lf 3277107)) (node (lf 1008911880453030032) (lf 5704818693) (lf 9076870067985174806694) (lf 3309947)) (node (lf 128105521160359) (lf 6376005711) (lf 2056403) (lf 123158187999296)))) (node (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 53331750412305) (lf 13946306041455445753914)) (node (lf 2951695242168969052172) (lf 12148170899) (lf 14967087323) (lf 3244303)) (node (lf 101715094462601) (lf 11658900736126696767532) (lf 141302345490649) (lf 3293511)) (node (lf 99517413499013) (lf 56630687883271) (lf 1957999) (lf 116558433779736))) (node (node (lf 10134560903) (lf 1433647) (lf 5704933395) (lf 68726725247036)) (node (lf 14161207443) (lf 3691405351) (lf 12839366271999406669900) (lf 3244321)) (node (lf 119859250946194) (lf 8523309111) (lf 59930162520133) (lf 3277149)) (node (lf 56628540137479) (lf 5369266184) (lf 16040960209) (lf 2064508))) (node (node (lf 2751537157) (lf 26941189333009) (lf 120960776315090) (lf 9445881521099734106334)) (node (lf 30238247673863) (lf 101717107875993) (lf 69825498701903) (lf 3244331)) (node (lf 1297089473536073752) (lf 141300197728417) (lf 56631493189671) (lf 3309933)) (node (lf 26940786663461) (lf 6241755149) (lf 1007715) (lf 138550545711156))) (node (node (lf 1207006484530044932) (lf 106114751766673) (lf 9076798002144061472918) (lf 1157564759124213952)) (node (lf 118209782161559) (lf 3959840795) (lf 14967070935) (lf 3309885)) (node (lf 55528357437477) (lf 11953940565911115702276) (lf 15638241449) (lf 92368640737296)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 1728691) (lf 139650862661696))))) (node (node (node (node (node (lf 141838207991812) (lf 138552693194836) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034107016) (lf 14027448519) (lf 16577781975)) (node (lf 1216014783430647814) (lf 11879653521) (lf 123709622493337) (lf 3252619)) (node (lf 14429642887) (lf 1126003273486450842) (lf 17114587343) (lf 3277119)) (node (lf 55528894341157) (lf 125358554316997) (lf 1639370194458083372) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 139654889193596) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 12396644407632502292496) (lf 17114816699)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 14967070875) (lf 3293461)) (node (lf 119309428007049) (lf 106115557138605) (lf 8302034753247350751392) (lf 3260747)) (node (lf 1026915284316102788) (lf 117661570228358) (lf 17114718439) (lf 138548666662936))) (node (node (lf 11208417415) (lf 7449468967) (lf 14698586323) (lf 1153060609606910172)) (node (lf 5704687635) (lf 828762948696850582) (lf 139103053766869) (lf 3260709)) (node (lf 87971266216078) (lf 1432213955031810094) (lf 59380406698020) (lf 3277151)) (node (lf 96218610196615) (lf 1695949) (lf 15906709713) (lf 117659019165736))) (node (node (lf 79790579942186610048679940) (lf 11215841098488869093392) (lf 47834326425623) (lf 1148555360443678942)) (node (lf 10256632912558071889926) (lf 864792845495992488) (lf 12913288357382577635406) (lf 3211569)) (node (lf 12953329809) (lf 1153027619828400288) (lf 60480052314150) (lf 3260783)) (node (lf 22542538801160) (lf 15906480325) (lf 679987) (lf 123157516910646)))) (node (node (node (node (lf 9798992004) (lf 126458199326806) (lf 9798992004) (lf 9798992004)) (lf 163831125229612) (lf 14966972615) (lf 2056315)) (node (lf 13892706439) (lf 3959857203) (lf 123159866671256) (lf 3326211)) (node (lf 2214797335) (lf 68723570860085) (lf 53332690051105) (lf 3178821)) (node (lf 10773348927599370608644) (lf 5839118407) (lf 15906676909) (lf 138548129792016))) (node (node (lf 1543577607) (lf 15906250925) (lf 15101206733) (lf 68727732019261)) (node (lf 1204243) (lf 103916265447589) (lf 53332555817045) (lf 3227927)) (node (lf 972878684850667656) (lf 864795044787683500) (lf 9445746396616225063072) (lf 3211601)) (node (lf 25841275035655) (lf 4765294601) (lf 17114718383) (lf 1490998))) (node (node (lf 22541129293831) (lf 16040468655) (lf 981902380739747986) (lf 1153060608667254972)) (node (lf 5704687621) (lf 1107986675685179542) (lf 139103053717709) (lf 3211559)) (node (lf 122056126677134) (lf 4362575921) (lf 130307497435301) (lf 3162467)) (node (lf 127004935774343) (lf 1679437) (lf 17248886961) (lf 138549740404776))) (node (node (lf 84122371432581) (lf 11879702697) (lf 47834259308566) (lf 17249067233)) (node (lf 100615582834835) (lf 864792845361676440) (lf 123710025162959) (lf 3326257)) (node (lf 123705863905425) (lf 6778626117) (lf 8781695141208057757862) (lf 3252619)) (node (lf 92919941079177) (lf 15906480269) (lf 2023635) (lf 139650191573046)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 12483674284) (lf 16040714383) (lf 8523833435)) (node (lf 44533509529617) (lf 11289668611578937106450) (lf 6376087635) (lf 3178765)) (node (lf 17593863946248) (lf 68723570810925) (lf 53332622934048) (lf 3162439)) (node (lf 99517145063557) (lf 5839052807) (lf 139104127590573) (lf 98966247473176))) (node (node (lf 2617434119) (lf 15906349229) (lf 1728595) (lf 68727664902204)) (node (lf 3422740499) (lf 103366241173668) (lf 68725987057749) (lf 3244315)) (node (lf 12550627475) (lf 4362526767) (lf 15504023779) (lf 3277139)) (node (lf 56627600613383) (lf 43985163288584) (lf 131407143362735) (lf 1835104))) (node (node (lf 1140924421) (lf 1071953480082833550) (lf 6241820741) (lf 69827176546398)) (node (lf 1237015) (lf 101717107974297) (lf 69825498701915) (lf 3326247)) (node (lf 53330676293657) (lf 35738154827808) (lf 1062975421309026468) (lf 3178861)) (node (lf 1035923583082487942) (lf 6241755205) (lf 1153052362329948336) (lf 123157382692916))) (node (node (lf 684626317392527492) (lf 106114751766697) (lf 8191327264458147414166) (lf 17249050817)) (node (lf 14429659287) (lf 8254890043) (lf 15101321423) (lf 3309875)) (node (lf 1351717) (lf 6778560517) (lf 15638257893) (lf 3342715)) (node (lf 97318121808009) (lf 7449747535) (lf 2056371) (lf 125357211287616)))) (node (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 6510223437) (lf 17114833147)) (node (lf 114910844559503) (lf 12550856883) (lf 14832853203) (lf 3178773)) (node (lf 119307280507017) (lf 11658900734477227950124) (lf 123709890961569) (lf 3342663)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 69826438291535) (lf 117657945423896))) (node (node (lf 11208302727) (lf 3288719399) (lf 6107619411) (lf 141304224768221)) (node (lf 14161240211) (lf 30239992635415) (lf 12839492374438441861196) (lf 3293473)) (node (lf 10805797015) (lf 8523276335) (lf 59930162520101) (lf 3293533)) (node (lf 10846928735012546469894) (lf 647245) (lf 16040960177) (lf 2080894))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 118761551708356) (lf 1153061709118619886)) (node (lf 47830433718279) (lf 106115288703145) (lf 69825364451415) (lf 3260715)) (node (lf 1297089473536073744) (lf 869298094524989600) (lf 61029808136231) (lf 3342701)) (node (lf 22542605918217) (lf 14027432133) (lf 1007699) (lf 139650057355316))) (node (node (lf 95117487743109) (lf 12953460909) (lf 9076798001593970114710) (lf 3162371)) (node (lf 12282159251) (lf 12685107355) (lf 17114587355) (lf 3326269)) (node (lf 29139809902597) (lf 125908377247941) (lf 128108541542568) (lf 98965710602256)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 1126035161941164210) (lf 117661971955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa414c39508d5 0xb3a415c39b09b2 0xb2a163c2c70be2 0x10e423642cf8532) (w 0x18d42ef8458905b 0x180c2808474905f 0x15942f282c29063 0x20d61ca84709067)) (q (w 0x20de36e833f041d 0x20e600386850d0e 0x15b241dc2550125 0x197241ec5f10bf6) (w 0x117241fc5ef0bea 0x179c2364841888e 0x191c2fa845c9087 0x211e30f8646908b))) (q (q (w 0x3dc424c60308f1 0x213630886389097 0x213e07680f3001d 0x11de23b85ef08f9) (w 0x1fea23ec7690da5 0x1f12369c81902d6 0x1582428c2e305c2 0x19b432548538a66)) (q (w 0x162c42348558c3e 0x1fec3fe87f710af 0x1f3c42b87ca90b3 0x1dcc39148578fa2) (w 0x217630f864a90b7 0x14a242fc32910a9 0x178c2a448618ce6 0x219630282ca90c7)))) (q (q (q (w 0x219e3e282dd0fc1 0x219c16d82e50f85 0x1e5416c879a90cf 0xb2a434c8670f32) (w 0x21943f0486b8c16 0x184432b486d8ffa 0x21c6279847890df 0x11ac439c5df0cad)) (q (w 0x1e5416f879a90eb 0x187c324487790a2 0x21ee335885c90f3 0xaca43ec191042d) (w 0x1ab4074487f8be2 0x220613b821681d3 0x1ec4441c2e50f55 0x221e1428368910b))) (q (q (w 0x1aca444c58b0c9d 0x17dc324468d8d1a 0x1f5417287c08d67 0x1d2c394485190a2) (w 0x222e10783c50dc2 0xcac446c5af042d 0xa74159488f8646 0xff420188749123)) (q (w 0x100e194864a87fb 0x1b8a43ac16306cd 0x1172371c20f0d22 0x72c1634893888a) (w 0x225e1948360912b 0x212a44cc5e50a91 0x1dbc357484b8a0a 0x1f0416e87d28d5f))))) (q (q (q (q (w 0xb8c16b87c29137 0xb743d7489b9136 0x1a4435a489d8f56 0x1f5244fc0e70d6b) (w 0x81a450c7d702e2 0x14cc2a448a3850a 0x229e2c0864e914b 0x12aa454c4f308ed)) (q (w 0x58c09448ab8c42 0x22be2668524915b 0xf32370c6e1041d 0x9ec2ed48b187ca) (w 0x182c16648b38b26 0x3e4077800e916b 0x9640a88356916f 0x18a631485fe9173))) (q (q (w 0x22ee1e2885b0ec5 0x187c32e48bd8b46 0x23060318778917f 0x1b74461c76f0d09) (w 0xcb410b48c5800e 0x23262568460918f 0x1c92463c325118d 0x230e1e280071186)) (q (w 0xab2465c5f70ccd 0x17742a348cd851a 0x234626d846a919f 0x302347c6910d1d) (w 0x1dc43904691853a 0x234e03e83c50d2e 0x235622c85e30a89 0x79246bc29f0bfd)))) (q (q (q (w 0xa7c10b48d98302 0x237621c846a91b7 0x152246fc6110c69 0x16541e648e18302) (w 0x238e2ec85d3080e 0x8be2ec822f0ba1 0x7522cdc5d10b36 0x85a472c24d03e2)) (q (w 0xc4c1ab48e78c4e 0x23ae070847091d3 0x45a476c25906ad 0xdcc22c48ef81ae) (w 0x23ce20c851a91e3 0x1a163438685000d 0x1762343c24d06c9 0x112c31448f58832))) (q (q (w 0x23de03283b88c53 0x18e247cc3730fb1 0x1b8c3b648fb8626 0x1d8c3b9868291fb) (w 0x1fa247fc5a3000e 0xf6431a490186e6 0x241646d82ca9207 0xa64158490783a2)) (q (w 0x242e0e482169213 0x146a462c8c5041d 0x1b74107490d884a 0x243e2ee85448dbb) (w 0x85a392c7250789 0x177c31c49118642 0xaca48ac4591227 0x3343d649178462)))))) (q (q (q (q (q (w 0x246e14582b69233 0x1ec22cbc5970aa5 0x12d422c491d82ae 0x1a0433f8006923f) (w 0x1a0606b84708cff 0x248631284ff0ccd 0x45a491c4d30a2d 0x59c1af492581ba)) (q (w 0x24a630f865e924f 0x92c2d1833511f9 0xa34161492b8cae 0x24be256845c925b) (w 0x1552498c5e70585 0x6040f34933870a 0x24de2f08638926b 0x1f4249cc0651269))) (q (q (w 0x17fa3e3c7c709b6 0x1f1249dc4490542 0x2aa49ec7e1039a 0x1341dd493f80ea) (w 0x250e22284789283 0xc0e18283030bfd 0xc161e2885b0e85 0x189c33344e789ce)) (q (w 0x2516128809290b7 0x24424a3c26506ad 0xa1c49f4911864e 0x12b40a8852a927f) (w 0x252e1b584629293 0x151a4a6c44508bd 0xf8c2e9494f8bca 0x1940f449518bb2)))) (q (q (q (w 0x11bc2f1856092a7 0xd8c138891092ab 0x22c055495786ce 0x256e2da821692b3) (w 0x19824aec4ef08e9 0x19824afc60b09e2 0x14cc2b1496189f2 0x21b606b886c92c7)) (q (w 0x2596024804b0599 0x259e2cf85a11115 0x15b24b4c5e30ac9 0x128c09e496b8a6e) (w 0x4cc01082b492db 0x25c62ee856092df 0x14b24b9c4290a59 0x15d24bac42909de))) (q (q (w 0x95a4bbc59d071a 0x17dc15949798116 0x744164497b8c96 0x14cc1ca856492fb) (w 0x26064b4846e92ff 0x21324c1c59d0cad 0x18141644985895a 0x26262408942930f)) (q (w 0x257a4c5c0210571 0x25a4235495f8ce6 0x19224c7c395131b 0xe5423749918b16) (w 0x26561ad89589327 0xad24cbc5fb0561 0xf8c29749998bf6 0xfbe1f780849337))))) (q (q (q (q (w 0x15c2347c68f000d 0x267629b85770c0e 0x24424cfc0630779 0x74c16649a184e6) (w 0x26961ca85669347 0xad24d3c2150661 0x94c16449a98346 0x181430f865f1357)) (q (w 0x26be2f582ce935b 0xb3a4bec60912f9 0x245c15a49b18c12 0x21262788848922f) (w 0x17fa4d9c1ab058d 0x9440a649b58602 0x93416349b7858e 0x26ee29985649373))) (q (q (w 0xee24dec605059d 0x26b446349bf872a 0x5ac1b349ad8532 0x270e265845c9383) (w 0x85a4e2c24f11cd 0x15aa195c32b0646 0x26e41b349c78a6e 0x2726011845e9373)) (q (w 0x199433085af11cd 0x273607a88649397 0x18044e549cf8532 0xd9c4d0836293a3) (w 0x27562f9855693a7 0xd8a4ebc8e70cc1 0x17ac33249d98652 0xdcc40f46638cc6)))) (q (q (q (w 0x9411981a68ccb 0x20ee20b883a8467 0x26f24a2c0431289 0xb5c4e749db85a6) (w 0x2776241894c939f 0x241a44ac1051129 0x38443649078c12 0xff627083fc90db)) (q (w 0x1a345c68b000d 0x1a2400346838d06 0x1a2636c820e800f 0x83a36cc6db041d) (w 0x1bcc14b420f8dbe 0x1b7e37a82968db7 0xa5a379c6f7052d 0x1c841e242978de2))) (q (q (w 0x1bd639183c48de3 0xf1237bc7270789 0x1cac1e247218e52 0x1c8e39b8442878b) (w 0x14d2221c7350885 0x1d5429a47278ea2 0x1cae3a985348e53 0x187229ac74f0a69)) (q (w 0x1dd430e47358eee 0x1c063b887008c3b 0x1b32355c7710d55 0x1dc438b46cd8ee2) (w 0x1cde3b887608e2f 0xa5a344c7710d11 0x1dc437842978ee2 0x110e3b884428de3))))))) (q (q (q (q (q (q (w 0x1a8229ac7710a69 0x1dcc36146a18ee6 0x1cee3b9873a8d87 0x1a0a3a7c7730eb1) (w 0x1dcc36c46838ee6 0x1bd63b986f48db3 0x1b12351c76f0d45 0x1dbc36846c58ede)) (q (w 0x1c463b787108da3 0x1b6a38dc76f0e35 0x1dbc39346db8ede 0x1b1e3b486c68e4f) (w 0x1a623a8c7690ecd 0x1da437546998ed2 0x1e3b480068dd7 0x1bda107c769041d))) (q (q (w 0x1d2c35346f78ed2 0x1afe3a586be8d4f 0x1c72389c74b0e25 0x1d2c398471d8e96) (w 0x1cfe3a5873e8e63 0x1a2a3a4c74b0e91 0x1d2c390468b8e96 0x1c2e386870a8e43)) (q (w 0x1b5a365c70d0d95 0x1c3435446d78e1a 0x1bfe38686fe8d53 0x2252377c70d0ddd) (w 0x241c163470d85b2 0x1d4e16f88968e97 0x1d5631e85810aad 0x118c22f84ad0bf2)))) (q (q (q (w 0x1d860c0854a8eb3 0x1d9e0c088990559 0xad448b8021034d 0x1dbe30485708ed3) (w 0x9ec1974771839a 0x193c32385db0c46 0x17423b9c57d0b16 0x192a3bac58d085e)) (q (w 0xcc41594777846e 0x225e2fb8627122e 0x22660cc829d0569 0x152410f83d91115) (w 0xe543ed49078a8e 0x27861cb868493bf 0x278e23684710882 0xa644f2c1970569))) (q (q (w 0x27a618987ac93cf 0x3a4f5c4290a49 0x15ec41e49ed8892 0x7342b649ef8b4e) (w 0x15f429b89f18b4e 0x8ac4e249f38c0a 0xd9c1b186610cc6 0xab24e2c6030a0a)) (q (w 0xdac23049f58302 0x151c2ee863493ef 0x10f421d88c293f3 0x27f6179888a93f7) (w 0x178c15c81770a91 0x6dc46249ff88b2 0x187c3304a018362 0x1a2437c831e9407))))) (q (q (q (q (w 0x9f41388216940b 0x9f606c868484e3 0x3aa503c1b512c5 0xd2a504c0070d62) (w 0x7a2505c6d90e06 0x230a506c1170582 0x183c3254a0f81b2 0x284e32a85189423)) (q (w 0x1eba50ac0070d61 0x27ec22c4a1785a6 0x31406e868e9433 0x1a3a50dc1170196) (w 0x31450d805900a2 0xb4c08482ca943b 0x1b7250fc60b0532 0xb4c1594a21835a))) (q (q (w 0x12bc22c4a238532 0x28360328a0c944b 0x289e25784d70a2d 0x1a12514c1c303c9) (w 0x14145014a2b818a 0x280a517c603145b 0x12b44534a318c06 0xd141068348914f)) (q (w 0xd262a085e8868b 0x199a519c61f0f7d 0x6ac1684a358a0a 0x28e6311864a946f) (w 0x41c51dc101001d 0x28fe1f48084947b 0x290637887390981 0xa41c54a438922)))) (q (q (q (w 0x291e0da8564948b 0xf32524c3eb0c95 0xdcc1de4a4b89f6 0x6cc1614a4d80ca) (w 0x294616982ca949f 0x2474529ca1f0f5d 0x59c50f878094ab 0x296619487b094af)) (q (w 0xb0c13ec0dd04f9 0x296c14a80d494b7 0x297635181e70306 0xd9252fc065022d) (w 0x12dc28d4a6182a2 0x299637c831894c7 0x18d417b8a678d12 0x32c5154a698c7a))) (q (q (w 0x185416186dd0366 0xbcc5334a2b8bc2 0x1b72515ca2b0c72 0x151c0f181dd14ba) (w 0x1c1a535c5dd0c2a 0x29be1a38a6d841e 0xa4c2f44a7185e6 0x29d6281847694e7)) (q (w 0x1b2253bc6150c71 0x29ee0c78a798d16 0x1b6253ec6030ccd 0x29fe13486e7067a) (w 0x19dc5184a81843e 0xadc14c82ec9507 0xdc0f34a858572 0x1cba543c051022e)))))) (q (q (q (q (q (w 0x9943d84a898dea 0x16243a786e69517 0x87c1ea8a8d84d2 0x293446a8241151f) (w 0x2a460aa815706e6 0x2a4e37887570b11 0x23c254ac21f07aa 0xfd454a8a978876)) (q (w 0x235254ac51b0a2e 0x2a4454a8a9986e6 0x2a5633b83649523 0x24740a882590652) (w 0x2a7610f8a929537 0xe7a54fc17703cd 0x241c0f385330076 0x904134820b0436))) (q (q (w 0x135c37a86e70e32 0x19c41b24aa187f2 0x2a962d186569547 0x9a4553c6890dc9) (w 0x2aae00d854a9553 0x162254dca9b0f79 0x1a7c06a4aad843e 0x7444bc4aaf8cfe)) (q (w 0x19a445f4ab18b56 0x1fbc30385a71567 0x7841614ab58fd6 0x60c5554ab7822e) (w 0xca452b8a949557 0x1a3c1bb88f69573 0x2c406e83c51542 0x135c1fa8065022e)))) (q (q (q (w 0x2ae455dc41f1543 0x2ae6212834d04b2 0x287c541ca830fdd 0x60c3474abd89a6) (w 0x162411f875f03ce 0x2afe1a6821f151e 0x246e2f481771235 0x1a9406a4ac18a8e)) (q (w 0x2b161bb8aae9587 0x60c1cf868f0e3d 0x14cc562854b11ee 0x139c24b84991582) (w 0x45c05880dd157e 0xca41fa82a500ca 0x2ae42128abd083e 0xf1255cc5170a36))) (q (q (w 0x2af654380eb0d6a 0x2afe1e283350dc5 0x8f41344ac184b6 0x2b1e37882170dca) (w 0x2b1a564c1d1118d 0x2a1419683251582 0x2c455e81770436 0x434032841f022e)) (q (w 0x2b0626b83f503b6 0x2b0420f83391541 0x17fc2d385389543 0x180c33488bf0532) (w 0x23da560c4450c3e 0x3ac54380390a86 0x87c2c487570d56 0x2b1e03281170162))))) (q (q (q (q (w 0x1ff2518c6691461 0x2b063f887e11582 0x152c07583771429 0x19408b80b1150e) (w 0xbe436d86dc942b 0x2b2656488249597 0x23da566c253118d 0x2b2c50480390692)) (q (w 0x125c24c8a150306 0x2b0412d825f09ce 0x107c08b80b1158e 0xfd426982a500ca) (w 0x19fa1a4c4251542 0x281c1cf88f706ee 0x1cdc3d8825b0b4a 0x87c2c487570e2e))) (q (q (w 0x45c06e80b107ea 0x281c3fc4ac180ca 0x180c45f859d0b4e 0x152a567c7fd0cd2) (w 0x1b82568c0b1158a 0x60c569c68b0666 0x2b3c12d825f15a2 0x45c05880dd1582)) (q (w 0x2a841a48065083e 0x2a441528ab9084a 0x2a6c28d851709a6 0x1fb42128aba8693) (w 0x2afa550c34d143e 0x1fec12f825b083e 0x2a861fa84d71542 0xb4c1b083271395)))) (q (q (q (w 0xc9c5514ab98ce2 0x10943c781671396 0x2aee30182590ce2 0x2b060858103001d) (w 0x28542a08acb0bd1 0x23dc27384970932 0x2c406b847f071a 0x19420f8117158e)) (q (w 0x180c22283f5054a 0x2aec3fd825f04b6 0x23da55dc4d3104e 0x37423f838d158a) (w 0x19408b80b101ae 0x2a8441386031576 0x134c1a48807088a 0x2a4454d851b0a2e))) (q (q (w 0x1bbc1e24349854a 0x90410e858304d2 0x213426b84dd0c6a 0x9045154a918c22) (w 0x29a2515c21f021e 0x28ac31e821d0482 0x28ae0ab82a514aa 0x29aa54dc21f14e1)) (q (w 0x18f431a821d0482 0x185454d863894d7 0x90454dc21f1552 0x28ac5488a5514d6) (w 0x28ae152815702aa 0x213410e824113f9 0x184431a858309ae 0x3524fec51b07ea)))))))) (q (q (q (q (q (q (q (w 0x17a2535c0eb0002 0x18f2548c5a30a66 0x2aee2c28aa1843a 0x146c1fa8a9709cd) (w 0x160c1bc88d4952f 0x29da54bca97158b 0x281c1cf4ac7861a 0x41bb80eb11ee)) (q (w 0x19408b80b101aa 0x1c5c39b8ad18b4a 0x1b9c37286a10d56 0x146c1fa8abb04d2) (w 0x282401c88f68d57 0x79c05881830a86 0xe7c47b4ad5822e 0x281c347871f15af))) (q (q (w 0x3640c1854301ba 0x19408b81e715aa 0xfd427386130c6a 0x243c31a4ad58a36) (w 0x2b5256cc58307a2 0xa943558243047e 0x1aae515851b15b2 0x2b4256ac7130dd9)) (q (w 0x1a9c346871d0eda 0x146c1fa86e10dc6 0xa94355825b158e 0x2a5c2128a2b1576) (w 0xd24515851b13fa 0x9041798aa88d57 0x1ff2515c84d13fb 0x2a6c5344a978a0a)))) (q (q (q (w 0x5540ab82411576 0x145c0ab81551456 0xa941a48abb0d56 0x1aae55a87ec8693) (w 0x258a515c0390ac9 0x2ada54dc243047e 0x1b9c149868301ba 0x1fea55ac2691552)) (q (w 0x14cc2a34abb959e 0xb4c48882b8959f 0x2b6e1ff856095a3 0xca43de4add87f2) (w 0x2b861948a2295bf 0x1ff2515c0371455 0x1522571c7fb145e 0x2b7c1b24ae58036))) (q (q (w 0x2ba60a8891d15cf 0x78c2f28a8f0a8d 0x2bae08b8ab70482 0xd1a576c505104d) (w 0x169c2ec4aef85f6 0x2bce299854495e3 0x2bd60e1806503cd 0x2b443fd88c7056d)) (q (w 0xca44844ad18532 0x276c4134af785a6 0x16bc4944af995ee 0x2be43fd87fd15f7) (w 0x14041e64af995a2 0x21e4541849d07d6 0x1f843f7832910aa 0x19dc3f04a838fda))))) (q (q (q (q (w 0x12d406a4afd8fda 0x9a437386a10dea 0x2b4408b823d0162 0x5dc10d81e30306) (w 0xf6c2a54ad1854a 0x3142604aff87ae 0x1c9437b86850e7a 0x9a410583409603)) (q (w 0xf1438386ef0482 0x143c5688aff0dee 0x234a568c4dd0922 0x282401a809907ba) (w 0x2af2469c0b10306 0x45c05888d315fe 0x1374568805f04c2 0x234e287850d0922))) (q (q (w 0x114c24980b50885 0x2a3610f8a8c8887 0x2af6305810905a1 0x195c56583f71521) (w 0x186405887370886 0x9a455481170dca 0x904152821b03c6 0x1db436b8af49523)) (q (w 0x177432b83f70b46 0x2a445438acf0a8e 0x2a4628c8241151e 0x182c16782d31515) (w 0x2a4402f811701ae 0xd2457e88d314aa 0x37406c86829517 0x9a408b86e715a3)))) (q (q (q (w 0x2bd610d81e30306 0x179400d8a0f156d 0x2bfc54e85470a96 0xf7403e4a0f950e) (w 0x1a6c34b80870132 0x37406c86830cfe 0x78c0c18af5022e 0x124426e8a0f0436)) (q (w 0x151234bc50f0a1a 0x29742f284571502 0x1ba40ee81e30586 0x1b9c568821b04d2) (w 0x1ba610d818304d2 0x1dac38e839f0775 0xfec1dd471d8b46 0xb0c0f081b30e3a))) (q (q (w 0x283e16081e68e3b 0x177432b871d0226 0x2a3456785470bca 0x55428986e915fe) (w 0xfdc2d146e98482 0x6c34286570eca 0x152c54380d90bba 0x2bd45758acf0a8e)) (q (w 0x109438ec241151e 0x90434b86e90a32 0x29761a482a51516 0x143c15286e914a9) (w 0x295c1b246e98692 0x234c3f687e10652 0x90434b4a5784b2 0x28240bb8a868d2f)))))) (q (q (q (q (q (w 0x16042fb8aab056e 0x45c327864b0162 0x1fb43f0805f0652 0x12b434b88d314ae) (w 0x146438e8a908d2f 0xadc2fb864a8e3b 0x1c7252bc32911a7 0xd2434b8519084a)) (q (w 0x2b0a34bc6e914ba 0xcd4445820f096a 0x78c0c181170162 0x97c12d8157054a) (w 0x2afa374c4dd0922 0x1374374871d95fe 0x97c12d83490922 0x1b8c3af46e98d2e))) (q (q (w 0x12bc06a4a5d955a 0x2a2e20d888a9503 0xcd410786a51502 0x78c0c181170162) (w 0xf4c12f825b054a 0x2972540c1570a32 0x17744954a8d866a 0x2a342a38acf151f)) (q (w 0x177452e8546951b 0x2a341fb8657066a 0x1ba428c8a8107a6 0x97c12d81570692) (w 0x19dc3fe46978d2e 0x2b4416146e98cd2 0x2aa413482930dce 0x1fec338882694bb)))) (q (q (q (w 0x96457486e98dd2 0x2b7c15c4a818d2e 0x287c5714a8d85a6 0x2be2548c6e91506) (w 0x2a0e3748a830c16 0x2a0a55bc3db0a89 0x169c3314a8391de 0x209c4118aed1587)) (q (w 0x2aee54b8aba95a3 0x2b44331859d140d 0x295c571c82715da 0x5dc0f18a831576) (w 0x297a541c6e9095a 0x115c5574abb941e 0x1a143ad8aad0a96 0xd1c1058ab495d3))) (q (q (w 0x17c00387070482 0x297c06c8abb00b2 0x2a045418a91150e 0x28aa383c3490d2e) (w 0x19a43f74a818a66 0x2b245668a349507 0x2a0c305829905a2 0x28d61a68a850c82)) (q (w 0x201c541c44508c1 0x23dc1b58457146a 0x43450480391502 0x2c406b84ad03b6) (w 0x78c08b818302ee 0x14143554a3582ae 0x2b3449446ab8fde 0xa6446982d11592))))) (q (q (q (q (w 0x2a04355860b15a2 0x12b451a80d71412 0x45c058818302ee 0x1a5c1a4815703c6) (w 0x2b3c0e146978e0e 0x1a0c3af86cf155a 0x4440f380b10d1e 0x96c52f8aff150e)) (q (w 0x1b340e146ab82ae 0x152455685330eae 0x16400d81e70a96 0x1a5c5438aff0d56) (w 0x1c1c12d81570692 0x180c3348a2c8d2f 0x1b3619986dc8d57 0x45c06c80dd15a5))) (q (q (w 0x97c12d81e30306 0x28d657f8ae8945b 0x1cfc26083c315ad 0x2ab43ab875d0e2e) (w 0x6c0f3854b036a 0x36451a80590196 0x28b45438aff14be 0x55c1a482a50d2e)) (q (w 0x110c2f446978e0e 0xbe417986370a7e 0x55413486e51552 0x1c1e10d86110482) (w 0x264286841d1549 0x1a64375807d04d2 0x2a0434f86a50e6e 0x2c455780d5006a)))) (q (q (q (w 0x78c0c18707022e 0x90425c84b70436 0x1941dd40358c22 0x1b5434680ea8e0f) (w 0x3ae2a485330386 0x45c0588aaf0036 0x1c5e543824103ce 0x195a39bc5850a95)) (q (w 0x28b626e851907ee 0x28d62c2821d0c6d 0x9040aa8a7f14a9 0x45c1608716954b) (w 0x1b94134805f03ce 0xd45528a2d0de2 0x12c425c84b7054a 0xd63088a350482))) (q (q (w 0x35402fc6f10d3d 0x78c0c181170162 0xd40ab8a2d0e3a 0x12c425c84b7054a) (w 0xd63088a350482 0x55452a824114b9 0x1c5e0c181dd0436 0x18b6316853f0bd1)) (q (w 0x1fba38ec90f0c6d 0xa64528490f8a0a 0x297620d83ba94a3 0x2abc34f80390de2) (w 0x2a9608b80b101aa 0x12c425c82a50e2e 0x1c5e0c181e3096e 0x60c38b81571549))))))) (q (q (q (q (q (q (w 0x12c425c82a503c6 0x2c45574717896e 0x2ad6014800e954b 0x16400d80eb03cd) (w 0x12dc1528aa50006 0x55c52f8157150e 0x2a9402c8a0e81d7 0x2a1c0758abb94be)) (q (w 0x12dc152815704b6 0x3ae1a486970e2e 0xef2529ca530f61 0x2a1c55d4ac9884a) (w 0x28d2543c4b7054a 0xef2467c585119e 0x29c42f486370a7a 0xa4c3728443022a))) (q (q (w 0x90455482690c2a 0x2a1c0aa8513119e 0xd438b80eb14a6 0xd63dc83490d2e) (w 0x79a075c0511249 0x87c55043498032 0x1c0c516834a8887 0xd5c179888b0db2)) (q (w 0x1c5e2d386668d2f 0x1a5c51ac24512a5 0x12c43188357062a 0x2812318c3570972) (w 0x285234bc35705e6 0xd5c34b817d044e 0x60c02c81ea8d2f 0x18c451a8696940b)))) (q (q (q (w 0x18c601a8a0d054a 0x7a408b80371549 0x28363058a508d2f 0x1a5a50ac63114a5) (w 0x1a5e1528a0500ca 0x19dc3928a111459 0x1a5e01a8696946b 0x1ef442a8a350f7d)) (q (w 0x314075868515be 0x12bc50a87b10196 0x18c434b84b7096a 0x2a0c3d94631895a) (w 0x144c03283bd06d6 0x2b9a50ac631095a 0x1ef43bd86770512 0x12dc48e815102aa))) (q (q (w 0x152a318c631142a 0xf5446a4a1582ee 0xdc4fd48d587a2 0x106c08b81e908b2) (w 0xdcc06583bd11aa 0x18c401a869700ca 0x186c53886388d2f 0xe7c38c86f50db2)) (q (w 0x160c1dc83bd0836 0x6b40d98a690a86 0x5f40f48157036a 0x1e024fdc06503d6) (w 0x27ec52a4a358512 0xbcc47e49fb854a 0x195c125855f0b46 0xee41de85110836))))) (q (q (q (q (w 0x213430886350a86 0x7ac0be81e913f6 0x1d942d14a5380ca 0x29a614085d694ab) (w 0x117c543c3e509a1 0x2aee2d688be9543 0x2b36196859310f1 0x1a5a534c59d14d1)) (q (w 0x19c43df4ad1923a 0x1a5c31889fa95a7 0x28bc3df49fb806a 0x27ec3748a9115c6) (w 0x2b7a4fdc69702ae 0x1ef2548c309109a 0x1dec0a88289152a 0x27ec5488a5302aa))) (q (q (w 0xd4318869715a2 0x18c6334885c806b 0x1ee234bc0d7146d 0xf544174035806a) (w 0x1d742c3485d87a2 0x1db42d149fb8e42 0x294e25b8516946f 0x18e2548c3d51115)) (q (w 0x97c3704a958c26 0x7442b64ad184b6 0xd43da4ad78b56 0x2b363348acc806b) (w 0x181455c827f1395 0xb4c1b04ab98ce2 0x2b9e2f9866695c7 0x2ba630f86690cc1)))) (q (q (q (w 0x1162575c44508fd 0x19c44e54aed8876 0x2be61bb83b895eb 0xd9257ec1b503cd) (w 0x1592581c28902ce 0x6d42998a0707f6 0x2c1e21b8458960b 0x2c260568143014d)) (q (w 0x117422f83e50715 0x1342586c00b1617 0x188c3244b0f8796 0x231c2c986489623) (w 0xdac1dc4b13842e 0x1174458845e962b 0x19742f9856a9163 0x137426b8720962f))) (q (q (w 0x137426b87249633 0x289621d8a249637 0x2c7627e85030799 0x145a58fc10910c9) (w 0x10443334b21895a 0x255e0b389569647 0x85a211c4230a35 0x1462592c27f04e6)) (q (w 0xe3423f4b27884a 0x1fb2595c0d71653 0xc2448a4b2d896e 0x255c3c249ff93fe) (w 0x2cc618a8356965f 0x3a599c3090c79 0xa6458f4b35889a 0x166e2d6859a966f)))))) (q (q (q (q (q (w 0x2ce62c884cf108d 0x28a59dc5af0cbd 0x18456440a38112 0xed41fc85189593) (w 0x14c08b4b3d8836 0xdbc2c18544967f 0x9ec13782169683 0x2d161f3838a9687)) (q (w 0xb0a5a3cadd0a31 0x1a2c13e8b49837a 0x15825a5c6e10dba 0x2d1c5a6c3f707e6) (w 0x2d3e1c683b4968f 0x2a25a8c7630b49 0xd5a5a9c0ab003e 0x714164426384c6))) (q (q (w 0x2d5e27d847496ab 0x27c25acc2250315 0x16742b149f18af6 0x18e430785dd0cce) (w 0x2d76189863696b7 0x161a5afc4110751 0x39a5b0c6890eae 0x2c9a5b1c0070d62)) (q (w 0x7c0424b6582aa 0x276200fc0a90156 0x19d43234b678cf2 0x2dae269846a96d3) (w 0x191a5b6c4cb08c5 0xcac1b14b6f8b16 0xd9a4dcc0f51372 0xd8c1918b71964a)))) (q (q (q (w 0x27fe1b989fe96e7 0xee24d1c6091345 0x1041d44b7586e6 0x2dde23c847b09de) (w 0x21c624280f710e1 0x4ba5bcc58d0ab1 0x11e25bdc2cd007e 0x19b44944b7d81fa)) (q (w 0x2dce33b8b7296ff 0xea25c0c06f0265 0x2e0e23d8479081e 0x1a40b080f30261) (w 0x2e1e076800e970b 0x69a491c1511245 0xed22a6c0290a9a 0xf40994b89872a))) (q (q (w 0x26642aa4b8b825a 0x20ee41d8666971b 0x5325c7c1510a2d 0x17dc41d40938126) (w 0xb1c0d5898c9077 0x26361ca883501ae 0x154a5c8c3091099 0x21325c9c58f033e)) (q (w 0x14dc2a94b95896e 0x17e20d805e972f 0x2e6607f8105001d 0x75a5cdc44508f5) (w 0x8945494b9d808e 0x36c06f868e973f 0x1c941e289e31743 0xff61fe84049747))))) (q (q (q (q (w 0x198c33089ab11cd 0x59c138835e880b 0x2e96265864e84e3 0x2e9e18a844306ad) (w 0x221a5d4c0e108dd 0x18442f4488785be 0xacc14e8ab49757 0x16bc3314ab58572)) (q (w 0x95612a814c975b 0x121c22e4baf8cc6 0x2ece21a852a9763 0x66415c4bb58cea) (w 0x169c32e4bb785c6 0xbdc5394bb98c02 0x1114241884a94e7 0x2eee21483cc9097))) (q (q (w 0x16b45dec4f50cc5 0x2f06206814c977f 0x21d25e1c60708f5 0x58c0964bc5850a) (w 0x2f260b18132978f 0x2f2e0cc82df0571 0x198a5e6c4f90cc5 0xaa5e7c5ad0a0e)) (q (w 0x103c23d40838106 0x55c28b4bd188f2 0x58403a812897a7 0x11741f2845e97ab) (w 0x2a86550845c97af 0x11e25ecc4c908c5 0x11fa5edc4750092 0x162c2a94bdd820e)))) (q (q (q (w 0x2f86030811697bf 0x8125f1c0e1022d 0x11fa5f2c06d05ca 0xb844ec43a38746) (w 0x2e3e2568b8e97cf 0x2fa62f585f517b5 0x176a4cdc99b0c9d 0x66415a4beb850a)) (q (w 0x2c462c58b1097db 0x22aa5f7c5370aa9 0x19e420148ab89d2 0x13ac31284aa97e3) (w 0x1024205866297e7 0x2fde0b8852c97eb 0xab25fcc44b17b5 0x1a8c37d4bfb8626))) (q (q (w 0x2bee3348afa97fb 0x15fa5ffc5b10ba5 0x16b42ec4c0183b6 0x301607b812a9807) (w 0x1274603c3a908e9 0x30265eb84d10796 0x224a605c4b708b1 0x112c23c48938906)) (q (w 0x112c27e8478981b 0x2dee07c8b7a981f 0x2222608c4190a55 0x182c1684c138cea) (w 0x305e16d8b72982b 0x187c2c586690c8d 0x306e12385a49833 0x211a60ec6050ccd))))))))) (q (q (q (q (q (q (q (q (w 0xb3260fc4cb0cd6 0x182c4a14c21839a 0x308e14c82b49287 0x3096302859d1251) (w 0x70a55dc4f51575 0x1cc436a4c278da2 0x18141684731884e 0x30ae16a82b29853)) (q (w 0x30b616a81991845 0x6ac2ce88cb1851 0x166a465c5650ac2 0x166e33783c70852) (w 0x2cd2617c8430585 0x181c23b8479074a 0xccc05888c4966b 0xac2618c3370586))) (q (q (w 0x2202619c1990536 0x1824164488184d6 0x30de21c846e986b 0xf1261cc6010ad5) (w 0x235a61dc3db0922 0x18042b948d78c12 0xcfc4454c3d8b4e 0xa40d24c3f867a)) (q (w 0x159412381be9883 0x14dc3b84c438ac2 0xeec0898518988b 0x19cc0b589c48227) (w 0x31c067868e938b 0x312625b8914988f 0x22aa625c4490d21 0x30ea455c4c50896)))) (q (q (q (w 0x18e431b80190d1e 0x3d41634c4d855a 0x180c2258b56989f 0x314618b863896af) (w 0x11da629c4890259 0x155a62ac0fd090a 0x15e46224c578b32 0x31661128b60988b)) (q (w 0x1b140728a4f0319 0x316e37086dd0d16 0xab462ec2250c79 0xec2374c5f862e) (w 0x1752630c0e50586 0x184c2f44c6387be 0x319e269846c98cb 0x7444b54c698cce))) (q (q (w 0x31ae439846c92d7 0xad2636c4cb1125 0x18044b04c6f8bfa 0x31ce0cf859698e3) (w 0x31d62d386011251 0x1c8a63bc3d90769 0x134c3314c798dee 0xf9c1c44c7b8b3a)) (q (w 0x31fe2fa847e98fb 0x17d423c4c818cce 0x32160b883669907 0x321e30884db0cad) (w 0x2f52644c5870c6d 0x58c1af4c8b85c6 0x323e1d68514991b 0x4a245dc8bb0b49))))) (q (q (q (q (w 0x4a2648c0f900da 0x17d42304c9381ea 0x30609b80c0992b 0x14ba136c26d12b1) (w 0x136c28b4c978812 0x326e30b85e89933 0x2f4a64ec3d30981 0x177c4684bd389b6)) (q (w 0x25aa64fca2d07e6 0x25dc635496b8c12 0xb2406b85fb08e2 0x136c4bbc609058e) (w 0x328e0ab83569943 0xe22453c309114d 0x10bc2ed4ca58052 0x13344cd4ca78b22))) (q (q (w 0x5bc21a852c9337 0x111424089c29953 0x32b630786609957 0xef2657c04d0779) (w 0x19a463a4cb187b2 0x279e16a89e698eb 0x2fb24f8c60113e1 0xb746484cb385c6)) (q (w 0x210626388409923 0x2b1244bc61f112d 0x1ba442c4ac58976 0x1d4e3368752996b) (w 0x2ba265bc2d313a5 0x19c44e94ae98c0a 0x233e10d88ce93a7 0x1012587c3c7161d)))) (q (q (q (w 0x180438b44058c0a 0x15bc2f685728e2f 0x15ce14e8cb28adf 0x2352586c4491619) (w 0xf4c56c48d587a6 0x217625d885c95b3 0x32ce25784b50789 0x2302470c53311c1)) (q (w 0x4243f048c180ca 0x23c445387609973 0x28ac46248a78ece 0xab412082f30162) (w 0x6d414682c303ca 0x79410e82ac9977 0x4c0da828d1976 0x60429981b503ce))) (q (q (w 0x32f639485e89977 0x32fe0db805103cd 0x2eca45fc66b117d 0x6d41614bb38cde) (w 0x23d62ce88f49983 0x32ca652c3e51949 0x36c2374cc3988e 0x14a2662c3950882)) (q (w 0x18145014cc78916 0x332e036800e9993 0x14cc666c3950ac1 0xed421b89f6999f) (w 0x19b45dc4cd188d6 0xcb43274cd38c3e 0x13341e64cd58b26 0x8dc4e54cd7898a)))))) (q (q (q (q (q (w 0x191c2c883cd09d6 0x187c55d8cd710f6 0x13c42428ca89577 0x1fb44e788269953) (w 0x11b266cc7dd0f4e 0xe6c4614cdb81b6 0x3376416846b01b6 0x337e37a874309c9)) (q (w 0x112e301844b08fd 0x338607182950585 0x338e25d890308b1 0x339633f869f01a1) (w 0xe3c46e83f50775 0x33a610d818e99cf 0x29ea675c6c1031d 0x86c06580cd018a))) (q (q (w 0x29ee03281e903ce 0x202a676c0e1185d 0x120c6044cef92fe 0x72440b8cef1126) (w 0x244444081fd0356 0xa6c2f88073102a 0x17f40cb82b90652 0x4ca604c2e113ca)) (q (w 0x2f22677c48702e2 0xd9a678c2e100e6 0x25fc3dd4cf39102 0x136c41a4cf58f6a) (w 0x1efc67a880d103a 0xf3267ac1ab0af6 0x33e62838cf789fe 0x7f41038cf50cce)))) (q (q (q (w 0x35c0cb8cf306b6 0x220412981fc99eb 0xe0467a4cfb9222 0x33ec2fb85f10056) (w 0x65c15c89e50536 0x2444128814a99eb 0xfb4268849d0946 0x7f467a802708c2)) (q (w 0xa6c2fe8cf306b6 0x65c15c832913ca 0x128e2be893286b7 0x30240b1835b0251) (w 0x266467884830946 0xb840048073032e 0x128e268846086b7 0x22b2604c35b109d))) (q (q (w 0xb842b9800f00da 0x2442678cc0906b6 0x4a41ac81fd038e 0xad414e800f00da) (w 0x22b267ac35b05c2 0x128a456cc0905c2 0x19642ff44a38716 0x142412a46598cb6)) (q (w 0xf8412ac6710baa 0xf1c170836707d6 0xf9c1ef82548a13 0x128c1e3850908c2) (w 0x1124625813906ce 0x48c0fd806d001e 0x33d44888881115a 0xca41908c0919e2))))) (q (q (q (q (w 0x48e241835b05c2 0x323209cc5b50ccd 0x85c170812304d6 0xae40c882b30536) (w 0x7f2091c12305c2 0x2f940074255838e 0x7dc09943e786b6 0x2c341f344a386b2)) (q (w 0xb8409184a30332 0x220412a821687cf 0xc8414e800f00da 0xb8415c82b5064e) (w 0x7bc5e4425586b6 0x128e12a812305c2 0xa7400781631715 0x48c1ad82e10566))) (q (q (w 0xf9c0fd8bc886b7 0x48c12a84a306b6 0x256c2ba412385c2 0x325c29441fb8c02) (w 0x38c0728ce484ab 0x13c423f435b81c2 0x125c39143e78c06 0x128e14c8c2a892f)) (q (w 0x2c32284c3150c71 0x10423b465b9132 0x40459a403d807a 0x195a391c00b09e6) (w 0x222a456c61709be 0xf324adc4df09c2 0x3322218c4310856 0x17e42304bc98cd6)))) (q (q (q (w 0x14641e9851697cb 0x1a2c36a81c09813 0x1e9c16e87ec9857 0x327437b873c992f) (w 0x33d61cc856499e3 0x23441fd839711fd 0x15e42b648ff9052 0x1e3a67dc537039a)) (q (w 0x311c1e24cfd884a 0x29e653c818c99ff 0x340636e86d1037d 0xd5c681c33315a1) (w 0x106c1c783b49a0b 0x342624e83cc9a0f 0x6d416185e50ac5 0x182c08184789a17))) (q (q (w 0x223c5bf4d0d889a 0x81401081fe911f 0x343e2fb864696ff 0xb3a688c0cd0f65) (w 0x12a409e4d1385ae 0xf40954d15817e 0xb6c1654d1781f6 0x17f42f78d1981fa)) (q (w 0x250e07e89429a37 0x347637887390979 0x29e6156801914f1 0x347e1b982ab0a95) (w 0xe5c0dd85a10acd 0xf143928c470e4e 0xe3c23541bb9116 0x311c3944d2189c2))))))) (q (q (q (q (q (q (w 0xab2691c395072e 0xb544844d25830e 0x349e0588ce49213 0x34a626c84d50e49) (w 0xb1c43281c511b5 0x34ae16b89a891b7 0x3082696c36d1185 0x182467d4c218c12)) (q (w 0x34be02083a699f7 0x7aa698c5770ad9 0x17f422f4d338302 0x2ad65c582b3156a) (w 0x34d62b6804b0ad5 0x25fa5eec3a517b9 0x3f41664d37836a 0x34ee0da81e89a73))) (q (q (w 0x2e761648b9d0595 0x15ba69ec6010cbd 0x11045574d3f871a 0xb441c686809a83) (w 0x350e30485750d03 0x351616185e71751 0x31042a84d4781c2 0x194c2f44c418aa6)) (q (w 0x352e071846c9a93 0xad26a6c0fd0261 0x2d8c2374d4f85ae 0x354e1888d249aa3) (w 0xb746274d559a02 0x356619b888a9aaf 0x151a6adc2990591 0x4a26aec221044e)))) (q (q (q (w 0xc443714d5f81ee 0xa445004d618616 0xdcc4704d63851e 0x3a634180e89acb) (w 0x26026b3c17f03d5 0x18d24c0c39d01ca 0xb1a6b4c6130966 0x3dc23b4d6b81fa)) (q (w 0x35be03281ea9adb 0x16926b8c0c716c5 0x12c1d44d7391fa 0x35de0bb82ac9aeb) (w 0x2b3a6bcc2ab06ad 0x184431b4d7b8302 0x35fe34586d49afb 0x3dc0964d819886))) (q (q (w 0x1141d44d8382ca 0x3240618b4a808b 0x23ae26d88ea9b0b 0x26324ffc4b713fd) (w 0x2d642a24d8789b6 0x30c4614b598a92 0x362e14782ac9b13 0x363626e859f0cad)) (q (w 0x1a2a6c7c01b1549 0x233c4624d919502 0x3656364818a9b27 0xdcc6cbc4b315d9) (w 0x5f412f81ea9b33 0x2a2654484269b37 0xdee0c1837b0a91 0x6dc6cec39d1375))))) (q (q (q (q (w 0xef41eb851a9b3f 0x2adc28d4da1883e 0x1b9a6d1c41f06de 0x99c02d80530d06) (w 0x369e03283bc9b4b 0x1a126d4c24503d1 0x20b26d5c6dd0366 0x124431a4dad81c2)) (q (w 0xc3c31b4daf8c26 0x150c1564db18c2a 0x36d616a82ce9b67 0x12fa6dbc049074d) (w 0x146a39ec6f70e7a 0xc46a24db9896a 0x1b3a6ddc0e10066 0xfe41da4dbd8db2))) (q (q (w 0x4244c44dbf87ea 0x36f66de81c09b83 0x1b826e0c60b1b81 0x371619d8dc3866a) (w 0x338a6e3ca81186d 0x5e46e24ce38872 0x3726132806303d6 0xab26e5c2db06cd)) (q (w 0x1da40944dcd8436 0x37461b987669b9f 0xc726e9c5dd0ac5 0x338237cc6890df2) (w 0x18c1dd4dd5836a 0x376626a888a9baf 0xf12211c4b90845 0x3943424ddb89aa)))) (q (q (q (w 0x377e0de89809bbb 0x3786122824b0ac5 0x1c5a67ac1b719e9 0xdcc4314de38a0a) (w 0x379e1d784589bcb 0x7a26f4c0cf0d09 0xe46934deb8076 0x10e4416846b1bdb)) (q (w 0x37c627c8bc89bdf 0x280a6f9c3f908dd 0x8843704df58cd6 0x7ac345824505e6) (w 0x44406f835703d2 0xe742374df7821e 0x30da6fccba10d1e 0x6dc1ce81e9005e))) (q (q (w 0x10c12881d69bf7 0x37fe17c86f29bfb 0xde422c8c3b0a89 0x11bc1fc84990e4a) (w 0x32c21c8df7105a 0x1a146ff85e9018a 0x32c21c8df90d16 0x38062998dfb018a)) (q (w 0x116217ec2fd0935 0x1efa55bc379156e 0x1692701c7af1852 0x7744b189bb07f6) (w 0x1d7c3b68aad159e 0x37e43458dc31536 0x7766cf825b04be 0x1b8430a82f90bd1)))))) (q (q (q (q (q (w 0x31406584390d16 0x2ab62d2856285f3 0x2b6a6e1c4950bd1 0x37e41e28cdd0736) (w 0xfec4374adb8872 0x3816270846b19bb 0x12fa6e3c39d1b8d 0xfe43784e078786)) (q (w 0x382e27c8bb29c13 0x97c12d82f903b9 0x14cc6cf8ab71c02 0x31406582a50872) (w 0x11bc0288dea83bb 0x70a17ccba10d1e 0x20b408881e9048a 0x1a0c1e286cf0922))) (q (q (w 0x235447b8397071e 0xbe4526837311e2 0x37ae06280cb0872 0x169c27c866f0cc5) (w 0x383663a87be9c03 0x109a707c4b31529 0xe5c1c7868f0e66 0x29341b988d511ee)) (q (w 0x37ac13280c50196 0x23542488b008e67 0x10e452688f1072e 0xf126f5c3f90196) (w 0x7743994e119b32 0xfcc257872483bb 0x14642358c090a2e 0x235428d47338872)))) (q (q (q (w 0x1ccc26c8d291966 0x55c06f8ba10d0a 0x32c0ee815714be 0x1a3c70841dd818a) (w 0x38462c286368e67 0x11620eec1dd0f55 0x33844614e1386f2 0x23543994e15836a)) (q (w 0x32c1fc8a4d1bd6 0xd4c0f44deb818a 0x37ac07581b300a2 0x38441684391752) (w 0x15220eec1dd0f56 0x246e22b84951236 0xbf62f082fd0de5 0x1efc3d789db0f61))) (q (q (w 0xbf42f486171c2f 0x35c1528a591236 0x17a248dc439105a 0x1ef4259861305fa) (w 0x2adc3458adb1236 0xa9421c853306f6 0x20b406f80db03ba 0x246e3048a5085fb)) (q (w 0x1fd43f08df10ff9 0x1fb448d87fa94a3 0x21bc70b491b9046 0x7ac11f81c29c33) (w 0x2bdc3d74e1b83ce 0x7740868a59150a 0x1a0c3678e1b02ee 0xbf408880db0196))))) (q (q (q (q (w 0x3862542c82d01be 0x246c562873307f6 0x37c17e80cb150a 0x20b423580d701b6) (w 0x1eba17ec1dd0872 0x1cce52c8a511446 0xd8a528ce0f0ff5 0x2b7c36988270ce6)) (q (w 0xb4c4c387be950b 0x18e4542881895ef 0x1ccc52887af05a6 0x137c2f486f305ea) (w 0x1a2c26a84910932 0xdec55b80c515b6 0xa9421c85331b3e 0x385a399c2fd03ba))) (q (q (w 0x79a528c46f01ae 0x1442378a858076 0x44470d4adb81be 0x37ac341846f0d9e) (w 0x314065843915b6 0xbd414b8a649c33 0x150c2a0863b0bd2 0x1506248849908b2)) (q (w 0x37fc179862d0c6d 0x5f430882410dc2 0x29960ee87b08c77 0x12fa6ffcae10f5d) (w 0x1c8417c87390c76 0x137c27083c50de2 0x2a3654687ec8c77 0x31406584390c75)))) (q (q (q (w 0x150c46f463b9c32 0x386421c863b08b2 0xfe4528463b958a 0x1504562863b19be) (w 0x5f40bb8dff151a 0x10e415280c51c32 0x18d430a83188c77 0xf142a186ff0c7a)) (q (w 0x18ec25b84d908b2 0x37fc5468ac50a82 0x38640bb817d14ca 0x10e417e8733018a) (w 0xd1a17ec1dd054a 0x2adc36c895b0e06 0xa4c0f4817d0482 0x31840288adb0bca))) (q (q (w 0x10e45d48deb0366 0x77417e80e1105a 0x19e44bd41dd8f56 0x357470842fd8652) (w 0x12fa2a0c4df187e 0x1854644463b8e72 0x1bc444587570e67 0xa64614497b8966)) (q (w 0x299630a863694a3 0x63c0f482090385 0xd2a546ce1b19d2 0xd2e0c7820b0412) (w 0x32263f682d3058d 0xf146f5c6d71c35 0x2a3270cc55f07f6 0x1a2c36786c9072a)))))))) (q (q (q (q (q (q (q (w 0x37c06581110d06 0x20b423580e101b6 0x38760ee82a50872 0x2e8438383f50789) (w 0x25ec31d4e1f88d2 0x29443fe463b8de2 0xd3470b497b8fc2 0x1cce186873294a3)) (q (w 0x11a408884570771 0x37dc19a8ad09c43 0x38726fbc4e50f62 0x9942134e219c42) (w 0x1c1c3d8834b03d6 0x387c69483c309be 0x1cbc381868508d2 0x37c341868b0d92))) (q (q (w 0x37da1a5c2a501c2 0x37c341868b0e86 0xefc1e083d10a36 0x10e471084590696) (w 0x3140658e1d03ba 0x385a1a5c111021e 0x38406b8e1f09be 0x9641b24df7869a)) (q (w 0x37fe6ff87bc9c2f 0x237c70fc3d908b1 0x10e42728dff0976 0x146a6ffc3c1077e) (w 0x37fc659845907a2 0x1d0c1a58df7077e 0x387421c86830d1e 0x37c07080c50196)))) (q (q (q (w 0x33a456d434b821e 0xbe636582f90d1e 0x369a56dc1a3001d 0xbe46fbc3c507a6) (w 0xa940ee80cb018a 0x10e41a5846f07f2 0x37fe22b8e1d0922 0x17a2519ca3316dd)) (q (w 0x1b245464e218c3a 0x388e341868b0d9e 0x38960328395072e 0x137c713c36d0789) (w 0x11ba714c46f07f2 0x10e406580c51c4a 0x38a621c8e289c4b 0x2b440f581770569))) (q (q (w 0x1a2c2f4828b0526 0x1941ca83970e52 0xbb471484e50932 0x4343d88e250576) (w 0x1d3470e846f07f2 0x32c062834b05f2 0x37fc22c82a503ba 0xfe47134e258872)) (q (w 0x3141a582f908de 0x116415281dd0196 0x387426a84391bfe 0x12446fb4dff9c4a) (w 0xbe423783f908ae 0x10e415280cb018a 0x389626f83c49bef 0x9840f582230135))))) (q (q (q (q (w 0x12642f482930dc2 0x6b40438e2509ca 0x1b3c364815f151a 0x1a2c53d869b0d76) (w 0xe5c08b87290d06 0x1941ca836d075a 0x11bc1fc8df708b2 0x32c06282f90e9a)) (q (w 0x26e1a68439054a 0x88e0f38ce903d1 0x7aa34dc24b068d 0x389c22c4a7b8442) (w 0x26c26a8cb31bef 0x11bc1fc82f91bfe 0x387406580c50696 0x1eac0ee82a50872))) (q (q (w 0x7764f08d288137 0x1bf418c8209068d 0xbe6341868b0e06 0x1f743eb8df10fbd) (w 0x87437c434b8fa6 0xbcc12583408df3 0x24626ffc84d10de 0x1a2c379409b8136)) (q (w 0x184467183c48de7 0x146a70ec4df09c2 0xc547084e2982ae 0x38ae04d87929c23) (w 0x2a32716c4eb0799 0x14d439486c10dae 0x38c634680e69c5f 0x63c0f24e338daa)))) (q (q (q (w 0x222c186863a9c6b 0xc34532463b8966 0x1d3c39986d894cb 0xdd41c788c28e67) (w 0x38de16d82c68e9f 0x1b72528ca510f59 0x273c3df4c27984e 0x217c3df4e398f5e)) (q (w 0x38f62568e3b8f7a 0x15c271dce3b0f61 0x160450a4e3f83a6 0xd22469c64f11a6) (w 0x640f543498026 0xb5c3f64a158026 0x38c45684e418f4e 0x2d8c01c80b1142a))) (q (q (w 0x1ec419a83391c63 0x11ac01c80b10136 0x382a721c82d0872 0x1edc3bd8e4582ca) (w 0x1e3a723c7930f7e 0x391a722c8191c8a 0x37bc723ca1504ca 0x26c72187b1095a)) (q (w 0x2b8416087ae9c87 0x392e3678e1a9c93 0x12ec2598e1910dd 0x640f380390f7a) (w 0x11ac1528def0026 0xb0404d882d0872 0x4c00c81e71c92 0x390c416809b1bde)))))) (q (q (q (q (q (w 0xe45b14e19854a 0xb840b88b669c87 0x392657087990fce 0x37b212ec25d0db9) (w 0x20b422c846b0036 0xa9404d8ded8872 0x33c6b84e199c32 0x2c401c8e309c9b)) (q (w 0x26c3ea8339066a 0x20b421c846b1c32 0x393e30b83c49c63 0xc72728c21f03d5) (w 0x394e2a58767044e 0x35c272ac5ab0ae9 0x20b421c846b0072 0x348c64d4d71819e))) (q (q (w 0x10e41b9836d0e9e 0xce43d84e57818e 0x26c7188e4d1cb3 0x20b421c846b0072) (w 0x6c1b98e229c63 0x386670c87ac9c47 0x386a72dcc170fd1 0x2d8a72ec3af072a)) (q (w 0xdcc4534e5f819e 0x39861468e56914f 0x17a241cc1791071 0x7940da87291422) (w 0xab4184831d043a 0x1164256833d1072 0x35c414688a71cc2 0x31c62386850df6)))) (q (q (q (w 0xe404d8679019e 0x18ac416843908d6 0x1edc70c8e31069a 0x20de18b88369423) (w 0xcf441c82ad0f7a 0xa3407180cf0d0a 0xe45088e191ae2 0x26c21c882d08d6)) (q (w 0x11f44158e1a9423 0x39c35686b10dea 0x6422c8a25096a 0xe46f780130036) (w 0x20b4058843908d6 0x4c00c8a0e9057 0x26c4158def141f 0x2846508882b905a))) (q (q (w 0xb0418e821d03c9 0x20e415688370672 0x33c34286fb067a 0x28446b8828d01c6) (w 0x10e423580390136 0x14dc61c4837905a 0xf32508c5770b4e 0x38662148d71885e)) (q (w 0x5fc5b14e318a56 0x398e390872a9cc3 0x3882732c38f072a 0x399e1c78e650e42) (w 0x1c92734c2db0259 0x972735c4bb0966 0x14dc3dd425d84c2 0x362a130c58b0aae))))) (q (q (q (q (w 0xebc7114d8b861e 0x26b41594e23872a 0x381a736c2d70532 0x2641344e07877e) (w 0x2c404d8e5e8133 0x20b421c846b0072 0x9941e987309cbf 0x6450a83bd1c36)) (q (w 0x388c22c8def0026 0x1cc621c838f072a 0xe4737c0b116c5 0x26c3984e7188d6) (w 0x10e423580390162 0x262398ce5f105a 0x1b5c0e14e7383c6 0x39d61c78395078a))) (q (q (w 0x20dc528ca510f61 0x1cc472f882d01ae 0x397e0ef83bc8e63 0x17a424a83330e69) (w 0xa3421c81811a46 0x288651081e49cef 0x1d3c30d833718b5 0x348c22c85e906da)) (q (w 0xa3434784391cee 0x1cd273bc1790302 0x39ee24a8e7985ee 0x79273ec6450aad) (w 0x33c73b4e7f835a 0x288273bc0e301ca 0xab4188830b15a2 0x387c1e24a21851a)))) (q (q (q (w 0x39dc7078e6b0c7a 0x1a3c21c8a210556 0x394067868b0d0a 0x1cd2510c38f01c6) (w 0x387e24a873585f6 0x6b473bc24103d1 0xdb41e2861b18b6 0x5e470f8459075e)) (q (w 0x186e1c7828d0872 0x116410e83af03d5 0xab417b8e7b063a 0xbde14684390c36) (w 0xbdc73586131bed 0x10e41468d230bd2 0x394a17bc38f0df6 0x23c46e88e6b05e6))) (q (q (w 0x288417b818106e6 0x1bec3478439071e 0x38c07280cf0d0a 0x21e124808685ef) (w 0x2742124c3d90c79 0xc76410881d09f2 0x206c3eb885f1031 0xbee17d85e88c37)) (q (w 0x11ac17b809b1bdd 0x20dc398882d0872 0xbde398882d141e 0x330a398cc8f08b1) (w 0xe43988837871e 0x283e21c882d08d6 0x28863fb8e5b0f45 0x1f72507ca0f05ed))))))) (q (q (q (q (q (q (w 0x323e3ef87d91832 0x1ba4647840310b1 0x323e25b88f090b3 0x37b2661c2e10571) (w 0x20ac17b4dd1896e 0x10646eb42f7941e 0x19bc5d9852b0f1e 0x306457487e88f1f)) (q (w 0x283e02181d69057 0x17dc2d785a71852 0x2ece30286610cc6 0x375e26984ad1055) (w 0x1d3e1b683970e9d 0x14c42ce856104c1 0x5dc20c85570bae 0x7a40f383bb04b2))) (q (q (w 0x11a45b18037005e 0xaa472e42618b16 0x126434185e90d9e 0x11bc3a78d23072e) (w 0x31c067843904c2 0x98633487b906d6 0x11626f7c74f08dd 0x98621c8dd704c2)) (q (w 0x2ece07a8bb30299 0x26c17b82610f79 0x375e31083cc84c3 0x1f9a130c2610f7d) (w 0xcc5424df79992 0x10e433488a6950b 0x387e01781e6914f 0x387a453c8a70f79)))) (q (q (q (w 0x2a16542846f006e 0x98613088a70f7d 0x1541dd8dc9084d 0x1bd4623872f0e9e) (w 0xdb406383c50e42 0x10a46eb8b6e914f 0x5945da852b0f16 0x134c6e4c99f0cea)) (q (w 0x10e422c84ad05ee 0xf3c1e987930f6e 0x138445384590e7a 0x98417b84db09be) (w 0x229e3de84390136 0x387e1e28aff1c25 0x2a1406780c70d1e 0x137c27088a70302))) (q (q (w 0x229e17b843904c2 0x1efc50186050f5d 0x1ba43de84d31ca7 0x19d433b87f49cb7) (w 0x19e416d89b89cf7 0x10bc2148dd69373 0x28842958b6f1d03 0x28863db879302ca)) (q (w 0x14c429b8a2b0f75 0x11bc54281770aae 0x162c1e2874f188e 0xdac06384390f72) (w 0x2884256845906da 0x13843de84391cf6 0x134c72d84db09be 0x137c2708e1e9443))))) (q (q (q (q (w 0x6045428c4704c2 0x26c21c88a71442 0x37dc40d426185ee 0x288633c881a914f) (w 0x37de336866b0fe9 0x28866fb8a210ff9 0x35426fbc2910d1d 0x38c2374d5187f2)) (q (w 0x159c12585a49c3f 0x17a4691872b036a 0x10e414683c30932 0x1cd42f44e5b8eda) (w 0x1cd614685670e52 0x1ca41568e790bd1 0xeec39a81b503be 0x13941fc83f507fe))) (q (q (w 0x396c39ac74d051a 0x10e4063868b188e 0x6d432a85669cf3 0x137c2708e269d07) (w 0x1cd2713cc471cf2 0x32f239acc470872 0x32f616181b50ca6 0x1cd465e84690769)) (q (w 0x116424884bf07a6 0xbdc62387411c4e 0x10e41468c61019e 0x169c69e473584c2) (w 0x389e1b684589a7b 0x1cd426c8d291966 0xbdc0638c470d0a 0x10e41468c61019e)))) (q (q (q (w 0x18043dd473584c2 0x3a1630f8e798cc2 0x23c457f8491097d 0x311c3a081810872) (w 0x34a46598e12897f 0x311c34284bf09b2 0x33c6308735018e 0xbdc21c8261051a)) (q (w 0x2d8c72e846e84c3 0xaa454286830d9e 0x12fe06380cf0872 0x2a143428d511cd5) (w 0x1cd606380cf0872 0x10e415484bf08b2 0x35461ec8586897f 0xc4c62f8e138c7a))) (q (q (w 0x12642f44e5d8ebe 0x11bc3a78d231d0f 0x10e406380cf16c6 0x14dc2d38d309d13) (w 0x18143304d318c02 0x12fe25f8e889d17 0x11bc744c02f0775 0x337c746c3f907ea)) (q (w 0x383c12484391d1f 0x12fc54282ab109a 0xbdc130843908ae 0xf644fd4e918136) (w 0x3a4426c84d50c7a 0x12fc54281790556 0x26c17b826108ae 0x39c23744bf8872)))))) (q (q (q (q (q (w 0xf143588e9187f2 0x33c21c8c47000e 0x1541dc4e93818e 0x12ec7498e95872e) (w 0x26c25f84590922 0x12fe21c826105ee 0x12fc0c0873511e1 0x98417b809b0872)) (q (w 0x1cd60da8566897f 0x39aa74bc3f50769 0x31c34284571b7e 0x33c21c828d18c2) (w 0x31c3458e5a9d33 0x31846238e1d019e 0x1b8272dc439051a 0xaac187825d1cfe))) (q (q (w 0x146c62f863d02b6 0xf1427283d107b2 0x18f212ec74d051a 0xa3415681790b0e) (w 0x9040f24e7f877e 0xc5c3708e9b835a 0x17a430a8e7f0556 0xfe41ff87350e52)) (q (w 0x116472e8e5b04ba 0x1d7c70e86b91d32 0x311c33f868b0d0a 0x98417b809b018e) (w 0x10e41468c61019e 0x90446c425d897e 0xc5c34586e1035a 0x60415680c7061e)))) (q (q (q (w 0xa340678c6104ba 0x97621c8261097e 0x11bc4c983af1519 0x12fe23e8e1a84c3) (w 0x1f5a4d7c0f5135d 0x1c4c3644a8d8cea 0x88c01b846e9cb7 0x1b241cb8e5d80aa)) (q (w 0x39fe0008e8d0e42 0xa644d488b71379 0x207c3f688271c82 0x98274cc7dd0f4e) (w 0x98605886c90daa 0x1efc364cae90f5d 0x2d8c711846e9d3b 0x3a62711c01b0872))) (q (q (w 0x1f4a74cc4d31d3a 0x388a74ec7df1992 0xdb473f872104c2 0x1dfa130c4390036) (w 0x14ac5da8419133e 0x2a341308459095a 0x1e5c0b284d30872 0x3a6427084df0fae)) (q (w 0x3a7e2f98550951b 0x3a8627084df04c1 0x1cf41e783d31b91 0x9943bc4dc9895a) (w 0x5440b4830906ae 0x37243d18cc71826 0x1164256846508a2 0x26bc5b74dc98872))))) (q (q (q (q (w 0x37243d0881505ae 0x10e422c84ad09a6 0x19d43db49af8f5e 0x137c75089af1b93) (w 0x26be5468e9909c2 0xd9c050840d1289 0x4a429582c7029a 0x228416d80f50cf2)) (q (w 0x1f5c3cb87d30faa 0x28472487b08143 0x26bc1308459095a 0x138426f84d30872) (w 0x26fc41140a19d32 0x134167860904c2 0x390407a81650252 0x1f743d387ed1032))) (q (q (w 0x3a6426f84e10142 0x28612e82f70136 0x25163ef8ae90fa5 0x26be26a84d904c1) (w 0x1164256882b0f7d 0x136c2698439135e 0x1e6c4e787fc9057 0x1f543368e9c935f)) (q (w 0x20ac66c49bf8fbe 0xbdc04d80a109b6 0x167439a40a184ba 0x180433187db13be) (w 0x20ae33c861f12c2 0x231c30085b5117d 0x8dc5b7831c917f 0xc7630f864b0c8e)))) (q (q (q (w 0x19a418e8b6f1029 0x15dc2a8431d8c3e 0x1fe274cc58b151b 0x22fe42f887b117e) (w 0x79a6a4c2951a91 0x3384347801d002e 0x337c1fc878e9d3b 0x20640b284d3104e)) (q (w 0x3a8600983bc8f1f 0x206c3fe817117cd 0xd8a5f3ca210f52 0x88a751c2e102e2) (w 0x3940d9846f0066 0x1eb2752c6c30d06 0x31c43dd4ea784ba 0x264c30f866b18e3))) (q (q (w 0x14dc74c4ea98872 0x274274cc8251042 0x3aa440b8669159a 0x10e423489931d32) (w 0x198a74cc36b09a6 0x3aae39a8ea98b3a 0x3a64756c35b08dd 0x6c12e82f70872)) (q (w 0x2ab274ccea70142 0x6d416185e5066e 0x2ab418e87be955b 0x11a427287470ea2) (w 0xc7624884ad07f2 0x13943a18e471d49 0x11bc0588491095a 0x3a5c21c8459063a)))))))))) (q (q (q (q (w 0x10e474c8459063a 0x26c17b825d0142 0x1d460d58d30863b 0xebc33f86c10446) (w 0x2ab640f8827072e 0x207c556875119c1 0x264c4114751904e 0x1d4621c84690ea2)) (q (w 0x7940bb85770aa9 0x17a414982bf15a2 0x207c41187290a6e 0xafc3378eaa857f) (w 0x1a2c3a184e50932 0x2c40728ea50d1e 0x134c21c875108de 0xce418e88271032))) (q (q (w 0x974050801b06d6 0x183c32e475185ee 0x180433785a7057e 0x2c4411868f0d16) (w 0xffc746846f0e6a 0xdac00d875107f2 0x209c40c84d30872 0xbdc0508339063a)) (q (w 0xf4c4cf8e44857f 0x116425684910f1e 0xc743d38827057e 0xbdc05084390672) (w 0x2f9c3ef42bf8136 0x28842698e84863b 0x10e42348993063a 0x1d4600d84391d5a)))) (q (q (q (w 0x2a32415c82b0fa9 0xdb43904a218a6e 0x10e43a78d490e56 0x2a363a884e109be) (w 0x187c22c84ad10b1 0xafc21c831d0ea2 0xbdc12e862b0142 0x3a8218ec1db0136)) (q (w 0x1cf41ad875187a6 0x137c12e846f0c56 0x116417b831d09c2 0x10e40ed862b0142) (w 0x1cf43a88ce490b3 0x138426f87519d2a 0x18ac21c8459063a 0x76c04d82f704ba))) (q (w 0x7840ef8228955b 0x1bfc371831b077a 0xcf41ee83db07a6 0x338439e8cbd035a) (w 0x97415f8aad0166 0x116418e84e109be 0x11a421c862b0142 0x7860ed82f710b2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,62871669684270893737582734),(26,8412530502476195242009),(30,999917878961578119),(34,126457663250575),(47,1247550429136035916),(65,61662448698732287580242053),(67,148439304364038),(73,67102983830884593691656326),(76,50512286591066231371096169223242743816),(77,92364815900697),(80,50779459666752502504013865),(81,6493974569610130817159),(96,945858738031607955),(116,3172948079714691497988),(117,247720521641435143),(137,3579091732649788776471),(145,8265100717857529208985),(156,9408965512754148130991),(221,172880059753965457153665213017122918539308),(238,29319956398883716089397252),(240,76468247871833435898675241),(253,77077544414117043620905126),(263,220455974060076),(273,88255274414892394825711620),(279,1153052362061512877),(281,125355601207437),(292,563000536124137532),(298,9445746396616225054880),(302,756652571858739241),(304,136128733176457622849378239669066422099992),(305,292766964148076561),(310,7674633757517434462344),(312,869298094659272849),(318,1787959290313760772),(331,14351828127814722674706),(351,415985333590077034011120115753),(355,101167352037526),(359,1107986675685302422),(379,756656420283916329),(380,311980234963793677700837720068),(381,53881573171250),(382,9335065932172424052917),(385,1108009767241474203),(386,192970331111500),(405,139101174472878),(418,174830805057590),(420,2751774725),(421,6641395388264651079732),(429,391843407640846340),(445,454917444138770437),(465,74357129229057803783684231),(482,224306412503116),(499,9408852905719624155286),(503,130303671771268),(510,38387453479846891496267846),(513,9445872513898734166197),(514,77380661294714143680905388),(529,563003284902903825),(536,123709689569425),(545,68725651152941),(549,9408839397120100843670),(571,999917878962077846),(574,3285287),(587,14757823148216879308818),(593,103366375415977),(607,121198576795374533795184646),(627,4649007398023202455628),(644,563017029805154349),(666,213861857525859),(672,21104030036373894519718715196072099895),(678,1049447026616762533),(695,1071984270166769830),(697,1031423831812808851),(715,9335097462319832473764),(717,9408974512256620175567),(781,67707963335075671623598132),(782,14905536733288342437946),(788,9076816018191838306482),(790,37782953708079925550268453),(792,140204712886460),(797,20771215912812273885561248038315737132),(812,9482775003198496850098),(813,7969952807730374058131),(817,140754603065566),(818,1135032458745126981),(831,213856219611140),(832,74356280534697630130487383),(833,216055242866692),(834,218254266122244),(835,9445602263833211363488),(836,213858904293420),(837,222652312633348),(838,3318039),(839,224851335888900),(840,945855437886111891),(843,1107986125592780823),(844,3285261),(845,1432213958185975866),(848,3219733),(849,3252501),(851,3318037),(852,3350805),(853,17114833111),(855,3252503),(857,1153060608666992819),(858,3350807),(863,3318049),(865,3219749),(866,3252517),(867,3285285),(868,140204712902710),(869,3350821),(870,1783461190257983532),(872,3252519),(873,1134995625105686592),(875,3350823),(876,216057927548972),(877,14646976032994075500562),(878,217707194990636),(879,14757656497436332810258),(880,222105241501740),(881,224854020571180),(884,141295700901952),(885,3285297),(887,3350833),(888,213861052039244),(889,17531416866987303042596868),(890,216060075294796),(891,220458121805900),(892,4575080794195117875246),(895,3350845),(896,3187007),(899,43985163067417),(901,3350847),(902,106115154387079),(904,3252549),(905,3318085),(907,140204511650014),(909,3252551),(910,563009333827764284),(912,222657145061452),(913,1040455223477985427),(914,217709342736460),(915,218259904036963),(916,224307217989731),(917,222108194734179),(920,3579091739247865643079),(921,118781573913557492344143916),(922,495452588557656105),(923,563005483322286116),(925,3219805),(926,4575224926977527496780),(927,3318109),(932,3318111),(933,1040432681274671254),(935,3320805793169309999122),(936,168796006615221845511999943814504564064274),(937,9408978994412616286377),(938,69219341984054532276715580),(940,69218973125751846554542140),(944,486444289657053225),(947,454900949786730537),(948,8412544059460740776073),(951,8560329705973257527462),(952,8560329705973257527465),(953,633901773121805018082743582889),(954,9445804950009323200717),(955,9445872513899875238061),(967,41875144376185391123832343809288142889),(995,9371909852130196578344),(1044,56631157776466),(1045,42374274372414037024055559215896756265),(1046,51682885672982),(1047,563009333223923780),(1048,9408812373322977894598),(1049,463909248217432086),(1050,56631157776406),(1051,29319882611912369053802502),(1052,2576009637333004807194080471728132),(1053,77078097798414408218697862),(1054,1071984270166614182),(1055,1153061708313116883),(1056,139102919524565),(1057,51682885394454),(1058,9445872506202152960213),(1059,1153061709319864540),(1060,9408852906269715611798),(1061,140202162692249),(1062,69827377725500),(1063,10268893316),(1064,833250047998459944),(1065,60480052568134),(1066,1148557007965921468),(1067,77379369779402714337017896),(1069,1148553160883421371),(1070,68725181653069),(1071,1148557007965921461),(1072,77077323035185857238147232),(1073,55530907795492),(1074,1148519072331612310),(1075,833250047998476328),(1076,833201119059836952),(1077,968375087236792470),(1078,475424592240896690130000224279),(1079,69827377872990),(1080,1108009217821393049),(1081,69826371108947),(1082,1153027619828400281),(1083,833265441161150488),(1084,1153061709319864508),(1085,1148557008301686972),(1086,837769048171552933),(1087,135802304004277),(1088,106115355779241),(1089,106115288473640),(1090,101715093749800),(1091,9445602263833614033056),(1092,1153060608197492924),(1093,3320765255823988736044),(1094,140203773083820),(1095,1148557009710751933),(1096,103366442524819),(1097,120960709206169),(1098,101167352062087),(1099,1148555906575171765),(1100,1031425481885687955),(1101,833250047327371304),(1102,101715093667880),(1103,15089679859869974413318),(1104,6641553030194527731764),(1105,8560158546095726952584),(1106,56631627382820),(1107,77380587516765934992490550),(1108,1013428677844189334),(1109,1139534415481462938),(1110,69826371084375),(1111,77380587521269540660576461),(1112,981903480318476494),(1113,9445872504002324045993),(1114,7932928714643804045462),(1115,100615582834820),(1116,97317584117820),(1117,4649079455616703496238),(1118,4095636601008770613294),(1119,631425892895669318738854592576),(1120,83572547723273),(1121,3320765255821304053764),(1122,2140029502323630850052),(1123,139100905971886),(1124,117112082825309),(1125,631423777164628849821932601414),(1126,32989040255012),(1127,68726255132717),(1128,572010484829143110),(1129,77380587498732848476364868),(1130,55531042119757),(1131,9224412492627606724791),(1132,454892702644117542),(1133,9408668240540165546134),(1134,51682885673030),(1135,69827377856604),(1136,463926291520200745),(1137,77380034150470326601253037),(1138,833265998501306502),(1139,140204578291884),(1140,562985691106377760),(1141,4685909891719534927897),(1142,97311141625888),(1143,83015275585544),(1144,55531511914578),(1145,114905475416096),(1146,1153049059767738449),(1147,38487470710809),(1148,1026919676791791668),(1149,563017029805154357),(1150,201764276387884),(1151,2576140871672403003661194046357508),(1152,1026920776303419446),(1153,563017029805252677),(1154,9076626847213527859350),(1155,250093509938992619872183500836),(1156,846777347407683748),(1157,1040433780048076967),(1158,53332488224785),(1159,1004420926618452022),(1160,106115557138606),(1161,68725651431484),(1162,563000536661000252),(1163,101167217918125),(1164,12080291865),(1165,76169005032684441536299062),(1166,105559626096665),(1167,436895898602676292),(1168,140204243271899),(1169,122606351818844),(1170,247715573369208839),(1171,869298094524989585),(1172,1153061709319946478),(1173,38387896237737305700835372),(1174,30240126844950),(1175,118761551708253),(1176,45633423851542),(1177,8560320698775009263749),(1178,454892702174330888),(1179,68725651243059),(1180,454892702174330905),(1181,9224480046622218576019),(1182,8523260544995784310824),(1183,7674606730971398152334),(1184,9194569798),(1185,8191327264458348617881),(1186,9335052399378812026932),(1187,292766963879641105),(1188,9445746397715198877729),(1189,120960776314949),(1190,118761685950660),(1191,59380406312996),(1192,1153052362061488304),(1193,26391030841369),(1194,495452589698629654),(1195,1153027619828441233),(1196,7674638264415596716168),(1197,38386900045993434027507756),(1198,74357239914028594649227462),(1199,9408965501208202059959),(1200,1153061709118619873),(1201,60480052568102),(1202,9076694401758298259591),(1203,38387490413869084560539692),(1204,56630419439654),(1205,8781695141208258961583),(1206,121508518387858),(1207,65288783476258500376731781),(1208,67627347927110),(1209,9445746397715736682656),(1210,9445746394417134690464),(1211,69822255308813959751778391),(1212,1071953480082833553),(1213,58035117810536893215408182),(1214,1040432681274720431),(1215,56631627538470),(1216,463918594066268167),(1217,131400163344478),(1218,121504558719036),(1219,1148519072331612326),(1220,9076811516241478590614),(1221,846777897163235461),(1222,828762943663095895),(1223,56631157776422),(1224,1153060609606852796),(1225,56630687973398),(1226,636364051456599911014700556424),(1227,1022420481855627428),(1228,124806919266468),(1229,77380587521266241387331744),(1230,1040457422433992870),(1231,43985028849681),(1232,106115557138609),(1233,8523224525002509566087),(1234,60480052453414),(1235,1135012671898640556),(1236,1031425481885761669),(1237,9076874545743393079471),(1238,77380661434328480975610037),(1239,7084373982550535176216),(1240,1040432681274744982),(1241,101167351906343),(1242,9076816013242291151026),(1243,8191183131675536392342),(1244,9335065917328345792665),(1245,56631627399206),(1246,1148519072331636886),(1247,76472749255711228795732020),(1248,1153045212618490032),(1249,1139534415280120018),(1250,1148541614467588280),(1251,9076870068535266418886),(1252,972894631594369157),(1253,1153061708849987756),(1254,1148519072331612313),(1255,140200014946457),(1256,1153061707843354796),(1257,1148524020201070752),(1258,1130533264211607716),(1259,9445881518899099713708),(1260,9445872482560236757152),(1261,1148524020133961878),(1262,118211795779737),(1263,1035926876180766772),(1264,1787976885586771972),(1265,1787980734951243780),(1266,828761849185247365),(1267,100617462030469),(1268,98964435640381),(1269,9445746397716005191887),(1270,117112149426308),(1271,1148544910586355878),(1272,1148544913740587177),(1273,1148544913941913769),(1274,454896551270432809),(1275,120960574963781),(1276,563009333827960868),(1277,4021840617514677665836),(1278,288263914545053712),(1279,6789217039383924580437),(1280,31131979875570177766735876),(1281,1153061709319946462),(1282,454889953395154949),(1283,495452590638030889),(1284,3173083187703512612868),(1285,567485442510143532),(1286,968380035039142038),(1287,1035923583082487951),(1288,140203236565190),(1289,572018182081609760),(1290,3221561349),(1291,106115288703030),(1292,27808430148951558582222852),(1293,15089819488501457166344),(1294,15089819488502061203481),(1295,118210453495989),(1296,129757876101316),(1297,106115490046133),(1298,53332421550148),(1299,572010485097603104),(1300,727939572700668332718904606726),(1301,56631425687559),(1302,572024229395554336),(1303,140754603188439),(1304,140204712902871),(1305,1153060608197492862),(1306,869294795519344656),(1307,1837529677708247086),(1308,1153060607593251003),(1309,118207634522244),(1310,14429642884),(1311,108313439215748),(1312,4575211414528975290444),(1313,4575220423377497473100),(1314,125358017388709),(1315,463924642386993193),(1316,9445872513899875115196),(1317,1148540514956067020),(1318,454910296977645593),(1319,247725470047715335),(1320,675609217633534004),(1321,563003286044188704),(1322,1783486482179801134),(1323,9445872497404247711908),(1324,139100905971776),(1325,14646962519995230396420),(1326,53331616120840),(1327,22542136057878),(1328,1153027620096835617),(1329,563003285440167968),(1330,68726725025851),(1331,2361457992901419450412),(1332,9445795929612170174575),(1333,688378080897443154994013593618),(1334,175375997321260),(1335,567488741313462316),(1336,567488741514788908),(1337,441397847553171511),(1338,972895730905170070),(1339,68725651243067),(1340,247606143699950350403966746630),(1341,274745968568901640),(1342,1148555359906676951),(1343,38385756203730831747153936),(1344,56631627014151),(1345,120960709206212),(1346,391858250309730311),(1347,1135030266232520901),(1348,3542180230654153293840),(1349,29319771904421380357472300),(1350,23111132114428926887245128720820580667897277743128),(1351,38387158354463558436659244),(1352,32946549363266367393218604),(1353,4575283472122610548780),(1354,68725651497020),(1355,1004420927289540672),(1356,59380406648917),(1357,56631627227183),(1358,4575283472122610548785),(1359,90712461066248),(1360,9298167939327409692882),(1361,1148524020469465248),(1362,378330957544996868),(1363,167679415926828),(1364,2361444477154332344336),(1365,59380406231045),(1367,378330957209452548),(1368,1040432131049119889),(1369,1148557009711120606),(1370,65289853418943272866545817),(1371,454917444139106381),(1372,1148539963723669685),(1373,1153061709319946465),(1374,118209782366374),(1375,38386715538020300755419180),(1376,118209782145156),(1377,140754603008222),(1378,68726255427661),(1379,68725651284027),(1380,53330877554705),(1381,1992482575181888716818),(1382,140204712566957),(1383,59380540940324),(1384,1819489987478298665),(1385,17248559230),(1386,2662705),(1387,9076843046387410460847),(1388,68726255394893),(1389,1031423831544316038),(1390,56631426277455),(1391,106115557138556),(1392,139101174423733),(1393,9445602263833748349104),(1394,55531914166277),(1395,1148553160883462366),(1396,140204712902839),(1397,9076798001594171441302),(1398,50583642480708),(1399,1432213958991282222),(1400,9445881511203122577584),(1401,59380540940356),(1402,1148553159809441964),(1403,7121267470701444776062),(1404,55530034888709),(1405,140204713099439),(1406,463901000940683272),(1407,55531578957860),(1408,307037240588845604125068541956),(1409,140750441906321),(1410,463926292258414633),(1411,116004651442244),(1412,7674638251220450508936),(1413,1026939476592181380),(1414,125358822826131),(1415,138553499295951),(1416,1153060608197230779),(1417,9445872513896452366510),(1418,13221019656),(1419,633902378211985201893505482950),(1420,1824027674583752780),(1421,1783495277937418316),(1422,14967038156),(1423,1148536114828992690),(1424,121502545199136),(1425,9408965512753544028359),(1426,12953534641),(1427,53332622442513),(1428,9076798001593969721415),(1429,9076798001593969074199),(1430,9297978721614351212598),(1431,77379074744119415330734096),(1432,562985690770808864),(1433,103912238317660),(1434,8523395679932774531204),(1435,1148536114828992693),(1436,1153061709319676109),(1437,1153061709118619823),(1438,53331616104480),(1439,17593863946247),(1440,68726255534157),(1441,12483698857),(1442,130307430326404),(1443,463924644199129120),(1444,463901001544548359),(1445,2089231806845254059076751080964100),(1446,56631426162767),(1447,13355319364),(1448,1765480330611507246),(1449,7674638256168252850309),(1450,9076626847213796319401),(1451,1148538315999994054),(1452,88255311515560969450618884),(1453,631423777164367615204283351078),(1454,563017030878896181),(1455,131407076188294),(1456,4021840609816753848364),(1457,1992356458997280194564),(1458,53332622385169),(1459,9335065917328413073568),(1460,1139548160517742812),(1461,122601385640006),(1462,1139534415280120004),(1463,1153060609606852828),(1464,1153027619962683552),(1465,139101174431904),(1466,55531042029576),(1467,609136020865042665328319053961),(1468,1044961021390258340),(1469,74356907728502485467472007),(1470,74357129233564152391721113),(1471,8560118009301034123397),(1472,7969822190145161535621),(1473,74357424381469331744276614),(1474,972878684850626695),(1475,84122774061188),(1476,56630687957060),(1477,972878685320454279),(1478,8560320682280388829348),(1479,121506840191070),(1480,103912372674652),(1481,1044961022799421613),(1482,572025878663045180),(1483,1062977070912282788),(1484,12282159236),(1485,9076770979996407218326),(1486,74357424237336549335089320),(1487,4575283472122610548773),(1488,1842020078028251140),(1489,28413077566733106960080900),(1490,9445872506202488479932),(1491,563000535318634528),(1492,391858252256043033),(1493,572025878730129458),(1494,140754602934447),(1495,9445881505701805949078),(1496,1013430876733325465),(1497,77380661294713592918311065),(1498,9335065933273747423377),(1499,1031427680908943513),(1500,1153061709118496990),(1501,123709689569484),(1502,1153061708313141455),(1503,140754602959055),(1504,999914030134198422),(1505,8523368657784919343254),(1506,1153027619828342937),(1507,972883634733392022),(1508,1148557008301703351),(1509,1031430430157873321),(1510,140754603065569),(1511,17181958351),(1512,9076770979996205965462),(1513,4685909894469454929945),(1514,828755250437603473),(1515,118761551708365),(1516,1013428677710028996),(1517,9076798002144061571207),(1518,9076838537839242788999),(1519,1139538264443338916),(1520,17593863946257),(1521,391843406298685448),(1522,124809335447748),(1524,1130525566757953671),(1525,9445795942808658911401),(1526,1031425481885761705),(1527,1044962122512498852),(1528,9335178524913699397813),(1529,9408852908469007302810),(1530,140754602827983),(1531,77379554490087314971697305),(1532,9076798003793396162695),(1533,562985691106394148),(1534,2597141),(1535,9445795942808591663279),(1536,128108541542441),(1537,9445881511201579065520),(1538,972895727750684808),(1539,609136020754362200886062203014),(1540,53332622811168),(1541,563003285440184388),(1542,9076798003793396162710),(1543,1108005919353659542),(1544,9445746397716004733009),(1545,1139536614907412668),(1546,968374537145335958),(1547,1139516820879048857),(1548,140204712960220),(1549,1648386740299874343),(1550,1148555359906676919),(1551,1148557009039925461),(1552,8523224525002509721750),(1553,101167352160420),(1554,1153061709319430255),(1555,30829748465705265861550086),(1556,1148518522240155798),(1557,30829305680793252013326340),(1558,125906363785385),(1559,423386197419933718),(1560,19647073935790005314174980),(1561,8449455565305607004329),(1562,1040432681274720422),(1563,47834460635158),(1564,9408911461862038323398),(1565,1837528577726980174),(1566,1148545463832068262),(1567,4685878361574743662636),(1568,71335183677961894102401192),(1569,88859848212345678522023942),(1570,1040457421293019305),(1571,224855832567814),(1572,563003285440069692),(1573,959366236768223379),(1574,2535603286540910613948541442342918),(1575,101167352037529),(1576,563017029805056045),(1577,67707742059747068282609814),(1578,8302034750497363517593),(1579,8449626711987856973988),(1580,4021840609816753848357),(1581,16617114660564635238629881849370001412),(1582,563000534983090213),(1583,563000534513369133),(1584,391858251249369095),(1585,8781713156154913759408),(1586,563003835598651442),(1587,122601385639958),(1588,77078245480485820719317014),(1589,572017632124526614),(1590,1139534415213011097),(1591,116010826244260),(1592,1153061709118447718),(1593,9335097462319832539309),(1594,17114833127),(1595,59928753053766),(1596,27204004159657838140555282),(1597,140754602025055),(1598,130306356584580),(1599,9261373532570748764310),(1600,77078097870495646521802902),(1601,9261373532570816012438),(1602,9445746381770670342297),(1603,572025879535558743),(1604,76169447894176891979923510),(1605,815244451555491985),(1606,869298094524989593),(1607,563005485268770898),(1608,824251651280019591),(1609,828762947488784520),(1610,138003474981060),(1611,9297992271997732044824),(1612,572010485164728352),(1613,572011034853392434),(1614,12839492372788973043793),(1615,4685909891720273322016),(1616,69822255308813959751802967),(1617,436884902009765913),(1618,121510263562405),(1619,9445872504003465158832),(1620,9445881507353757687953),(1621,139103322169557),(1622,1153061708849987707),(1623,9194569796),(1624,59928753053704),(1625,1837521980522930254),(1626,8117432152838212714560),(1627,1153027619761332384),(1628,968379483134885942),(1629,463926290647785513),(1631,463893304023654407),(1632,463901001544704022),(1633,869298094323564697),(1634,56630687506451),(1635,633893310382813301946463813784),(1636,1153061709319749815),(1637,761192459464155268),(1638,60480052543575),(1639,60480052568151),(1640,8117526710835718258758),(1641,1148557008704356545),(1642,1153060607593193645),(1643,139103322218702),(1644,9297726534876007923736),(1645,423386199231766547),(1646,572025878461669447),(1647,4649011904371877331020),(1648,47832447107091),(1649,563017029469773901),(1650,234200375970807812),(1651,47834460708872),(1652,10773348927599706152964),(1653,14315123789751604518916),(1654,423386197419933721),(1655,8301994206005149507720),(1656,37480131907821365780660300),(1657,9445602262734303731872),(1658,56631425835015),(1659,140202699505868),(1660,17114587340),(1661,1071983720276615337),(1662,1134986279256858705),(1663,3320796782122099974150),(1664,17531416839961858464342022),(1665,1819489987276972073),(1666,14905261978522136944672),(1667,53332153065540),(1668,122610379243724),(1669,495452587550908438),(1670,999917878961954963),(1671,1153060608667254963),(1672,14227513369),(1673,1107986125795041430),(1674,14161494171),(1675,8191327264454791602311),(1676,9076766464300138512537),(1677,968389931314897049),(1678,3542193746401240399948),(1679,486444290797969461),(1680,69824827506767),(1681,3689794718939480645685),(1682,454896551270432813),(1683,234200376306352132),(1684,1783478785128718412),(1685,8449433044008532385925),(1686,27203967239140392348729348),(1687,117661570228361),(1688,140203236565158),(1689,454892702644117512),(1690,9076870068535266394247),(1691,463926292795285545),(1692,74356870835014338048475289),(1693,463901001410486280),(1694,140754603163879),(1695,1071984270166507591),(1696,3210111816827383365636),(1697,589329282504676333603024257111),(1698,3210048751038498021398),(1699,391851654179504153),(1700,4685914399718014115859),(1701,423386199232012307),(1702,65289927187904618030112904),(1703,824258249557835929),(1704,1639370194458026028),(1705,454899300049502253),(1706,16782821947026167265237107175562993670),(1707,100616656699545),(1708,27203708975713964821766188),(1709,1107986675685302438),(1710,55531914371117),(1711,968375085693083784),(1712,1842007985816510510),(1713,31131795439656287464644612),(1714,463926292661051433),(1715,238717171281231877),(1716,68726725238869),(1717,968375087236694169),(1718,999917878962077849),(1719,26391030824985),(1720,123709689569486),(1721,4649079449018291306540),(1722,126457663250599),(1723,90713736257586),(1724,292763116058746912),(1725,486445391383273513),(1726,69827377856572),(1727,162179173105668),(1728,255045269358156281734655688708),(1729,1013428677844074649),(1730,255033179546553315131432206361),(1731,6789226047682825166935),(1732,27203708975707365537005572),(1733,68723436593188),(1734,572024229798355023),(1735,378340305340129286),(1736,14942326625993236824068),(1737,309515537338333352333466976260),(1738,14905203422929881440260),(1739,68725584339012),(1740,68726255476821),(1741,454899299512557576),(1742,463926292795146247),(1743,463926292795170823),(1744,53331481591816),(1745,454917444944371744),(1746,121332028120386471392262094857),(1747,43985028849689),(1748,26391433519112),(1749,143617668984422448746939432964),(1750,423386199433338905),(1751,68726725271643),(1752,68726724976693),(1753,4021845109568224796722),(1754,1107986125795172502),(1755,117661570228375),(1756,436895898468458528),(1757,391843405828792327),(1758,30829748429675369062522886),(1759,6375989316),(1760,1013431976379195575),(1761,441403896880578610),(1762,222109872169004),(1763,463926292795531271),(1764,17249050720),(1765,9445602261084499345561),(1766,270245118056210477),(1767,564556275180358766082282168470),(1768,37782510954693660795895832),(1769,67627347927078),(1770,463918594066292755),(1771,139105066926284),(1772,240189082819664412155060797484),(1773,15052980065543490486348),(1774,14647106637931078631428),(1775,56630687752199),(1776,6913015855),(1777,140204511650007),(1778,55531042136100),(1779,414377900465774601),(1780,1787975784867184646),(1781,123616428434603792144596998),(1782,3468402264857574277144),(1783,27204041057649034826792978),(1784,140204712927415),(1785,427889798859579414),(1786,1148557009711014110),(1787,1842001388075270148),(1788,123616465476733266517180420),(1789,3800421139084214607879),(1790,126455112851599),(1791,96114288695359378257608758),(1792,17114652897),(1793,801732003204415542),(1794,572025877991931983),(1795,1567320846489067599),(1796,1751952487889862727),(1797,1148541614802862225),(1798,16980435070),(1799,68725584339004),(1800,563017030409134125),(1801,110016861721360227189096492),(1802,2089311044680208033113542966165508),(1803,1153027620096704561),(1804,15101280465),(1805,88859811120683203371794438),(1806,15053115190025522962517),(1807,391858252256043027),(1808,1000293637481139055464473378866),(1809,1764780106180336712452179830652934),(1810,15053115173532311601228),(1811,50583239802957),(1812,436899746759057433),(1813,92369177993301),(1814,1148541615004565708),(1815,2069053397503233977329353310126084),(1816,9445746397716005208224),(1817,10883822211064196644870),(1818,722987208006830026910370938884),(1819,869295344537772182),(1820,99516071002166),(1821,990891432280555584),(1822,869294242341552221),(1823,74357498236005667501957255),(1824,9297992278594801811480),(1825,2619680866042317520900),(1828,9334921795537360830488),(1829,118478493701241618152095750),(1830,3136189716049170718726),(1831,1837538475210555468),(1832,490917101146767368),(1833,1153060607726960694),(1834,9076838540037124907174),(1835,314463067251329494049802829830),(1836,12885942327),(1837,2662693),(1838,5922711218571306997774414086463492),(1839,360325356336767013),(1840,133713544022730623951749398534),(1841,3763586205431351590988),(1842,3689794720588882346055),(1843,20937856200018489703487720575944048690),(1844,7969862735186661417110),(1845,1783494178157273166),(1846,9445881522744773222553),(1847,243207575561093124),(1848,28412966863737468936708100),(1849,413796651754014567392019858821846929621004),(1850,222855504012169952133688647686),(1851,25841275027464),(1852,1153061709118423142),(1853,141304223498304),(1854,76473007717346079250292900),(1855,2028476196176672308781892231307271),(1856,139105067081937),(1857,4685936917715345661993),(1859,441404996392206386),(1860,43985162919943),(1861,1153061709118423223),(1862,427889798859579399),(1863,311989907624873326180309762055),(1864,5638745104719790798569898594418694),(1865,1927051767851252924138447939239942),(1866,47833319546887),(1869,30239724216356),(1870,123615875099843272185790470),(1871,1130533264413204676),(1872,5369266181),(1873,9445746381770938818713),(1876,140754602934383),(1877,77380661294669605875671081),(1878,3210102802481504747524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78400d8a8d1d59 0x26c12e80a10872 0x76c17b862b057e 0x8a61a48ce483c3) (w 0xc6e0da8ce11302 0x28404d825d03c2 0xbea0f0c1db0c56 0x6c67242938526)) (q (w 0xc760ed809b04ba 0x10e418e80e51bdd 0x78426a862b0142 0x1f6a18ec1db05ee) (w 0x21663ea87df19a6 0x399a546caef0bd1 0x11bc1b68e6505f6 0x10e418e80e30166))) (q (q (w 0x135426d862b0142 0xbee0ed82f703c2 0x18ac3dc86e91465 0x33841a480d0863b) (w 0x1164256831c955b 0x78426d843905f6 0x399a18ec1db05ee 0x17a2577c33306da)) (q (w 0x29cc30e8be7857a 0x1aa43958d05155a 0x143c25a8cb30e42 0x97421c82fb08b2) (w 0xc7426a84d90136 0x18ac05081e109b6 0x28418d81db05ee 0x76c04d825d0c56)))) (q (q (q (w 0x6b40598a8c83c3 0x1c2c00d8e9d0d1e 0xf1469487271cfe 0xdb426a84db09b2) (w 0x76c12e82f70872 0x1a94363818e85f7 0x26c17d8260863b 0xbdc26a84d904ba)) (q (w 0x8940c742fb83b6 0xbec60587bc8c3b 0x1b7a17dc1e10872 0x1b1c29a85e905ea) (w 0x36bc707861d0d82 0x28404d82610932 0x3a3454280050036 0x10e40ed82f704ba))) (q (q (w 0x17a41d78e2e85eb 0x388c05880b308de 0x76c12e809b0872 0xbdc13084990036) (w 0xbd40ed809b04ba 0x14d47378df28a6b 0x26c00d82f705ea 0x1e6217ac43903b6)) (q (w 0x397229ac2d305c2 0x1a9437886c707f2 0x1400080d10d3e 0x39945d58cde8dbf) (w 0x339423780b307f2 0x1a34748472b9cde 0x386c36786d50dea 0x1cac00180130032))))) (q (q (q (q (w 0x124425d868d8dbe 0x10e405082f508b2 0x76c17b809b04ba 0xe5c237472b85f6) (w 0x2a3621c8a7381ca 0x1c2c1a382f30c71 0x337c24c85e90e52 0x237c1138c3e9757)) (q (w 0x6b45d584df109a 0x2a3467280b319c2 0x10e41ad846f07f2 0x76c04d825d05ee) (w 0x6c22b872b05f6 0xd8c2da8910951b 0x35225d5c6730cc6 0xf14392868f0e4e))) (q (q (w 0x209c26f84e11cfe 0x206436982e11756 0x1f743d387fb1046 0x26c12e8439151a) (w 0x7840ed82f709a6 0x2a3600d872b05f6 0x2a325c3cb870259 0x93c4884a8d86da)) (q (w 0xb840b88ea306ce 0xb845d5424f8ce6 0x208c40c86d3104e 0x12ec3c987dd0ff6) (w 0x2eae24884d319be 0x1aa4556872717cd 0x10e470e86111cd6 0x76c17b809b04ba)))) (q (q (q (w 0xbdc04d8bab0f7a 0xbec0f081db04ba 0x10e43958a8d08b2 0xfd454683b485f7) (w 0x76c17b82fb07f2 0x264c05880d085f7 0x1cae00d83c50d52 0x1f543ef86711765)) (q (w 0x37ec3638ce8951b 0x34467286a5150a 0x76c04d825d0872 0x5dc12c81e48d8f) (w 0x2bda5d5c2b906be 0x2eac3f781ab0532 0x2bde3d8853513a6 0x2bdc3cb8a8d0fa5))) (q (q (w 0xc243638dd503b6 0xf6428d863d02a2 0x302c00d872b07a2 0x97404d8439096e) (w 0x136c26c82fb09a6 0x2a360ed82f709aa 0x974546831b0141 0xc6e17d81db0136)) (q (w 0x1e824d7c9af0fc1 0x2eca546c16302d6 0x1f5445087df0ce6 0x2bde3eb87970fa6) (w 0x1e4c339824f0cc5 0x2bdc3d887bf0f6e 0x2bde33d8cb6849f 0x288c48880f5136d)))))) (q (q (q (q (q (w 0x14d454687930f5e 0x277c1dc45358f62 0xb6c07a8129009a 0x1e5c3e987d51142) (w 0x137c27082610a6a 0x134c12e809b049e 0xbec2ad81db05ee 0x26c114424f8636)) (q (w 0x33844c081db04ba 0x8a612782fb036a 0x79a127c0d71325 0x41416342fb9366) (w 0x97404d82608637 0x76c17b84d509b2 0x1b1a29ac4391816 0x187431e49819baa))) (q (q (w 0x2b441d7831503d6 0x34a4390888b0d8a 0x187656384d509b2 0x146c4d9c3510c79) (w 0x18744dbc3d107b2 0x14d41ad846f066e 0x10e425b8c0b0036 0x8a40ed825d05ee)) (q (w 0x2a1418e80d08a6b 0x2c44c9431d800a 0x116400d82f50d8e 0xfe466f42f58872) (w 0x10e4693861d88de 0x124429a809b04ba 0x1b1e25d81db05ee 0x11bc07387330d59)))) (q (q (q (w 0x96c12f863b07f2 0x1b7c3638003142a 0x10e417a84910976 0x76c04d825d05ee) (w 0x1392001c5350452 0x1b743a387271d0e 0x2cc67081ad041e 0x11bc1fc831d19ca)) (q (w 0xf6466f42f586b6 0xbd418a8e0f0c7a 0xfe44c08ac70a6a 0x116400d835b08de) (w 0x8a4001809b04ba 0xbd60ed82f70872 0x97421c835b0c39 0xbdc24880030a6a))) (q (q (w 0xc7617a84bb03b6 0x1ab61fc82c108dd 0xd2412d825f0c76 0xbd425d831d142a) (w 0x8a40ed82f70872 0x264a001c0030a6a 0x338c34686df1a4e 0x97426f85350c22)) (q (w 0xbdc04d80030872 0x97c31d42f583b6 0x116417a8a1504b6 0x26c12e843904c2) (w 0xbdc27084df0a6a 0x8a4001861119c6 0x8a4001833903b6 0x98619b86e08007))))) (q (q (q (q (w 0x136c3a780b31ccd 0x6c1ad833308de 0xbdc26a843908b2 0xc050825d057e) (w 0x11641b6822903b6 0x34c441142f58872 0x209c40f81ab036a 0xbd465986a9155a)) (q (w 0x28415f84d909b6 0xbdc0f082290006 0xe0ed809b04ba 0x2860f4802f08dd) (w 0x7860018439191d 0xc114c43911e1 0xbd61348a28857f 0x26218ec49119bd))) (q (q (w 0xa5c03e815d041a 0x18b434c86eb0d7a 0x7a434f86a50d46 0xdc01780d1150a) (w 0x100423780b11cde 0x161418e83f907ea 0x1b4438283448133 0x641bd85331c36)) (q (w 0x1c7404c80010026 0x12dc25d82f70872 0x76c04d825d0006 0x187204cc2bf08ae) (w 0x124421c82978162 0xafc25b84bb05ee 0xbc0f4431d83b6 0x11bc1068e73006e)))) (q (q (q (w 0x100403e831902ba 0x1bf435e83f907ea 0x1a8c37886990dd6 0x339434f86a50d4e) (w 0x152c0be831d01a2 0x10e404c86331556 0x12dc25d82f70922 0x76c04d825d0006)) (q (w 0x79203ec2bf08ae 0x18c17a8241048a 0x1c742c2862d1c36 0x5f417983188133) (w 0x14cc04c86330a96 0x184400280b30bd2 0xdec2998e1a8133 0x34400080130032))) (q (q (w 0x1bfc377809905eb 0x1f470e86d70d52 0x97400182f70872 0xafc22b81db0136) (w 0xfe40d780a080fb 0x1a9c378868915a2 0x2660688ce50d3e 0xa5a050c3730005)) (q (w 0x1b4417a42978922 0x12fc35842f58d46 0x2a1467280e70026 0x1c74565862c863b) (w 0x5f404c820d061a 0x11bc429831d0032 0xbd473583f907fe 0x97421c80a1052e))))))) (q (q (q (q (q (q (w 0x7840018ac50136 0xbdc03e82bf0922 0x16146e2409983b6 0x124427087210a96) (w 0x7840be8dc483c3 0x2b1427087210142 0x26415f84910006 0x1f60ed807d05ee)) (q (w 0x1cda04ccc3f19bd 0xfe41b9809902fa 0x2b1421c80e308de 0x124425b800300fa) (w 0xbda0f0c1db05ee 0x1f456281db0132 0x33941a486ad0006 0x9742a58a850b0a))) (q (q (w 0xbdc24884b70136 0x28415f81e103b6 0xa5e001807d0872 0x3442378e090d3d) (w 0x78414b801906b6 0xbdc21c82bf0922 0x2b140ed809b04ba 0x353a03ec00300fa)) (q (w 0x21643ee41e18532 0x281c149869a852f 0x38ec4df42938a66 0x12b426984db19b2) (w 0xc7630d87f485eb 0x100607a81650259 0x32240a6855b1bf9 0x1e9c3f680f51236)))) (q (q (q (w 0x1f4a25fca8d1c92 0x1f5c3cb87dd1372 0x373a25fca8d097e 0xa6416b80f502ca) (w 0x1f543cd87e10fea 0x97404d82f5097e 0x14ec0ed82f709a6 0xbd615f807d0006)) (q (w 0x1c2c1498e3b052d 0x10e426c84db1966 0x12b403e84d304ba 0xbd40ed82f7057e) (w 0x38f415f42938006 0x20ac3ef429780fa 0xbdc26982970fba 0x12b4149831d05ea))) (q (q (w 0x76c12e807d057e 0x2adc1bd8e14852f 0x10e42998b051b3e 0x22fc3fe437b8006) (w 0xc7414b87d50ff6 0x12b403e84d304ba 0x124417a837b0526 0xa5e0ed82f7057e)) (q (w 0x1eda18ec07d0f79 0xb84663437b8526 0xc741bd82fd0cf2 0x12b4269846508a2) (w 0xa4c17b8a8d057e 0x2bfa17ec1db0136 0x1d44670873d03be 0x14ac20c88f9077a))))) (q (q (q (q (w 0xbf43eb87dd0cf2 0x134c04d825d151a 0x1244256807d0a76 0xa4c00182f5057e) (w 0x76c17b829709c2 0x2ba43cc42938f62 0x251471c84d30f52 0x134c12e809b19b2)) (q (w 0x76c17b84db00fa 0x152c113831e852f 0x2ab41de81df0666 0x1aa437f8d050142) (w 0x143c25a8cb30e42 0x135414b82bf0a1a 0x26c12e82f709b2 0x76c149807d0006))) (q (q (w 0x199c4d588c68143 0xbd60ed8e2a852f 0x1ea43d38bc90f31 0x1f40508e390f42) (w 0x76c04d82f709a6 0x28403e825d0696 0x7843d742fd83b6 0xc7639e8aff02ee)) (q (w 0xb5c14c87691925 0xc18e82f4863f 0xafc24880a100fa 0xbf40ed82f709c2) (w 0x9760ed825d0f5a 0xcdc199820f0e8d 0x1cf457f817d09ca 0x284149807d0006)))) (q (q (q (w 0x76c17b849104ba 0x83c1df878e841f 0x1e9c15f84ad0922 0x76c03e809b05ee) (w 0x281c3d2407d8142 0x280c33186010b3a 0x198a107c7a90cd6 0x191c0b2852b0b7a)) (q (w 0x83c3df861f0cd6 0x12b404d80a10f6e 0xc12e807d057e 0xce40ed82f709a6) (w 0x1dea001c29304ba 0x6fa03ec7b102ce 0x1a2c37986d5041a 0x14cc4298563073a))) (q (q (w 0x91c6ce86f28137 0x1db404d85a5041a 0x17a406580b31bf2 0x26e29980030872) (w 0xd9c1b1826b1221 0x24643c940a18ce6 0xde46308cfe82cf 0x1e9c3cb8c0b051a)) (q (w 0x3343d4420d8872 0xc3d5420f8fbe 0x9ae1468c6084bb 0xa144e04293988e) (w 0x15f45c642bf8cf6 0xbde3dc82f58332 0xb7c21c8c0b06d6 0x2b7c5e542fd9c56)))))) (q (q (q (q (q (w 0x8a471582fd103e 0xc760b587b685fb 0xb7c18e80a10f6d 0x59c17e87bf1c56) (w 0xbf662f8a788143 0x19c414282e510e9 0x1562050c0a104ba 0xd9e2be81950b1e)) (q (w 0x1d52050c0a10f7d 0xdee15c89990612 0x17ec2c08b33056d 0xdea25fc5550ab2) (w 0x3d446d437b8332 0x21942fb86608a6b 0x1ec230dc60501ea 0x18144e540a18142))) (q (q (w 0x2f5441d814c8c3b 0x181464880f510ca 0xefc1e084e48c77 0x3846f784588d1b) (w 0x187c74584390f5e 0x13543c980c50cda 0x246234cc4d30142 0xb7c336831d13b2)) (q (w 0x1a6e71587931232 0x1a6a352c0cd0f25 0x1a663df80a10d32 0xacc3a9829b1101) (w 0xc8c440469b8652 0x1a9e0b1887506c6 0x33ca356c2e50cda 0x972363c3630646)))) (q (q (q (w 0x28605086990d5a 0x1efa34cc329110d 0x275a050c7b10142 0x2eb446346d59676) (w 0x1b542f882b30dbf 0x275a36ac61f159a 0xae42f8819115f6 0x23c0a646eb8566)) (q (w 0x2234333408f81e6 0x1e62079c5f70536 0x1e9237ec7d3019a 0x311c37fc7a31b8e) (w 0x1c5c47c8727819a 0x1f6c0628df88e67 0xa4a39bc4390f2e 0x36ec34242938872))) (q (q (w 0x1d46062827d022e 0x1d4e37e82930f2e 0x19943aacba70dc1 0x20ae47887a28f1f) (w 0xeb4237483b9c52 0x221e4de885981ae 0x144469487530789 0x6c26a84d907a2)) (q (w 0x31c14682fc8ea7 0x8343cb831304d6 0x1bf43a98e290f4e 0x116426a84d90006) (w 0x216446d420d8872 0x1c9c39b42fd8872 0xd9c39985f313e2 0xdac1e883c505fa))))) (q (q (q (q (w 0x93c46d42fd8036 0x20ec4f983670f4a 0x134c10682fd1c52 0x11641b584d509b2) (w 0x1e3a106ce2b0872 0xf4439083370666 0x2402127c43908b2 0x20ec288824f110e)) (q (w 0x135426c820d05ea 0x38ac21c845906d6 0x2e840ee846e841b 0x6c21c8799018a) (w 0x136426a83d1078a 0x93e563875483bb 0xcdc12787510f4d 0x1444694872103ba))) (q (q (w 0x6c26a84d907a2 0x12fa0eec43908b2 0x20ec3d381990afa 0xdac16a81dd1c52) (w 0x776715843908b2 0x1cdc06686ff1d25 0x134c39985f313e2 0x2d6a17ec2bb0036)) (q (w 0x1e9c3d280370626 0xeb40668e9308de 0xf1417e89f30e6e 0x135426c84d307a2) (w 0x38ac21c84590036 0x77417486050576 0x156217ec34d041a 0x18e42c085e11aee)))) (q (q (q (w 0x15f4189863d06cf 0x38a441d87a70f2e 0x38ac10681dd05fa 0x77621c845906d6) (w 0x310a106c337049d 0x161431e42fd9456 0xcdc39581c0897f 0x1b44068800519c2)) (q (w 0x135426c8d290d46 0x273c48046fd8036 0x1eac17a836d0dfa 0x11641b58003054a) (w 0x2840ee810d0872 0x1b142a1818c85eb 0x178469482ad18be 0xc4c31e863907b2))) (q (q (w 0xd5a37fc7cf0f82 0x1c9e189824f0482 0x1f72395c7d30fda 0x1cac1498337049e) (w 0x7345ad87da849f 0x3d416389e90356 0x1ef2395c6050fba 0x1c84127872b0e4e)) (q (w 0x134c1e88511078a 0x6c37f84d509b2 0x93e001843908b2 0x1ebc393c2930df9) (w 0x116426a84d9078a 0x18f2399c10d0872 0x1f4c3f687518626 0xf644d987dc8ea7)))))))) (q (q (q (q (q (q (q (w 0x1ef23aac43908b2 0x1ccc1ec87550ea2 0x54431d843908b2 0xbd437f824f0a36) (w 0x116400d84d30006 0x93e05081dd0872 0x226c3e789b70df9 0x10e422c82a505c6)) (q (w 0x150c2c342f5821a 0x18e42f08c5f055a 0x226c64b87530626 0x1d7439382dd021a) (w 0x135426c83c50e42 0x6c17a86ff021a 0xc050843908b2 0x11640ee824f06da))) (q (q (w 0x11ba0eec0a10872 0x2e8408b868f0066 0x93e21c8157018a 0xbd63f6837b0fd1) (w 0x10e422c83d91365 0x1bf62f082ac86f7 0x1bfe16b82d51c55 0x1c9e3d388fb0f2d)) (q (w 0x38a412783d10789 0x1cce21c84590036 0x1eba0eec1dd0f7d 0x337c1fc846f06b6) (w 0x77415284590036 0x27443f547558872 0x1e6417a809b0cde 0x11641b582a50fce)))) (q (q (q (w 0xc2415c81910872 0x11ba04dce2b0c72 0x45a3c7c4391bce 0x1e4c3c7c78f06a2) (w 0x134c31c809b06b6 0x6c15281dd0142 0x12641e1843908b2 0x240204dc7bd0eaa)) (q (w 0xc3e182f50a76 0xbd621c845906d6 0xa943aac3f91d59 0x20ee21c84590036) (w 0x1a7c42cc3370d11 0x1b8c394488781a2 0x17a419b853d0aba 0x221c45fc0b319c2))) (q (q (w 0x36bc284835b08de 0x20ec46dccdf0932 0x7740508ac705ea 0x10e422c801b054a) (w 0xd6c4c942f5821a 0x26642aa85791046 0x1f3c3f686650332 0xa94001809b05ea)) (q (w 0x10e422c801b06d6 0xdec3a4820c8137 0x8361e083bf09ca 0x383a1bdc4391c4d) (w 0xfe441dccdf0f1e 0xbd43d48ba901c2 0xdec04d88270fde 0x26e21c81dd0142))))) (q (q (q (q (w 0x10e422c801b0ea9 0x22fc3c7888685eb 0x383c284835b08de 0xbd466f84991b5e) (w 0x6c15281dd0f5e 0x284563843908b2 0x1d5617a88da86f7 0x10e422c836d06f5)) (q (w 0x1e3e2bc8bee86f7 0x207c0cc83951046 0x2ea422c836b0452 0xc3e782e30f4e) (w 0x10e41bd87ed0136 0x15842bc87ea8137 0x1fa41fc83ff0ab2 0xab40bb854319be))) (q (q (w 0x18e470785e10bba 0x1f4c3a983130b02 0xdac0ee80030f86 0x10e4050809b08b2) (w 0xab42a18a7886f7 0xa343a8831318be 0x10e422c80c704d6 0xbd4070883a910f)) (q (w 0x1d5217ac0a10f2e 0xdec44382f5021a 0x116400d81dd0006 0x28404d8ac70872) (w 0xf64106875285eb 0x26c22c81dd05ea 0x70204dc4390142 0xb0c19b820d8aba)))) (q (q (q (w 0xc4437042f588d2 0x26c3de437b8616 0x1d4e616882a8137 0xfd423781110775) (w 0x7743aaccdf07f2 0x19bc202482b8872 0x18f418482b90322 0xde41ec8821102a)) (q (w 0x38ac61687531056 0x10e422c81dd09a6 0x1d4e04d86ff0532 0xc415c9cf0fa1) (w 0x273c410483b8136 0x26c41d8c2d0452 0xc2415947538ea6 0x126414c86ff0c72))) (q (q (w 0x36ca3a9c09b0ea6 0x1e5c2f087510626 0x27bc168483b8e4e 0x214c06b87db039a) (w 0x337c1fc83ff08de 0x7741bc883b019a 0x181471580a108b2 0x26c21c8753041e)) (q (w 0x15642bc87a4841f 0xfe41ff81770ac2 0xc4c66f8581055a 0x1e8c2f085dd0ea2) (w 0xdac0ee87270f2e 0x1d4c21c80a108b2 0x7743aa820f1c56 0x1d3434647558872)))))) (q (q (q (q (q (w 0xe3462287370d1b 0x11bc5d0868c8e6f 0x1d443cb87d90e6e 0x774107875507b2) (w 0x10e422c801b0136 0x83e71587530142 0x10e422c853b11f1 0x83c24c8727019a)) (q (w 0x1f6a346c7530142 0xe342348c451326 0x161a39bc7d90872 0x11bc5d087558ebe) (w 0x1424066868d0e6e 0xf0424c8daf0e4e 0x6c04d8e2b041e 0x1d4c050843908b2))) (q (q (w 0xf0637e8638841f 0x3a3c74944998a86 0x1d4418983d91c1e 0x43415d87c10d1b) (w 0x10e422c8753041e 0xc05081dd0136 0x134c39587de8e4f 0x1c9c16e80a10ea6)) (q (w 0x434346809b041e 0x28421c8459041e 0x1ef404d82bb03ba 0x136426a87328137) (w 0x83e0a9877a83bb 0x1a362be858b0ab1 0x6641ca878f0f75 0x1ebc21c8ba90f72)))) (q (q (q (w 0x1e4c21c845906d6 0x128a393ce2b0452 0xa5e30f8605052e 0x1bfc14c8e2b0f52) (w 0x1efc33584048e57 0x1cac0ee89170f6e 0x134c39382990dfe 0x38820eec09b0142)) (q (w 0x2cc23782f50666 0xbd6068835b000a 0xbd2202c6690da9 0x26c152862b0006) (w 0x135426c87210036 0xde469486d10d46 0x43421c80a108b2 0x2bba1bcc7af03ba))) (q (q (w 0xd6c237862b0166 0x10e422c801b054a 0xa941ad846f0e9e 0x1ebc21c84590036) (w 0x26c05084d506f2 0xad42f88a028143 0x190c2ab435b8332 0x6645db835b1332)) (q (w 0x264c40e435b85c6 0x2ebc4b080d70c02 0x19ac37588c702ca 0xb8c30f835b102a) (w 0x4a420c894086b7 0xe540b280d70a56 0x15e432188251326 0x26642aa8e7d0aae))))) (q (q (q (q (w 0x206c4108199176e 0x10e412e82e306b6 0x8a422c836b09a6 0x77404d84390142) (w 0x20ac0e28d568143 0xa6400182b3118e 0x26c0ee80a10dfe 0x4e630081388143)) (q (w 0x10e40eec8f10f71 0x28605087ac8453 0x35da1adc1650f6d 0x19a44c8868d0612) (w 0x8a4050828d04ba 0xdac04d861f0f5e 0x2863df843908b2 0x1dea114c4d315d1))) (q (q (w 0x8a404d437982c2 0x2c0204dc7bf0142 0x38406581171b76 0x8a63f687a70143) (w 0x2863f080a10f35 0x2843c980cb049d 0x1244256822910be 0x32cc25a850f096e)) (q (w 0x1ec2050c09b09b2 0xb8c202422990be 0xc05087bd0f56 0x28604d84b709a6) (w 0x93e33486df0c61 0x38ac3de8299052d 0x1bfc04d84b709a6 0x28605082bb1c72)))) (q (q (q (w 0x1a1214bc4391751 0x1d1406580c514e6 0x1e4c14b83f909ca 0x1ebc04d84910872) (w 0x8a43de42978142 0x8a475082f48453 0x1d1c3a486a108fa 0x12ec1e983d70e86)) (q (w 0xc21c8cdf09ca 0x43404d8491095a 0x8a614b80a10f5e 0xb8c094804d19cd) (w 0xc61b80d70f56 0x28411483f906b6 0x19bc2954229852e 0x2843db42978832))) (q (q (w 0xfe406b8c3685eb 0xa642488cdf10ca 0x28404d84bb0dfe 0x26b443d40a18452) (w 0x28437f87bd0cd6 0x8a404d84ad05ea 0x8a648c87968143 0x1eda050c0a10f59)) (q (w 0x28217ac09b096e 0xa4c3d744058d4a 0x26c05084d91966 0x1fec386800e88fb) (w 0x1ab43d846a18f9e 0x2ba43de46ad8f7a 0x11f617a84d308fa 0x20642698669114d))))))) (q (q (q (q (q (q (w 0x1d3236ac2f508fa 0x1b7e24884e5188e 0x1b7c70382930e81 0x1b54375c43904d6) (w 0x28404d82f508fa 0x11f60b887b085eb 0xef41da80330dbd 0x134c31d46d59b7e)) (q (w 0x22743d587af02ca 0x37c43de463b8006 0x101431d82f48dbf 0xfd422b86d4880b) (w 0x142c25d849119be 0x18ee17a809b0142 0x1baa106c20d0bd1 0xbd4285809b0c76))) (q (q (w 0x242204dc0a1080a 0x14cc62140a18332 0x26e04d87be85eb 0x101637f82df0fc1) (w 0x1f5231dc9db10d9 0x101620287d305b2 0x37b236acdad0f25 0x1b3c17a46eb821a)) (q (w 0x2d0c2d785d685eb 0x19241f08325118e 0x1c3630f85910c8e 0x1c9e21c873108d5) (w 0x19a43868cf9049d 0x1ef43d587ad0e1b 0x1c9c25b84ad0006 0xe439388370136)))) (q (q (q (w 0x26c21c882d08d6 0x35c14c863a8e4f 0x18ee06b89db0f36 0x20b406b89bd0f5d) (w 0x7344ef472b8136 0x20b406b846b058e 0x26c21c872b0fa6 0x1bfc3d7472b9c56)) (q (w 0x1b5439587ad0e63 0xe543dd472b8136 0xef427c82968e67 0x115c06b8129009a) (w 0x1eaa14bc35b095a 0xc3db829705c6 0x1cac3d686eb105a 0x93a14bc09b0e4e))) (q (q (w 0x43472646eb89f2 0x221c1c78e6a8e57 0x2c406786850e56 0x1eda395c0390006) (w 0x1a9414b47278e4e 0xe40668e4c8e6f 0x1d16416843908d6 0x23c43dc8c450f75)) (q (w 0xe3c1cb86851cd6 0x11ac21c838d072a 0xc21c87af0f56 0xa5c06780c70136) (w 0x1d3c6918c648e8f 0xe3c735845911e2 0xa34135868508d6 0x31c04d84390e8e))))) (q (q (q (q (w 0x1eaa3a3c297019e 0x1cdc00187470d5a 0x1d1e0b7877a8d5b 0x187c335839518e1) (w 0x10e4235872b0f7a 0x1cdc356809b105a 0x26e3df82970e4e 0x1dc214bc2991841)) (q (w 0x702335cc210bf6 0x1c9e67086ad848a 0x30245d083f30789 0x43c0658519144e) (w 0x136c6e8472b89b6 0x220433b83608e6f 0x1e9c19482b30536 0x1e5c3cd88770e6e))) (q (q (w 0x20b412e80030e56 0x10e404d88d109b6 0x1d262c085468e6f 0x30d23a6c2bf0f41) (w 0x1ebc14c87bb039a 0x31421c8e1d1bf2 0x1cdc12e874d0196 0x1ee23a6c7b10136)) (q (w 0xa2c2f2854117da 0x314065868f18c2 0x387412e84390f26 0x184467184e10e9a) (w 0x1a3a2a0c7ad0136 0x2ea406280cb072e 0x3874001843910ee 0x150420287ad0136)))) (q (q (q (w 0x2d9c3de440584ba 0x15063d8831d0f6e 0x1a623a6c16b0fcd 0x1e843d386998cf2) (w 0x1f9c57088188ea7 0xb2c07f86a08ee3 0x65c5b387ed0532 0x1a823c7c2b910fe)) (q (w 0xa6464480ff13ca 0xca448887ed038a 0x10142a046a18f1e 0x2e6416344058e6e) (w 0x279c25188c7038a 0x101620281668a83 0xb0c329833f0419 0x8a416f87b0841b))) (q (q (w 0x37fa114c25d080a 0x32c34287051cd6 0x20b401c80b10f26 0x11ac308865707f6) (w 0x101636a84390136 0x1dc416f831d0d41 0x2a343a946a18006 0x1cdc20286a11b5a)) (q (w 0x8a63d8825d0452 0x101633c816b0d8d 0x1eda114c22902cd 0x1a8604d84db057e) (w 0x97236ace650bd1 0xc11488510d42 0x58c11446a18f62 0x20b406b8c528e6f)))))) (q (q (q (q (q (w 0x1d4e23284510a16 0x7de15c81f706bd 0x213425983951179 0xfec12581f70612) (w 0x338c094846b10de 0x10e4308882d01ae 0x214435087370136 0x1dc612e82290006)) (q (w 0x20b406b81f70251 0xca415f881883ef 0x1cdc3a9877103ee 0x8a400188510d42) (w 0x7de3d687b104ba 0xee2114c3390135 0x34b2350c3750026 0x32c347473786ea))) (q (q (w 0xe5c3c98753818a 0x26c21c846f1c3a 0x1e3e2a087a68ee3 0xd5a3e7c2970f75) (w 0x62c08a82210436 0x1b041e98aff077a 0x1d4c33f8459078a 0x32c1cb874f0f72)) (q (w 0x137c0018439018a 0x1bfc3c78c2d09c2 0x1ebc0fb825d0136 0x62e21c846f0ee2) (w 0x1ee43dd865510a5 0x1bfc616829708d2 0x9740c580d70f5e 0x62e0fb82290136)))) (q (q (q (w 0x1ebc3dd80f5052d 0x34237fc2e31326 0x1bfc05880e70002 0x1ad4354825d0872) (w 0x26c0c5810d1c3a 0x4a407a87ae8d6b 0xf4c17183bd009a 0xee237fc35b0e7a)) (q (w 0x1dc61cb846f005e 0x137c26d84570dfd 0x62c12e809b09c2 0xdcc17b46b58d6a) (w 0xdac0c5825d05c6 0x8a421c86b508b2 0xf4c1de418b83ee 0x184425986d485ef))) (q (q (w 0x1f3c3d746b58872 0x20b41ca80d70e62 0x326a36ac43908d6 0x1b5412e46ff8e52) (w 0x1eb40fb82290316 0xef40268c928317 0x1dc4749835b07a6 0x137c26d818b0872)) (q (w 0x7de08682dd0136 0x15ba12ec6a50315 0x7dc3d746d58b7a 0x7de21c845904ba) (w 0xab212ec35b0251 0x10a42954731844a 0x7dc3d547718cea 0x19d43fd41f78006))))) (q (q (q (q (w 0x115c0fb478f8cf6 0x237c29e81ba8f9f 0xc5c18785e919c6 0x10e4308884d054e) (w 0x355a0ddc18b0136 0x1ef43dc868d03de 0xb7407a825d06d6 0x1f3c0dd84db06e6)) (q (w 0x26c26f84e103ee 0x1d3c14886b48377 0x6ec3d741ef86e6 0xc3d5818b0d4a) (w 0x33c3428e6a8377 0x19aa0fbc459018e 0x1d140c5425d8af6 0x162c74f41bb8376))) (q (q (w 0xf3229ecb6f0afa 0x1c0c1a0466b89ee 0x7ba35ac6d90d1b 0x184467181f70966) (w 0x34920f7c4391a42 0x30ec2f487291a3e 0x914329833d0db2 0x83416186cf0dae)) (q (w 0xa3421c8469072a 0xf4c1da41f789c2 0x1a3c39b83c5041b 0x7dc23786a101c6) (w 0x6ec21c826b0006 0x26c27084df0316 0x22b419f85a283ef 0x3732350c76d0e7a)))) (q (q (q (w 0x21c36e809d043a 0xef4033833f067a 0x57435083d307ba 0x19fc34e86bd0d26) (w 0xc06782930d0a 0xe546908229051a 0x9ac46e809b03de 0x62c41680e30872)) (q (w 0x1a3c37f40038376 0xc1ba83730e6e 0xa3404d8d21072a 0x38c46e843904d6) (w 0xe0dd818b105a 0x348400182931965 0x62c6d6809b0872 0x1cda001c1f70376))) (q (q (w 0x116404d84df09c2 0x10e400180c704d6 0x2372043c18b0376 0xc22c80871cae) (w 0x26c21c826b051a 0xd92001c1bb0316 0x1cac2354087964a 0x299a04dc439105a)) (q (w 0x576125809d844e 0x165a0c5cd2f0409 0x16ac2b641bb832a 0x7de0ac890c83df) (w 0x14aa10ec4f70ee1 0x16c42eb422987c6 0xdd61ea83b48527 0x85a1e9c67516dd))))))))) (q (q (q (q (q (q (q (q (w 0xf941c443dd8b2e 0x30cc4cb83dc8873 0x80c103824d118e 0x165e0398cca87bb) (w 0x1a4e2aa8c7d0aa5 0xf7234ec6851a51 0x17c415a43dd8332 0xae414d887c8d43)) (q (w 0x240d446ff8566 0x1ca60a98be08353 0xf72395c419169d 0xf762b9857d0b2e) (w 0x20f42088b430315 0x734610825d053e 0x9762ce856e8317 0x3a2b9c3971185))) (q (q (w 0xccc6ac459792ca 0xee401885648e7b 0x12ec259888a8e8b 0x1f3e184835e8e9f) (w 0xb0c415c24514e1 0x20de217852e905b 0xd8a41dc4290b71 0x6f44624851863a)) (q (w 0x9761c6825c90bf 0x2312436c4190769 0x98243ec333066e 0x7bc10b42618666) (w 0x182416885fb053e 0xf4c7408772910f 0x229e21283ba8ee7 0x11aa41cc17f1071)))) (q (q (q (w 0x107c1de48bf9d06 0x2376212899e91b7 0x187c32f84151405 0x23ee12982c691f3) (w 0x812353c2e50d4d 0x22143c948819102 0x101616c84049213 0x1b1e16c831d0d8d)) (q (w 0xfae47c83eb1a11 0x243616c81cd1941 0x24662e985ab0655 0x3a48dcb111649) (w 0x164c10b494183a6 0x188c56b864f128b 0x25624b0c64b0be6 0x9342e9495984ea))) (q (q (w 0x94c12685d892cb 0x25924c0c21705a2 0x6ac12e496584a6 0x195c19a8966932f) (w 0x26ce56b8216933f 0x2e5a4dbc5f30c46 0x107428c49bd8aee 0x4c607a8130883b)) (q (w 0x37124dfccf91991 0x20e415649e98e42 0x27c6028811693df 0x3a524f9c1d105a1) (w 0x16d44b54a2386d6 0x28a60bc82ac8b6b 0x113a4f9c60913e5 0x235c18380bf0952))))) (q (q (q (q (w 0x1540f440bf853e 0x12a60138a3e860f 0x250a225c4fb0895 0xa6469549438906) (w 0xa5e16a8296947f 0x329a555c66f1951 0x5a47054aad8cea 0x1a6e16f869a956f)) (q (w 0x14d2566c60915ad 0xb8c1ee453585ba 0x2aee3348aba87bb 0x18ea079c5f101e5) (w 0xb7c15f45f18ca2 0x18ee0028726857f 0x39d20c5c57b0315 0xbcc17c4727872e))) (q (q (w 0x2b5e2428d8285f3 0x263a2a0c2d50a81 0x188c4a24aef8356 0xb424a2c64b0c9e) (w 0x36da57dc5eb0bee 0x33ec622818b0822 0x292652488789603 0x145a582c1570f25)) (q (w 0x1bfa599c6851a52 0x136c04d46ff918e 0x2e361ef8388969f 0x1efa5cbc5eb03dd) (w 0x8c46204bab8cd2 0xb42118c537137a 0xe3406b85710bf6 0x136c30488d108da)))) (q (q (q (w 0x62e16e818a975f 0xce44688e4308d9 0x30643df4bb389b6 0x96447985da976f) (w 0x28e410b48f386ae 0x17cc3254a39918e 0x2f2e6cd892a9793 0x70a5f3c0df08d9)) (q (w 0x8c460941c38062 0x149a5f6c5770b16 0x133c1e6442b8856 0x1ddc4234bef898e) (w 0x2ac419547778c3e 0x2ac63bd828906ca 0x206a605ca8516c5 0x1eca610c6750cd2))) (q (q (w 0x2340a64c2d8006 0x2aa61bc4f71867 0x30ee046814d0812 0x12b43db8bd30f7d) (w 0x15bc41e86809883 0x2ebc2ef86570b3a 0x1eca340c60909b6 0x4144f94baf8996)) (q (w 0x314e2208c2a988b 0xf324cbc99718d5 0xcfc62948f991f2 0x314e0708c2f08da) (w 0x11c212ec25d18d5 0x3941618c618076 0x31c60e687ae98cb 0x16f41008d2f0add)))))) (q (q (q (q (q (w 0x15ec29587710b96 0xf345a18aac98fb 0x188c310856d0b52 0x32262bd85eb0be6) (w 0x221c3bd80d717c1 0x323e0a887af02d2 0x1dc463e81a9074d 0x323c2bd852b0daa)) (q (w 0x32243258647046e 0x134c232857b18e2 0xf320d4c53b0996 0x1dcc3dc46d5880e) (w 0x6a63db81a90996 0x17dc30789831a85 0x97423847738be6 0x191c2c9888701ae))) (q (q (w 0x15ec63887af0ee6 0x6a60d487b70996 0x1dec12ec1691769 0x60403281eb04ca) (w 0x260e3d587b10f72 0x260a5dac26503d5 0x31c626584d317da 0x191a63ec37f0799)) (q (w 0xf340d585910ee6 0x19427b84ed126a 0x1ebc3dc87ab1306 0x1edc63884cb17da) (w 0x6a600187b30352 0x1ebc3b9c1cd0d01 0x1ee24c1c1a90af6 0xdac2c0858b0ec2)))) (q (q (q (w 0x31c62468463108a 0x11943d587b11882 0x6a44c1850b0ca2 0x260e2bd87728353) (w 0x6a600181a90f65 0xef41dd836f0ae5 0x278c1fd8a548ae7 0x6a24f1c47118d6)) (q (w 0xcec47f41a99b92 0x106c5d1843f115a 0x1ec448e85191812 0x6a406180c909b6) (w 0x1b1e36387ae8353 0x138418e8c110ae5 0x392a2b9c4d309be 0x278c06f88ff8d06))) (q (q (w 0x24d40f5823f0ae6 0x2fb43dc80650302 0xc3d587b7175e 0x1b1c06180c90ab6) (w 0x24343d745738352 0x24360a881168d8f 0x2956285846518e1 0x145c0a881551561)) (q (w 0x1ebc3d58a55095a 0x6a42b986c709b6 0xef22b9c0030f66 0x1c3c1be46c7822a) (w 0x6a433b857294ab 0x15ce1e883b88353 0x27c20d4c1a90f59 0x37c59f49f181be))))) (q (q (q (q (w 0x278c1258c6a9563 0x2cfe72c81a893c7 0x1ecc230836b076d 0x19e45d7852b0832) (w 0x11c40a884d30f6e 0xec21b811711d6 0x76c615826b0062 0xa3407082c30006)) (q (w 0x5e462d426b867e 0xab43d58c118302 0x2142620c28d0612 0x21463db850b0cf2) (w 0x310442884db13c5 0xcfc19e826b05d6 0x30c06482bb01c2 0x6a60d48b3f0ab6))) (q (q (w 0x3846178c6118a5 0xc8c59289c090a3 0x6a60d487ac967f 0x1dce3d787730f6d) (w 0x3042620cd7903d5 0x6a47064c11851a 0x314e17f832e8353 0x316e01380230149)) (q (w 0x318615681790db9 0x11b20d4c1a90f25 0x322626f8c71887e 0x137c21f8e7113c5) (w 0x19fc34f80d2991f 0x324400c82ac9923 0x325e2208d4a9927 0x11b264dc5e70559)))) (q (q (q (w 0x32866488e6f0882 0x292653c3cf0799 0x3945274ca98112 0x32f619e8838949f) (w 0x14bc12a88411ae1 0x14be33a84870996 0x33260d48cc782ca 0x188c2c989f3042d)) (q (w 0x334e325864f0bee 0x16040c0894f13e9 0x253e5b78647102a 0x230a66cc9f70ecd) (w 0xdbc6478d21150a 0x1d9c2f382910036 0x1d9a461c18113ea 0x1b8c51b494b9296))) (q (q (w 0x305e0b18c16946f 0x21a647c28d1925 0x1eda671c64b0c46 0x339e00187b31992) (w 0x2552674c28d13e9 0xa346604cf39d52 0xf3426388549983 0x21562d785ad0656)) (q (w 0x215467dccf90cc5 0x4ec19748559672 0x131c25587770c96 0x2f3c33083cd0bde) (w 0x33fe30f8b3919f2 0x33fa5c4c4191711 0x33e267fc2a510aa 0x8c2682cbb91672))))))) (q (q (q (q (q (q (w 0xd92118c58b0aee 0x17f41644d0982c6 0x10943c64d1f8bde 0x34960da898e9a47) (w 0x1d82693c0e11981 0xb7c1b0476193ee 0x17ac72a4d2b850a 0x100c66a8bc91472)) (q (w 0xca46954bc98652 0x34b642a87be9a57 0x20a2697cbcf0799 0x2c5a24d438bce) (w 0x175a6a4c2a308c2 0x2aa2115c5930456 0x188463e4d4b847e 0x229a29ecb6f0a7a))) (q (q (w 0x35ec40b48a780c2 0x353e3eb87c9102a 0x253a6acc1710a5d 0x1d824a7ccd90bea) (w 0x193c3b0c5f50b02 0x253e4a783090c96 0x17d42f2874916d1 0x6042658cd913ea)) (q (w 0x2e943b0864a8e93 0x1d2626587490612 0x23d438347618f72 0x15fc3ed89df199e) (w 0xd8a47ac7d90f82 0x175a59fcb3f02d6 0x10a43b88415882a 0xd6410e4cd982d6)))) (q (q (q (w 0x2c94149435999b2 0x31f2149c3230656 0x2fca1acc46106b2 0x111c26587d118a6) (w 0x121c69387a299b3 0x18043f4881d1082 0x1d244108abb0c0a 0x13ac5dc4abb99b2)) (q (w 0x2aee2c98aba99b3 0x35de41087490fa1 0x164455d83cd177e 0x132c4238d769577) (w 0x35dc3ef4abb9576 0x1e440b7852e9aef 0xee403280630f52 0x20941ca846106d6))) (q (q (w 0x17d45f68c190fa2 0x8725f6c4cb16de 0x100c31083cd02d6 0x35ee546821c9af3) (w 0x17d452b854d08c1 0x27dc469454d8806 0x234e20185f50652 0xca45d285911af1)) (q (w 0x132c37549f78996 0x291415a46eb8f7e 0x21145b685fd0b22 0x28ca522c4cb1386) (w 0xcac4a24a578996 0x35e621f8828928b 0x6ec5a18bff042d 0x15f42c585f30c46))))) (q (q (q (q (w 0x15ec0e4856e8377 0xa8c1d385ff0c1a 0x151400580090a62 0x1604230836b0716) (w 0xf24310844716d2 0x175a151c2150996 0xa8c1e68591085e 0x35242ff42a3850a)) (q (w 0x132c310844716d2 0x2ffe66787a48793 0x30c19e8b4b04d5 0xab40c4818717fe) (w 0xf342c88ba50612 0x16ac29c860d0792 0x119414682a30b3a 0x251411e82151ab2))) (q (q (w 0x1ee415d86510996 0x62620287af0f5a 0x85a135c74d0439 0x13ac5f982ff175a) (w 0x132c3bb887b088e 0x12aa151cb39079a 0x164c27683c998a6 0x18842238b690c96)) (q (w 0x333c41244ab8996 0x2ab42eb857b0b3a 0x10bc5b486231686 0x208425583cd0b22) (w 0x1ea2151c4cb0546 0x2efc3df44ab977e 0x17f44f2838a8c1b 0x121c5d882e316da)))) (q (q (q (w 0x6ec29e438b8996 0x20a42f18ccc8377 0x6d41ca8d468a7b 0x52c05c813c93cb) (w 0x10143f740b9829a 0x10dc6338a0297e7 0x2ffe07084610bde 0x1182629c0e119e5)) (q (w 0x35643fc4c678bde 0xb641b04cf38f4a 0xdbc6ae8a929a8f 0x60447089f5159e) (w 0x223c6a34d498a66 0x28e26a3c605050a 0x25a445f4a3999aa 0x11c245fc1b5072a))) (q (q (w 0x25a60708c5309a6 0x24a2629c33d0dc1 0x19142a2836b18ce 0x2fd45f746458b02) (w 0x191632288470ba2 0x192c423cbcf17dd 0x14cc667859d0c8a 0x31ec4c746458c3e)) (q (w 0x1f2c1ca81b50e6a 0x19162ad857f0c8a 0x1d8c0d88add0b49 0x1a0c4bf8ccf1052) (w 0x27d42f380b30036 0x2b3c2c088790612 0x19440c08d9f11c2 0x309466740b38a66)))))) (q (q (q (q (q (w 0x1fa2059c0b30f86 0x2ce432280b3137e 0x187c68287ba8167 0x34dc3d540b38166) (w 0x93c2638d2e8c8b 0x2ce43ed87cb99f2 0x19144dfcc751253 0x19143e587d88c8b)) (q (w 0x167466746459672 0x2cc4df8b3919f6 0x123442088f897eb 0x1fa43ec86051cda) (w 0x2ce4059864517ea 0xb0441a40b388ca 0x11943e38645931e 0x285247cccbb0f92))) (q (q (w 0xbcc64b8c910df2 0xa3452784db067e 0x4343d589f50f7e 0xc31587bb0352) (w 0x205a5fac28d054a 0xa9447c8bf519ce 0x10fc2cf8d4891f3 0x2fd64148ccf0bce)) (q (w 0x1b3c089841f0de9 0xbf421f859f0f2a 0x20d44148ccf182e 0x1f443e287c7072a) (w 0x44e29984650f86 0x18ac3df84db17e9 0x305c0d441138226 0x1f343e187c5184b)))) (q (q (q (w 0x209461287ee98cf 0x28d46844c258ffa 0x338c2568515084a 0x305c0b188c30612) (w 0x319c3dd81a9021a 0x1ec41528c2509b6 0x37dc6a441138226 0xf641bb84df078a)) (q (w 0x353c4708d9f17ea 0x206c67383f1102e 0x44c3e4894f17de 0xa94059862b11f2) (w 0xce43df41138f72 0x51c253814c87b3 0x10b404f8433079a 0x1ea43c880f502c2))) (q (q (w 0x10640f5870700c6 0x16042e985d104b2 0xe546678acf0b3a 0x27e3e887ef0302) (w 0x168454085e71aa9 0x25fc66788351052 0x27c26d8bf5066a 0x27e315855b0afe)) (q (w 0x129e184828b13e9 0x334c25683510a2d 0x230c18487af01ea 0xa943dd81a9021a) (w 0x27c3df87ab09b6 0x1edc08980b307b2 0x34b43fe409f8f72 0x234c5c789d88227))))) (q (q (q (q (w 0x9d400f45d185c2 0x17443d847d18422 0x175c2c9801e8ba3 0x1de42d48289011a) (w 0x60c43148c3879a 0x23ac4f1846d075a 0x5443dd88c301c2 0x145428b8419084a)) (q (w 0x136c46984ad099e 0x24745f143ad9082 0x12341d6879b00ca 0x34dc23287ad0ba2) (w 0x2cc08984db0f56 0xa243bf43ad813e 0x6a43cb88f516ca 0x17463e987d5182e))) (q (q (w 0x145c0a88a1713b1 0x17443d888d3095a 0x27c08984db075a 0xc7a1d6c7b70166) (w 0x445a245d182c2 0x36c5578463108a 0x1e4c032811701be 0x1ebc3bd85d1091a)) (q (w 0x146428b8425095a 0x1dfe26d800308ca 0x55c3c9831f0f5d 0x1eac3df877f02a2) (w 0x27c1d683d90f5a 0x18c5da409f8166 0x1ee404f87b68167 0x44c59c87ca813f)))) (q (q (q (w 0xc7e22383cc8227 0x394a1d6c36b17fd 0x1dfe5f787bf0a0e 0x2d1a3e5c8470f7d) (w 0x285465048418a66 0x211e46c81eb0062 0x218e5e78cf7049d 0xdac63e8b890525)) (q (w 0xca411884610f9a 0x2dbc44485f50c42 0x33fc3df48c38b16 0x1f5442a87de91a7) (w 0x27ba089c11311a6 0xa345278c97067a 0x14640a880b890ab 0xa4c20c840d0812))) (q (q (w 0x263c34b88348173 0x215405c87e10ff2 0xa94230823118fa 0x17d42f5858b1a1e) (w 0x222418486210c46 0x2e608984db16de 0xdac2eb89df10d9 0xca41188461164a)) (q (w 0x188c2fa88890b16 0x29643ea469796de 0x195c2ce80b90d2e 0x136c5b788890c1e) (w 0xa4c5f740b98226 0x167448d85d68527 0xa4c4c8860f0cae 0x7a149c4db0b16)))))))) (q (q (q (q (q (q (w 0x51a00fc0a9046a 0x29a432b40a985fe 0x2644588860f042e 0x106414987b0828f) (w 0x136c05c84ad0a2a 0x2e604f87ab0226 0x1f0c06b81ab15f5 0x1f3419c8835131e)) (q (w 0x44e23288570f8e 0x263c41481df1935 0x23412c80aa846b 0x8d4288835702c2) (w 0x106402680650f52 0x23741da83b90f22 0x175a11ac825072a 0x14641ab841904b2))) (q (q (w 0x1de4427814c8527 0x10262068409085a 0x564204822b065d 0x1674149815102ae) (w 0x44c11a84db0cae 0x11841b5838518fa 0x14ec31582a50462 0x17d42c58c19069a)) (q (w 0x2dbc31086230c1e 0x44e3d688890612 0x1ebc3c9884f1a25 0xce42ce829302ae) (w 0x11841c284db0cae 0x183c1848a330226 0x2dbc44485eb0bea 0x8ae3e581138b16)))) (q (q (q (w 0x1ebc19780f50151 0xc2400f88550502 0x2343e88147054a 0x1eac5f787930ef6) (w 0x145c20c815102b2 0x8ac26d8bd30a2a 0x133c256834d0b16 0x9d400f40a98226)) (q (w 0x1dec4638091085a 0x5440ac87ad17de 0x7e26784ad1932 0x2340cf87d1042d) (w 0x2fbc3bd82b7085a 0x32640a881590f5a 0x7c4c88b110bee 0x12b426780a90456))) (q (q (w 0x7e04f80b90226 0x1eda04fc275042d 0x6c605401f803e 0x179c1488843021e) (w 0x21543b3818113ea 0x2e650387ba8153 0x3242089ca590f59 0x2340a54147992e)) (q (w 0x5b60b68dca8457 0x1ec2118c1d31869 0x142c00f82358cee 0x281454e854a84eb) (w 0xa4e5d183770306 0x211a197cc9f0a31 0x17443d744098302 0x2b4420487ad0ef6))))) (q (q (q (q (w 0x5643df83350672 0x18ac52087210a2e 0x4343d582750006 0x1026285801f0cd2) (w 0x1db40f286d70385 0x24ac2d1817d1b36 0x60c37941c38672 0x157c2f481e5016e)) (q (w 0xd4405481c30a66 0x11b4235803906a6 0x2f2a054c33b0672 0x146405bc8290762) (w 0xcd430b88ad0152 0x102421f846b1756 0x1eac13a850b003e 0x1774299892a8387))) (q (q (w 0xf5c2a2840982fa 0x152a206c3db15fe 0xf541e885450812 0x70c5d5840d0a2a) (w 0x142c00f87ab04ea 0x12b41c78cd08387 0x2342204c1c30a2a 0x10241f983f710e6)) (q (w 0x7c33481c30f7e 0x136c5d541c38a16 0x142c00f81c30813 0x18ac14987928387) (w 0x2a2149c1c30f56 0x12543d48657066a 0x10fc28c851502ae 0x11ac05b87be881b)))) (q (q (q (w 0x103421f8517092a 0x142c00f86690526 0x2de3d582750386 0xcd430b80a91159) (w 0x10fc05b81570f52 0x70c3d582750526 0x2a6285801f0cd2 0x19a428c8c9f0f7d)) (q (w 0x2c14054850b003e 0x3022054c1c304ea 0x70c13a80a9160a 0x2de26d87be8153) (w 0x142c00f86690152 0x92c2d140a98f72 0xa4e2ef81c38cae 0x11c2206c1771379))) (q (q (w 0x20a41ca85e305fa 0x142c334801e899f 0x97c53d83568ba3 0xec43d587bf1256) (w 0x10fc24a846b1052 0xc315841b19e2 0x146413a85171812 0x17462e880b70ba2)) (q (w 0x5c22080550cfd 0x341c39c846b0776 0x1a5e52084c1071e 0xe1405789410d01) (w 0xce42a88bb30f5e 0x278c2bb853708ce 0x1bce1ca87bf0f76 0xf5c1da83bd00ba)))))) (q (q (q (q (q (w 0xc31585150d2e 0x1eac13a85d102ae 0x7c33480a90b16 0x10340f546978a16) (w 0x10361ca83b10f76 0xa4c19c8a2b01cd 0x11ac23885e30882 0x1efc19a8ad1081a)) (q (w 0x1c8437b86b10ed6 0x55c34b841b083e 0x162c3d582750ba2 0x142c00f86690152) (w 0xd4c0bd81ea881b 0x1efc379892b00ba 0x20a423583c302ae 0x1efc30b858b087e))) (q (q (w 0x9d42e880a9081a 0x142c00f86690f56 0x176285801f0812 0x178c21f88bb1999) (w 0x2a64c788290372 0x1740bdc6770d4d 0x1fa44c1881c8373 0x192c1848c9284eb)) (q (w 0x31943df861f0813 0x325c0868003051a 0x9b2206c517095a 0x1e4451c807502c2) (w 0x2a420689bf0fbe 0x302402e841b084a 0x145c25685190832 0x103617186fe84db)))) (q (q (q (w 0x1022136cbab04d9 0x102630f828d0006 0x1dec2e8c08d127d 0x145420c842517de) (w 0x43402e8409095a 0x31941368151192e 0x9b63df8669051a 0x334420f841b0151)) (q (w 0x1efc3e589bf072a 0x3962054cbab04da 0x38ca054c0a90372 0x133c41a80370882) (w 0x3272136c98f1052 0x133c21f86cf0e76 0x14d43d744099052 0x1efc334877f0eee))) (q (q (w 0x1fe229ac0a900ba 0x219c3f08983131a 0x35c41a469783b6 0x1b446c687248d4f) (w 0x20a426785df087e 0x17945728e6e8de7 0x24ac01c8d53030e 0x10fc30b846d08d6)) (q (w 0xe405880e68dff 0x1d8c149846d08d6 0x1bfc37b86f50d62 0x11040178b6281cf) (w 0x348423883bb06ee 0x39c20d838f1a0e 0x39e0ed86f304ea 0x2bfc2a28187151d))))) (q (q (w 0xf5c1da839504ea 0xefc20f851507b6 0x39e086869701ce 0x9d63e98c8b0f01) (w 0x2f5413a89831a45 0x33c421f846d01ae 0x145c60484250de6 0x76c44d832f0a32)) (w 0x527 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(3,220453289377796),(15,9445872499604613038167),(26,8412530502476195242009),(30,999917878961578119),(34,126457663250575),(46,1139527814988177495),(47,1247550429136035916),(62,10805051408),(65,61662448698732287580242053),(67,1153027620096917664),(71,999912927468396679),(73,67102983830884593691656326),(76,29017724957491957525307436),(77,4685909895568966721561),(78,4021678471983831351342),(79,102266461061265),(80,1031427681043259561),(81,6493974569610130817159),(84,76472417092704771179733047),(89,35736879661073),(91,139644487065687),(92,1035888394213187625),(95,619039843447665090482226553015),(96,945858738031607955),(115,37886892520983982875448587141039702069),(116,3172948079714691497988),(117,247720521641435143),(121,1148539962918330540),(137,139100905013300),(145,8265100717857529208985),(152,7969822202790015082632),(156,1148555359436914863),(163,28412966872745217947123716),(174,4095668111911370047540),(179,12080840789),(182,9445602261084499288209),(189,139101174309017),(196,348491185187354211584136281023157273354327),(197,8523359632990726725782),(212,1139537711398584407),(220,9335011874130803564631),(221,77380587638366979531382953),(225,13503588686185123004494),(238,125350500278354),(240,100617461989529),(247,9076843046387410395302),(251,53332488495121),(253,77077544414117043620905126),(262,51132458647620),(263,79169199546393),(270,1139534415548506272),(273,88255274414892394825711620),(276,77379997225459182223335584),(277,999912927468404881),(279,1153052362061512877),(280,1040432681274720391),(281,125355601207437),(282,17249050688),(292,563000536124137532),(295,1148557008100360373),(298,9445746396616225054880),(302,1139534415682830481),(304,222105711337516),(305,292766964148076561),(309,626465670073255485660189163574),(310,3800452665381520474136),(312,869298094659272849),(314,55012360481095751261650960),(318,1787959290313760772),(329,230056304100146845930734943483344644898848),(331,1040432131384615062),(337,348491185187354211584136276519557645975639),(351,123708011618473),(355,101167352037526),(359,1107986675685302422),(378,118478530806414892184436742),(379,51132458631176),(380,38083524775850419605782532),(381,6789226060323047637000),(382,88859848212345678522023959),(385,1108009767241474203),(386,192970331111500),(387,26391030841351),(397,101167352037511),(398,12953329760),(399,117112150016204),(405,139101174472878),(418,174830805057590),(420,2751774725),(421,6641395388264651079732),(428,348491185349623395560958007743021246324925),(429,10805780576),(435,574473396463276071850569334837),(442,59928551669828),(444,10805780496),(445,1819489987679658030),(453,626466576952114665014177374361),(465,74357129229057803783684231),(470,5192928284427538789802976402137113),(480,563000534983155748),(482,224306412503116),(484,5071152112789361013399244974227628),(489,1139548160047980764),(492,17046183991),(494,1139536611954204825),(499,9408852905719624155286),(501,77380661434359820614099165),(503,130303671771268),(510,38387453479846891496267846),(512,1013428675763691673),(513,9445872513898734166197),(514,1139534413736370345),(516,2515273834914088168106936467111976),(518,1139510223205376153),(522,9445795937860856701104),(526,436900846203306001),(529,563003284902903825),(533,68010268698602297288294545),(536,123709689569425),(540,121510263562372),(545,68725651152941),(549,1148538315932745878),(571,999917878962077846),(574,123705863905344),(587,14757823148216879308818),(588,37782953708079374922121269),(593,103366375415977),(595,851278742642139177),(596,13221855373),(597,9445746389465103843352),(607,563005484933021741),(615,10847149437785720930344),(627,4649007398023202455628),(644,563017029805154349),(663,1139534415078359193),(666,76472417092720714299719767),(670,60480052510807),(672,139100503318697),(678,5192923326622752550267012565532840),(695,1071984270166769830),(697,44535388880904),(715,74356280539203979342659716),(717,9408974512256620175567),(730,9408884439714383716527),(744,7674777872705510383761),(760,631405037375569779219562496023),(774,140752589545598),(781,9445881505702410117273),(782,1153061707239055532),(788,9076816018191838306482),(790,37782953708079925550268453),(792,140204712886460),(797,10847144930335655264275),(802,56631157776439),(812,9482775003198496850098),(813,7969952807730374058131),(817,140754603065566),(818,1135032458745126981),(821,123710025187532),(831,213856219611140),(832,70126220757660545743331415),(833,216055242866692),(834,218254266122244),(835,9445602263833211363488),(836,213858904293420),(837,222652312633348),(838,1765446242194079790),(839,224851335888900),(840,945855437886111891),(841,8560320698774942154884),(843,3894641113880497690085923049963574),(844,9335065917328211648672),(845,1148557006153883817),(846,29319956398883712532529156),(848,135802035544228),(849,3252501),(850,10201243701),(851,83020040880215),(852,3350805),(853,17114833111),(854,1324114368224616454),(855,3252503),(857,1153060608666992819),(858,288262265613172780),(863,3318049),(865,3219749),(866,3252517),(867,43985028784153),(868,140204712902710),(869,3350821),(870,1783461190257983532),(872,3252519),(873,1134995625105686592),(874,119860794851527),(875,3350823),(876,216057927548972),(877,14646976032994075500562),(878,217707194990636),(879,140202833535100),(880,222105241501740),(881,224854020571180),(884,141295700901952),(885,1139534415078531198),(887,3350833),(888,213861052039244),(890,216060075294796),(892,4575080794195117875246),(894,67623992074276),(896,3187007),(899,43985163067417),(901,3350847),(902,1148557007965823145),(904,3252549),(905,3318085),(907,140204511650014),(909,3252551),(910,563009333827764284),(912,222657145061452),(913,1040455223477985427),(914,217709342736460),(915,27204041017110589860069415),(916,35735805804561),(917,14027382852),(920,490925348289396781),(921,15435751495),(922,495452588557656105),(923,3320796782121629925382),(926,3320765255824458571820),(927,3318109),(930,463924642387099655),(931,123705863905296),(932,77380587521264585139462185),(933,1040432681274671254),(934,869294794445946934),(935,37782363340203724858834988),(936,563009333223759925),(937,224855832338438),(938,1837528578062385196),(940,69218973125751846554542140),(944,77380587534781988607533097),(947,454900949786730537),(948,8412544059460740776073),(951,8560329705973257527462),(952,9335065933273747808416),(953,70126220942309779732881462),(954,9445804950009323200717),(955,1153061709319733421),(967,141302344679488),(999,869295894964731965),(1044,56631157776466),(1045,567488741514772519),(1046,38083524775852071021019158),(1047,563009333223923780),(1048,9408812373322977894598),(1049,463909248217432086),(1050,56631157776406),(1051,9445746396616225038496),(1052,314454301432251563378183651334),(1053,9372022476214332170414),(1054,1071984270166614182),(1055,1153061708313116883),(1056,463926293466570784),(1057,51682885394454),(1058,9445872506202152960213),(1060,9408852906269715611798),(1061,140202162692249),(1062,69827377725500),(1063,10268893316),(1064,314467601055266492132563820548),(1065,60480052568134),(1068,1751935993067790380),(1069,1148553160883421371),(1070,68725181653069),(1071,255033179546521786635035754500),(1072,77077323035185857238147232),(1073,9445881522747256438965),(1074,1148519072331612310),(1076,833201119059836952),(1077,968375087236792470),(1079,69827377872990),(1080,1108009217821393049),(1082,1153027619828400281),(1083,833265441161150488),(1084,1153061709319864508),(1085,1148557008301686972),(1086,2398324451752210907140),(1087,135802304004277),(1088,70124818818631641123307656),(1089,106115288473640),(1090,101715093749800),(1091,8560329682332012560534),(1092,1153060608197492924),(1093,3320765255823988736044),(1094,140203773083820),(1095,1148557009710751933),(1096,103366442524819),(1097,120960709206169),(1098,101167352062087),(1099,1148555906575171765),(1100,1031425481885687955),(1101,833250047327371304),(1102,101715093667880),(1103,15089679859869974413318),(1104,6641553030194527731764),(1105,8560158546095726952584),(1106,56631627382820),(1107,53331011772433),(1108,1013428677844189334),(1109,1139534415481462938),(1110,69826371084375),(1111,77380587521269540660576461),(1112,981903480318476494),(1113,9445872504002324045993),(1114,7932928714643804045462),(1115,100615582834820),(1116,97317584117820),(1117,4649079455616703496238),(1118,4095636601008770613294),(1119,572013783363805225),(1120,83572547723273),(1121,5192923325413826730652382517714984),(1122,2140029502323630850052),(1123,139100905971886),(1124,117112082825309),(1125,631423777164628849821932601414),(1126,32989040255012),(1127,68726255132717),(1128,572010484829143110),(1130,55531042119757),(1131,9224412492627606724791),(1132,454892702644117542),(1133,53331481886728),(1134,53330877685777),(1135,69827377856604),(1136,463926291520200745),(1137,77380034150470326601253037),(1138,833265998501306502),(1139,140204578291884),(1140,562985691106377760),(1141,4685909891719534927897),(1142,97311141625888),(1143,83015275585544),(1144,55531511914578),(1145,633896635297198113816643600416),(1146,5192866379868312242083247556034585),(1147,38487470710809),(1149,1076461478293659798),(1150,201764276387884),(1151,252556090025577527100190015492),(1152,1026920776303419446),(1153,563017029805252677),(1154,9076626847213527859350),(1155,250093509938992619872183500836),(1156,101709120864280),(1157,1040433780048076967),(1158,88512363937800),(1159,1004420926618452022),(1160,106115557138606),(1161,68725651431484),(1162,563000536661000252),(1163,101167217918125),(1164,633901773380113490954656653488),(1165,9445872502352050094257),(1166,105559626096665),(1167,436895898602676292),(1168,140204243271899),(1169,122606351818844),(1170,247715573369208839),(1171,869298094524989585),(1172,77380661434351022909472820),(1173,38387896237737305700835372),(1174,30240126844950),(1175,118761551708253),(1176,45633423851542),(1177,8560320698775009263749),(1178,454892702174330888),(1179,68725651243059),(1180,454892702174330905),(1181,9224480046622218576019),(1182,8523260544995784310824),(1184,1040432130444902532),(1185,999917329071923353),(1186,1153060607593291950),(1187,292766963879641105),(1188,9445746397715198877729),(1189,66498890031566697129222185),(1190,118761685950660),(1192,1153052362061488304),(1193,26391030841369),(1194,495452589698629654),(1195,1153027619828441233),(1196,936844940499099784),(1197,38386900045993434027507756),(1198,74357239914028594649227462),(1199,9408965501208202059959),(1200,633901773749048372430659616951),(1201,60480052568102),(1202,1153051262549614759),(1203,38387490413869084560539692),(1204,77380660758732454125559833),(1205,8781695141208258961583),(1206,121508518387858),(1207,65288783476258500376731781),(1208,67627347927110),(1209,9445746397715736682656),(1210,9445746394417134690464),(1211,69822255308813959751778391),(1212,1071953480082833553),(1213,58035117810536893215408182),(1214,1040432681274720431),(1215,56631627538470),(1216,5192905995159528256579049956409494),(1217,8523220013702877814871),(1218,121504558719036),(1219,1148519072331612326),(1220,9076811516241478590614),(1221,846777897163235461),(1223,56631157776422),(1224,1153060609606852796),(1225,56630687973398),(1226,636364051456599911014700556424),(1227,574473998380395573308752715798),(1228,124806919266468),(1229,77380587521266241387331744),(1230,1040457422433992870),(1231,314473646016437503046470606892),(1232,106115557138609),(1233,8523224525002509566087),(1234,60480052453414),(1235,1135012671898640556),(1236,1031425481885761669),(1237,9076874545743393079471),(1238,77380661434328480975610037),(1239,7084364945110549839896),(1240,1040432681274744982),(1241,74357498236005666696650924),(1242,9076816013242291151026),(1243,76473819464163364680687788),(1244,9335065917328345792665),(1245,56631627399206),(1246,129757876101284),(1248,1153045212618490032),(1249,1139534415280120018),(1250,1148541614467588280),(1251,9076870068535266418886),(1252,972894631594369157),(1253,1153061708849987756),(1254,1148519072331612313),(1255,140200014946457),(1256,1153061707843354796),(1257,1148524020201070752),(1258,1130533264211607716),(1259,9445881518899099713708),(1260,9445872482560236757152),(1261,1148524020133961878),(1262,118211795779737),(1263,1035926876180766772),(1264,1787976885586771972),(1265,4685932413567103057924),(1266,463918594066292761),(1267,100617462030469),(1268,4685878361574743744556),(1269,9445746397716005191887),(1270,117112149426308),(1272,391835709717291015),(1273,1040432131183337622),(1274,454896551270432809),(1275,9445872500154369056949),(1276,563009333827960868),(1277,4021840617514677665836),(1278,288263914545053712),(1279,6789217039383924580437),(1280,31131979875570177766735876),(1281,1153061709319946462),(1282,454889953395154949),(1284,3173083187703512612868),(1285,567485442510143532),(1286,968380035039142038),(1287,1035923583082487951),(1288,140203236565190),(1289,572018182081609760),(1290,3221561349),(1292,27808430148951558582222852),(1293,15089819488501457166344),(1294,15089819488502061203481),(1295,118210453495989),(1296,129757876101316),(1297,108307734142983),(1298,53332421550148),(1299,572010485097603104),(1300,270245118056177705),(1301,56631425687559),(1302,572024229395554336),(1303,140754603188439),(1304,140204712902871),(1307,4095636594410358423596),(1308,1153060607593193646),(1309,118207634522244),(1310,14429642884),(1311,1031424932129742981),(1312,4575211414528975290444),(1313,4575220423377497473100),(1314,633901773084934052332917162165),(1315,463924642386993193),(1316,9445881522749269713084),(1317,1148540514956067020),(1318,454910296977645593),(1319,391843407506776071),(1320,675609217633534004),(1321,563003286044188704),(1322,14315123807345938309124),(1323,9445872502354197782654),(1325,14646962519995230396420),(1326,53331616120840),(1327,22542136057878),(1328,1153027620096835617),(1329,563003285440167968),(1330,68726725025851),(1331,2361457992901419450412),(1333,688378080897443154994013593618),(1334,175375997321260),(1335,567488741313462316),(1336,567488741514788908),(1337,47834259185671),(1338,972895730905170070),(1339,68725651243067),(1340,247606143699950350403966746630),(1342,1148555359906676951),(1343,38385756203730831747153936),(1344,56631627014151),(1345,120960709206212),(1346,391858250309730311),(1347,1135030266232520901),(1348,3542180230654153293840),(1349,29319771904421380357472300),(1350,106113677393944),(1352,32946549363266367393218604),(1353,4575283472122610548780),(1354,68725651497020),(1355,1004420927289540672),(1356,59380406648917),(1357,56631627227183),(1359,90712461066248),(1360,9298167939327409692882),(1361,1148524020469465248),(1362,378330957544996868),(1363,167679415926828),(1364,2361444477154332344336),(1365,1148541614467260561),(1366,1139538264174731440),(1367,378330957209452548),(1368,47830903496711),(1369,1148557009711120606),(1370,65289853418943272866545817),(1371,140202833838225),(1372,1148539963723669685),(1373,2854839789054805701293013026199100041707839541),(1374,118209782366374),(1375,38386715538020300755419180),(1376,118209782145156),(1377,140754603008222),(1378,68726255427661),(1379,68725651284027),(1380,53330877554705),(1381,1992482575181888716818),(1382,1044962122311065775),(1383,59380540940324),(1384,1819489987478298665),(1385,17248559230),(1386,2662705),(1387,123709488038041),(1388,68726255394893),(1389,1031423831544316038),(1390,56631426277455),(1391,106115557138556),(1392,139101174423733),(1393,9445602263833748349104),(1395,1148553160883462366),(1396,140204712902839),(1397,9076798001594171441302),(1398,50583642480708),(1399,91816133902423),(1400,9445881511203122577584),(1401,59380540940356),(1402,1148553159809441964),(1403,1013416031312847008),(1404,55530034888709),(1405,138000991568022),(1406,463901000940683272),(1407,55531578957860),(1408,8523427204028574392489),(1409,140750441906321),(1410,83569393803297),(1411,116004651442244),(1412,7674638251220450508936),(1413,1026939476592181380),(1414,125358822826131),(1415,138553499295951),(1416,1153060608197230779),(1417,9445872513896452366510),(1418,13221019656),(1419,633902378211985201893505482950),(1420,1824027674583752780),(1421,1783495277937418316),(1422,14967038156),(1423,1148536114828992690),(1424,121502545199136),(1425,9408965512753544028359),(1426,12953534641),(1427,53332622442513),(1428,9076798001593969721415),(1429,9076798001593969074199),(1430,9297978721614351212598),(1431,77379074744119415330734096),(1432,562985690770808864),(1433,240188176125290669791984533508),(1434,8523395679932774531204),(1435,1148536114828992693),(1436,1153061709319676109),(1437,1153061709118619823),(1438,53331616104480),(1439,1153060607928836280),(1440,68726255534157),(1441,12483698857),(1442,130307430326404),(1443,463924644199129120),(1444,463901001544548359),(1445,2089231806845254059076751080964100),(1446,56631426162767),(1447,572010484829167641),(1448,1765480330611507246),(1449,7674638256168252850309),(1450,9076626847213796319401),(1451,1148538315999994054),(1452,88255311515560969450618884),(1453,631423777164367615204283351078),(1454,563017030878896181),(1455,131407076188294),(1456,4021840609816753848364),(1458,53332622385169),(1459,9335065917328413073568),(1460,1139548160517742812),(1461,122601385640006),(1462,1139534415280120004),(1463,1153060609606852828),(1464,1153027619962683552),(1465,139101174431904),(1466,55531042029576),(1467,609136020865042665328319053961),(1468,1044961021390258340),(1469,74356907728502485467472007),(1470,74357129233564152391721113),(1471,8560118009301034123397),(1472,7969822190145161535621),(1473,74357424381469331744276614),(1474,972878684850626695),(1475,7969822190145161445508),(1477,972878685320454279),(1478,116562259910788),(1480,103912372674652),(1481,1044961022799421613),(1482,572025878663045180),(1483,9261310487124505911462),(1484,12282159236),(1485,9076770979996407218326),(1486,74357424237336549335089320),(1487,4575283472122610548773),(1488,1842020078028251140),(1489,28413077566733106960080900),(1490,9445872506202488479932),(1491,563000535318634528),(1492,391858252256043033),(1494,140754602934447),(1495,139103322218580),(1496,1013430876733325465),(1499,139103590645886),(1500,1153061709118496990),(1501,123709689569484),(1502,1153061708313141455),(1503,140754602959055),(1504,999914030134198422),(1505,8523368657784919343254),(1506,1153027619828342937),(1507,972883634733392022),(1508,633901773195591988880090767526),(1510,140754603065569),(1511,17181958351),(1512,9076770979996205965462),(1514,828755250437603473),(1515,118761551708365),(1516,1013428677710028996),(1517,9076798002144061571207),(1518,9076838537839242788999),(1519,1139538264443338916),(1520,17593863946257),(1522,124809335447748),(1523,423386199231766535),(1524,1130525566757953671),(1525,9445795942808658911401),(1526,5192923325414011198085972787970135),(1527,139103053717710),(1528,9335178524913699397813),(1529,76776124611446279999832118),(1531,77379554490087314971697305),(1532,9076798003793396162695),(1533,562985691106394148),(1534,2597141),(1536,128108541542441),(1537,9445881511201579065520),(1538,972895727750684808),(1539,609136020754362200886062203014),(1540,53332622811168),(1542,9076798003793396162710),(1543,1108005919353659542),(1544,1764713253186938012756388855562244),(1545,1139536614907412668),(1546,968374537145335958),(1547,139101174423705),(1548,140204712960220),(1549,1648386740299874343),(1550,1148555359906676919),(1551,1148557009039925461),(1552,141304223744096),(1553,101167352160420),(1555,30829748465705265861550086),(1556,1148518522240155798),(1557,30829305680793252013326340),(1558,1736791),(1559,423386197419933718),(1560,19647073935790005314174980),(1561,999912927468372113),(1562,1040432681274720422),(1563,1013423726350483601),(1564,9408911461862038323398),(1565,7637744768021169315976),(1566,1148545463832068262),(1567,4685878361574743662636),(1568,2398315446753523138568),(1569,88859848212345678522023942),(1570,1040432131183337607),(1571,224855832567814),(1572,563003285440069692),(1573,959366236768223379),(1574,2535603286540910613948541442342918),(1575,101167352037529),(1576,563017029805056045),(1577,1819524072137408556),(1578,8302034750497363517593),(1579,8449626711987856973988),(1580,4021840609816753848357),(1581,7674732831760427630725),(1582,563000534983090213),(1583,563000534513369133),(1584,119685870012375052243550249),(1585,8781713156154913759408),(1586,423386197420032007),(1588,77078245480485820719317014),(1589,572017632124526614),(1590,1139534415213011097),(1591,116010826244260),(1592,51683154124822),(1593,9335097462319832539309),(1594,17114833127),(1595,59928753053766),(1596,27204004159657838140555282),(1598,1031444175731146949),(1599,9261373532570748764310),(1600,77078097870495646521802902),(1601,9261373532570816012438),(1602,9445746381770670342297),(1603,572025879535558743),(1604,69825095983126),(1606,869298094524989593),(1607,25389656068923175989297158),(1608,378315564046663684),(1610,138003474981060),(1611,51682885427219),(1614,12839492372788973043793),(1616,28412966872744668191309828),(1617,436884902009765913),(1618,121510263562405),(1619,14631419981),(1620,7674566190327542120583),(1621,139103322169557),(1622,1153061708849987707),(1623,9194569796),(1624,59928753053704),(1625,1837521980522930254),(1626,8117432152838212714560),(1627,1153027619761332384),(1628,968379483134885942),(1629,463926290647785513),(1630,38385424153325907069779974),(1631,463893304023654407),(1632,463901001746030614),(1633,869298094323564697),(1634,56630687506451),(1635,139103322153113),(1636,9335092956520309489751),(1637,761192459464155268),(1638,60480052543575),(1639,60480052568151),(1640,8117526710835718258758),(1642,1153060607593193645),(1643,139103322218702),(1644,9445881521098727366875),(1645,423386199231766547),(1646,572025878461669447),(1647,4649011904371877331020),(1648,47832447107091),(1650,234200375970807812),(1652,454896551404675113),(1653,14315123789751604518916),(1654,423386197419933721),(1655,8301994206005149507720),(1657,76473044606326222686257176),(1658,56631425835015),(1662,1134986279256858705),(1664,17531416839961858464342022),(1665,1819489987276972073),(1669,495452587550908438),(1670,999917878961954963),(1671,1153060608667254963),(1672,14227513369),(1673,1107986125795041430),(1674,14161494171),(1675,8191327264454791602311),(1676,9076766464300138512537),(1677,968389931314897049),(1678,3542193746401240399948),(1679,116010826260646),(1680,69824827506767),(1682,463922444504588329),(1683,3800421122591875735577),(1684,1783478785128718412),(1685,1153060605781254313),(1688,140203236565158),(1689,454892702644117512),(1690,9076870068535266394247),(1691,463926292795285545),(1692,74356870835014338048475289),(1693,463901001410486280),(1694,140754603163879),(1695,1071984270166507591),(1696,3210111816827383365636),(1697,56631157776435),(1698,3210048751038498021398),(1699,9445881522745444327593),(1701,2361444477154198085648),(1702,65289927187904618030112904),(1704,1639370194458026028),(1705,454899300049502253),(1707,100616656699545),(1708,1139534415078629529),(1709,1107986675685302438),(1710,55531914371117),(1711,968375085693083784),(1712,1842007985816510510),(1713,31131795439656287464644612),(1714,463926292661051433),(1715,238717171281231877),(1716,68726725238869),(1717,968375087236694169),(1718,999917878962077849),(1719,26391030824985),(1720,123709689569486),(1721,4649079449018291306540),(1722,126457663250599),(1723,5192925808547755421060078167720062),(1724,56631157809239),(1725,76472860116364195026173976),(1726,69827377856572),(1727,162179173105668),(1728,255045269358156281734655688708),(1730,255033179546553315131432206361),(1731,6789226047682825166935),(1732,27203708975707365537005572),(1733,68723436593188),(1734,572024229798355023),(1735,378340305340129286),(1736,14942326625993236824068),(1737,309515537338333352333466976260),(1738,14905203422929881440260),(1739,68725584339012),(1740,68726255476821),(1741,454899299512557576),(1743,463926292795170823),(1744,53331481591816),(1745,454917444944371744),(1746,121332028120386471392262094857),(1747,43985028849689),(1748,26391433519112),(1749,143617668984422448746939432964),(1751,68726725271643),(1752,68726724976693),(1754,1107986125795172502),(1755,117661570228375),(1756,436895898468458528),(1757,391843405828792327),(1758,30829748429675369062522886),(1760,1013431976379195575),(1761,441403896880578610),(1762,222109872169004),(1769,67627347927078),(1771,139105066926284),(1772,240189082819664412155060797484),(1773,15052980065543490486348),(1774,14647106637931078631428),(1775,56630687752199),(1776,6913015855),(1777,140204511650007),(1778,55531042136100),(1780,1787975784867184646),(1781,123616428434603792144596998),(1786,1148557009711014110),(1788,123616465476733266517180420),(1792,17114652897),(1793,801732003204415542),(1794,572025877991931983),(1799,68725584339004),(1800,563017030409134125),(1801,110016861721360227189096492),(1803,1153027620096704561),(1804,15101280465),(1807,391858252256043027),(1810,15053115173532311601228),(1814,1148541615004565708),(1816,9445746397716005208224),(1818,722987208006830026910370938884),(1819,869295344537772182),(1823,74357498236005667501957255),(1824,9297992278594801811480),(1831,1837538475210555468),(1832,490917101146767368),(1836,12885942327),(1837,2662693),(1839,360325356336767013),(1840,133713544022730623951749398534),(1841,3763586205431351590988),(1844,7969862735186661417110),(1845,1783494178157273166),(1847,243207575561093124),(1851,25841275027464),(1852,1153061709118423142),(1853,141304223498304),(1860,43985162919943),(1861,1153061709118423223),(1869,30239724216356),(1877,77380661294669605875671081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5413a89830f19 0x278a13ac1db1136 0x9d406b884f0022 0x1a5c149815904da) (w 0xc315853501ce 0x6e4086805d03b6 0x3d45ea40e78152 0x2faa136c7af0ef6)) (q (w 0x6e43d842758cee 0xa1c33485d88373 0x1dec3df842d0b5a 0xa4e2be8bb717de) (w 0x226c3e98b010fb5 0x1a5c65a432f83b6 0x1fbc0c588248a6b 0xc4447685d48317))) (q (q (w 0x62c456892b0b3a 0x125423680d70a6a 0xcbc60c8a41087e 0x106c20484ad04ea) (w 0x146428b8c090832 0x76c00184650c56 0xf742c5857d0a76 0x355c57787ba8317)) (q (w 0x15f428587af0ee6 0x62c0dc81590526 0x2a605480e700ba 0x39e1ee817b0fa9) (w 0xf220bdc0e31bb9 0x2f3c50183cd0bde 0x19a459c86310eee 0x1efc152834d0c3e)))) (q (q (q (w 0x2a40dc84db09a6 0x2fbc1bc85d08317 0x146c20c84250ef6 0x62e02e818b095a) (w 0xb0c19b83331b79 0x333c43187d88373 0x2ee4331859d1252 0x9d63348b390c3e)) (q (w 0x25fc37a824716a1 0x10343ec4293999e 0x107c5d689290526 0x2ee413a84ad0a36) (w 0x1743df861f0cd2 0x135426c84db09a6 0x176a13ac18b0152 0xc24479432f84b2))) (q (q (w 0x19a41e4c991095a 0x10362c5861f1832 0xeec1da801706f9 0x39c20687de892b) (w 0x9d40c5857d07ba 0x39e05484db00ba 0x62e05484d30d91 0x9d624a87111a51)) (q (w 0xf7653980311261 0x3244206c4411c3d 0x1a0a29ac3951bbe 0x19e0338695081a) (w 0xed41dd80170a69 0x19a473c440d872a 0x434001840d0c3e 0x2a4073851109a6))))) (q (q (q (q (w 0xeec00b806681cf 0x5e1ca8ddf076a 0x1efa033c5f30ae9 0x62c05484db01ce) (w 0x2a605484db0f7e 0x25a2073c2e30f59 0x1e4c3dd818b872a 0xa940d487b10cda)) (q (w 0x30c34742e38152 0x1a6c3d6440d8192 0x6c46d45358f62 0x70402d86cf0dea) (w 0xec1ca838f1856 0x17417185348383 0x14d6054879285c7 0x145c236843f1939))) (q (q (w 0x16944aa45d18a32 0x1ce42e884d9072a 0x30ac341867f0ec6 0x32406183371b76) (w 0x14d407081170586 0x1740ed80030c56 0x2c14171828d0ca2 0x1c32171c0a905c6)) (q (w 0x19a45e787ad17de 0x34aa171c05d05c6 0x10fc0e045d18cee 0x325c238846d048a) (w 0x38402e81db185e 0x70617180b70a6a 0xa6416a8b55118d 0x7043d742e38c0a)))) (q (q (q (w 0x146420485168cdb 0xc02e81db0382 0xcc6a044098c56 0x45c23684710026) (w 0x6a420487ba8d2b 0x70436440a98152 0x95a34bc0a909a6 0x2a2048c5b10122)) (q (w 0xaca054c697016e 0x2de16a829905c6 0x19b2171c5410fdd 0xb8c02e80a9016e) (w 0x70402e840909b6 0xa5c3dd41c18152 0xa94001869501ae 0x2a433681c10a6a))) (q (q (w 0x2e6414b42e380ba 0xb8c26d80b7104a 0x2a402e866d13ce 0x5445b940a98382) (w 0x55c02e87b105b2 0x17633685350152 0x187c2c583c91831 0xf8c1ef85508153)) (q (w 0x1f143a487f6816f 0x39ec2978d591142 0x1e8c3a487968383 0x70673d81c10f2a) (w 0x70466389f70f35 0xa5e02e8e7b003e 0x17473d8b3f003d 0xb8e14b810d05d6)))))) (q (q (q (q (q (w 0xf263fb87490fa9 0x39ec00f82e30f8a 0x16c46eb42e380ba 0x17d44e185230bb2) (w 0x1fe21f1c273155a 0x27dc3e287e113ca 0x39ec00f829705c6 0x32ec3eb429780ba)) (q (w 0x205c3e487e7102a 0x1f6c69b87d885c7 0x1e8a204c7c10fa6 0x148e33a87950e92) (w 0x1f0c1ca896907b1 0x349c3f4452f8f9a 0x148c2978749103a 0xb8c33a8409198e))) (q (q (w 0xce461042e380ba 0x102602e801f0fce 0x1bac297c3390f5d 0xa5e14b82e30812) (w 0x39ea171c5230f2d 0x7e02e801f0812 0x356467988bf0f89 0x19d414b8bed021a)) (q (w 0x22fc3ca4409803e 0x102433a8bed19e6 0x1f12204c01f052e 0x33043ea45239186) (w 0x87463e45358ff2 0x14d42a0c16b08c2 0x188420480e10a46 0x132c2c58b690bea)))) (q (q (q (w 0x102600f8675052e 0x2e9420483590fc1 0x2da42fa86210cea 0x7c26582970b16) (w 0x1fe44f2879a8813 0xca45d887c50fc2 0x17d433a8ba50812 0x132c14b858b16d2)) (q (w 0xe5447b4409803e 0x1f0c3f587990a47 0x2ec4230836b0672 0x2da42fa840914ae) (w 0x162c00f84cb0cea 0x1743db401f852e 0x28ac73082ac852f 0x20d42f385e30882))) (q (q (w 0x9946b344099052 0x1cbc388842706fa 0xeec1e886f50e4a 0x138426f85358772) (w 0x17d431083588cdb 0x1e6c2c58c1307a6 0x19d4265805d0382 0x1d8459288f48383)) (q (w 0xc8e33a832306b3 0xd621e4c6750791 0xf24191864b0c46 0x7043d586750996) (w 0x1502191c297198e 0x132c1e986210bea 0x19458a846086b3 0xc8c1e985f5072a))))) (q (q (q (q (w 0x132c66381c10f56 0x153c42241c1852e 0x121c15a8b6d148a 0xa6433a84cb05ae) (w 0x70457087b08793 0xd6419141c1803e 0xc8e14b81c10ff2 0x9cc191832915c5)) (q (w 0x7c0e087f9128a 0x70614b86750996 0x178c21f8b4d0a69 0x194383866d1052) (w 0xc3a48abb072a 0xc8e1a6867500ba 0xd2c1acc3351401 0x26ec6cd88f706ee))) (q (q (w 0x277c3ec8065198a 0xaec02e862b0646 0x70466382e30f56 0x2072191c297003e) (w 0xd2e33a87db0e92 0x10a44c0866d0d4d 0x1d241e6839500ca 0x14d633a805d0006)) (q (w 0x23d410b824d0591 0x188c3108d770a6a 0x16442c985eb0bee 0xc8c5d2887b0c96) (w 0x15fc3d582e30696 0xd3417786750996 0xa5c00f81c1198e 0x1840b4877c85c7)))) (q (q (q (w 0xdac63e83b9043a 0x1f343ca839508c2 0x132c1e986210bea 0x1dc40b488c08647) (w 0xe54269866d18fa 0x1e5c3d2840908c2 0xc2429d805d0006 0xf4c31085f51826)) (q (w 0xdac291434b8996 0xc8c1a584610f76 0xb8c1e98bed0bea 0x132c00f82bb198e) (w 0xb8e0e082970cea 0x7c17183c90f25 0xddc1ac4323852e 0x148c3dc897f1b36))) (q (q (w 0x1bac3dd8065198a 0xb8c0e087ab0646 0x9342eb41c1852e 0x2e6451c8afb0b62) (w 0x11841c28c7d0852 0x162c1e985f50c42 0x132c00f82e30382 0x2f3200fc2970cea)) (q (w 0x2e8438a41c18b3a 0x2ce4716866285c7 0x622191c4ab0f52 0x132c02e83231af6) (w 0x39ec667859d057e 0x331c3d1879b00ba 0x2bca191c297003e 0x132c60f8581075a))))))) (q (q (q (q (q (q (w 0x351c3d7434b8f7e 0x2421a5c34b17e6 0xb0c4a281890356 0xa14265828d01c2) (w 0x10141354091854a 0xa94265805d0312 0x25a43f440918122 0xd2c41083951a8e)) (q (w 0xafc3d640918122 0xa5c191801f0122 0x2463d8805d1cf6 0x62666786551069) (w 0x1b74345817b1691 0x622135c33304c2 0xafe299839505fa 0xc8e14b8cc70f25))) (q (q (w 0xd3430686eb0545 0x7c04882970cea 0xafc5408d7e8547 0x2be20c4ccc50312) (w 0xe540c482bf80b6 0x6c1dc418983b6 0xa8c19c81888697 0x1ee400f83230122)) (q (w 0x37c1ce84708123 0xa8e2208cda8313 0xd661ca8cc51b01 0x6ee26581bb07a5) (w 0xe764aa82c10acd 0x6ea1d6c5dd1999 0x7c0ddc2970cea 0xce440d401f8122)))) (q (q (q (w 0x20d432a89548123 0x10161ca83c981c2 0x1a0c1b8805b0771 0xffc2728cdf0e86) (w 0x2ea44aa8471087e 0x33141ca80e11bbe 0x12ae00f87ba8813 0xd92272c2971992)) (q (w 0xca45f8827307c6 0x28e43d886750996 0x139414b84cb0cea 0xf8c2a687b087c7) (w 0xa5c265867519aa 0x1bac14b43e389ca 0xf8c29ac4e50672 0x176445c852a8a83))) (q (q (w 0x241d38429081e 0x2da45f28309168a 0x26dc56689610ade 0x182433a84cb08ca) (w 0x95a2a6c1d10b56 0x5160e889f3028a 0x50e168814304ad 0x17240a181450a55)) (q (w 0x182433a8b690b8e 0x1eaa0a1c1d10b56 0x11841c6836b11ee 0x50c2f985f50aea) (w 0x16ac0e883230a9a 0x12ac3048cd51472 0xf8c2a087af0532 0x139414b84cb0cea))))) (q (q (q (q (w 0x3c0b28b8a8287 0xe2c5868b6d0702 0x139443b8297090e 0x1a620a2c14303b6) (w 0x1740a2879b151a 0x1760a184e5052e 0x1da0a2c2151471 0x2f240b98b7f0082)) (q (w 0xb7c34c82851102 0x33540a2890b0f62 0x132c255857b0cea 0x4340a184e5052e) (w 0x356a02ec53500ba 0x242c3d782d50c12 0x1eba191c32d064a 0x12ac02e83230946))) (q (q (w 0x324202ec14309ca 0xe142ab41438162 0x162c4b28b968647 0x132c29b83d30aee) (w 0x139446384ab00ba 0x68c191438b852e 0x24ec622800e8647 0xc8c3d786090532)) (q (w 0x231c1c586430c82 0x12ac02e84e50a6e 0xa5c2658c130a82 0x17602e81bb00ba) (w 0x1dea0ddc159164d 0xdcc2a4429782b2 0xe2e6ba82c68647 0x11d21e9c4b70c71)))) (q (q (q (w 0x251a1f1c4450902 0x11345bb44a382b2 0x13962d489c68957 0x36aa29ac01503c9) (w 0x39ac6484541835a 0x130c29345498d0a 0x13dc215454d89da 0x13dc5e085268857)) (q (w 0xfd42f1846a8aaf 0x150452d457f969a 0x164614680c30192 0x15b42b5804b03a9) (w 0xd8c4d089c08b8f 0x176602e87b28b93 0x95c10b460d8006 0x303423b86071aea))) (q (q (w 0x172c2de87b50796 0x183409d813f0282 0x192c11b85250a52 0x4fe31084c50c8e) (w 0x183409f88ab0f69 0x1fc402e87f2827f 0x45c59583ba8283 0x172e2ec87b484af)) (q (w 0x4fc2e584810f65 0x190600187b48b97 0x3a2a321c04b05a1 0x1843c2464789d6) (w 0x172e27685ca8cdb 0x7aa34accab0f69 0x6040328935047e 0x176434a87b28d2f)))))) (q (q (q (q (q (w 0x1a6e1b98af28bb3 0x59a353c4110bad 0x14aa2ecc5d915c2 0x5c44dc46b189e6) (w 0x17e42ba45d98bb2 0x14b436a8d6c8aeb 0x133426281710cf2 0x13bc1e646c9890a)) (q (w 0x131626284cd0d92 0x5c426284f30a51 0x4fa262c679090a 0x11cc1d5413f89d2) (w 0x16cc1d08c388757 0x1b26009811688e7 0x42460a81f10595 0x13c46fa41f18c16))) (q (q (w 0x12c69846d58c06 0xc5c51446eb9422 0x51e0a38ca08de7 0x1bde0d189991265) (w 0xf1237fc1370661 0xcc2b2470d8962 0x1cbe54081170062 0x1ce63f280030fc5)) (q (w 0x20a239dc0030fe5 0xb3a3a1c43f09be 0x20023a4c11701ae 0x26f23b0c00300ba) (w 0x121429647738b16 0x10fc248846a8eef 0x8361eb820c8efb 0x138a3bfc3db1a39)))) (q (q (q (w 0x12b431e4305860a 0x138e1b5854308c6 0x1e165a683910769 0x1e4630f86691321) (w 0x222a3cac3131729 0x105c640479787f2 0x105e0a686030826 0x159a3d4c0c71bd1)) (q (w 0x5320dec1bd0732 0xea423f47c18826 0x198c2fa85ad0f8f 0xea23e5c6030cc2) (w 0x13c43bb47cd880e 0x13c44c447778ce6 0x1f4e26185288fa3 0x160446f47d589d2))) (q (q (w 0x1f660848c288faf 0x11042308a23155d 0x137c5f347db886e 0x30c25e868b087e) (w 0x1cfe39f80c9019a 0x1f7e24280f71151 0x1a2a422c50508fd 0x11aa423c0c50196)) (q (w 0x23a42ac43f1b5e 0x2182047c4f702ca 0x177c237485782e2 0x276c023898688df) (w 0x3a430c29905a6 0x1a0a431c06f00d2 0x14cc6f046838186 0x21b649b89f490cf))))) (q (q (q (q (w 0xd62439cde508b1 0x146a1acc05b00a6 0x139243bc41f0972 0xa423144e58742) (w 0x23421680a488c7 0x220626c847090f7 0x31f2450c28d17f5 0x2cd423d849d081e)) (q (w 0x2bf2454c607088a 0xdc08b48ab80ca 0x19412b48b980a6 0x181c1d0895c917f) (w 0x214c1238d729187 0x20da469c5330aca 0x1f541e648378992 0xd5a3eac975106e))) (q (q (w 0x249246dc227043e 0x14dc3b748ed80a6 0x23d66ed851691e7 0x2a9a47cc30f0a81) (w 0xdf2485c2670666 0x13a4606492587a2 0x24c627e8c7c9253 0x2bc249ac44908b9)) (q (w 0x217428d49378cde 0xb43e5485d896e 0x11ee078847a8f97 0x2cd249fc37f17b1) (w 0x12043ea4945947a 0x19ec4a3c16b0fab 0xcf419f8a66929f 0x15b402588e492bb)))) (q (q (q (w 0xcac48d49618ad6 0x2ec2ff427384e6 0x117422f84a11152 0x2ee29b8607088a) (w 0x288222fc60709c9 0x2c05d44a18b1a 0x2d5c5fc83a88177 0x424305847e89cb)) (q (w 0x16c02986849153 0x246e3058b7c80b7 0x259650886eb074d 0x20c24b4c6711771) (w 0xce44ae4831907e 0x102c2038830907f 0x257638884949063 0x192a4c0ca2b1691))) (q (q (w 0x7c2325c64d0b76 0x9ca0f8cb43053e 0x180c55942738cee 0x63a326c5ad0a02) (w 0xdb448f49838032 0x117e2bb845e923f 0x106c32b83fb0769 0x1a4654498989ba)) (q (w 0xef4019839e931b 0x106c28a49a1876a 0x57443749b989ba 0x184442682f30c6a) (w 0x26fe0658a1882bb 0x17542ed86710b71 0x271e3018af49387 0x5724efc3a51785)))))))) (q (q (q (q (q (q (q (w 0x40c166415d82ae 0xf32166c60b0542 0x8842a549ef8992 0x5760ae85168a97) (w 0x19824fbc15517c1 0xe145414a038c4a 0x285e3388ac2940f 0x307250cc6691671)) (q (w 0x41c1d1488d911a 0x288e031815a8747 0x14cc54d872f1189 0x9c1f48388918b) (w 0x1a0e0648682804f 0x23f22bfc3f30afd 0x22b40e182f30496 0xbf226fc61109be))) (q (q (w 0xbf6238846b0bc6 0x22b61d3840f1645 0xada47ec1270055 0x8de0cf8553046e) (w 0x1a42514c2990a6e 0xb1614c82b3058a 0x1a4629b819f0d25 0x2fc4d882af0d25)) (q (w 0x11242fa800b0a6e 0xe9a005c0bd089a 0x15b416884110206 0x14dc14c800d0ede) (w 0xc0c18082c50c12 0x14dc304800b0bfe 0x3fc4f9400b8532 0x14dc0058237042e)))) (q (q (q (w 0x25042b8400b8532 0x14dc30489a90b2e 0x26d205ec00b0532 0xf2c15b8217089e) (w 0x68c2a983a70b1e 0x10e42a840bf8012 0x231c2c589b70c96 0x1dbc2b6804913e6)) (q (w 0x31cc14c860903a6 0x8de005800f0a6e 0xb4c11889a9001d 0x2002118c00b0532) (w 0x222a157cc870006 0x135c26e831510ba 0x294c19a833b0c72 0x1fcc4058157096e))) (q (q (w 0x1844157879f0ffe 0x2022118c2d70462 0x8c4157c8130006 0xe9c3b740bd817a) (w 0x231c0e8896b0b6e 0x8dc00481a3056e 0x3902118c2990a6e 0x1d2a04dc4db0136)) (q (w 0x26a4348800f020a 0x201c40888190136 0xaec05e8231104e 0x3a04dc00b0532) (w 0x15ac4b581d3017e 0xa6429b86090ada 0x2fe2d380bd8016 0x74c3b7804905a1))))) (q (q (q (q (w 0xa6429b860903a7 0x1492118c00b001e 0x17fc1e684a5093e 0xc042d485bb0b7a) (w 0xe0c15b809b0916 0x28fc0d185550aa6 0x182410b80bf0462 0x2f42ce82990a6e)) (q (w 0x36dc3b7409b9452 0x26c0e885b713e6 0x26e05e82990a6e 0x3c0d18933001d) (w 0x2c14c853703a6 0x38fa04dc6090136 0xf3205ec609074a 0x2fe00783830b52))) (q (q (w 0x18a405f8adb0aa9 0x15ac0e88a29042e 0x2c14c86090ae2 0x2fe29b809b017a) (w 0xe0c1e686291365 0x28a400781a30aaa 0x2f400582990c12 0x26c05f83a10a6e)) (q (w 0xb34007400b8aee 0x67c19682b68137 0x7460cf8c56817f 0x1eaa0e9c10b1345) (w 0xc3cf42318af2 0xb1632087b2846f 0x1532166c75f1aa1 0x21343df42d182ca)))) (q (q (q (w 0x2a42181c4ad0603 0x2b1c1ab863d0482 0xbcc04e432d974e 0x2d9a1d2c639013b) (w 0x32943b9443982d6 0x29ca227c58b1442 0x306c429448b8bce 0x180c3e8449f9376)) (q (w 0x14642588a8a894b 0xb0a2a6cc090a2e 0x24a421845518d5a 0x237c1b883748863) (w 0x259c370820d0d16 0x325c414843f0b42 0xe546ef833d0caa 0x161c1bb83b486e3))) (q (q (w 0x31da1bac72107ee 0x15e610688df07aa 0xdd41fb8e890d09 0x11ac21f84411116) (w 0x256c3af886f08e2 0xdd637086e30dba 0x2f3a235c24b10dd 0x156c00f45978ce2)) (q (w 0xeae02483aa803f 0x30da2dbc4f31b81 0x5c43bb45bd82d2 0x191e31286468c97) (w 0x11ea348c10910d5 0x1404418447b889a 0x105e28384168d27 0x22022e4c67b0b91)))))) (q (q (q (q (q (w 0xdcc43946ad871e 0xd6603283588edf 0x1f723bbc4510fb5 0x1d423e8c7a7019a) (w 0xc4c1b5845706ce 0x15b412685c686cf 0x189466c45c78baa 0x16046be47db8cde)) (q (w 0x9342b647dd8612 0x20c630085f311ce 0x70a435ce630bd1 0x21ce727876d1c4a) (w 0xc5c6be82251199 0x24a610889a69103 0x124630984910c71 0x1d4a309c41f1b71))) (q (q (w 0x151a4a0ca1b00a6 0x40c3e3496b8436 0xb223e3c60b001a 0x1cec3f849a385a6) (w 0x180c2788bda8e77 0x6645c685c6934f 0x26f429b86070346 0x20122e3c5771442)) (q (w 0x26c6407800300ba 0x21ba1fcc3f919b9 0x1ef21fbc3f707ea 0x159a00fc7b3003e) (w 0xee24d9c2450496 0x1f4a492c3bb124a 0xf8429644ed89da 0x6d4419452d8a52)))) (q (q (q (w 0x20ce2af8c6a8fa7 0xf2607083c909b6 0x1982135c33704d5 0x25ba4dac62509fe) (w 0xf724b7c9c90bfa 0x19c457843dd805e 0x111c2618bb0936f 0x27240108c6e888f)) (q (w 0x22d614c88b49377 0x1214078844d1091 0x12cc25d8a8881e3 0x9544cd83cc9093) (w 0x266e4f88b3284ab 0x35f24e4c25f1661 0x11aa50dc5851aba 0x15cc1dd4a2989b6))) (q (q (w 0x1d8c3b286f500b6 0x141432e45738b4a 0x28d60ab8a629467 0xef251cc4ad11bd) (w 0x29721b7c36f15b2 0xa0404f4a3f871e 0xa0637182cc813f 0x1a3a166c41b0a31)) (q (w 0x161c6b44a459562 0x237a52bc75f078a 0x109a1d2c611074a 0x45c0f48511012e) (w 0x70c1cf80390076 0x1bc43b5871b0e5a 0x23dc1f987210e4a 0xdcc0328a4d1b32))))) (q (q (q (q (w 0x3152213cac50c22 0x199a38dc3a109de 0x10de2fa843716d6 0x235a323c6730c8d) (w 0x199a396c21711ce 0x8ea2b4c47f0ad2 0x12b43eb48d7804e 0x29662bf83c48faf)) (q (w 0x159a196c32d0a35 0x232a2b3c23f0486 0xf5431a48cb8c0a 0x21a52dc4b90a2a) (w 0x165c4b240878cee 0x29a64da83cc94bb 0x17521e4c3c9185d 0x13451f4a738b1a))) (q (q (w 0xe3c23880d70252 0x8e611c83ee94f7 0x295a0ecc03f03b1 0x1f0466b43ef9b32) (w 0x104c02247c181ee 0x26564ca8910808b 0x274a4b9c4f512e5 0x1eb24e9c7ad05c2)) (q (w 0x51404349119222 0x1eb20a2c3290996 0xf5c48143298652 0x2a2e2618bba9207) (w 0x79a546c05d0f79 0xd245574a8f8222 0x2a6e30b81c29523 0x2a7629b85771725)))) (q (q (q (w 0x293a4bcc5ab12f1 0x19d4457448b8916 0x2a9e2f78d12915f 0x63436283370d99) (w 0x51a556c0190d9b 0x3ec4ef414798ca 0x225e44b87ac93bf 0x46608f811912dd)) (q (w 0x174a4b7c4fb1405 0x20e4547483b9076 0x330419e80d901ba 0x296c61f4839836a) (w 0x29da501c6111102 0x12b44364a77861e 0x19e0338666951f 0xa34161824510bd))) (q (q (w 0x2abe28188a890bf 0x1872169c2d30f59 0x5ac57b4ab189e2 0x32dc3d64ab38f5a) (w 0x2ae655c87ac9577 0xd7a50fca1f0f59 0xb6c07a874b04fe 0x2b3658987ac8e97)) (q (w 0x24d649a8463001d 0x213256cc4b70f65 0x2b6442647cf8f9e 0xa940b3879c95b7) (w 0x2b8630687b482cf 0xf32572c0c91b11 0x30c5224aef8706 0xc543714a458192))))))) (q (q (q (q (q (q (w 0x424218852695e3 0x2a3c4a5443189e6 0x106c52283c49297 0x145c28c8c090962) (w 0xd601a87ac948b 0xdd247fc8b911fd 0x15ba1bac92b071e 0xd21c7c5a90742)) (q (w 0x13546384a8f819a 0x242e19b890a95f3 0x1a2a57ec63b01a5 0x354c13080e50032) (w 0xa341618ce1055a 0x2c4e2d98bbc9603 0x23e6156831711f1 0x29d201fc03f0ae9))) (q (q (w 0x5844c6457581ee 0x2e145c08b86931b 0xc246244a7582c2 0x290e5218518962b) (w 0x31ba0a5c08b0295 0x212591c45d08c6 0x29605580a5045a 0xb0a116c66d022d)) (q (w 0x30f2336c28d11f2 0x164436e48f98356 0xa3407082c3035a 0x29563788a548b23) (w 0x1cc618b87310c6d 0x164614686f30b21 0x2d4a42cc33310b1 0x31f422d4b27813e)))) (q (q (q (w 0x2ad655a87ac9657 0x1eb2598c0f7178d 0x141c61942b38566 0x1bd43b181c29667) (w 0x22ba59ac41b0a1a 0x31f451048af885e 0x2cfe28289ca9673 0x1392166c4d90599)) (q (w 0x1eb21e5c3cb09f6 0x12c428b429d853a 0x2d0e2f3873089cb 0x1bf2170c2e10f59) (w 0x236c1ab8b5d0436 0x19cc34946fd8622 0x6743d646938c96 0x6460c887ac833b))) (q (q (w 0x1eb2158c2b10f59 0xb3c3d642b5856a 0xc8619087ac859f 0x1eb2193c3270f59) (w 0xae43d642b7856e 0xb7e16f87ac8573 0x1eb20cbc1970f59 0xb5c3d642d585aa)) (q (w 0xa6614c87ac85af 0x1eb214dc29b0f59 0x6643d64325864a 0x67e0cf87ac8333) (w 0xbba0d1c1a30f59 0xa9417542ef854a 0xba615282e885d7 0x692173c2a505cd))))) (q (q (q (q (w 0x276c3d641a5854a 0x262e4c587ac93b7 0x1eb24e7c9cf0f59 0x231c3d64917922e) (w 0x26b64d687ac918f 0x1eb24d4c9a90f59 0x22643d649999332 0x1da63b487ac9133)) (q (w 0x1eb2506ca0d0f59 0x2b7c3d64ae395c6 0x2cbe59787ac95bf 0x1eb24abc9570f59) (w 0x100c3d64b37966e 0x2d1662587ac8807 0x1eb25a4cc230f59 0x196c3d641238246))) (q (q (w 0x279e4f387ac8cb7 0x1eb25a6cd130f59 0x36d43d649ff93fe 0x25ee4bd87ac96a3) (w 0x1eb24d7c9af0f59 0x93c3d640f381e6 0x17c62f887ac849f 0x1eb2050c0a10f59)) (q (w 0x2bdc3d646998d32 0x21fe43f87ac95ef 0x1eb2350c6a10f59 0x1d243d645d18ba2) (w 0x1bde37b87ac8e93 0x6a22e4c5c90f59 0x330c3d641a9854a 0x224644887ac96a7)))) (q (q (q (w 0x1eb2430c8610f59 0xa943e844398872 0x7460e887ac854b 0x1eb23e8cb930f59) (w 0x2c3d640bf817e 0x268e4d187ac8017 0x1eb22e3c5c70f59 0x31bc3d648b5916a)) (q (w 0x26ee4dd87ac96ab 0x1eb20f0c1e10f59 0x26543d649d993b2 0x2a9e55387ac932b) (w 0x1eb208cc1190f59 0x2a743d64145828a 0x1eb659187ac953b 0x49629281250a55))) (q (q (w 0x2c8e1fb83f90775 0x16342ed83df0ab1 0x95633c825487bf 0x1636313829b0bfd) (w 0x17fe24084451655 0x2baa313c9990aa9 0xc345784aeb8c06 0x2cae2828d6c95e3)) (q (w 0x2d5e2a083070d15 0x21346be84910efd 0x30bc4cb847096c7 0x2d9e61687fe932f) (w 0x27624b5c21f12d5 0x13ec32e4b6982c6 0x35f232ec6030c4a 0x5e418b81e5043e)))))) (q (q (q (q (q (w 0x26442fb82b696d7 0x1c925b6c3290cee 0x32408786851812 0x1ce42ec814096ef) (w 0x2df6232876100ba 0x206440885b70fd9 0x16dc0a04b7f900e 0x1f920a0c5d90fe2)) (q (w 0x1edc0a087e31956 0x2df43de414196fe 0x254c3cc4b7d8282 0xb142ec84c50f86) (w 0x84c48247c388a2 0x1e843c482db04e2 0x4240f4806500c6 0x1f9c3e4832b0c16))) (q (q (w 0x9c600187c31016 0x241413b831d06bd 0xcac305810905b2 0xd923c4c80b0fce) (w 0x19e43a6832b050a 0xc13887890bb2 0x20a138cb7d0f7a 0x335c00783871876)) (q (w 0x10c0f681f3099a 0x264460a82cb1c62 0xa7c17f813b026e 0x53430582170c46) (w 0x7c427981090292 0x20ec45940838e76 0x3054165893d03ea 0x164c0ed87e10c16)))) (q (q (q (w 0x11fc2098cd68277 0x164c09d85fd1a1e 0x182c32881f10106 0x1cec08484f3029a) (w 0x1ef43fa878f0fc2 0x594352408388a2 0x182c3fa8b510106 0x1f84228873b0212)) (q (w 0x12143e084308107 0x1e6c3c181650fbe 0x1f140f4806500c6 0x182c3fa84f30106) (w 0x1f8422887bd0e76 0x9041228b7d04e2 0x20e11e833b067e 0x2a9a09dc00b0069))) (q (q (w 0x39420a4c91b01fa 0xf8442b41ed82f2 0x161a0f8c4f10c96 0x18e45ae81f387b6) (w 0x28b444541f58626 0xbfe182899e84e3 0xad21c3c05103d5 0x112458543e18516)) (q (w 0x33c36688cc8863 0xc4c1b38c488c47 0x36c40c081f286cf 0x17220f9c20b1b16) (w 0x6d43dd45c982d6 0x1d3602e87b48c97 0x1562024c0490c85 0x2142321c58f033e))))) (q (q (q (q (w 0x38467688eb1066 0x2b9a3c4c0c909b6 0x8e405347c18bda 0x1f0e5608a0c8473) (w 0x2efa3e2c4b10de9 0x18441ba47c98cde 0x11b407083408fbf 0x22f4439843f0e16)) (q (w 0x11b6019868e8683 0x9c2131caf104c5 0x12e4258821f066a 0x2d740ab833b06ae) (w 0x87e3088313109a 0x11aa138c4d709c9 0x1d5c3ae86891632 0x296c17982270b0e))) (q (q (w 0x18441e984b711be 0x222c3a78a948e17 0x20ee1fa8a569067 0xed2428c4851235) (w 0x11fa42bc36d083e 0x21ce305844d0206 0xc4c1468c5f0c45 0x63436587548c47)) (q (w 0x177c1e0891f0ea2 0x33c189853b07a6 0x22ce2f08c5e8eab 0x1d5618983d30eaa) (w 0xc4c3a884991891 0x89c2a54499896e 0x177459a89a08a97 0x1bd434d85450e32)))) (q (q (q (w 0x1d6a482c4b51526 0x15141c985890f52 0x262420d85dd076a 0x36522a2c4b5120a) (w 0x1ca454080cb108e 0x541cf8b748b13 0x1b2c38c8b590002 0xc8c21d83c50dea)) (q (w 0xfcc5ba43238bc6 0x9cc1b2439f877a 0xb1238cc32907e7 0x34440b34729898a) (w 0x1a52394c72902cf 0x193a394c72900ba 0x10e2114c4cd0452 0xf3221cc72905c2))) (q (q (w 0x172c1948229043a 0x5442798baf0cf2 0x1e743d58065022e 0x5440b9822c843b) (w 0x10e43ce821d0d32 0x35ba0b9c72916ce 0x5ac34c87ab1c2e 0x19e421c879d0652)) (q (w 0x15040f4421d8e52 0xd94043825905e2 0x200c10e818302fa 0x1eac03280d90e32) (w 0x5cc0b583290d32 0x19e439484390f3a 0x19e40b58144810f 0x952043c0870e52))))))))) (q (q (q (q (q (q (q (q (w 0x4fc394832902d6 0x25d41e641458cf2 0x133433c813f02d6 0x5ac34c4145828a) (w 0x2d5c37041738e52 0x1ee40be876e843b 0x285419f833d043a 0x9640ee843d0f7e)) (q (w 0xca433c86d506ca 0x21c0b987ab0e52 0xfcc0a2851f095a 0x19e419481450a3e) (w 0x5ac11441458e52 0x188419483cd09e6 0x19e439481450806 0x13bc0b5877082e7))) (q (q (w 0x87645587ba83bb 0x19040b9814503b9 0x2c40dc4087810e 0x264a002c28d000a) (w 0x9ac16081458882 0x118c45b8aa682e7 0x11fa0dcc1e11762 0x2572090c4750242)) (q (w 0xff20eec7251512 0x8a61fb859f09c2 0x1eaa116c92f0c71 0x115c56340a18142) (w 0xed4009846c84ab 0xcc672426b877a 0xce1de83b50026 0x37606c80dd0cfd)))) (q (q (q (w 0xbc619f888118a5 0x228a1f9cb2d0fc5 0x2b643de42e585ca 0xf345778b7887fb) (w 0x26a40d188fc8807 0x110601c8a088873 0x2cc2236c1611865 0x172e17084cd8906)) (q (w 0x127443f832909a1 0x5c4020803d1736 0xb8407d8b8b025e 0x224c4ee83e50906) (w 0x3ee10387aa807b 0xb843db84851661 0x6643d542078f6a 0x13461708b30893b))) (q (q (w 0x262c1848ad90601 0x9643e7467985c2 0x120c17087bf15b2 0x274a268c16309a2) (w 0x81c3da84d102c6 0x89450a854089a3 0x2b6431c863d0c2a 0x2bc2e58b530612)) (q (w 0x274c33c45cb82ee 0x19e60b1802313ba 0x11fc18485050601 0xb843508b5516a6) (w 0xf40208ad901ee 0x3a01ec67900f2 0x19e401e80690b96 0x13440f581e902ee))))) (q (q (q (q (w 0x1eac02682070f6a 0xc0614e82b4807b 0x1ed401e8a1f0f5d 0x13460b18d5e807b) (w 0xf63da82e1007a 0x1ef4170867716d1 0x19dc4ec403d807a 0x19c41708bc48b97)) (q (w 0x23c44044679807a 0x1a6642689131042 0x15f434c83090571 0x2b6433c82e105ca) (w 0x81c285803d0246 0x1a641848c8c85cb 0x66434ccad905c2 0x142c091828505ca))) (q (q (w 0x666103803d0cf2 0xf40cc85d10f79 0x48c14286988333 0x1ef417088990a16) (w 0x1b41038679001e 0x172c01e819900e6 0x2d3201ec2e102c6 0x139c28b419981fa)) (q (w 0xa6c59242078c26 0xb9617082b3191a 0x29d22e5cc2d0079 0xc59745d185c2) (w 0xb842e88487012a 0x2e2c03c4095807a 0xb8467784871376 0x25403cc2c502e2)))) (q (q (q (w 0x1e204ac03d08ca 0x265203cc03d08ca 0x148428e814d023e 0x5c41708a750116) (w 0x25403c82e51222 0x196c4dd8cca80f3 0xb141708cef090e 0x1e603c803d08ca)) (q (w 0xb9419082e116e1 0x48c56d409582c6 0xca43de80790612 0x29ec45e411f85ca) (w 0x244411e8d2510de 0x2e4425c84b10f5e 0x1ef4170811f0f56 0xb9404a835d0652))) (q (q (w 0x1efa08fc03d09b6 0x47c04a835d13a6 0xfdc668409585ca 0x2543db411f89c2) (w 0x26ac634407980f2 0x183c4ed860501ae 0x213448986390f7e 0x46c49a40958532)) (q (w 0x1efc52889d310c2 0x25425687bb1b0e 0xc2401e834d0f6e 0x78415d83290f7a) (w 0xb942e5891112fa 0xf603c829905c2 0x1e401e817115ed 0x1b603687aa807b)))))) (q (q (q (q (q (w 0x25a203cc2030f55 0x25628084730be6 0x18b208dc505142d 0x6ac6a2412388a6) (w 0x3842b5856d071a 0x80e1c688f883c3 0x18042d387c103c1 0xb9616d8d6a85c3)) (q (w 0xc8630f86031465 0xd5c19a825f0dc5 0x8ea1aec33b1ac2 0x1214349423b84fe) (w 0x50e00c814288a7 0x2e72280c9cf1609 0x147614c82b31252 0x283a290c9cf0f25))) (q (q (w 0x13e40a68b510116 0xa6415d820f1c06 0x1484302865102a2 0x22e29081570f6e) (w 0x13e4302866f13ad 0xf3409e822a8ad7 0x84c16284c90986 0x8544b6814a8457)) (q (w 0x52c115856a8297 0x1ddc4c9414b89f2 0x52c16289e70f56 0x3fc3da800f0022) (w 0x83c3dd8109020a 0x55c04580d70f6e 0x3804045c1510a42 0x8ae58287b68297)))) (q (q (q (w 0xbea0a5c9cf0296 0xb1217dcb4902ee 0xb5c2008487090a 0xbec3d544c98f6e) (w 0x1340ac82bb04da 0x3d426481510252 0xd4c4a9426d85ae 0x22540d587ab0f26)) (q (w 0x4161368105058e 0x147435081771add 0xbee315834d03b6 0x132607f89e7001d) (w 0x21fc00780c10661 0xb3c2f789e7122e 0x21fa060c2990992 0xb3c16381d71252))) (q (q (w 0x2c2412c82fa8993 0x1a843b48233086a 0x3fc00789a90a3a 0x3043d582990992) (w 0x79207fc34d0c56 0x6ac15a817706a6 0x3043d580ff186a 0x8ac1a682990c56)) (q (w 0x306107810504da 0x2b843058109059d 0x9b43c980c10f7a 0xcd462c8d6e8183) (w 0x213419d84bb06a6 0xbfa07fc3511afa 0xd44707899f15ba 0x3fc2998ac51c22))))) (q (q (q (q (w 0x1ee207fc4650c22 0x3fc3dd800b084e 0x1eac23285b70f66 0x1efc1158b0505aa) (w 0x3fe13680c10296 0xcd43ef83511af9 0xd445b1410588d6 0x1941b7810509c2)) (q (w 0xb543d58003160a 0x1eec00587b91c22 0x9b406080ff0f6a 0x4160a587bf0c22) (w 0x8ce2c1890315e5 0x1b7450282a30d09 0xcec1a9833512b6 0x18446cf8e110466))) (q (q (w 0xd443be884c85f7 0xe542bc822903ba 0x1ed4001810505f6 0x2c1416a87ab01fe) (w 0x3040a587bf02a6 0x335c12e40c184da 0x2b8408484f30b7a 0x8ac10780c10f7a)) (q (w 0x306136879304da 0x19a457483eb10f1 0x292207fc6050c62 0x17439c41058c3e) (w 0x1d4c1e2414b8fca 0x1244272420f9b2e 0x28b41388abe84db 0xbee5f7846084e3)))) (q (q (q (w 0xbfe30180f71089 0x26d21f5c03d0f25 0xc00f44278c0a 0x1326301896e803f) (w 0xf2a08cc11d0231 0x5a4215411d8c06 0x7c624281f082d3 0x1f1a1e5c2991345)) (q (w 0x58c3a5442b889a 0x14763378ab089cb 0x15a2290c603167d 0x12dc42445698c02) (w 0x10de2f784368ad7 0x3042114c39b0451 0x14cc397439b82fe 0x137e1e184de8b7b))) (q (q (w 0x1eaa13bc2770f55 0x9ec3d5427984f2 0x64e0c987aa84f7 0x1eaa0c8c1910f55) (w 0xa143d542838506 0x15f62be87aa850b 0x1eaa2bdc57b0f55 0xb7c3d542d985b2)) (q (w 0xa1e14387aa85bf 0x1eaa137c26f0f55 0x1cc3d5407580ea 0x1c603887aa80e7) (w 0x1eaa035c06b0f55 0xb743d54197832e 0xb5616a87aa85bb 0x1eaa0e2c1c50f55))))))) (q (q (q (q (q (q (w 0x7243d541c7838e 0x73e0e787aa8393 0x1eaa0e6c1cd0f55 0x66c3d54195832a) (w 0x7e60fc87aa8337 0x1eaa0e5c1cb0f55 0x7fc3d540e781ce 0x7f60fe87aa83ff)) (q (w 0x1eaa102c2050f55 0x76c0ea42018402 0x75e0ed81d683ab 0x6920d3c1db034d) (w 0x76c17641a583b6 0x1ee0ed807a85db 0xbaa177c1db05dd 0x76c17342eb83b6))) (q (q (w 0xc5c0f68d7c83b7 0xb9e2828aea83db 0x8122e5c49d0aa9 0x7342b845d1850a) (w 0x17be5428c908ae3 0x18c614c82d70565 0xca32dc57d0b95 0x60c05a80d100be)) (q (w 0xdcc3b78d9911e2 0x312202fcac5096e 0xdcc25b876f0556 0x15c63048570816b) (w 0x34cc6c580371b25 0x1940c089390d2e 0x79c4678d4a806f 0x1244196467983d6)))) (q (q (q (w 0x145c196c51b07ea 0x10fc6fc876c8d27 0x33141ca8293093e 0xcf41fd8340893f) (w 0x28a464388eb14b6 0xd0630884db0672 0x19c43a481511575 0x207a1fdc60505a6)) (q (w 0x324615469992c6 0x26a350c03b072a 0x174204dc02103f2 0xb7469c41f985b2) (w 0xa6455e45d18c16 0x1c663f6810d05de 0x1fc13c80710159 0x1fe2be85d480e3))) (q (q (w 0x238213cc2df06c1 0x9bc10b472f88aa 0x12dc3a8474984f6 0x73416c89868e97) (w 0x2ea42ae892c8ed3 0x1ac23b8c5e301c2 0x33ba358c50b0da6 0x3bc734477780e6)) (q (w 0x11940d489b08f3b 0x1eae0e689768353 0x1f1e098806d001d 0x362c3efc0190319) (w 0x7f2422c6c30db2 0x42c16341938326 0x2f441c541fd8396 0xe2e30584451736))))) (q (q (q (q (w 0x7a2424c3131295 0x3f41c5405180a2 0x24a40eb82c88717 0xb5c14c863116f6) (w 0x29f243cc03d0c0a 0x225639a887f8b3a 0x226607c81cb1c6d 0x220c338828510e9)) (q (w 0x66e0cd893290eb 0x532451c2310a6e 0x2772467c477008a 0x65c15c48eb870a) (w 0x1d863b0881891f3 0xa7c16381c5042d 0x9ec07d48fd90ca 0x246e1e88a88920b))) (q (q (w 0x247e1ca83710739 0x64a494c49d1691 0x1cb4007827700e6 0x7342fd85fd0542) (w 0x64e44187691132 0x7ea388c71106f9 0x8542fb85fb115a 0x1da444c81cd0422)) (q (w 0x3a0c9c6010326 0xaf40b941fb8602 0x170c2e7865e82e7 0x6ac54f85548423) (w 0xaf669885370aee 0x23ca2e1c3db16c1 0x28a2e7c1cd0462 0x331402d40a380d6)))) (q (q (q (w 0x21bc6f087968e5b 0x1da6299896710a6 0x151e2c281870a8d 0x205a0c4c4db0311) (w 0x1e5e40d87f50236 0x11fa353c4070d4d 0x180c4474415882a 0x24440e283ca90a7)) (q (w 0x41459d88c68797 0x214c3d841058c3e 0x123c23b461f8f22 0x2e7a3c8c3a915d6) (w 0x14cc34d88a50f0a 0x223e2d3832090a7 0x222244cc65d0799 0x15dc2c58919089e))) (q (q (w 0x1a9c20a48f384e6 0x15ec0e481ee882b 0x1926194864883df 0x1f8a353c4ef13d5) (w 0x17663f880870bb2 0x15662be849d0ab1 0x180c27889a7180d 0xeec2bf849e8fe3)) (q (w 0xe541ac8b41057e 0x15dc3ba42bf8a66 0x24dc117883086b3 0xf94295422f8b4e) (w 0x13240f883cc87cb 0x6841c189d483e3 0x114c0f841a18b32 0x198c20887f083e3)))))) (q (q (q (q (q (w 0x13c4222848107c6 0x114e4418c848707 0x132626184eb0a55 0xa144db89511775) (w 0x13ae2d387db0af6 0xf9a2ccc48717ed 0x684007810b0092 0x14742ca89c31802)) (q (w 0x2eb421585f50bee 0x10bc30284f112be 0xf9e32387c9079a 0x166441b8a8b0a51) (w 0x1f1a215c48702e2 0x5c43ce82db0eee 0x3245d1451d890e 0x19aa294c829087e))) (q (q (w 0x121c215883709da 0x163c4de442b82e2 0x73c03b4599832a 0x196c07d81ff0046) (w 0x1de2bd8537093a 0x3a0e7c1950aa5 0x1e42323c06d00e6 0x11dc2fe84110092)) (q (w 0x18142828479183a 0x72c08588b48cd7 0x1d54406410b85aa 0x1dd600184b70932) (w 0xb5459b47918ffe 0x31c22b826a8f3b 0x126425b86228f8f 0x11d23f8c7bd0c47)))) (q (q (q (w 0x198c2fa8be916be 0x3ea45ac6030cc2 0x15f424e828700ea 0x214a48cc7e90f02) (w 0x2c846874853944a 0x19a4518886509a6 0xb7407e88fd0b26 0x1fa22c9c2c50f5e)) (q (w 0xfcc3f687550932 0xc4c25b86928eab 0x164c497c7bd0d27 0x52c4d680fe8b27) (w 0x3fe07386690d56 0x39c48c80a10f71 0x12dc07381f713fe 0x12dc28b832d0612))) (q (q (w 0x3fe2c980ff0f7a 0x4c22c9c9ff1231 0x52c3c382dd00ea 0x5640a886ab0912) (w 0x634362875a8263 0xf046248d51031b 0x1d2c24c84b7019e 0x23f410c87bd0626)) (q (w 0x1ef2244c2dd01fa 0x12263aa84890eea 0x1ef407385010b25 0x3fc0ac81310912) (w 0x15f405440ff8006 0xdcc42940a98cd2 0x1aac407880d0c26 0x2a6001862b0152))))) (q (q (q (q (w 0x27fc52b83370dc5 0x146c28b8ac707ea 0x1ef425b885d174e 0x3fc054892f01ce) (w 0x4c635582c48153 0x3fe09887f101fd 0x189c15c836b1629 0x357a244c57d093a)) (q (w 0x39c244878b00ea 0x16041b585588913 0x39c4ff84888a03 0x4c407f87bd0f6a) (w 0xc054815102b2 0x1414641866a8153 0xa9207fc6030212 0x188c3d342a58d26))) (q (q (w 0x1ef2152c2a502ae 0xa943aa80ff0f22 0x4c40548003091e 0xa963ce87ec81ff) (w 0x365c6b485010fd1 0x217400184e71b32 0x12dc28d851707ea 0x1e62244c6510f3a)) (q (w 0x12242c9c1570182 0x14043d142a5854a 0x139c6cc8d971ad2 0xfbc10344898006) (w 0x217400184891282 0x146c28b83f5174e 0x16ec53e43ef896e 0x156432185f30a42)))) (q (q (q (w 0x12262be85050b96 0xa943de822b07dd 0x366440642a58ca2 0x1ce410383090142) (w 0x12dc1f783f5065a 0x1ef40ab8a53146a 0x4c407f82a50f3e 0x28605486510006)) (q (w 0x2904054c4931b85 0x2843d940ff851a 0xd5c4b582608143 0x4c61e2872115e2) (w 0x1b9c37a88411089 0x1bf4136824104ce 0x81e0ab831311d2 0x217a050c0a10f61))) (q (q (w 0xccc13086cd1b22 0x1eda152c8a10dfa 0x1b543de40a18142 0x124e05082c507df) (w 0x4ba280c2dd1a99 0x12143d7889d01fa 0x3012097c0f10c8e 0x1eec06382a502a2)) (q (w 0x3c42428647025e 0x124c05082c5019e 0x191c2428c04825f 0x4bc39d80f108fa) (w 0xd0a097c6a50142 0x39c56b42a594da 0x2821a1c0a1025e 0x6340fa43ef87de)))))))) (q (q (q (q (q (q (q (w 0x7d624288b4831b 0x11f633787c914d1 0x300a249c6ab0f79 0x12741ef83cd0852) (w 0x12221efc66f0afa 0x64413d858f11ae 0x234c1cc89be8b77 0x14cc34d87850c66)) (q (w 0xd0c3c945cb958a 0x22942c4877a8687 0x1ee42568373156e 0x26d430783df0c72) (w 0x9ec3dd866f0cc2 0x4bc33785210432 0xfbc30180a109e2 0xdcc2e543df8686))) (q (q (w 0x14842dd87bb0f72 0xf7c1848315061a 0x28433786510686 0x1ecc16283ef025e) (w 0x4be0e0839c8143 0x1ee2050c0a10f61 0x2820e0c7bd0c3e 0x141445a434390ea)) (q (w 0x19c41a1848f07bf 0x32b431c43438142 0xb7c4e243ef8612 0xd0c33981f10d4a) (w 0x17d423a40a18142 0x190405087b283e3 0x11ec00740a18f66 0x18540c68d8a8687)))) (q (q (q (w 0x328c12080c91416 0x11d618981570dfa 0x11ee37e850f18bd 0x99a290c5830ea1) (w 0x11ec0a342678dca 0x228400c828d155a 0x160e0c8890488f7 0xada0a4c4f10291)) (q (w 0xc242c085530bf6 0x1c7409189148b13 0x113e2278c188247 0x15ec3de83670f6d) (w 0x1742227c0a1089e 0xc822ddc1cd107a 0x2842d387bd0cd2 0x24041f989148643))) (q (q (w 0x48a1f9c62b0fce 0x2284311881506e6 0x1e4a091c313051a 0xc4c09183f30b76) (w 0x15ec2d3844f0642 0x20f43ec43218142 0x334190444f839a 0x29f42cc88e68643)) (q (w 0x194429b81ef152e 0x16ee05085a70c02 0x19443fd86e9111d 0x1fd42dd87f7016a) (w 0x1ef2190c0a10642 0x172e05085bb98ea 0x30d21b3c57b06cd 0x15ec0e6883d05ba))))) (q (q (q (q (w 0xfcc11b85d18b4e 0xc4c05080cd06ce 0x1edc1b381230b96 0x1cec19080a10b96) (w 0x11cc6b841238642 0x13c45dc85f3045e 0x190411bc7db0cde 0x48e050857b0246)) (q (w 0x4b409980ed0c8d 0x197404a83cc81db 0x25a204ac5a70ce2 0x18d428a860f09a6) (w 0x10642c087bd096e 0x1edc4db85d318ea 0xa1433885a70af6 0x13aa190c1230142))) (q (q (w 0x28409183210ce6 0x16041b5882e8247 0x14dc24e85530aaa 0x19a408288988643) (w 0x8c419043678c9a 0xc6436286fa8643 0x11ce3008b1687e7 0x18042d383670f79)) (q (w 0x7bc2f9813886cf 0xc2419641398c02 0x1d414b85170572 0x4e410b81910b06) (w 0x15ec073850510b6 0xcb630085a7096e 0x10f4191841b0065 0x1e8c1b98ac511e2)))) (q (q (q (w 0x239c38b4033896e 0x16042ea827b04de 0x134c1fa84e71ad2 0x28d428b885d0832) (w 0x15ec2d3865102ae 0xcb40194323896e 0x12dc19084650ab6 0x1ec41b384650646)) (q (w 0x812019c0a10246 0x48e2bd826f0392 0xce32080330f6d 0x14dc00581e10fcd) (w 0x15ec4a88094840b 0x25614286710b4e 0xce32080a10066 0x2842bd82370589))) (q (q (w 0x1a7a019c7b30066 0x1400c80d310b2 0x64a190c1870143 0x1a12191c1cd05ca) (w 0x2bf2196c6d10c76 0x113a1b3c6a30da2 0x238a21ec57b0b4e 0x216c4e884730e92)) (q (w 0x15ec2d3860109f2 0x3072227c66f0fb6 0x6dc183447391f6 0xe3463f866089d7) (w 0x180c6608eab01ae 0x17d41c688948aab 0x11de301847908ee 0x11da23cca2b1411)))))) (q (q (q (q (q (w 0x9440eb447781ae 0xab422b8e5e8b97 0x188e30a83d28c3f 0x17f42b44627861e) (w 0x76c56b4569858e 0x4242fb85688c67 0x21fc6854569963e 0x16362c682168c77)) (q (w 0x34ea321c05503cd 0x18a232ec82300ca 0x11dc31d46298536 0x11dc1c681f088ef) (w 0x5220f8c6031d56 0xe41074149890a 0xdcc08b8b75073e 0x3ac423420f80ca))) (q (q (w 0x6d44a98d0306a6 0x444360822288ef 0x172a06ec34901ba 0x14d40f440438086) (w 0x1ed229ac2c102f6 0x19fa2e5c0030926 0x282c3ab8245060e 0x9543a581791aa2)) (q (w 0x244c22c83c10932 0xc4c25b80cf018e 0x1edc2e580330ca2 0x20457784388c77) (w 0x17f4226800f079a 0x22417f8b2b0896 0x11b40b0814d008a 0xbfe07b81f70f02)))) (q (q (q (w 0x37845058315097d 0x1fac17f87e90a66 0x171a17fc651121e 0x17c31a87e90b02) (w 0xbfc2d387170c1e 0x12dc0198ac70f32 0x38d217fc651121e 0x282c52b82450d96)) (q (w 0x14ec18a885d07ea 0x55c0658a6314a6 0x12dc5638a8f1946 0x7a41d98a248873) (w 0x282c1fa824509ce 0x146c5d3885d0a2e 0x2b1c21c82ff0182 0x119425b80330ca2))) (q (q (w 0x1e7a17fc5cb0c76 0x19440018439139e 0x172c17f80330e72 0xa9217fc7b70c76) (w 0xf042ee81791bc2 0xaac0f243f58c72 0x189c1fa83171402 0xfd625b80c7019e)) (q (w 0x10e63f0803d0f31 0x19c455c89231575 0x1eec08d87b08897 0xcc32882ff07ea) (w 0x1640c7411b8b96 0x7940f48b5b0442 0x25ec3fc853b0356 0x32e454b813b006a))))) (q (q (q (q (w 0x19443d7844b135e 0x46c30184650066 0x19441a287030d86 0x19042e584b705fe) (w 0x5e461840598f6e 0x33040da802f03ca 0x46e14680cf1a76 0x46c2dd86ab1045)) (q (w 0x150208dc0590066 0x41452542ff818e 0x180c3348a310c9a 0x46e08d81058f7a) (w 0x1d2c62486f30501 0xfd6189828d0932 0x3172226c85919d5 0x79400a844d062a))) (q (q (w 0x3122226cd3b036a 0x146a25fc4b71c26 0x16ee42e85171076 0x1b8c3ab84bf06a2) (w 0x12dc19b833310b2 0x183c6f187ba8c77 0x12dc226863b0a12 0xccc19b811b07ea)) (q (w 0xfd402f803300b2 0x16419983370236 0xc5431d444d8066 0x113401a8ca30a76) (w 0xcdc08d83f508ca 0x190401980590666 0xc0e087b48237 0x236417982fe8383)))) (q (q (q (w 0x33c08d81c119d2 0xd1a0e0c03300b2 0x31c0d9868b0e12 0x82c104817903ca) (w 0x16401980cf0382 0x1ed4082811b0ca2 0x33407441c18006 0x7a406380cf005e)) (q (w 0x31c3798541125a 0x3a6067828d0c4e 0x1a2436589831d35 0x12fc30a87570ebe) (w 0x63a17fc4b70c72 0xbcc41581e507e6 0x3a6c53742ff85fe 0x312431e86150a86))) (q (q (w 0xb0a18ac4b70c72 0x34214ac2950162 0x20ac14a831917fa 0x14ec01a831505e6) (w 0x34650a80e905fe 0xecc031815b0a35 0x1c2435f8847052b 0x7940f581b3068e)) (q (w 0x12dc624863d044a 0xa52112c2090416 0xbe438480c50d7e 0x7ac41781b3068e) (w 0x894110822703ca 0x82410584b7142a 0x194423280e901a2 0x70408d80590066))))))) (q (q (q (q (q (q (w 0x12ec5b040598c82 0x1eda068c6390c6e 0x6ac614405980b2 0x17dc0d08ac112a6) (w 0x6ac38c82c88237 0x208c3d3811b0d32 0x16742d38851079a 0x198c2fa85f70c4a)) (q (w 0x13c433087ed0c3a 0xcc33786030daa 0x46e1a680590f92 0xc08d86df0fc9) (w 0x252431c411b80b2 0x2adc46041a186ae 0x161c31a84ad024a 0xac40c786cb0ebe))) (q (q (w 0x7940f48177002a 0xc4c1868a0b048a 0xcc32881a10612 0xf3c30785f70236) (w 0x198431283cd085e 0x1f2433784f10c06 0x258c3dd401580b2 0x6841868a0b048a)) (q (w 0x169c1e68015085e 0x198c30786250b3a 0x194430184f10cc2 0x46c02c87c90cde) (w 0x9fc1f340158c82 0x19bc01987ed0ff6 0x1d5c38083448237 0x4961e786370b0e)))) (q (q (q (w 0x2754013c0270475 0x7062ca87e90fc2 0x70442880650f25 0x9140f281e902ee) (w 0x49418482f3054a 0xf3430785f50ca2 0x46c3e486610c4a 0x13c44e586630b4e)) (q (w 0x1ed436a866f0c06 0xcc02c80150006 0x176c13f87b08237 0x14ec2ca842f1802) (w 0xf34019811b024b 0x169c3e486610c4a 0x180c27889cb0cc6 0x5400187b50cde))) (q (q (w 0x67c3dc401580b2 0x149424282ed0562 0xf3c5b08635095a 0xc2418980b9085e) (w 0x10bc1a682bb0342 0x183c31283cd0f7a 0x19842ce85a70bee 0x1b5427889cb0cc6)) (q (w 0xcc3e4866f0c06 0x2e619983370f6a 0x12140a88a1d0f25 0x161c292852b0ebe) (w 0xf3c31c8637095a 0x169c0fa411b885e 0x68633784f10cc6 0xbb42aa819f0561))))) (q (q (q (q (w 0x70615d87f90fee 0x30040e8819f004d 0xd8417580278b2a 0x6840e0827f0bb6) (w 0xcc15d811b0612 0x169c30785f70be6 0xf342ca842f0cc6 0x272c3e486610c4a)) (q (w 0xc3da84f10c06 0x494019411b8cde 0xf3433185a71396 0x13c430186610c4a) (w 0x1f2433780030f6a 0x1b543de811b8236 0xc00a80b90f6a 0x13c44e5401580b2))) (q (q (w 0xb1405cc66f0c06 0x5602c80150432 0x19443748a2f0f79 0x146028884680b3) (w 0xd41e680270fa1 0x1e942d685f30c4a 0xfbc01e86630cc2 0xcc3fc8671138e)) (q (w 0x15439b40278c06 0x68614686f2824b 0x70631c82270c69 0x9e3da8717004d) (w 0x1ec413f83e70f5d 0x198c2d380b90066 0x1e8a05cc4f10cde 0x2b1c14041d1807a)))) (q (q (q (w 0xc4c25b874b1892 0x78c1c883b883cb 0x9546c583db13f6 0x383c12f8a65158e) (w 0x177467a41e38626 0x78c36e80d10f52 0x78e189825f04b6 0x96c29d81e50f6d)) (q (w 0xcc00a849304be 0xd542dd4105820a 0x1a243718757097e 0x1edc0f2c4b7158e) (w 0xcc29d825b04be 0x79a082c105002a 0x1ea43dd8a01009e 0x1d5c25f80cf0556))) (q (q (w 0x31c36e86891552 0xcc53b80150886 0x374c3dd404f896e 0x79a0f5c4b70c72) (w 0x178c22c82ab075e 0x8fc25b85630ace 0x90c0f587bb0486 0xcc00a804f047e)) (q (w 0x1ebc22587b0809f 0x16425b853b009e 0x17a082c7b7020a 0xc54781e50932) (w 0x1edc0f5c25f04b6 0x41400a80330b96 0x14cc39785e883eb 0xf0431782a70f76)))))) (q (q (q (w 0xcc027818113f2 0x112c4d7404f896e 0xd421c84b70ca2 0xc019804f0413) (w 0x4140fa80590f6e 0x207a027c0030f6a 0x29ba02cc8231976 0x110c313824107ea)) (q (w 0x2a3c02f4105896e 0xc12d81e50a76 0x41402fc4b70886 0x7d63288033002a) (w 0x9045378a710c45 0x19440fa84b70886 0x13c2e587b7002a 0x79429d81ea809f))) (q (q (w 0xf320f2c25b04be 0x29ca0f5c6250942 0x13ec28a83cd0832 0x163c63141f589a6) (w 0x189447381eb079a 0x7d43d785b50e2e 0x169c25b857708be 0x1ed400a8259009e)) (w 0xf5c0030b96 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,30830006724629745713348627),(3,220453289377796),(5,127008962437172),(10,140201960316976),(11,31133049948863736154619920),(15,8322342999),(19,347129557137445367723693614551829970419764),(25,17114497064),(26,8412152194057900466201),(27,309515537153829871254816047108),(30,12953264180),(31,74357719596926305678991495),(33,126455045546025),(34,15436669071),(36,1107994922022486151),(39,1148544363850793045),(40,14942245532064094142489),(44,76170813164884432853049385),(45,218254735982601),(46,16980287575),(47,37782510914149167307038761),(51,77078097870500594793889958),(53,79723788034088),(54,84121834545192),(56,7674624745369370665000),(57,84121834528808),(58,84122371432488),(59,571997515942213160755727335464),(60,8560118003803140194344),(61,684622468900487209),(62,10805051408),(63,8781713154505847472168),(65,69827310649391),(67,139103321989175),(69,9408875406115842981921),(71,123708950913159),(72,1144037457097400375),(73,67102983830884593691656326),(74,1148544913002471464),(76,29017724957491957525307436),(77,64986515060305552884154408),(78,490927547849539630),(79,12483698833),(80,2069013773146144276429607014801432),(81,6493974569610130808872),(82,62871669612198455084646532),(84,53882311630898),(89,35736879661073),(90,563005485268770869),(91,1044961022799651021),(92,9408852905719757275190),(93,69823915677937673894011027),(94,8560329705974398378119),(95,1139536611752910900),(96,100609676443681),(104,309521885748574968614087933996),(110,30225174866423560580309015),(115,101715093651496),(116,309514329445693540368763977769),(117,247720521641435143),(118,972878685320454184),(120,1148541614467260563),(121,1148539962784055348),(125,8560118009300698333224),(127,307038751856827609554493038645),(130,311998672410829972944395313193),(133,968374534258720808),(137,139100905013300),(140,7859002109165579575348),(141,631417429934879747029441372204),(142,1148544363515281623),(143,66498778963805882869735494),(144,74357129229057803179991193),(145,1040432680737505320),(146,27203967239140393892331529),(151,77380661308180405898756151),(152,20771236200172730741745051834108985376),(156,1148544913472086056),(157,69822218027972258880102425),(159,9445872500154771898583),(160,4575224923128834031670),(161,378322711275036678),(162,56630687481875),(163,28412966872745219692101636),(164,9408852905717811847220),(165,139102583701558),(174,38388006895683750760710169),(179,14228324405),(180,1013430876934627473),(182,9445602261084499288209),(185,31133049881309742012620804),(189,1787976884513071108),(196,4685936918815997894663),(197,9445881440274957656089),(198,2535603288051588241590765597532164),(200,95118829191208),(201,77077544360071099111907368),(202,125905692565544),(203,90718635196456),(204,1108003718115303476),(205,8560320698775009009704),(206,95118829854772),(207,125905692565556),(208,562980193548214313),(209,125905155432500),(210,774709854475821097),(211,1026915284114505769),(212,1139494275454263349),(220,68010194893609953062494260),(221,53332622712849),(222,60480052191239),(224,68727664771117),(225,13503588686185123004494),(226,100617059360808),(227,96218475716648),(228,127005338427432),(229,100616522227752),(230,127005875298344),(231,8707908163813707718696),(232,1026926824623865880),(233,8523364137141049639047),(234,819750800901324841),(235,1035923583015108649),(236,1035927981531652233),(237,864792845494951977),(238,247617025397539084602490535952),(240,609138438975003871652071530521),(241,309516143350931801873951629353),(242,4612122914324849500201),(245,77077470618141240135950390),(246,4686035973815725793288),(247,1108012517094187048),(248,633902377326442397809204715561),(249,13429792686745225437225),(250,42373970153603260006175378621541916764),(251,53332488495121),(252,8560158545545769582632),(253,828752500383318068),(254,968375087236440104),(255,8560118009300832780328),(256,8560081975006121230376),(257,1148545463831027751),(258,40878588658345834333469803795362250777),(259,2535556245423806914847112490590224),(260,42373767064548155475359055336362639401),(262,6241755206),(263,37782658488107803559067673),(264,1148555360443637937),(270,1035858153616736281),(271,4686035998006323879961),(273,88255274414892394825711620),(276,572025879065714767),(277,123155503390753),(278,7969952822020266737724),(279,77380661425344924375326928),(280,128108608659496),(281,563017030543646797),(282,17249050688),(283,1148545463832289495),(284,71636529450414700315607172),(292,563000536124137532),(295,1148557008100360244),(299,609133602644441458769033109512),(302,1139534415682830481),(304,222105711337516),(305,123617277034373528068292625),(307,14314894102872073764880),(309,224855497146386),(310,563003285842657312),(311,11879702568),(312,2576175541549399997815824071360544),(313,139103590424753),(314,247617327813474943094565208134),(315,106114751766568),(316,9445602263833277530152),(317,11879686184),(318,1787959290313760772),(321,106114751537192),(322,12953460776),(323,11879456808),(329,38084963802053049397657676),(331,79171347292193),(332,12282388532),(333,12550823988),(334,12013690932),(337,51682885181459),(343,139652339761278),(345,103366442500148),(346,101167016476724),(347,103366039732276),(348,103366442385460),(350,9408879935013028962312),(351,38085775467805539186425881),(354,1753300),(355,101167352037526),(358,53332153065504),(359,1107986675685048372),(360,8302021240249244057753),(361,106115288719412),(362,101717106917416),(363,101717107744820),(364,106115288719400),(366,101717107744808),(367,106115287646248),(368,77077581330136376671658009),(369,1463717709329129476),(370,968380035039019161),(371,1148536116775272598),(372,864792845495762997),(373,833265996822650921),(374,864792845495762985),(375,864792843481686057),(376,1819524076835102773),(378,118478530806414892184436742),(379,51132458631176),(381,1139527817807642820),(382,88859848194340626935234600),(384,101166076813364),(385,139652808810556),(386,3542202753600629358668),(387,26391030841351),(397,101167352037511),(398,12953329760),(399,117112150016204),(400,2069055868850246566422063412977688),(401,9408879915220948164648),(402,139100906020916),(403,106115557072948),(404,139101174472756),(405,139101174472878),(406,119989651124386389173518340),(407,1153051262549884977),(416,38388006918203397829484569),(417,74356907868122318575288452),(420,2751774725),(421,4697686021),(428,9445804949459567386829),(429,10805780576),(430,15090008645184774283296),(435,982955222011103912747275059204),(439,68726255362056),(440,38388006958739093010702380),(442,1416267481563093009654195872530452759590584364),(444,10805780496),(445,1819489987679658030),(449,77380661402825826324111573),(451,216195324518277127),(453,69521204589672050294448281),(455,1044962121573064870),(461,215419098289421144135301373970),(462,495452589698629687),(463,454910296910757896),(465,9076798001593970188423),(466,4686035995257477693486),(469,126458401448087),(470,67627347927127),(480,563000534983155748),(482,224306412503116),(484,314467903397433403022699077654),(485,9076667382909312073768),(489,563017030140862524),(492,17046183991),(494,47832446869511),(495,1153061707776196823),(496,101166076035123),(497,9076811516241478590662),(498,77379554490082916723892384),(501,12952436760),(507,69827377635407),(508,69827377619015),(509,9408708772928757637128),(510,138552692973661),(512,1013428675763691673),(513,8560320694376492990597),(514,572013783363805209),(516,4649043430118823223321),(518,224853684854790),(522,5192905996368712438710847963267222),(523,1148536116372308118),(526,436900846203306001),(529,563003284902903825),(531,140754602909879),(533,1153045213960741017),(536,1026939476591665284),(539,1148548761023864902),(542,1148544913002389544),(544,3173159765939943784452),(545,68725651152941),(547,123709756711065),(551,140203236532264),(553,9445746381770133282856),(559,127008962699471),(561,990910679572848773),(565,69827377741871),(566,999912926998610065),(567,67625804152854),(569,77078245372369749291688086),(570,2555893125296656269965773613891609),(571,3800412120890313351193),(572,31133455804254404632264708),(573,20771215915286340538450540156099559448),(574,140204243165388),(580,9408870920117192917032),(581,47832447131655),(584,68725852823612),(586,11953940565911384195142),(587,14757823148216879308818),(590,125905154768936),(591,311992023466405064918792609796),(592,127008962617540),(593,436884902009708561),(594,1148541614467752086),(595,851278742642139177),(596,13221855373),(597,609136020865042665324292497545),(610,1139534415212847257),(612,77380661308244186030014624),(614,968391030826533017),(615,10847149437785720930344),(616,968380035106021512),(623,38388006918200099294650412),(625,65289853135170859092639781),(626,1040437629412630681),(627,4649007398023202455628),(629,56628070391815),(630,9445746396066469290144),(640,65289927183388373549121576),(654,8301994206005082398760),(656,4612140932572455116853),(657,463918594938707993),(660,31133308234818612279812121),(662,9445746397715736666272),(663,12214853697),(666,14647106637932756541463),(670,60480052510807),(674,172884047478534964082710493506473199837228),(675,563005485335617581),(676,37782363308648837968609284),(677,55529901105197),(678,37782510954677715259981856),(680,88859811125191751070040070),(682,633902377326437832633704947753),(683,8302025743848468381846),(684,1062975419294580776),(692,9408879931166014505143),(693,4612104899927413997584),(695,1071984270166769830),(696,8560329705973257527336),(697,311994440912175387758825775122),(698,972895730905170073),(700,69827377602630),(701,15638257704),(702,15638241320),(703,56630687965263),(705,8560118007649551155240),(708,8560320664683168636980),(710,77078097816445851171913780),(712,37782141857665005685907481),(713,5608247083309310836769),(715,17114456257),(716,127008962355240),(717,9408974512256620175567),(731,123709488275639),(734,463926289104052231),(737,4021840619162602684460),(739,589330793846625478553500041268),(740,123708011642932),(741,17113776213),(743,1040457421293019176),(744,1148544910854660136),(748,1139534415010627648),(759,215426957303318770511025160196),(760,631405037375439139094697246743),(767,69219305198682468769243342),(774,2072663),(777,53332018831392),(781,9445881505702410117273),(782,1153061707239055532),(783,230282539932496838912784015399),(787,563003285439995957),(788,9076816018191838306356),(790,37782953708079925550268453),(792,103366375186484),(793,68010010318065780465770537),(800,1753173),(801,22542538801159),(802,56631157776439),(803,84122438541352),(804,9445872513899807907892),(805,126447528517671),(812,9482775003198496850098),(813,1031448572635545640),(814,76170812696472137985499161),(817,140754603065566),(818,1135032458745126981),(822,309501634506904309066553769988),(828,309515537559734810867056902152),(831,213856219611140),(832,70126220757660545743331415),(833,216057591832582),(834,218254266122244),(835,9445602263833211363488),(836,213858904293420),(837,222652312633348),(838,1765446242194079790),(839,224851335888900),(840,118209849516210),(842,139103322153046),(843,454892702577008665),(846,29319956398883712532529156),(848,215423027224516386889220169746),(849,3252501),(850,10201243701),(851,9445746396616225120463),(852,3350805),(854,53332153065494),(855,3252503),(856,633901470742776165685137473600),(857,1153060608666992819),(858,288262265613172780),(863,3318049),(866,3252517),(867,43985028784153),(868,17593863946245),(869,3350821),(873,1134995625105686592),(875,3350823),(876,216057927548972),(877,14646976032994075500562),(878,217707194990636),(880,222105241501740),(881,224854020571180),(885,140203236565127),(887,3350833),(888,213861052039244),(889,562979093835259945),(890,216060075294796),(891,8560320691626237272116),(892,4575080794195117875246),(894,562985691106353184),(895,9298023808193461969043),(899,43985163067417),(901,4686035999657739141205),(902,15053106167432971141196),(904,14647165200672710238212),(905,3318085),(907,140204511650014),(909,8523409190181364228249),(912,222657145061452),(913,1040455223477985427),(914,217709342736460),(915,27204041017110589860069415),(916,139103321989173),(917,14027382852),(918,1787985682753593353),(920,563017027187785773),(921,15435751495),(922,495452588557656105),(923,3320796782121629925382),(924,117661972742198),(925,117661972824128),(926,3320765255824458571820),(927,1002769818758124531896023425049),(929,69825901322327),(930,463924642387099655),(931,123705863905296),(932,12483698728),(934,16980295893),(935,37782363340203724858834988),(936,563009333223759925),(937,224855832338438),(940,69218973125751846554542140),(944,123153624596567),(947,454900949786730537),(948,314474552710833739215743172652),(951,55531511914532),(952,3800475183379724541977),(953,139103724937380),(955,68009936535594184767217704),(958,51133398310982),(959,4021822604766240997454),(964,38386973832958183658029081),(967,141302344679488),(970,4686035998007666155573),(971,8265109688217842221120),(980,218258762801158),(981,69822255308792517060386856),(982,8117540287062052216884),(992,140203706310878),(993,968380035038740532),(994,14499703845221684592716),(995,1842023380590133301),(997,77380661330763833568051207),(998,126457864577158),(999,58337459990946486665846876),(1000,1044961022799355956),(1001,463909248217456662),(1002,1153045214095122592),(1003,130306959990909),(1005,140203236532443),(1006,130304812507261),(1007,1315106069726691365),(1044,56631157776466),(1046,38083524775852071021019158),(1048,77078282337941882249027756),(1049,309510702373046261654355296300),(1050,56631157776406),(1051,9445746394417000456352),(1052,4685936895723972141081),(1054,1071984270166614182),(1055,571990691472113708),(1057,51682885394454),(1059,222656809082886),(1060,65289853135170858824146985),(1061,140202162692249),(1062,69827377725500),(1063,10268893316),(1064,8302034750498168823961),(1066,563009333156831302),(1067,53332018831430),(1069,1148553160883421371),(1072,1148524020133584948),(1073,84122438606985),(1074,1148519072331612310),(1075,6913040431),(1076,833201119059836952),(1077,302088200883787143912926838834),(1078,4612140932571314167849),(1079,69827377872990),(1080,1108009217821393049),(1081,999917328065290387),(1082,140200685805608),(1083,68725986926624),(1084,631425590848654813878047637545),(1085,932333093527847048),(1086,2398324451752210907140),(1088,572025875844210733),(1089,106115288473640),(1090,101715093749800),(1091,8560329682332012560534),(1092,1153060608197492924),(1093,3320765255823988736044),(1094,9408965499556988379308),(1096,103366442246196),(1097,120960709206169),(1099,1148555906575171636),(1101,833250047327371304),(1103,15089679859869974413318),(1104,562985691240636452),(1105,1040457422299242536),(1107,53331011772433),(1108,999917328870719671),(1109,463901000940683289),(1110,9408965512753007091846),(1111,1139534415682797773),(1112,981903480318476494),(1113,563017579560869933),(1114,9445881510103007035607),(1115,100615582834820),(1116,21442624430087),(1117,4649079455616703496238),(1118,4095636601008770613294),(1119,609133602644441458769637146649),(1121,8523409190731657134287),(1122,2089338270595290063989420543066116),(1123,139100905914420),(1124,117112082825309),(1125,77077212179042539022336070),(1126,32989040255012),(1127,8486502191785355509910),(1128,572010484829143110),(1129,38084963802046451186876460),(1130,55531042119757),(1133,59927746158624),(1134,53330877685777),(1135,69827377856604),(1136,463926291520200745),(1138,833265998501306502),(1139,140204578291884),(1140,562985691106377760),(1141,1031442526463271045),(1142,30238717452295),(1143,83015275585544),(1145,9445872503453977837761),(1146,123314012683421475182051360),(1147,38487470710809),(1148,846777893941313576),(1150,9408668240540165390376),(1151,16948752297899146146178560586592354308),(1152,1026920776303419446),(1153,68727664648261),(1155,250093509938992619872183500836),(1156,101709120864280),(1157,2398324454502735085584),(1158,88512363937800),(1160,106115557081140),(1161,68725651431484),(1163,101167016550452),(1165,3542180230654153236496),(1166,105559626096665),(1167,4686036001306335174700),(1168,140204243271899),(1170,11953940565910712549380),(1171,869298094524989585),(1172,1031425482018947112),(1173,38387896237737305700835372),(1174,30240126844950),(1176,8449613206687674122437),(1180,454892702174330905),(1181,9224480046622218576019),(1182,8523260544995784310824),(1183,1031448024223228109),(1185,999917329071923353),(1186,1040453574210543748),(1187,1153045214095122625),(1190,118761685950660),(1191,123709488275649),(1193,26391030841369),(1194,495452589698629654),(1195,1153027619828146228),(1196,936844940499099784),(1197,38386900045993434027507756),(1200,609138438975003871658649239729),(1202,1148544913942167758),(1203,38387490413869084560539692),(1208,67627347927110),(1209,9445881507353825239200),(1212,1040428282691240081),(1215,56631627538470),(1216,463924641380319239),(1218,121504558719036),(1220,572024229395554372),(1222,936832844864520327),(1223,56631157776422),(1224,1153060609606852796),(1225,56630687973398),(1227,70126220505419381507285014),(1228,124806919127092),(1229,1967621538818381207476031801409540),(1230,1040457422433992870),(1232,12027736550504988786756),(1234,60480052453414),(1235,9408852906269715611783),(1236,1031425481684066356),(1240,139103657705574),(1241,6912786479),(1242,140754603131099),(1244,69825498677327),(1246,129757876101284),(1248,1153045212618490032),(1251,1148539965200146604),(1252,562985690569449504),(1254,1148519072331612313),(1255,140200014716980),(1262,118211795779737),(1263,8523368657784918974599),(1264,1787976885586771972),(1265,4685932413567103057924),(1266,463918594066292761),(1268,4685878361574743744556),(1270,117112149426308),(1271,1013431426824708302),(1272,391835709717291015),(1273,1040432131183337622),(1274,454896551270432809),(1275,53327991848977),(1277,4021840617514677665836),(1278,288263914545053712),(1279,6788964824610383765556),(1280,31131979875570177766735876),(1281,314474552489441285133971152949),(1282,454889953395154949),(1283,1031445275377049733),(1284,3173083187703512612868),(1285,567485442510143532),(1288,140203236565190),(1289,572018182081609760),(1290,3221561349),(1291,140203236507841),(1292,140204712829133),(1293,572025878931587117),(1295,118210453495860),(1296,129757876101316),(1297,10625612839375056601097),(1298,53332421550148),(1299,572010485097603104),(1300,572025878663061551),(1301,56631425687559),(1302,572024229395554336),(1304,140204712902871),(1307,4095636594410358423596),(1308,121504558719084),(1309,118207634522244),(1310,14429642884),(1311,53332153065480),(1313,307038449625372706996845379616),(1314,37782510954693658648248345),(1315,463924642386993193),(1318,454910296977645593),(1319,391843407506776071),(1322,30226466282644251840389124),(1323,123315045737117300424278060),(1324,15053007084392475664460),(1325,563017030140936269),(1326,1148544913942167745),(1327,22542136057878),(1328,1153027620096835617),(1330,68726725025851),(1331,2361457992901419450412),(1333,688378080897443154994013593618),(1335,567488741313462316),(1339,68725651234869),(1340,247606143699950350403966746630),(1343,38385756203730831747153936),(1345,120960709206212),(1347,1135030266232520901),(1350,14295203927),(1352,3099287214106366590982),(1356,59380406648917),(1357,13503588675189469831246),(1358,127008962355252),(1360,9298167939327409692882),(1361,1148524020469465248),(1362,378330957544996868),(1364,2361444477154332344336),(1365,1148541614467260561),(1367,968389382498730167),(1369,123708011634740),(1370,65289853418943271457202228),(1374,118209782366374),(1376,118209782145156),(1377,140754603008222),(1378,68726255427661),(1379,68725651284027),(1380,53330877554705),(1381,1992482575181888716818),(1382,9445872513896452309044),(1383,59380540940324),(1384,1819489987478298665),(1385,17248559230),(1386,2662705),(1390,56631426277455),(1391,106115556671540),(1392,2072790),(1393,9445602263833748308020),(1394,3320765255823653019654),(1397,9408839394920943370390),(1398,50583642480708),(1400,1842040971433844782),(1402,1148553159809441964),(1403,1013416031312674868),(1404,53332421566486),(1405,138000991568022),(1407,55531578957860),(1408,30528586971505176942649382),(1409,140750441906321),(1411,116004651442244),(1413,1026939476592181380),(1414,125358822826131),(1415,138553499295951),(1416,1153060608197230779),(1417,1153061707843379407),(1420,1824027674583752780),(1421,1783495277937418316),(1422,14967038156),(1423,1148536114828992690),(1425,69827377618952),(1427,7674683292164526555269),(1428,9076798001593969721415),(1432,972895729965531289),(1433,1148531715171598481),(1436,8707903660213543805134),(1438,53331616104480),(1440,68726255534157),(1441,563017029201076269),(1442,959351393092788276),(1443,463924644199129120),(1445,2089231806845254059076751080964100),(1447,572010484829167641),(1453,631423777164367615204283351078),(1454,563017030878896181),(1456,4021840609816753848364),(1458,53332622385169),(1461,4686035973815725793318),(1462,1139536612759470132),(1463,1153060609606852828),(1465,139101174431904),(1467,1967626491485306554723745220673542),(1471,9297717512285738139702),(1473,74357424381469331744276614),(1477,972878685320454279),(1484,12282159236),(1487,4575283472122610548773),(1489,28413077566733106960080900),(1491,563000535318634528),(1492,391858252256043033),(1500,1153061709118496990),(1511,17181958351),(1512,9076770979996205965462),(1515,118761551708365),(1518,9076838537839242788999),(1519,1139538264443338916),(1522,124809335447748),(1527,139103053717710),(1533,562985691106394148),(1536,128108541542441),(1543,1108005919353659542),(1545,1139536614907412668),(1546,968374537145335958),(1547,139101174423705),(1550,1148555359906676919),(1555,30829748465705265861550086),(1556,1148518522240155798),(1557,30829305680793252013326340),(1558,1736791),(1560,19647073935790005314174980),(1562,1040432681274720422),(1566,1148545463832068262),(1567,4685878361574743662636),(1568,2398315446753523138568),(1569,88859848212345678522023942),(1571,224855832567814),(1572,563003285440069692),(1574,2535603286540910613948541442342918),(1575,101167352037529),(1576,563017029805056045),(1581,7674732831760427630725),(1583,563000534513369133),(1584,119685870012375052243550249),(1590,1139534415213011097),(1594,17114833127),(1596,27204004159657838140555282),(1598,1031444175731146949),(1603,572025879535558743),(1604,69825095983126),(1607,25389656068923175989297158),(1610,138003474981060),(1611,51682885427219),(1617,436884902009765913),(1619,14631419981),(1621,139103322169557),(1623,9194569796),(1624,59928753053704),(1625,1837521980522930254),(1628,968379483134885942),(1629,463926290647785513),(1630,38385424153325907069779974),(1631,463893304023654407),(1634,56630687506451),(1638,60480052543575),(1639,60480052568151),(1643,139103322218702),(1648,47832447107091),(1652,454896551404675113),(1654,423386197419933721),(1662,1134986279256858705),(1664,17531416839961858464342022),(1670,999917878961954963),(1671,1153060608667254963),(1672,14227513369),(1674,14161494171),(1675,8191327264454791602311),(1676,9076766464300138512537),(1677,968389931314897049),(1678,3542193746401240399948),(1679,116010826260646),(1680,69824827506767),(1682,463922444504588329),(1684,1783478785128718412),(1688,140203236565158),(1689,454892702644117512),(1690,9076870068535266394247),(1693,463901001410486280),(1694,140754603163879),(1695,1071984270166507591),(1697,56631157776435),(1704,1639370194458026028),(1705,454899300049502253),(1712,1842007985816510510),(1713,31131795439656287464644612),(1714,463926292661051433),(1719,26391030824985),(1722,126457663250599),(1724,56631157809239),(1726,69827377856572),(1730,255033179546553315131432206361),(1731,6789226047682825166935),(1733,68723436593188),(1734,572024229798355023),(1735,378340305340129286),(1739,68725584339012),(1740,68726255476821),(1744,53331481591816),(1745,454917444944371744),(1746,121332028120386471392262094857),(1747,43985028849689),(1748,26391433519112),(1752,68726724976693),(1758,30829748429675369062522886),(1762,222109872169004),(1769,67627347927078),(1772,240189082819664412155060797484),(1775,56630687752199),(1781,123616428434603792144596998),(1788,123616465476733266517180420),(1792,17114652897),(1794,572025877991931983),(1800,563017030409134125),(1804,15101280465),(1836,12885942327),(1837,2662693),(1847,243207575561093124),(1851,25841275027464),(1861,1153061709118423223),(1869,30239724216356),(1877,77380661294669605875671081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac2e580b50f71 0xcc0f281eb0412 0x7962e58003002a 0x1604013860f0c69) (w 0x15dc22f85c703ea 0x13c2d3855b04b2 0x17c3da82bb096e 0x172c0f28651020a)) (q (w 0x9e0018033002a 0x27f2027c1d10fed 0x13c1b98c4911ba 0x110c02f8027006a) (w 0x194425b81e5020a 0x172c00180150066 0x21b422b8766804f 0x9c3db404f8626))) (q (q (w 0x540f187ba804f 0x1f2a02fc5cb0066 0x31408b8a090212 0xc3c980cb00ca) (w 0x1ebc278808b0292 0xcc013866f00be 0x2b14107879280bf 0x52404580330b96)) (q (w 0xcc2e5804f0f5e 0x9a027c05f004e 0x13e027805f9c02 0x2aac24281f10f19) (w 0x22e27880330cde 0xd3c1c8874f16b5 0x1e940da8eab0666 0x13c4301825f04b6)))) (q (q (q (w 0x41423b87ba820b 0x13c04585cb0cde 0x9c00a803304ca 0x9c278866f1586) (w 0x2e43da404f8c82 0x22e013804f0006 0x1ed4278866f1169 0x1e4a05cc0270006)) (q (w 0xc3da80b9090a 0x86c08d40b9804e 0x13c2e580151156 0x46a00ac033004e) (w 0x543fc89c70432 0x1ed427885cb0172 0x22c0138003009e 0x107200ac7b300be))) (q (q (w 0x14d457c872109b2 0xc3419b82610dba 0x272413284a30846 0xd641e6402782b2) (w 0xce2d3866f0fb6 0x2baa027c84b0029 0x17e1c683b111de 0x1e4a045c0611b49)) (q (w 0x1c4c24a404f809e 0x120c16e838a8173 0x224c08e8a86820b 0x28c43c9848313ba) (w 0x30c045411b802a 0x98208ec41b04ae 0xdec1ab88cd0436 0x32419b80c30d16))))) (q (q (q (q (w 0x5260ab87ed11da 0x36c42a18ac9040d 0x282c23a88771b16 0x23a412086fd0fd6) (w 0x23b434541d182ae 0x74406482610186 0x19440ab81490dfa 0x52608d8a310f6e)) (q (w 0x1ef20e8c3850911 0x11c23f41e39462 0x15f410040479aea 0x17c46941e5893a) (w 0x12c4563851b174e 0x219c2998b470262 0x55c43b80150ca2 0x2a9402f834a8263))) (q (q (w 0x180c228811704ae 0xb9a0f5c015088a 0x7946ba80471476 0x1dec3dc828703a2) (w 0x1fa023c4450c06 0x281c216808d0472 0x1d24587877b0f72 0x4c402385ad10b6)) (q (w 0x23b40f5804d00c2 0x1ebc51880150c06 0x46c0f187bb02ae 0x1e4a023c7b70292) (w 0x6ac033411b9286 0xe8423f80d7125a 0x5422286030b66 0x4c602d83b880cf)))) (q (q (q (w 0x1ec20a4ca430a35 0x3409e4047808e 0x1141d583a9029e 0x1f42198070801b) (w 0x4044fb800f0ef6 0x3423f80d7020e 0xf7c4da83cd0f26 0x54222884b0b2e)) (q (w 0x2bd41098671069a 0x11e02387b70c06 0x139c37881bb04cd 0x9b443b8241023a) (w 0x1e6418981571946 0x180c32884650fc2 0x2282083c015088a 0x22a050c79b0142))) (q (q (w 0x328c0618257066e 0x1114301831302ae 0x175420c87b1002a 0x216c3a483cd0b2a) (w 0x28449082190c06 0x11440f1810700ce 0x212c04a857b0ab6 0x216c10b8219002a)) (q (w 0x11c09c85a70c06 0x28613e892c80cf 0xcdc19981ab0dba 0x22840bb801903fe) (w 0x1f9c40c87970f42 0x1d2410b821900ce 0x212c09c885b05d2 0x156c2d3857b012a)))))) (q (q (q (q (q (w 0x28c43018651008e 0x17dc38b4067802a 0xc244858ca2820f 0x7ac0308107056e) (w 0x13c10c815711da 0x180c42d82170322 0x1ebc3d881390b4e 0x1edc0338047012a)) (q (w 0x2a740e4858c808f 0x2b02033cd310a6e 0x22343e08afb0336 0x15f410a85af038a) (w 0x19642988560812b 0x85c333829f0b3a 0x180c30e809511ce 0x36c204ac015088a))) (q (q (w 0x73a083c20b13f6 0x207c2be80950b1e 0x208c46585310a66 0x424454838d1462) (w 0x1eea04ac015088a 0x640c6853f1196 0x282c6c586151b62 0xc4c1ab82410dfa)) (q (w 0x4760a882bb0ca2 0x4743c988a700f9 0x1140a6838d1286 0x42400a84451152) (w 0x10f402387b7012a 0x65c5604095808e 0xb5414c82cf056a 0x11e3018047012a)))) (q (q (q (w 0x19bc1c1857b046d 0x11e00a8603008e 0x21f204ac0651881 0x297c075825f01b2) (w 0x2560648157012a 0x23dc39280370e21 0x21dc13680c30836 0x297c06488bf00be)) (q (w 0x1144301831302ae 0x3660238015088a 0x15543dd411d8f62 0x285c33880470f5e) (w 0x4760f1804f023a 0x17dc025847303ad 0x32e44548b1f058e 0xaec222879301b2))) (q (q (w 0x250c02382ef03c6 0xbbc2b48015023a 0x11c00a811d1286 0x84c00688a88097) (w 0x3a2c312860315ea 0x198c2d68a17116a 0x54222804b0ce2 0x7aa006c7b7023a)) (q (w 0x12e023806501d6 0x35406cc6a90e29 0x2c402f8001124a 0x17e45f8a5f03d6) (w 0x114430187e10b26 0x1940868015088a 0x11c23280350a76 0x35448e804a81ab))))) (q (q (q (q (w 0x12c0a88aa281ab 0x2bd413f83270f5e 0x34301804f01aa 0x13e00a811b0097) (w 0x114430180c100bd 0x14ec0328015088a 0x17e0238465006a 0xea4453807d082d)) (q (w 0x32e423f838d0092 0x4ec14c84450c06 0x11c02f84650576 0x26a43e1405f802a) (w 0xd402f80d585a6 0xa640238465009e 0x363db800d0096 0x3c40b78c5b001d))) (q (q (w 0x1ebc3e987a50f1a 0x129406b83b900c6 0xdac47b84070826 0xf34461838d129a) (w 0x269c22e84c317ae 0x1114240860307c6 0x16dc023800d002a 0x36282800d002a)) (q (w 0x11e222848317ad 0x27ea025c3130f61 0x32ca027c8df18a2 0x343df405f8f8e) (w 0x46e0e682e481e3 0x191c1dd838d10e5 0x1f1c28d411d809a 0xb7407e81288273)))) (q (q (q (w 0xc601883b88277 0x17940e183990e89 0x115c10d82ad0bc2 0x27a41888357188e) (w 0x1c843b583c50a2e 0x184c51385190836 0x137409c83c482df 0x4ea09cc61309ae)) (q (w 0x1dec1bc807580ea 0x63619c87af0f26 0x2dca0c8c16316e5 0x66e1bc87b1110a) (w 0x137430880b5009d 0x66c3de404f89ae 0x63402780b58f26 0x184c09c84250a1a))) (q (q (w 0x15ac05a404f81e2 0x145c0b784250836 0x3444078804f0a32 0x2d64418190809f) (w 0x1342027c04f0f65 0x4ea09cc457195e 0x1154435411d823a 0x9ac0de836d06e6)) (q (w 0xcaa09dc28d188e 0x1d43d7418d838a 0x544285822b052e 0x54408e86a48323) (w 0x13c28887af09a6 0xff45b987b0823b 0x1d603a87828337 0x1f3c1af832b19f9))))))) (q (q (q (q (q (q (w 0x3c10b827700e2 0xb94150829f038a 0x106403a869103fa 0x5440cd8515084a) (w 0x644434811d0f5e 0x1c63c9804f01e2 0xb1c2fe81cd1705 0x1a440fe860b0212)) (q (w 0x247424787af05b2 0x13c2858071021a 0x1c400683d880e3 0x1ec4442813880e3) (w 0x13c03885130f26 0x1f3c05a87bc80eb 0x1ec40a88883050a 0x13c03880f100ea))) (q (q (w 0x13e3d98d110f26 0x1c625182ab0165 0x1374287835d1965 0x2d62cf805e80eb) (w 0xd442f0861f1ba5 0x5bc28980b50cae 0xe6439b40b580ea 0x4a402683bd0776)) (q (w 0xd741e2404d818e 0x47626b841f0a22 0x4961da81250775 0x48409cc737160d) (w 0x134092838d0732 0x31c26984d7023a 0x13ac3d4404d9372 0x486390872515a2)))) (q (q (q (w 0x4d427587a90d6d 0x10ec30b849b06a6 0xcd428a841f0242 0x31c4dc804d02de) (w 0x1360388379016a 0x17a038c1810edd 0x17e03a816f0a26 0xcec1a887a918c1)) (q (w 0xed44c483930bc2 0xcd4289805f08ae 0x25c202fc07502de 0x1d66c6859f0722) (w 0x2d602a81b703cd 0xe341cc813908fd 0x86c12082688243 0x1bb43d484eb016a))) (q (q (w 0x49458c8b1b084a 0x134c26b812110ae 0x1d9a090c0c700ea 0x12dc1b985450a96) (w 0x182c68c4125895e 0x1ec433b8d0f0d4a 0x4943dc858b00be 0x12b43df83fd0f5e)) (q (w 0x17e232804f001a 0x24ac1e2811d04d5 0xe242ef8219079e 0xa45128459034a) (w 0x1eec510877306d6 0x162c3058109009a 0x1ef43d787b90f26 0x1c40638795019a))))) (q (q (q (q (w 0x17c00687bf1372 0x305c3d84029809e 0x48427287ba809b 0x213438587b10612) (w 0x182c07e804d0f7a 0xa435280710f5e 0x3402787bf00be 0x1a3c0d986428053)) (q (w 0x12bc61f8cb302f2 0x1ea435e404d896a 0x2cf41de815b00aa 0x115c46e804d0836) (w 0xf12026c0cd018e 0x135c32a86530276 0x10941b689b90a2a 0xce4026405591ba))) (q (q (w 0xa4067800d0f7e 0x2aa4183404d809e 0x23340da8179197a 0x2c0c47983090f76) (w 0xcf43d8833f0cee 0x2aa4074405f8ef6 0x15402f87bd1102 0xce403887b9067a)) (q (w 0x1343df833f018e 0x13c014800d08ca 0x1bcc4fa8b608053 0x1c4c1be8988809b) (w 0x27d43ae817f13f6 0x36c418781f31b16 0x12e4308820b051e 0x73416340558962)))) (q (q (q (w 0x16c405b83cc80bf 0x1c62ed85d30be6 0x154a03fc58b00fd 0x140c49840b78462) (w 0x4fc35383cc818f 0x1c2067c675115e 0x2b92038cb6f0b16 0x1c2074c3910732)) (q (w 0x181c5ee40718c42 0x486064837c823b 0x49627484ef0bfd 0x424163818d06c1) (w 0xc5c36e413585b2 0x2aa40f44139861e 0x17f40218c148277 0x534021c0451152))) (q (q (w 0x53607e8165027f 0x39da09fc109027d 0x27bc092416f8362 0x76407d412589de) (w 0x14dc05b418d83fe 0x734118856c816f 0x61c46641918a6e 0x1242f988ac830f)) (q (w 0x73461e856d107a 0x21343bf86368337 0x73444341a58c22 0x29604680a48363) (w 0x17a0dec2dd0f55 0x170407d405f85ba 0x23f430d8c1d04f6 0xb7430282cb0bee)))))) (q (q (q (q (q (w 0xb7420040fb81ea 0x3bc32341cf890e 0x74618f845c81df 0x76600781cb0635) (w 0xf220f1c4d701d1 0x1c45b741e589b6 0x7ae286827480e3 0x3a0f8caf90e79)) (q (w 0x136414941f58862 0xec49241fd89aa 0x1b746de80a08403 0x64630481908143) (w 0x81e5b284d304ad 0x2a6a104c0290f65 0x145c28c84c10836 0x9f43a0876d1636))) (q (q (w 0x23b46d080cd081a 0x83e064806514be 0x1c4c345820103cd 0x29dc31c86e10556) (w 0x2684135871e8403 0x89600687b48427 0x1ef2113c9b11045 0x30c34e42378e9a)) (q (w 0x32443b89f1148a 0xe5c0bf8dea8473 0x12c41dd8ba3078a 0x28fc28785130972) (w 0x15ca11dc23900ca 0x32ac3de423f89b2 0x95606688068487 0x1eba12bc6951a21)))) (q (q (q (w 0x6cc65e42678b6e 0x30c087892d0cda 0x176440341b38192 0x9b64518b9884d7) (w 0x209a0d4c1a90f79 0x9d623282af00ba 0x295439289e10771 0x444171892484ef)) (q (w 0x47608e800e8223 0x240c0af8421076d 0x29dc3af81f282bf 0x9f62458591081a) (w 0xaac15481af1899 0x9042708d6f03d2 0x1844061806508d6 0xf6c39f875c835f))) (q (q (w 0x80435a8db103e6 0x30c064827d00ca 0x278a100c1af0c22 0xdc1b78d8b12b6) (w 0x6bc0f682010302 0xde06180c900ca 0x179c53b8c5f0ed1 0x1cb46fc8d1d04ee)) (q (w 0x15e439283c50192 0x33141ca82290e86 0x80633b8b02835f 0x81e0aa8425040d) (w 0x1ed43db84450c0e 0x7244bc427780c2 0x1ef414282010656 0x39643dd82770ef6))))) (q (q (q (q (w 0x200402787fe8393 0x7263d781c9019a 0x80633d89470f69 0x90c13bcae11021) (w 0x203a0e4c1670392 0x1ed213fc825001a 0x3c411b428181e2 0x1f9400687ee850f)) (q (w 0x7240788276852b 0x2f42fd81d28393 0xb640fc81ff0136 0x26e0e6857b050a) (w 0x11041dc40bd8f62 0x2c6c54d41d3822e 0x74c02d87650e4a 0xdac59e8213083e))) (q (q (w 0x55c06480c305f6 0x111405e87b70576 0x1eec2bd81cd071e 0x1eda109c1c90f7a) (w 0x84e3da8213009e 0x84c13bc5b71a21 0x204a0e4c7b50392 0x9fc078881118ea)) (q (w 0x20120e4c1a90392 0xe344ce42138052 0xdac0f388f70356 0x162c3b98a2102ee) (w 0xbcc37c429780ca 0x2dcc3fb8ce91a66 0x194107809502a2 0xbac3db87af067e)))) (q (q (q (w 0x32447f40958392 0x604061893900ca 0x2af42538b02841f 0x55448e86770ef6) (w 0x1ee449c81ab041e 0x2543db82bb052e 0x1ed43dd81c9052e 0x1ed407887bd04ae)) (q (w 0x72606489e2812b 0x30fa04ac1a90129 0x21dc51681c309ae 0x1a0c3b141a98c22) (w 0x6a644081a911da 0xeec58c83f70385 0x1db408a803b0af2 0xcf417886e30142))) (q (q (w 0x6a408780c9125a 0x1edc308833f1102 0x31e4316403b812a 0xc5c2c28d7c8143) (w 0xee01d87ae84af 0x2f63dd80bd0f69 0x150c395429f843e 0x2fec2b88b610bb6)) (q (w 0xa2c2fd821904f6 0xf6c0848abd0362 0xcd45ae884d0b02 0x19f43fa83130676) (w 0x202c2bd81cd0136 0x18ac01d829f102e 0xee04a86110ca2 0x1ad204dc1b30351)))))))) (q (q (q (q (q (q (q (w 0x7b40c086971b16 0x26c3d741a980ca 0x26e3db803b012a 0x1520d9c2411b51) (w 0x87c35a8a770c4e 0x9ee03281b303da 0x36c40bb85811379 0x6a435a88151b16)) (q (w 0x205c03281b303da 0xa2c02641a984f6 0xbbc42682cb07b6 0xd34189833516ba) (w 0x6cc30881090352 0x9ec40b860900ca 0x9ec40580950576 0x25401d809b0576))) (q (q (w 0x26e18e87d48077 0x59c28587b10cf6 0x1ed401d833902cf 0x2f605e828b8f5e) (w 0x6c214fc5b70f65 0x15ec2cc88a31732 0xf0c248892a8363 0x38443718741097a)) (q (w 0x203c19a81b1101a 0xf6c06682770ffe 0xc4c5ae884d0676 0x254308828b017a) (w 0x1ed205ec03b0a16 0x83a01dc03b02ce 0xcd45b08d3306a6 0xc4c5ae884d07b6)))) (q (q (q (w 0x6cc14582bb0076 0x184405e806503da 0x14c0af403b812a 0x1a8427080990d7e) (w 0x724178868b1172 0x3240618c89125a 0x1e2444080e1067e 0xec04a87af0c22)) (q (w 0x1eec26d87aa8133 0x1a0205ec2d90f6e 0x1fe43fa893d0af6 0x26401d80bd0576) (w 0xa1416c89c0817b 0x26405e87b10cf6 0x2f613e81a88133 0x2f42858003006d))) (q (q (w 0xde01d80950132 0x205204cc21f0fcd 0x864708888704da 0x20046e2857b039a) (w 0xf6c10f873f102e 0x18445ae8313109a 0x26606683390132 0x179c6448d210349)) (q (w 0x371437e8731021e 0xc4c42683db0e7e 0x142c05ec61116ba 0x2f204cc0cd0132) (w 0xce404c827b0006 0xde04a803b006e 0xee3fe800d0fe5 0xa02030c061040d))))) (q (q (q (q (w 0x3440d4099806e 0x17e445840bd9016 0xb840f0850709fe 0x169c300857b002a) (w 0x57c0cd87ae82bf 0x1eec2bd86010b4e 0x57e04c8465091a 0x57c0b3c44f0f75)) (q (w 0x19e20afc0370f7e 0x29743dc419b8302 0x55453b819b0f62 0x1edc03282390476) (w 0x9f423287bb0f7e 0x2540af80370132 0x6a670087be8337 0x66e01b819b0f76))) (q (q (w 0x1eda0d8c1570471 0x66c3dd81b10352 0x25401b809902be 0x2fbc03885b8806f) (w 0x162c2e985db0816 0x2a428b40718afa 0x103434283c51636 0x3245a38da30186)) (q (w 0x25614685331302 0xd945a58309030d 0x54406480c3067a 0x19dc03887b9012a) (w 0xcfc328855b0f7a 0x13c3d88285051a 0x1c63db87b5006e 0xa1433b81350f5d)))) (q (q (q (w 0x1c43d887b50f7a 0x1ca4100825480e3 0x132c067407180e2 0xa0403887b0812b) (w 0xcfc1468d8480e3 0x1b1a04cc33d1102 0x2a620f88771206 0x168443781e31365)) (q (w 0x41a067c6110152 0x36c453b84b10142 0x4c2050c28f1b16 0x12c4074872514aa) (w 0x3346c6825718a2 0x184405480c30192 0x363406780a10d6a 0x184405480c3019a))) (q (q (w 0xdc03880990143 0x26c3d940718f6e 0x142c3da867b019a 0x1c614087b100e2) (w 0x74c462871306f9 0x22c19a8dc51b42 0x30c06480cd1946 0x26619c833b02ae)) (q (w 0x16c1cc85bd1249 0x16e36e87130d16 0x33404c830b06f6 0xcec0ab80c30192) (w 0x158c1d88a128133 0x1a0c36781bf1886 0x11e408b409b80a6 0x86c15685e50136)))))) (q (q (q (q (q (w 0xce404c83111946 0xcec0ab80c30192 0x26e1cc89248133 0x2314054c7130d16) (w 0x20c19a8dc50116 0x16c370408b86ae 0x1eca02dc30b0106 0xce43da87b704ce)) (q (w 0xdc0388099019a 0x2a3413540718502 0x167c5bb40838ec2 0x136c0c4853d106a) (w 0x20a04cc743198a 0x20e0018099035e 0x22a067c14b0fd9 0x4444c9405b80b6))) (q (q (w 0x86c1568acf0bce 0x16c18888db06ae 0x2640d780c9198a 0x246a02dc3950006) (w 0x20d41dc83bb09c2 0x16c0a9810f022a 0xe543a180830132 0x10fc56e857280b7)) (q (w 0x20d44aa80839366 0xe5407087711752 0x178c041408b998a 0xe5441a899312aa) (w 0x1a0c17a4083998a 0x22c04180df0222 0xc1ca805b0192 0x4fa02dc03700e2)))) (q (q (q (w 0x2b54134407189e6 0x109427585bd0242 0x36840a48a0903a6 0x20e4032816f14be) (w 0x280409d408b80ea 0x195c24b85e88133 0x9a40f4855f0aba 0xe6434180070dce)) (q (w 0x26430c828f019a 0x19406480c302de 0x1bbc13484ea800f 0x249438787150cfe) (w 0xa3c00382f313ea 0x28404581550132 0x5bc06180c9019a 0x2a2003c83900ca))) (q (q (w 0x19450086e11272 0x22e06180c9019a 0x20e400380cd0281 0x19fc389809a800f) (w 0x27d40f987570eba 0xa3c003830f14ee 0x30c06480cd0116 0x1a32003c06502de)) (q (w 0x82c0bc8cbf0d06 0x1940b78839000e 0x5e412f8d6e800f 0x5bc00383350116) (w 0x16c01b828100ca 0x136c0d7801e800f 0x148c1e885290006 0x22e1ca87070afe))))) (q (q (q (q (w 0x20c064849f0221 0x1c1c2bf83d10116 0x1c1ca85230006 0x1e3c9803700b6) (w 0xfdc00d8013076d 0x70c36e817b07f2 0x184419f833d132e 0x18444ad83748027)) (q (w 0x16e2cf8a56806f 0x20e08182a10595 0x20a2045c5330a8d 0x177c2a48ccd07fe) (w 0x317c39881850bba 0xa346ef88cd01c6 0x5cc6184099862e 0xa346ef88a10032))) (q (q (w 0x244c10681ea8137 0xc1ca88351326 0x2a60f58d428143 0xe540a18a790782) (w 0x30e05080b10006 0x107c25c82490769 0x18445a188d08193 0x8a43a181a4819b)) (q (w 0x1cc206fc3130006 0xe54146809908de 0x15602a8a768133 0x1b6451f86bb1445) (w 0x321c02a854d146e 0x38e0018a2909b6 0xcec19a83db006d 0x259201bcd7d109a)))) (q (q (q (w 0x1b82074c66f1626 0x40e0018a2900aa 0x41c031816f1115 0x1da2087c57903ba) (w 0x40c08781811b16 0x1d0c11485790e42 0x2962081c3950006 0xc5b0849510aa)) (q (w 0x43e3718715072a 0x27ec3ae857f0171 0x36c4106877d03e6 0x2e61ca800314ee) (w 0x7b4066806303b9 0x8a42bc81030116 0x22e1ca80030e86 0x1db431c85a50759))) (q (q (w 0x43c37183bf041a 0x2e604583950172 0x25fc4fa83771ac5 0x233205cc0b911c2) (w 0x9ac40041038fbe 0x200c2e787e2821f 0x8dc00a82ae822b 0x543df412181e2)) (q (w 0x4d600a88088263 0x23d409dc4b90e19 0x5264598c508283 0xe9a0a5c1670f7d) (w 0x114a07cc05f01f2 0x1c0a9c2850cf6 0x57e1178bb882ab 0x59439186470255))))))) (q (q (q (q (q (q (w 0x59e003848501ee 0x10aa0b9c0f500bd 0x59c3da41858cf6 0xfdc1da41678f76) (w 0x59c3db418787f2 0x46e08d800682cf 0x57a0c4c163000d 0x17a0afc42909ea)) (q (w 0xb420cdc007116e 0x347c22e41a5890e 0x6a600382dd039a 0x6a43f48257006d) (w 0x121c189884d095a 0x6a60b380070f6e 0x1edc0d481cf0fd9 0x6a60b3805d000e))) (q (q (w 0x11940d481730e71 0x26120b9c167000e 0x1cc03c84630096 0x17c28e88b70ff6) (w 0x1740868869039a 0x15ec00387b7090e 0x1e40c287e080f3 0x7e203cc0070f6e)) (q (w 0x15ec0e6805f01de 0x5cc03c87390e76 0x17e0b3800708ca 0x15e41ee84690aa1) (w 0x1d8c009895b06de 0xcfc14686d90d9e 0x59c3fb833d1102 0x614003401380be)))) (q (q (q (w 0x1e400987fa80f3 0x17c3db857b0672 0x1cea009c16700ba 0x4c19c80ef82a6) (w 0x1c3db846500be 0x17443df401382ce 0x8bc32f405f800e 0x169c2cd83cd085e)) (q (w 0x1fbc3ed866f0c02 0xc202fc57b00be 0x642718c2b072e 0xcdc58088cd000a) (w 0x208413a8d530626 0x17c1468487089e 0xc009813500ba 0x160b380070f6e))) (q (q (w 0x4d422780790ff9 0x1edc00980050006 0x228c0cd400582ce 0x155c1bf81d08027) (w 0x16040b2884f1442 0xc4c42684ad16ba 0x121c23280cf0c22 0x1edc0098339000e)) (q (w 0x4e00288a302ce 0x191c224804b0459 0x18440b2884f0256 0x228c02e81550ff6) (w 0x59c3db8487000a 0xca009c013000e 0x8c43df866f02be 0x4e00987b7000a))))) (q (q (q (q (w 0xc6427812d000d 0x64420880f9000d 0xce29d8739022a 0x12e00a83391011) (w 0xc00280130066 0x4c077816708ca 0x59c00387b708ca 0x1ddc01840058f76)) (q (w 0x1c16e8c4e8027 0xce3d781cd0063 0xc84003810d08f5 0x14003810d1142) (w 0x4340a182ac80bf 0xce401940ef800e 0x17402f87bc81f3 0xcc228855b0502))) (q (q (w 0x394077403381f2 0x4340a3405f851a 0xa341568019000e 0xd1c25c8a7681cb) (w 0x24b412280e51a52 0x641b3870500be 0xa34003810d055a 0x15c1de4019800a)) (q (w 0xcc3d84057884a 0xa14569836881f3 0xa0400c830902c6 0xa1c2ad84510066) (w 0x6600380f91106 0x21a449e8c4f0fc1 0x1c08680330032 0x1ebc0c987be822b)))) (q (q (q (w 0x11940038019022a 0xc8c08d8812822b 0x6408a82950076 0xd7a00cc033000e) (w 0x3940b18309050a 0xee003888309b6 0x643d8800508a2 0x1eba08ac55b0066)) (q (w 0x1400c84db0f56 0xcc08a88690ab6 0x1ed200cc007021a 0x3e44418019099a) (w 0x13c1628019800e 0x6600c855b000a 0x1b8c390813b0a41 0xccc13084d909aa))) (q (q (w 0x11ec6a9831301ca 0xa34003810d066e 0x40a019c4510f62 0x358446683570436) (w 0x7f469483c50d8a 0x136419b8511083e 0x14cc07f40f989aa 0xed40fb83d703d6)) (q (w 0x43426c80f9002e 0x22ea07cc395000e 0x10fc00b857f083e 0x3e4414853d0376) (w 0xcc11387fb066e 0x114400c8007021a 0x26404d403380ba 0x143d88007021a)))))) (q (q (q (q (q (w 0xe54337812e8137 0x1402e809b104e 0x20dc4b983cc8137 0x19bc243816509da) (w 0xcc04d87b681f3 0x26e00c87ba8067 0x220c184867106c5 0x323a07fc189000e)) (q (w 0x1c086805f028a 0x3fc3df41039bbe 0xcc228809b0206 0x4e24380128067) (w 0xa0207fc7b702e2 0x7f441a40338066 0x3bc1478d008207 0x2d0412381031456))) (q (q (w 0x14cc2a38ccf12fe 0x34a081c31308a2 0x4017892501b2 0x2a40a440018162) (w 0x32400080c301de 0x1c08683950142 0xc4c2288103005f 0x2a601987b10136)) (q (w 0x1edc00381cf0f5d 0xc2054c0330152 0x3ea061c97f0356 0x6544c7864709a6) (w 0x219447e81ab0542 0x1c16e80f50062 0x17441380c3103e 0x30e0e787b68063)))) (q (q (q (w 0x2a41138031019d 0x1a018c0330032 0xa0401887bf10ea 0x1f8444083708063) (w 0x222a019cc870ff2 0xbc11485850e86 0xc4c04d8b5d066a 0x136c5148a5b0066)) (q (w 0xc430884510032 0x1f8404c891e805f 0x1406f8007021a 0x1fea002c031005e) (w 0xc400280cf0672 0x1d0c37a400580ba 0x167c2bc82fd0d9e 0xec3f5886f072a))) (q (q (w 0x114407f801909b6 0x1c00288830062 0xce26d8644805f 0x58c01980130f6d) (w 0x220c0178227019e 0xc400c8007000a 0x1c16e8d86800b 0x14018809b0186)) (q (w 0x1ef2002c7b5000e 0x1416240138c1a 0x1ebc72c80f1000b 0xc612187b6805f) (w 0x1194019c52f0501 0x14266804e8077 0x266003802f1106 0x26e3db84c50f79))))) (q (q (q (q (w 0x12054c4850f6d 0x2a400388831662 0xbc04c8005000e 0x64082804e805f) (w 0x13e0028007005e 0x182c00c84ab0c8d 0x14003802f01fa 0x26602787b68033)) (q (w 0x26400c835b0a01 0x13c0028007005e 0x14003804f0152 0x6672c87ae800b) (w 0x822017c00d0f7e 0x303c458404f8906 0x3f4222809997a2 0x824017860b000e))) (q (q (w 0x13c003402f8f6e 0x18cc017c7b7005e 0x24a054c005000e 0x218c0a6871b13e6) (w 0x594002812b1a2e 0x17f424280f71a1a 0x2a400384f310a2 0x164002402f805e)) (q (w 0x233c063894c80b3 0x1c0b180f700b2 0x140c4674059805e 0x111402c845d17de) (w 0xbc003816301ee 0x24e104809a80b3 0x1660178059000e 0x1c02c84830125)))) (q (q (q (w 0xf3c5b04059805e 0x13f409d83cd11be 0xcf446786e30a06 0xcfc0d08cbb1b1a) (w 0x58c07b8611000a 0x56a049c02f000e 0x24c3dd409b91ba 0x116c5b08a388153)) (q (w 0x2c7440a8c7d079e 0x233c279850309fa 0xcfc0d08cbb067a 0x1c0b180f7000a) (w 0x30e0548445005e 0x2a4061894f102d 0x24c10940a9805e 0x20041e7805a8127))) (q (q (w 0x134c2798b1d10de 0x32ec19e88cf0dc6 0x3dc002833f0342 0x1eec017800702c6) (w 0x21da02dc0a90126 0x237c5b08d510136 0x1b8c35f87570276 0x15465d86e10d12)) (q (w 0x434109802900ea 0x684017834d000e 0x2d2014c005067e 0x1b7406887a90556) (w 0x200440b8d65067a 0x16c24284830052 0x684003833f0c22 0x1ebc078800500b2))))))))) (q (q (q (q (q (q (q (q (w 0x181c07b80988053 0x1c2418029088a 0x1661d0857480ab 0xf3202ac0550411) (w 0x3dc3038c0f00b2 0x1543db4059800e 0x16433d852c80ab 0xa402a848509e6)) (q (w 0xa6017800702c6 0x58c16d804f0259 0xa4003802f01fa 0x182c68d88710f6e) (w 0xa601780070052 0xa43da402f846e 0x1d441ea8cb0809f 0x24b409d81f103be))) (q (q (w 0x3940a186e309b2 0xc4c5fd83370666 0x293c0d08007021a 0xa043d88005051a) (w 0x15601784511cb2 0x381401c889f0275 0x179c148884311a2 0x35f452d8335009a)) (q (w 0x28a430884db109a 0xc4c0028007021a 0xa441bb85ee8073 0x6044fa87670bce) (w 0x1360028007021a 0x1ee202ac0550f5d 0x4cc00780230eb2 0xe6c057835b1716)))) (q (q (q (w 0xcdc19988cd02ee 0x121c00283131092 0x13c3d880070f6e 0x154017800503b6) (w 0xfe450140238f5e 0xd241608af908e2 0xcf464b86dd0d0a 0x293c0d0833f09b6)) (q (w 0x2aa202ac005051a 0x5ec00d8a1500ae 0xa341878139105a 0x41a02bc0050342) (w 0x29bc26c8a770972 0x15c02f80e515f2 0x16602a80050342 0x56c43b82cd0281))) (q (q (w 0x90435c81e900c6 0x33840bf868f0cfe 0x43402c81ad1d36 0x141468a4f000e) (w 0x33a474d805680b3 0x15402c80050302 0x156228834d009e 0x8c02a80790f6d)) (q (w 0x12c43934023805e 0x38c0668b6b18a2 0x14003810d0116 0x1eba02aca290c22) (w 0xa416240238046 0x128c3bd40238046 0x143db802f0626 0x28540008e6e80af))))) (q (q (q (q (w 0x2844d980b904be 0xc01182bb072a 0x13c003810d0626 0x2ccc4b24001800a) (w 0x41bc87bb01ea 0x15c18984a30a76 0x1edc01780390f7e 0x8c15d80070052)) (q (w 0x132000c005009e 0xe6189804f0006 0xbc01c80010f71 0x2e401b87be8003) (w 0x7a40bc824501f2 0x1413280b300c6 0x40178313009e 0x13241e64037800e))) (q (q (w 0xe63378973106e 0x1eec0b481a51671 0x35f404584ad0b02 0x10d401c87bf109a) (w 0x1401b87470ef6 0x121c0178313009e 0x21243dc80070002 0x140038001090e)) (q (w 0x296c02a4001805e 0x8c15d861109b6 0xaf4399402f809e 0x1094031836b0776) (w 0x1efc027800511ba 0x19c40b64005805e 0x1c01782890f7e 0x143bd87b10046)))) (q (q (q (w 0x401487b7046e 0xbc5698362800b 0x143dc804d0612 0x8dc3d882db0312) (w 0x8c01480070f6e 0x16000804f0006 0x400281850f61 0x26f44124001800e)) (q (w 0x1d0c4b340059042 0x43d94007999e 0x2f7a000c04f0006 0x12742be80e71332) (w 0x31c23640238002 0xec46e878301ee 0x224c5f7803d0046 0x44ee836b0f7a))) (q (q (w 0x1fd404887e68047 0x1ef40068c6d0046 0xd0a011c001007a 0xa630389df0742) (w 0x8c017c60b0331 0x18a2011c2370002 0x31f410b80378002 0x2a7422f81ef0cb6)) (q (w 0xe600086070a6e 0xe746628af90ae5 0x3843568395066e 0x228c4f680668077) (w 0x13600086eb0c02 0xe5408b801b0221 0x1e4a00dc0650a46 0xb54494404f8046)))))) (q (q (q (q (q (w 0x15e00082b680ab 0x17ec02b83390225 0x424e857d17be 0x10642ce807e80b3) (w 0x11fc1c683b50ac2 0x16400280c7147a 0xe1402b88c704de 0x17b42fd853106d6)) (q (w 0x162c2be8bdf0ab2 0x34222849d0a76 0xce414040058002 0x1600287bc80b3) (w 0x1ebc02ac00100a9 0x1ef402e87b5000a 0xe14063811c800b 0x29c0ba405b888a))) (q (q (w 0x1ec0eb824d0952 0x4fc02180490f9a 0x11141c280c71152 0xa6455e81090c16) (w 0x18fc49d40438002 0x934298813d082a 0x75c2b2814f042a 0xe8c20c838d008a)) (q (w 0x2fbc28d8aaf0a06 0x10c54184ad098e 0x111405f8abd0356 0x4242c582990c16) (w 0x192c06e40438002 0x116000815714be 0x1acc15b81770439 0x1143d886770652)))) (q (q (q (w 0x116000858b0a76 0xa5c28580230085 0x13c0ab834d0f7a 0x1143d787bb000a) (w 0x1ef4002804f052e 0x1fe448e80428093 0xa5c022850b0fc2 0x175c21687808087)) (q (w 0x67c10b85b115c6 0x17ac5f78061056e 0x2c444c886b30c9e 0x111433b82730652) (w 0x10a02fc0010b16 0xa5c022805f0092 0x1ef4002804f0046 0x23dc0808b28800b))) (q (q (w 0x11141b580c700b6 0x1401840238c0e 0xc945884005846e 0x1f4419840318002) (w 0xad414d80010afa 0x1164cc82b90087 0x1274002862b01ce 0xce43cd40498002)) (q (w 0x42e440498092 0x41f58048809f 0x5844a288ce8093 0x237407b8783163a) (w 0x277402388eb06d6 0x12419c87f30906 0x2ec0148c7c808f 0x120c22289df001e))))) (q (q (q (q (w 0x233a014c8eb13ba 0x49407b805b82ca 0x1fd42418029088e 0xa602383390fe6) (w 0x12c445e83f9023d 0x296c1d28047895a 0xce44378d25067e 0x4002861109b6)) (q (w 0xe541b8873480bf 0x15e44728d3e80c3 0x16a42bb89fb0baa 0x2ad403087f909be) (w 0x70404785810612 0x149c25688df109a 0xfc430882bb0852 0x14ec27b8165000a))) (q (q (w 0x121c49f8447079a 0x17c3db83390002 0xa63c980490052 0xa4024c00107d5) (w 0x18ac01e80428053 0x12744cc82b9000a 0x322021c00101ce 0x1d8c3b686f515e2)) (q (w 0x136426a83370b4a 0x6d46928395134a 0x18d4578813a80bf 0x8f42ea85810c6e) (w 0x22b40ea860f1062 0x18042d383f1080e 0x25945088d310dd6 0x1efc0008577153a)))) (q (q (q (w 0x119415d805f0f76 0x18d2030c0050502 0x1bd425c80c9013a 0x26cc2ee85a50ec6) (w 0x269426c84d5148e 0x40da8d25072a 0x23242a782b680c7 0x160431b86350612)) (q (w 0x3cc30788310baa 0x103c20388ad086e 0x1bac30085a7071a 0x2a742bb89651422) (w 0x1843fe80630ff2 0x141408465007a 0x10e01480430002 0x186000803d0f61))) (q (q (w 0x10c3db80f90f7d 0x7ea014c7930052 0x1bdc0ff818d038e 0x15f472c82df050a) (w 0x156c000849d0576 0x10c01c87ba8087 0x27da01cc2810f6a 0x10e0008ac91b1e)) (q (w 0x18e07081e50681 0xa14184892700ed 0x16043fa8d7d05be 0x101440b80b70672) (w 0x1424e810d00c6 0xcb439240678002 0xb3408b86c900a6 0x2be401d815710ee))))))) (q (q (q (q (q (q (w 0x26cc11f405381c2 0xe546628835073a 0x2be43fe804d0ff2 0x14033805301c2) (w 0x6ac1f082c280a7 0x12742be828503fe 0x1de00082df01c2 0x14e014803900a6)) (q (w 0x206c0268409102d 0xe4014806700a6 0xce4204814a809b 0xe403b87b10a16) (w 0xc0201cc04d0052 0xb0406e404d8002 0x14e0008065022e 0x1eea033c0e114bd))) (q (q (w 0x169c102407793ca 0x42bb881b0c02 0x1e407487be80f3 0x55c23280770672) (w 0xe4014805900ce 0x5bc10d8a7e80b3 0x19e03288ab1a76 0x240c1118e5b06f9)) (q (w 0x19c04b8da7003a 0x1940da88ab1a76 0x14c3dd80010c22 0xa0429d8451000a) (w 0x28843eb8a82803b 0xa043da80050046 0xa401c8059003a 0x8e00083a4803b)))) (q (q (q (w 0x14e68e890305ed 0x27ec1ea89031b4d 0x14c30888df0382 0x14ec0328b2300c6) (w 0x384644861108a2 0xa400e8039000a 0x1ec452e87be80a7 0x14c4f287bb08ca)) (q (w 0xa400e803900b2 0xa60008a90803b 0x12c436b84cf1179 0x145c1668a290276) (w 0x184426d8c8714b6 0xf444d80448073 0x424e80050c56 0x401740458f26))) (q (q (w 0x1ebc029c793005f 0x1eba02cc01d0f6a 0x296c0234067803a 0x28a426d8d87109a) (w 0xc2416b8611190e 0x1efa023c0010c62 0x1416b8047139a 0x1edc3c980010532)) (q (w 0xc0a023c05900ce 0x121c18481b910f2 0x1e4c000862b0c62 0x14033800b008e) (w 0x116000801d008a 0x2c435186af14d5 0xcec19a81170dba 0x403280c11392))))) (q (q (q (q (w 0x1ec202cc281008f 0x414c87b501aa 0x154002845100b2 0x1600e804500ce) (w 0x7642685c31af9 0x4060801b0f75 0xfec6c387be80b3 0x43dd87b105a6)) (q (w 0x154002805900ca 0x114402280670016 0x2bda03bc0010a76 0x1edc3d8801b02a2) (w 0x2aca00dc0010f76 0x14ec00d40798002 0x1dc000800b08a2 0x14ec228800b00b2))) (q (q (w 0x1140338055000a 0x162446f40058002 0x407387928037 0x1400a83d8808b) (w 0x19e00287b280b3 0xf4a03bc0590f5d 0x1dc030401b8036 0x1461640778f26)) (q (w 0x12e001804a80f7 0x12c3f18b4f0fdd 0x1dc0028033002a 0x12e59188bc8067) (w 0x1ec203fc00507f9 0x12dc045c7bd16da 0x424e803300ce 0x4308801a811f)))) (q (q (q (w 0x12742be808f0116 0x6e000803300ce 0x1fc08982351111 0x1fe0008033095a) (w 0x18441e981c1107d 0x403f80670f7a 0xce01987b08117 0x1d4c2d88ca70789)) (q (w 0x3ac51684190bae 0x2982047ca270a36 0x23c00086770652 0x192410b860f0c42) (w 0x9cc33b819f0062 0x22c2c5803316da 0x1dc033801b00fe 0x1400a87bf0002))) (q (q (w 0xdac6cb401b8f5e 0x1de000819c8067 0xb3a03fc0010569 0x4169408b8002) (w 0x246000829c811f 0xa6a049c0010531 0x40c740978002 0x26e00081a28133)) (q (w 0x244204ec0010651 0x44e740a18002 0x2a60008916814f 0x225a057c001118d) (w 0x436d40b38002 0x2de0008acc816b 0x2b7a05cc0011595 0x401a40bb8002)))))) (q (q (q (q (q (w 0x2fe00082b2806b 0x27fa061c0011689 0x411140c78002 0x336000824e8193) (w 0x2bda069c0010be1 0x453340d58002 0x376000883e81b3 0x218206fc0011121)) (q (w 0x40ae40e38002 0x2e000800a81cb 0x462074c0010b8d 0x454e40eb8002) (w 0x3c60008a1e81df 0x255a079c00105ad 0x43d640f58002 0xf6000803c81f7))) (q (q (w 0xb7a073c00101cd 0x40cb40fd8002 0x30600080c081ff 0x23e2080c00105a9) (w 0x413c41038002 0x41e00083fa820b 0x42a088c0010b05 0x41e5410b8002)) (q (w 0x44e00d87b68003 0x156c07b84f300b5 0xce439d405b890a 0x1401e8015055e) (w 0x16e3c9811300b6 0x303c4a2809b0805 0x15dc24280f709e6 0x9fc04dc60708be)))) (q (q (q (w 0x19c001805b0672 0x26c3fc40f78226 0x44c01e805b01ee 0x26e00282c480b7) (w 0x19c001805b0f69 0x34d434381d480b7 0x16c3c940f78ada 0xcf406e801c80b7)) (q (w 0xbcc11080d8803b 0x7546be81e7047a 0x34d42b685810356 0x15dc29b800501d2) (w 0x3f402740d98c0e 0x44c02c87b1022b 0x96405d83648233 0x1ec4043816b0cba))) (q (q (w 0x164089878f0ab6 0xa5c3fd411b80b6 0x21c3de411d8ff2 0x164089811b023a) (w 0x7208dc05b0232 0x22ac69d816f0436 0x16c08c853b00ca 0xcc182401d8236)) (q (w 0xdc1e683cf0942 0x16742d5886f042e 0x181c0328b2301b2 0x1fe429b80ef08be) (w 0x3da00dc4650036 0x14dc00280e90fba 0x2882019c6070aee 0x16fc2e283cd07ca))))) (q (q (q (q (w 0x28410b8365006e 0x13cc0b580330b56 0x14dc077845f0c0e 0x19c00d867b0f76) (w 0x46c02c8113003a 0x1194140805b0232 0x22f4437401b8136 0x8c25d84b3060a)) (q (w 0x1a3c0db80c8803b 0xce06580c50d96 0x3a00dc01b0f5d 0x15400d40378122) (w 0x136026800e80ab 0x1e4c02cc02f0035 0x184c01983c480b7 0x15429d806500ea))) (q (q (w 0x16c03380c1144e 0x2c3dd87b70036 0x1409840338036 0x17d405b40058066) (w 0x175c66b85b1082a 0x9943bc843504ba 0xce279867504b2 0x335c2fa851f17a1)) (q (w 0xc24609899100e2 0x424019807186ae 0x2c02a860b0182 0xc402c858b0036) (w 0x10a420a40338cea 0x304c4c88cd70bea 0x162c33a801b0c16 0x106468a88be80b3)))) (q (q (q (w 0x94c12885d7029e 0x96402c80af157a 0x15430580c10126 0x42433a80310b16) (w 0x42403884f30036 0x3043de86750066 0x6c00580550c16 0xd3c1c34005800a)) (q (w 0x1b1404c86e1108e 0x14ec06880cb0dba 0xcec19a89c90c22 0x6c060806700b6) (w 0x14232828100aa 0x163d8807b0f6a 0x1400d80f10f69 0x404045400580f6))) (q (q (w 0x4243058053006a 0x3fc03f400b800a 0x1ed400580188037 0x6c041800e8017) (w 0x182c04981010216 0x2e00587b68033 0x372018c0050f71 0x3cc3c940338382)) (q (w 0xa1433b810480a7 0x40c0074055813a 0x182c00080be80b3 0xd7a02dc0fd0126) (w 0x10c03e877b0506 0x16407e834d005a 0x12407e80bb01be 0x44404240678016)))))))) (q (q (q (q (q (q (w 0x28c05585cd0866 0x3d4141808900d6 0xb4021807d0ef6 0xb607e834d0012) (w 0x30fa021c0df00b1 0x23242c2836b1312 0x18e46be84b10972 0x1ebc01680430612)) (q (w 0x111430880fd0f72 0x19c3d9800500b6 0xb63db800b0092 0x2c02cc0350091) (w 0xb63db802d000a 0x184425b803307a5 0x2c01680550f7a 0xb407887ae805b))) (q (q (w 0x162016c7b70016 0xb400587b7000a 0xb6009800b8f6a 0xcd450d8a5b000d) (w 0x1ee430884db0a66 0x73461a4007800a 0x1ebc3dd80930067 0x1e003879301ce)) (q (w 0x1f846c381bd0ff1 0x136c00389090f36 0x1e72c800b005a 0x1ec400581570071) (w 0x1e01680071cb2 0x1fea01cca8d0015 0x2724138405580ba 0x136c3088a5b1452)))) (q (q (q (w 0x16406087ae80b3 0x1c3d8800b0672 0x2a40d34007805a 0x16e2fe8b0a80b3) (w 0xe400580630091 0x6c0ec4067800e 0x1c07e87af0126 0x1194033848d161a)) (q (w 0x140058007007a 0x361c032804a807b 0x8c25887af011e 0x136c6438a2914b6) (w 0x12401e8611069a 0x2c003803900ce 0x24c019881c8047 0x201201cc005011e))) (q (q (w 0x136c01c80c70f56 0x1f1201cc08f1b0e 0x168c072876306de 0x21bc59188030496) (w 0x361c01c80650006 0x136c2328739011e 0xb40248063000a 0x1edc003800b0046)) (q (w 0x17a421f8906800f 0x1a2c05a8183140a 0x8e06d8a5e8017 0x121c073816501d9) (w 0xce401787ae805b 0x1e4c03087930f6a 0x24c08080be805f 0xf665587e28073))))) (q (q (q (q (w 0xe455e81c5015d 0xce43de87af0126 0x12606281d28073 0x30433280cb00ca) (w 0x12e00287ed16fe 0x142c025829f0079 0x1941b98048807b 0xf43d780c10196)) (q (w 0xc401780070072 0x99c3f140398672 0x12600c803d800e 0x24046cc818713d1) (w 0x1456286111c22 0xc402480190097 0xf200cc3390072 0x293201ec02f008e))) (q (q (w 0x1441a7883307ee 0xcec3708abd0356 0x2b140258093066a 0xbc7088019007a) (w 0xe430883390062 0x1b4c27980948033 0x142c08784810faa 0x2e7a01cc0070f1e)) (q (w 0x12b454c876f15da 0xe7c20c88d50d62 0x21c08a8065149a 0x1e3c01c83730f62) (w 0xc400c802f000e 0x8cc19e8768805f 0xe62998a1b0c22 0x1ec433d89470f65)))) (q (q (q (w 0x7201ec0070032 0x366419f81870072 0xc4003850b06e6 0x7600c802f007a) (w 0x1eba00cc0190f61 0x142c00c831d01aa 0x663da801d000e 0x7604981010065)) (q (w 0xbe0b2848701d9 0x1140038465058a 0x33a01cc7930032 0x14ba01ec4650672) (w 0x11607e87b10202 0xf400e801f044d 0x17a200fc01908ca 0x1b7421f82a3016a))) (q (q (w 0xcec114888b12b6 0x384419c85330466 0xc400c83350c22 0x7c297801d0f76) (w 0x1c02787b0803f 0x7e01c8045003e 0x3c05486ff0185 0x6201cc01b0086)) (q (w 0x14c29740138026 0x4b407581f4807b 0x121c0b281331716 0x1c01e8793000a) (w 0xf600c8465058a 0x8a44ad82a30015 0x184401885330466 0x2e37086dd0032)))))) (q (q (w 0x27c461380230051 0x27c419d83350016 0x184470880030182 0x1ebc19c80190062) (w 0x7c009803d0672 0x8e03087928017 0x2c8c61f403d8016 0x384644806506de)) (q (w 0x3812022c0190062 0x286c57f8d1d0bc6 0x142c022817d0382 0x322430880070006) (w 0x1ebc00c803101c2 0x6403c87b08033 0x2c009803d000e 0x7803e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1107991623890296872),(1,712789),(2,229),(3,127),(6,2089175),(10,2089172),(11,31133049948863736154619920),(13,101167016222760),(14,15503646760),(17,524312),(19,37782510923156366763040785),(20,378324911237775366),(22,123709353566248),(23,1013427026496004136),(24,100),(25,1040432681274720296),(26,1026874047126118425),(27,12013584516),(28,623986162184104622055218004008),(29,38084963784037000144150553),(31,74357719596926305678991495),(33,103366442139688),(38,101166076706948),(42,959372282068394048),(43,12617924772),(44,8412544057810600624169),(45,1026939476591927428),(46,16980287575),(47,311998672632244962617429778473),(54,84121834545192),(57,84121834528808),(59,11611185285),(63,12349489316),(71,12953526455),(72,1466515),(73,1499315),(75,1532083),(79,12483698833),(82,62871780490829527484792964),(83,17114259609),(89,140204578439352),(92,243222420511883282),(94,123153758814294),(96,12281454625),(97,117108324352147),(102,140204712902876),(105,77075810226494035534020631),(106,123708011634848),(113,140200686051463),(115,12416393256),(122,140750441873553),(124,140202833780889),(125,990910679573004421),(126,12953526312),(128,12416639016),(131,1148524020132683784),(136,1044936280230658088),(138,15101075496),(144,1032316),(145,1040432680737505320),(152,1736830),(154,14228111444),(157,1837537373954220110),(197,9445881440274957656089),(221,53332622712849),(229,100616522227752),(234,819750800901324841),(250,1026939476591558788),(254,38084963802056898225299532),(257,1148545463831027751),(264,1148555360443637937),(274,2089046),(277,123155503390753),(305,123617277034373528068292625),(320,1032278),(329,38084963802053049397657676),(351,38085775467805539186425881),(368,77077581330136376671658009),(374,864792845495762985),(407,1153051262549884977),(444,10805780496),(516,4649043430118823223321),(529,563003284902903825),(531,140754602909879),(574,140204243165388),(625,65289853135170859092639781),(695,1071984270166769830),(701,15638257704),(782,1153061707239055532),(790,37782953708079925550268453),(1063,10268893316),(1069,1148553160883421371),(1075,6913040431),(1085,932333093527847048),(1093,3320765255823988736044),(1139,140204578291884),(1147,38487470710809),(1158,88512363937800),(1168,140204243271899),(1181,9224480046622218576019),(1193,26391030841369),(1196,936844940499099784),(1200,609138438975003871658649239729),(1222,936832844864520327),(1229,1967621538818381207476031801409540),(1242,140754603131099),(1266,463918594066292761),(1272,391835709717291015),(1275,53327991848977),(1285,567485442510143532),(1292,140204712829133),(1330,68726725025851),(1360,9298167939327409692882),(1377,140754603008222),(1379,68725651284027),(1413,1026939476592181380),(1427,7674683292164526555269),(1440,68726255534157),(1443,463924644199129120),(1491,563000535318634528),(1511,17181958351),(1522,124809335447748),(1527,139103053717710),(1536,128108541542441),(1556,1148518522240155798),(1610,138003474981060),(1654,423386197419933721),(1694,140754603163879),(1724,56631157809239),(1744,53331481591816),(1772,240189082819664412155060797484),(1792,17114652897),(1804,15101280465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2e002805900fd 0xa02000c0010085 0x1c0904013800e 0xf3427f80cc8033) (w 0x28643348bcf17de 0x4ec131888a803f 0x2e9c6ec403d8962 0x2d1c211803d0a2e)) (q (w 0x564299833310ce 0xa4c0fe8d78807b 0x2d0401e80170836 0x1e4a00bc0070a66) (w 0x6400b87b7005a 0xc40098003026a 0xbc3db4003800e 0xe00187ae802f))) (q (q (w 0x1c20480070075 0xe00980030f5e 0x6600780b31275 0x62017c0070f7d) (w 0x72c16440198c0a 0xbc30280198032 0x156c29c834d0036 0x1400181010126)) (q (w 0x62001c0070262 0x181408080930036 0x6ec1bc81288033 0x216c00d84d3109e) (w 0x48c0888217012e 0x169c2bd860101ce 0x3c04880388037 0x39c039806d109e)))) (q (q (q (w 0xc1a687bb0036 0xbc00a801300ba 0xbc00a80e7002e 0x80c23840178f26) (w 0x15ec17084d319da 0xc3dd801b81c2 0x1ebc00b8013005e 0x209400c8014802f)) (q (w 0xcc00280070a72 0x4040498003069a 0x5e3d88003802e 0x6c0c580f50f19) (w 0x3844fb80fd0ce2 0x1ed400b80230f5e 0x5e0178003001a 0x1e6c0c5801b0ff1))) (q (q (w 0x19bc01680030fc2 0xbc00687b50fea 0x4543db40038006 0x1c00b81350006) (w 0x6407180008007 0x404302801d0a72 0x1401781350006 0x114400a4001800e)) (q (w 0x4d2000c02f0002 0x27c40144003800e 0x1bc034804c802f 0xdc0054019824e) (w 0x4093806f00d2 0x2c2c020803e8037 0x258200ec00503ea 0x2ac64a8be50422))))) (q (q (q (q (w 0x18044c6808907d2 0x2b2014c4330b4e 0x4dc230809f07d2 0xa400784490186) (w 0xa6219884f0252 0x3c04f81370185 0xa41f6898d015a 0x180449083cd0866)) (q (w 0x292007c84f0b4e 0x3e00783c7085a 0x180400780190039 0x20401540198b4e) (w 0x24841e640298702 0x2c9a015c5a70c02 0x10b4283808d10b6 0x6403780290056))) (q (q (w 0x7200cc5a70c02 0x169c300800f0036 0x239c108856e801f 0x10cc4ac80ad03aa) (w 0x169c30083a70056 0x1dc43d80010012 0x640078021004a 0x1eec013877b06f2)) (q (w 0x1ef4006805f0f26 0xbc3db822500ba 0x263d780070002 0xbc00480a70f25) (w 0x1402d800a8013 0x36844cd400b8002 0x19408b80b1006a 0x2f2007c0050002)))) (q (q (q (w 0x12b400787e701c2 0x45c005801101f6 0x3424682ed0456 0x1c032810d069a) (w 0x2e004802f0002 0x45c05880170069 0x3e002800100ca 0x2b1c47b84670c59)) (q (w 0x2f440c84e314ca 0x282c05c800f102a 0x96c0bb80570612 0x6ac4a981e704be) (w 0x35c058801f1852 0xbc006848d022e 0xaec0048065021a 0x400580c10126))) (q (q (w 0x2a82004c005000e 0x24011400b8bea 0x34f44da800a801f 0x19c44f287bb0c02) (w 0x3424687b10f5e 0x1ed4000805d021a 0x24017800f001a 0x19408387b08017)) (q (w 0x24005800f0002 0x260038135005e 0xbc00180f90f25 0x2b0c3dd40038012) (w 0x433789e509f2 0xbc00180130f5e 0xcbc0f4400b8012 0x11f470c81ab0b2a)))))) (q (q (w 0x13e42138c290c3a 0x1814049866f1802 0x194060811701ae 0xc70080050002) (w 0x3e004800b005e 0x1fdc02a82bf0ff1 0x2432002c005000e 0x43404780d501a6)) (q (w 0x4470080048023 0xaec032800d0f6a 0x2c01781350002 0x1c0048003001e) (w 0x54017400188a2 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h36 h44 h52 h56 h58 h59 h60 h64 h78 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u120 := (R (R (R Z3957 u14 14) u56 56) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1973 37),(R u121 Z3036 121)⟩,⟨Z286,(R u120 Z1224 120),Z2250,Z3318⟩,⟨(R u79 Z551 79),(R u85 Z1482 85),Z2425,Z3606⟩,⟨Z898,Z1756,Z2753,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u36 Z2024 36),(R u121 Z3137 121)⟩,⟨Z398,(R u121 Z1277 121),(R u101 Z2310 101),Z3413⟩,⟨Z601,Z1527,Z2478,Z3661⟩,⟨Z928,Z1808,Z2824,Z3931⟩⟩,⟨⟨(R u65 Z118 65),(R u31 (R u21 Z1131 21) 31),(R u57 Z2080 57),Z3188⟩,⟨(R Z455 u74 74),(R u31 Z1358 31),(R Z2354 u14 14),Z3488⟩,⟨(R u79 Z752 79),(R u31 (R Z1574 u15 15) 31),Z2551,Z3749⟩,⟨(R Z959 u17 17),(R u37 Z1875 37),(R u120 Z2890 120),Z4017⟩⟩,⟨⟨(R u36 Z159 36),Z1194,(R (R Z2168 u74 74) u122 122),(R Z3260 u95 95)⟩,⟨Z522,Z1432,Z2399,Z3524⟩,⟨(R u79 Z808 79),(R Z1654 u95 95),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩,⟨Z995,(R u101 Z1933 101),(R u57 Z2925 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R u121 Z3040 121)⟩,⟨(R u79 Z331 79),(R u120 Z1228 120),(R (R Z2270 u100 100) u124 124),Z3323⟩,⟨(R u79 Z557 79),Z1500,Z2429,Z3611⟩,⟨Z903,(R (R Z1760 u97 97) u100 100),(R (R Z2777 u53 53) u56 56),Z3909⟩⟩,⟨⟨(R u65 Z71 65),(R Z1102 u150 150),(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨Z403,(R u10 Z1296 10),(R u101 Z2320 101),Z3420⟩,⟨(R Z612 u74 74),Z1539,Z2484,Z3668⟩,⟨(R Z934 u81 81),(R (R Z1814 u97 97) u100 100),(R u120 Z2838 120),Z3939⟩⟩,⟨⟨(R u65 Z129 65),(R u31 (R u21 Z1143 21) 31),(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨(R u10 Z473 10),(R Z1389 u95 95),Z2366,Z3495⟩,⟨(R (R u79 Z773 79) u95 95),(R u31 (R Z1578 u15 15) 31),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3755⟩,⟨Z969,(R u101 Z1891 101),(R u120 Z2898 120),Z4025⟩⟩,⟨⟨Z172,(R Z1206 u56 56),Z2188,(R u120 Z3292 120)⟩,⟨(R Z534 u15 15),(R Z1443 u124 124),Z2409,Z3547⟩,⟨(R u79 Z812 79),Z1658,Z2639,Z3823⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4057⟩⟩⟩,⟨⟨⟨⟨Z35,Z4131,Z35,Z35⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u57 Z3106 57)⟩,⟨(R u79 Z346 79),(R u57 Z1245 57),(R u37 Z2278 37),Z3328⟩,⟨(R u10 Z567 10),Z1511,Z2444,Z3635⟩,⟨Z920,(R u36 Z1771 36),(R u120 Z2793 120),Z3917⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),Z2052,Z3168⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1336 u122 122),Z2332,Z3427⟩,⟨Z616,(R Z1550 u78 78),Z2488,Z3694⟩,⟨Z943,(R u36 Z1825 36),(R u120 Z2842 120),(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨Z149,(R u85 Z1167 85),Z2117,Z3211⟩,⟨(R (R u10 Z480 10) u14 14),(R Z1393 u95 95),(R Z2379 u78 78),Z3501⟩,⟨Z777,(R u31 Z1609 31),(R Z2588 u122 122),Z3769⟩,⟨Z980,(R u37 Z1906 37),(R u120 Z2906 120),Z4033⟩⟩,⟨⟨Z179,Z1216,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨Z542,Z1447,Z2414,Z3553⟩,⟨Z822,(R u36 Z1725 36),Z2644,Z3866⟩,⟨Z1020,Z1958,(R u121 Z2938 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4139,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1076,Z2011,(R u57 Z3118 57)⟩,⟨(R Z375 u136 136),(R u121 Z1265 121),(R u37 Z2290 37),Z3376⟩,⟨Z596,(R Z1521 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨Z924,(R u36 Z1775 36),Z2798,Z3924⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),(R u57 Z2067 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R (R Z1340 u74 74) u122 122),Z2343,Z3469⟩,⟨(R u79 Z657 79),(R u31 Z1560 31),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3742⟩,⟨Z954,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2858 u117 117),(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨Z155,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3239⟩,⟨Z515,Z1425,Z2387,Z3517⟩,⟨Z797,Z1646,(R Z2593 u122 122),Z3811⟩,⟨(R Z988 u81 81),(R u37 Z1911 37),(R u120 Z2910 120),Z4042⟩⟩,⟨⟨(R Z190 u100 100),Z1220,Z2219,Z3306⟩,⟨Z546,(R u31 (R u21 Z1458 21) 31),(R u79 Z2418 79),Z3598⟩,⟨Z894,Z1729,Z2677,Z3895⟩,⟨Z1029,(R u37 Z1969 37),(R u121 Z2942 121),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,(R u37 Z1974 37),(R u121 Z3037 121)⟩,⟨(R (R Z297 u69 69) u78 78),Z1225,Z2253,Z3319⟩,⟨Z554,(R u85 Z1490 85),(R u79 Z2426 79),Z3608⟩,⟨Z899,Z1757,Z2770,Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),Z2026,(R u121 Z3138 121)⟩,⟨Z400,(R Z1282 u81 81),(R u101 Z2311 101),Z3415⟩,⟨Z609,Z1530,Z2479,Z3663⟩,⟨Z929,Z1809,(R (R Z2829 u53 53) u56 56),Z3932⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),(R Z2086 u33 33),Z3199⟩,⟨(R u10 Z462 10),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2356,Z3489⟩,⟨(R u79 Z755 79),(R u31 Z1575 31),Z2560,Z3752⟩,⟨(R Z962 u17 17),(R u37 Z1879 37),(R u120 Z2892 120),Z4018⟩⟩,⟨⟨(R u36 Z160 36),Z1196,(R (R Z2169 u74 74) u122 122),(R Z3261 u95 95)⟩,⟨Z528,Z1434,(R Z2404 u15 15),Z3525⟩,⟨(R u79 Z809 79),(R Z1655 u95 95),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨Z1001,(R u101 Z1934 101),(R u57 Z2926 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1046 21),(R u101 Z1987 101),(R u121 Z3041 121)⟩,⟨(R u79 Z334 79),Z1235,(R (R Z2273 u100 100) u124 124),Z3325⟩,⟨Z558,Z1501,Z2435,Z3612⟩,⟨(R Z904 u17 17),(R (R Z1761 u97 97) u100 100),(R u120 Z2790 120),Z3910⟩⟩,⟨⟨(R Z87 u74 74),(R u85 Z1104 85),Z2046,Z3158⟩,⟨Z404,(R u10 Z1305 10),Z2325,Z3422⟩,⟨(R Z613 u74 74),Z1541,Z2485,Z3670⟩,⟨Z936,(R (R Z1815 u97 97) u100 100),(R u120 Z2839 120),(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z130 65),(R u31 (R u21 Z1144 21) 31),(R u121 Z2102 121),(R Z3207 u122 122)⟩,⟨(R u10 Z474 10),(R Z1390 u95 95),Z2367,Z3496⟩,⟨(R (R u79 Z774 79) u95 95),(R u31 (R Z1579 u15 15) 31),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3756⟩,⟨Z970,(R u101 Z1895 101),(R u120 Z2901 120),Z4026⟩⟩,⟨⟨Z173,Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3293⟩,⟨(R Z538 u15 15),(R Z1444 u124 124),Z2411,Z3548⟩,⟨(R u79 Z813 79),Z1712,Z2641,Z3824⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u121 Z2935 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4132,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R u57 Z3111 57)⟩,⟨(R Z349 u69 69),(R u57 Z1248 57),(R u37 Z2281 37),Z3351⟩,⟨Z570,Z1513,Z2450,Z3639⟩,⟨Z921,(R u36 Z1772 36),(R u120 Z2794 120),(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),(R u120 Z2053 120),Z3178⟩,⟨(R u10 (R u1 Z414 1) 10),(R (R Z1337 u74 74) u122 122),Z2335,Z3428⟩,⟨(R Z617 u74 74),(R u31 Z1554 31),(R u57 Z2490 57),Z3696⟩,⟨Z944,(R u36 Z1831 36),Z2849,(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1168 85),(R u10 Z2124 10),(R u31 Z3227 31)⟩,⟨(R (R u10 Z481 10) u14 14),Z1421,Z2382,Z3503⟩,⟨Z794,(R u31 Z1614 31),(R Z2589 u122 122),Z3773⟩,⟨Z982,(R u37 Z1907 37),(R u120 Z2907 120),Z4034⟩⟩,⟨⟨Z181,(R u120 Z1217 120),Z2205,Z3300⟩,⟨(R u79 Z543 79),(R u31 (R u21 Z1449 21) 31),(R u79 Z2415 79),Z3557⟩,⟨Z823,(R u36 Z1726 36),Z2645,Z3868⟩,⟨Z1023,(R u37 Z1959 37),(R u121 Z2939 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4140,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1077 21),(R u36 Z2016 36),(R u57 Z3124 57)⟩,⟨(R Z376 u136 136),(R u121 Z1268 121),(R Z2299 u173 173),Z3384⟩,⟨Z598,(R Z1523 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z925,Z1782,(R Z2804 u117 117),Z3925⟩⟩,⟨⟨(R u1 Z104 1),Z1128,(R u57 Z2070 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u65 Z446 65),Z1341,Z2346,Z3470⟩,⟨(R u79 Z660 79),(R u31 Z1562 31),Z2541,Z3743⟩,⟨Z955,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u120 Z2887 120),(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z156 36),Z1187,(R Z2164 u122 122),Z3242⟩,⟨Z516,Z1426,Z2388,Z3519⟩,⟨(R (R Z798 u14 14) u15 15),Z1647,Z2594,Z3813⟩,⟨Z989,(R u37 Z1913 37),(R u120 Z2911 120),Z4043⟩⟩,⟨⟨(R Z191 u100 100),(R u120 Z1221 120),Z2220,(R u120 Z3310 120)⟩,⟨Z547,(R u31 (R u21 Z1462 21) 31),Z2420,Z3601⟩,⟨Z895,Z1732,(R u120 Z2680 120),(R (R Z3896 u14 14) u78 78)⟩,⟨Z1031,(R u37 Z1970 37),(R u121 Z2943 121),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4117,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1040,(R Z1983 u167 167),(R u121 Z3038 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u120 Z1226 120),Z2256,Z3321⟩,⟨(R u79 Z555 79),(R u85 Z1493 85),(R u79 Z2427 79),Z3609⟩,⟨Z900,Z1758,Z2771,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u36 Z2029 36),(R u121 Z3143 121)⟩,⟨Z401,Z1288,(R u101 Z2313 101),Z3417⟩,⟨Z610,Z1533,Z2482,Z3665⟩,⟨(R Z930 u81 81),Z1811,(R (R Z2830 u53 53) u56 56),Z3933⟩⟩,⟨⟨(R u65 Z127 65),(R u31 (R u21 Z1140 21) 31),(R u121 Z2093 121),Z3204⟩,⟨(R u10 Z463 10),Z1375,Z2358,Z3491⟩,⟨(R u79 Z768 79),(R u31 (R Z1576 u15 15) 31),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3753⟩,⟨Z967,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2895 120),Z4019⟩⟩,⟨⟨(R u36 Z161 36),Z1199,Z2170,(R Z3262 u95 95)⟩,⟨Z532,Z1437,(R Z2406 u15 15),Z3545⟩,⟨(R u79 Z810 79),(R Z1656 u95 95),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u57 Z2927 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u101 Z1988 101),(R Z3050 u124 124)⟩,⟨(R u79 Z335 79),(R u57 Z1239 57),(R (R Z2274 u100 100) u124 124),Z3326⟩,⟨Z565,Z1504,Z2437,Z3613⟩,⟨(R Z906 u17 17),Z1765,(R u120 Z2791 120),Z3911⟩⟩,⟨⟨Z88,(R u85 Z1105 85),(R u120 Z2047 120),Z3166⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2329,Z3424⟩,⟨(R Z614 u74 74),Z1544,Z2486,Z3689⟩,⟨Z941,(R u36 Z1819 36),(R u120 Z2840 120),(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨(R u10 Z475 10),Z1391,Z2369,Z3498⟩,⟨(R (R u79 Z775 79) u95 95),Z1606,Z2583,Z3757⟩,⟨Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2902 120),Z4027⟩⟩,⟨⟨Z175,Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3294⟩,⟨(R u79 Z539 79),(R Z1445 u124 124),(R u79 Z2412 79),Z3550⟩,⟨Z820,(R u36 Z1723 36),Z2642,Z3825⟩,⟨Z1017,(R u101 Z1940 101),(R u121 Z2936 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R u57 Z3112 57)⟩,⟨Z353,(R u57 Z1251 57),(R u37 Z2284 37),Z3352⟩,⟨(R u10 Z576 10),Z1515,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨Z922,(R u36 Z1773 36),(R u120 Z2795 120),Z3922⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1110 85),(R u120 Z2057 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R Z1338 u74 74) u122 122),Z2340,Z3430⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u31 Z1557 31),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3697⟩,⟨Z945,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2850,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1171 85),(R u10 Z2126 10),(R u31 Z3231 31)⟩,⟨(R (R u10 Z484 10) u14 14),Z1422,Z2383,Z3505⟩,⟨Z795,Z1620,(R Z2591 u122 122),Z3774⟩,⟨(R Z983 u81 81),(R u37 Z1908 37),(R u120 Z2908 120),Z4035⟩⟩,⟨⟨Z184,(R u120 Z1218 120),Z2217,(R u120 Z3304 120)⟩,⟨(R u79 Z544 79),(R u21 Z1452 21),Z2416,Z3559⟩,⟨(R Z829 u78 78),(R u36 Z1727 36),Z2646,Z3871⟩,⟨Z1024,(R u37 Z1960 37),(R u121 Z2940 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),Z2020,(R Z3129 u53 53)⟩,⟨(R Z377 u136 136),(R u121 Z1271 121),(R u101 Z2304 101),Z3385⟩,⟨Z599,(R Z1524 u14 14),Z2467,Z3649⟩,⟨Z926,Z1785,Z2806,Z3929⟩⟩,⟨⟨(R u65 Z116 65),Z1129,(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R u31 Z1352 31),(R Z2351 u14 14),Z3471⟩,⟨(R (R Z669 u69 69) u78 78),(R u31 Z1566 31),Z2547,Z3746⟩,⟨Z956,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u120 Z2888 120),(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z157 36),Z1188,(R (R Z2166 u74 74) u122 122),Z3258⟩,⟨Z520,Z1428,Z2390,Z3521⟩,⟨(R (R Z800 u14 14) u15 15),Z1648,Z2610,Z3816⟩,⟨Z990,(R u37 Z1914 37),(R u57 Z2923 57),Z4048⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1222,Z2221,(R Z3313 u124 124)⟩,⟨Z548,(R u21 Z1464 21),(R u79 Z2421 79),Z3603⟩,⟨Z896,(R Z1737 u33 33),(R u120 Z2686 120),Z3900⟩,⟨Z1036,(R u37 Z1971 37),(R u121 Z2944 121),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4122,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1041,(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u120 Z1227 120),Z2262,Z3322⟩,⟨(R u79 Z556 79),(R Z1496 u95 95),(R u79 Z2428 79),Z3610⟩,⟨Z901,(R (R Z1759 u97 97) u100 100),(R (R Z2776 u53 53) u56 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4167,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R Z2035 u56 56),(R u121 Z3144 121)⟩,⟨Z402,(R u10 Z1294 10),(R u101 Z2317 101),Z3418⟩,⟨Z611,Z1537,Z2483,Z3666⟩,⟨(R Z932 u81 81),(R (R Z1813 u97 97) u100 100),(R u120 Z2837 120),Z3938⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨(R u10 Z469 10),(R Z1388 u95 95),Z2361,Z3493⟩,⟨(R (R u79 Z771 79) u95 95),(R u31 (R Z1577 u15 15) 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3754⟩,⟨Z968,(R u101 Z1889 101),(R u120 Z2897 120),Z4024⟩⟩,⟨⟨Z162,(R Z1205 u56 56),Z2185,(R Z3263 u95 95)⟩,⟨(R Z533 u15 15),(R Z1442 u124 124),(R Z2408 u15 15),Z3546⟩,⟨(R u79 Z811 79),(R Z1657 u95 95),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3822⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u57 Z2928 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4126,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1995 101),Z3105⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),(R (R Z2275 u100 100) u124 124),Z3327⟩,⟨(R u10 Z566 10),Z1507,Z2439,Z3632⟩,⟨(R Z908 u17 17),(R u36 Z1770 36),(R u120 Z2792 120),Z3916⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1106 85),(R u120 Z2051 120),Z3167⟩,⟨Z406,Z1325,Z2330,Z3425⟩,⟨(R Z615 u74 74),(R Z1547 u78 78),Z2487,Z3690⟩,⟨Z942,(R u36 Z1822 36),(R u120 Z2841 120),(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨Z147,(R u85 Z1159 85),(R Z2112 u97 97),(R Z3210 u122 122)⟩,⟨(R u10 Z479 10),(R Z1392 u95 95),Z2372,Z3500⟩,⟨(R (R u79 Z776 79) u95 95),(R u31 Z1608 31),Z2586,Z3765⟩,⟨Z972,Z1905,(R u120 Z2903 120),Z4032⟩⟩,⟨⟨Z178,(R u120 Z1215 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3298 120)⟩,⟨Z541,(R Z1446 u124 124),Z2413,Z3551⟩,⟨Z821,(R u36 Z1724 36),Z2643,Z3854⟩,⟨Z1018,(R u101 Z1941 101),(R u121 Z2937 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2000 101),(R u57 Z3117 57)⟩,⟨Z373,(R Z1256 u17 17),(R u37 Z2287 37),Z3372⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642⟩,⟨Z923,(R u36 Z1774 36),Z2797,Z3923⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R (R Z1339 u74 74) u122 122),Z2341,Z3445⟩,⟨(R u79 Z656 79),(R u31 Z1558 31),(R u121 Z2516 121),Z3703⟩,⟨Z946,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2851,(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1180 u95 95),(R u10 Z2135 10),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1423,Z2385,Z3506⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3810⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),(R u120 Z2909 120),Z4041⟩⟩,⟨⟨(R Z189 u100 100),Z1219,Z2218,(R u120 Z3305 120)⟩,⟨(R u79 Z545 79),(R u21 Z1456 21),(R u79 Z2417 79),Z3560⟩,⟨Z883,(R u36 Z1728 36),(R u120 Z2674 120),Z3872⟩,⟨Z1027,(R u37 Z1961 37),(R u121 Z2941 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u36 Z2022 36),(R u121 Z3132 121)⟩,⟨Z389,(R u121 Z1274 121),(R u101 Z2307 101),Z3412⟩,⟨Z600,(R Z1525 u14 14),Z2474,Z3651⟩,⟨Z927,(R Z1791 u33 33),Z2823,Z3930⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1130 21),(R u57 Z2076 57),Z3187⟩,⟨(R u65 Z450 65),Z1355,(R Z2353 u14 14),Z3473⟩,⟨(R u79 Z751 79),(R u31 Z1571 31),Z2548,Z3747⟩,⟨(R Z957 u17 17),(R u37 Z1873 37),(R u120 Z2889 120),(R (R Z3960 u14 14) u78 78)⟩⟩,⟨⟨Z158,Z1193,(R (R Z2167 u74 74) u122 122),(R Z3259 u95 95)⟩,⟨Z521,Z1431,Z2394,Z3522⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1653 u95 95),Z2613,Z3817⟩,⟨Z992,(R u101 Z1932 101),(R u57 Z2924 57),Z4049⟩⟩,⟨⟨Z285,(R u120 Z1223 120),Z2222,Z3317⟩,⟨(R u79 Z550 79),(R u85 Z1481 85),(R u79 Z2424 79),Z3604⟩,⟨Z897,Z1755,(R (R Z2697 u100 100) u124 124),Z3901⟩,⟨Z1037,(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122),Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
