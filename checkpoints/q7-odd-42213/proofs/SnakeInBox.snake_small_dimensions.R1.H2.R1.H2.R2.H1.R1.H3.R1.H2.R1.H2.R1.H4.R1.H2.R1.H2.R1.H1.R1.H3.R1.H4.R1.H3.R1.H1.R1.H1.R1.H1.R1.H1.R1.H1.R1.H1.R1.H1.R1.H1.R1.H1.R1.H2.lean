import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654620758136) (lf 57349) (lf 57349)) (lf 12282405043) (lf 51133398294557) (lf 3277077)) (node (lf 112710479126669) (lf 1564735) (lf 1585320401457348688) (lf 3408201)) (node (lf 1286173) (lf 1646665) (lf 68726792429613) (lf 3539315)) (node (lf 1333088032240467976) (lf 53331750412361) (lf 1711436586065690716) (lf 117659019165736))) (node (node (lf 4630814725) (lf 101167217918116) (lf 139103053766869) (lf 3326245)) (node (lf 115460667555987) (lf 21475344432) (lf 15436906723) (lf 3424597)) (node (lf 29140078370853) (lf 647245) (lf 140203773452463) (lf 3506557)) (node (lf 1532079) (lf 6107586579) (lf 1153060608667254972) (lf 116560447045686))) (node (node (lf 891803995215036551) (lf 101717107974297) (lf 53332690034775) (lf 3326251)) (node (lf 83417800140907063963435012) (lf 117111747322053) (lf 1062975421309026468) (lf 3375457)) (node (lf 125906229502117) (lf 6241755149) (lf 1859795) (lf 136349106503696)) (node (lf 15906218125) (lf 121510330785989) (lf 1153061708313116862) (lf 117661971955796))) (node (node (lf 84122371432583) (lf 12685107355) (lf 123710025195735) (lf 3359035)) (node (lf 5838921735) (lf 56629748359175) (lf 1071984270166769830) (lf 3408231)) (node (lf 127005338443943) (lf 7449747535) (lf 2056315) (lf 92369446043676)) (node (lf 26941189333009) (lf 6376104027) (lf 3326211) (lf 136354475212896)))) (node (node (node (lf 1204357) (lf 12282388627) (lf 68725987057741) (lf 3473689)) (node (lf 113809185431687) (lf 4228309039) (lf 141302345490593) (lf 3539273)) (node (lf 1279072873654419468) (lf 12101424440460528091144) (lf 139104127590573) (lf 3424633)) (node (lf 128104447385737) (lf 12396644407632502292496) (lf 208915598770268) (lf 138549740404776))) (node (node (lf 13221601413) (lf 4228309043) (lf 139103322218709) (lf 3309863)) (node (lf 46731190509587) (lf 2621488) (lf 59930162274341) (lf 3359063)) (node (lf 55528894341157) (lf 1794253) (lf 131407076245678) (lf 3408255)) (node (lf 3288702989) (lf 14698602707) (lf 1720444884832075838) (lf 126456051843126))) (node (node (lf 40133852209159) (lf 136901614297241) (lf 69825498701911) (lf 3375413)) (node (lf 3691192339) (lf 125907571875973) (lf 61029808136231) (lf 3514795)) (node (lf 1026919682631073957) (lf 15906513101) (lf 2039929) (lf 98966247473176)) (node (lf 7449485359) (lf 120960574963908) (lf 141304358969569) (lf 136353669906516))) (node (node (lf 84122371432581) (lf 16845856923) (lf 140202833862863) (lf 3440961)) (node (lf 10738671752) (lf 118211393167559) (lf 128108608659625) (lf 3178861)) (node (lf 127005875298439) (lf 7449862223) (lf 8523833435) (lf 116558702215196)) (node (lf 3288702993) (lf 14967087323) (lf 3514795) (lf 1867876)))) (node (node (node (lf 872488965) (lf 169328347856932) (lf 51132995575837) (lf 3490077)) (node (lf 6493974569610265067656) (lf 8523341871) (lf 1153045214564941984) (lf 3260747)) (node (lf 1288081174635429902) (lf 128106595147973) (lf 138554371571884) (lf 3539321)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 139105067180221) (lf 123157382692916))) (node (node (lf 4764803079) (lf 101717107957927) (lf 139103322218653) (lf 3424553)) (node (lf 46731190542357) (lf 55531042054213) (lf 1603340847750348836) (lf 3490135)) (node (lf 10773348927599370608644) (lf 5436448837) (lf 1007667) (lf 85771570872336)) (node (lf 11068532859376786243596) (lf 1744981) (lf 141304358887647) (lf 139650191573046))) (node (node (lf 40134925950981) (lf 136901614182553) (lf 8523620447) (lf 3506485)) (node (lf 712729) (lf 954875284611965060) (lf 1612349146650951718) (lf 3342691)) (node (lf 56628540153895) (lf 13758931085) (lf 3080313) (lf 117657945423896)) (node (lf 11879702695) (lf 5839151175) (lf 141304157634784) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 139100906021021) (lf 1144037465621479638) (lf 3178821)) (node (lf 101165808427144) (lf 118210990497927) (lf 136904835899593) (lf 3342701)) (node (lf 1035927981531652230) (lf 14966972615) (lf 17114833147) (lf 126454307012636)) (node (lf 97318457409704) (lf 14698569883) (lf 3211529) (lf 1884262)))) (node (node (node (lf 2483134469) (lf 101716973740197) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 172051) (lf 140200551866551) (lf 1859683) (lf 3293521)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 61029808201775) (lf 3375485)) (node (lf 483375) (lf 5839167571) (lf 1153060609606910172) (lf 136351522422836))) (node (node (lf 11208302727) (lf 101167352135846) (lf 139103053652125) (lf 3162411)) (node (lf 29139004465157) (lf 55531042021381) (lf 130307497435301) (lf 3244381)) (node (lf 99517145063557) (lf 6241755205) (lf 1666398938913718322) (lf 116557896908816)) (node (lf 12684992677) (lf 1531274456545771540) (lf 140203773386943) (lf 1638472))) (node (node (lf 40134926082057) (lf 4228341811) (lf 69825364418639) (lf 3424567)) (node (lf 712723) (lf 47834058006599) (lf 131407143297191) (lf 3457381)) (node (lf 10846928735012546469894) (lf 8707854109071898083468) (lf 140754200363192) (lf 1245208)) (node (lf 16040452263) (lf 14430126278) (lf 3227907) (lf 139652339056726))) (node (node (lf 7379454317793297612932) (lf 139100905906333) (lf 1843297) (lf 3211591)) (node (lf 10404369013426366930962) (lf 127008023044231) (lf 1117020816129425608) (lf 3342703)) (node (lf 26940786663433) (lf 14966972559) (lf 17114816699) (lf 139648446742556)) (node (lf 3557187603) (lf 53332555817045) (lf 3326223) (lf 2031736))))) (node (node (node (node (node (lf 155655) (lf 139654889193596) (lf 155655) (lf 155655)) (lf 12550840499) (lf 53332555767885) (lf 3375385)) (node (lf 112710479093893) (lf 4228341815) (lf 193520556818512) (lf 3424585)) (node (lf 51129237069845) (lf 44535120453701) (lf 1639370194458083372) (lf 3252619)) (node (lf 1333091880732508168) (lf 53331750395977) (lf 208915598884972) (lf 123156577386536))) (node (node (lf 11074084997) (lf 103366241173668) (lf 121510733455517) (lf 3162407)) (node (lf 29138736029715) (lf 21475344432) (lf 1876069) (lf 3473749)) (node (lf 29139809902597) (lf 745551) (lf 131407143362735) (lf 3539325)) (node (lf 12483674284) (lf 14430150867) (lf 2089087) (lf 117659958689846))) (node (node (lf 1122313) (lf 136901614297269) (lf 69825498701915) (lf 3391789)) (node (lf 83418980732527781374738436) (lf 125907840344261) (lf 1062977070777794724) (lf 3408225)) (node (lf 125905692565637) (lf 7315496973) (lf 1859763) (lf 138548129792016)) (node (lf 1433647) (lf 120960574963908) (lf 1148555359906676926) (lf 123159530176596))) (node (node (lf 110510650499207) (lf 16845873339) (lf 140202833862875) (lf 3350935)) (node (lf 1253401) (lf 56630687948871) (lf 1071983720075411622) (lf 3424615)) (node (lf 100616656707719) (lf 6375989319) (lf 8523849851) (lf 98966515908636)) (node (lf 3288719377) (lf 8255152219) (lf 3350935) (lf 138553498501216)))) (node (node (node (lf 1204359) (lf 837769598330101906) (lf 53332555702301) (lf 3490073)) (node (lf 113261375774854) (lf 516151) (lf 141302345474209) (lf 3162443)) (node (lf 990879889489084556) (lf 1477220814650114056) (lf 130307497500845) (lf 3449251)) (node (lf 6789194545579406164104) (lf 123709085573321) (lf 141304224768237) (lf 139649252048936))) (node (node (lf 13221798021) (lf 3691405351) (lf 123709890928797) (lf 3326247)) (node (lf 46732801122323) (lf 1613893) (lf 1603340847750594628) (lf 3408215)) (node (lf 55528894275589) (lf 1794255) (lf 139654017433774) (lf 3441023)) (node (lf 7315267629) (lf 14430134419) (lf 1720444884831944766) (lf 1490998))) (node (node (lf 40134925950983) (lf 101716973658265) (lf 6510338135) (lf 3391797)) (node (lf 5838675987) (lf 125908377247941) (lf 1612349146651181126) (lf 3539297)) (node (lf 1026915284316102788) (lf 14027432077) (lf 3080313) (lf 100065759117336)) (node (lf 4228243495) (lf 14765695172) (lf 141304224751841) (lf 138552693194836))) (node (node (lf 110510650499205) (lf 9224227824150620029082) (lf 140202699612375) (lf 3506497)) (node (lf 12349341849) (lf 127007486189767) (lf 136904835915977) (lf 3195245)) (node (lf 819750800968704134) (lf 14027448519) (lf 8523833403) (lf 117658213859356)) (node (lf 3288670225) (lf 16846135515) (lf 3547567) (lf 136354743648356)))) (node (node (node (lf 1409359877) (lf 169328347856916) (lf 68725718556701) (lf 3522845)) (node (lf 7674638247921714299016) (lf 1040447) (lf 9445746397716005126304) (lf 3293515)) (node (lf 88521223381137) (lf 128106595131529) (lf 1957999) (lf 3187075)) (node (lf 8560118009301034107016) (lf 123709085524113) (lf 141304224653533) (lf 125356405981236))) (node (node (lf 122887) (lf 105015777091751) (lf 139103053717709) (lf 3457321)) (node (lf 29138736029701) (lf 46734143692805) (lf 130307766132933) (lf 3539287)) (node (lf 99517413531813) (lf 6241787981) (lf 811091) (lf 92368640737296)) (node (lf 11879686309) (lf 51132995624981) (lf 141304358887615) (lf 123158724870216))) (node (node (lf 22541666230281) (lf 833265998702641304) (lf 69825364451415) (lf 3522869)) (node (lf 3691192327) (lf 1026932878649892996) (lf 131407277777095) (lf 3375461)) (node (lf 56627600613383) (lf 15906611405) (lf 3080313) (lf 123155503644696)) (node (lf 12819243183) (lf 1540282755446358086) (lf 3162371) (lf 1753174))) (node (node (lf 110511187435657) (lf 103915996946589) (lf 1144037465621479630) (lf 3227973)) (node (lf 1946378259) (lf 127007083520135) (lf 136904835899561) (lf 3211631)) (node (lf 1384489) (lf 16040714439) (lf 16980599003) (lf 1277980)) (node (lf 1466419) (lf 16846119067) (lf 3326217) (lf 136354877866086)))) (node (node (node (lf 4630618117) (lf 103916265447589) (lf 123709890978005) (lf 3195173)) (node (lf 417811) (lf 140200551833775) (lf 6913040483) (lf 3342673)) (node (lf 88521156264080) (lf 1044945627757707400) (lf 1648378493358686254) (lf 3391869)) (node (lf 163831125229612) (lf 6107603027) (lf 1153060609606910140) (lf 138550545711156))) (node (node (lf 13355786375) (lf 104465954168998) (lf 8265136760400524181660) (lf 3195179)) (node (lf 46731190509573) (lf 11953868503918762827780) (lf 1062977070778040516) (lf 3277149)) (node (lf 125906229469349) (lf 7315497029) (lf 2056419) (lf 117657408552976)) (node (lf 11611185293) (lf 1531270608053633044) (lf 1153061709118554334) (lf 136352864600136))) (node (node (lf 79790579942186610048679940) (lf 8254906427) (lf 6376054863) (lf 3473719)) (node (lf 5838921747) (lf 56630151028807) (lf 1071984270166999238) (lf 3506533)) (node (lf 10847144912193109417990) (lf 1695823) (lf 17181909176) (lf 136349643374616)) (node (lf 16040583343) (lf 14899929286) (lf 3252619) (lf 125359358771296))) (node (node (lf 9887797121270329483268) (lf 851282596235411612) (lf 1585320401457348688) (lf 3227975)) (node (lf 120407060603027) (lf 963883583378350214) (lf 1049465172316979368) (lf 3482023)) (node (lf 26940786647049) (lf 16040714383) (lf 1144052860663316666) (lf 98967321215016)) (node (lf 3959873587) (lf 68725987057755) (lf 3522833) (lf 2064508))))) (node (node (node (node (lf 141838207991812) (lf 12148170899) (lf 68725987057749) (lf 3408153)) (node (lf 918828892453707908) (lf 516155) (lf 193520556802128) (lf 3457353)) (node (lf 51129237020685) (lf 40136939708425) (lf 1639378441399271468) (lf 3375481)) (node (lf 1333091880732491784) (lf 53331750363153) (lf 208915598884956) (lf 1376296))) (node (node (lf 13221568645) (lf 103366442524836) (lf 139103053766813) (lf 3211559)) (node (lf 46730922074131) (lf 2621502) (lf 59930162520101) (lf 3490133)) (node (lf 55528894308389) (lf 181425459019852) (lf 140203773255855) (lf 3359103)) (node (lf 1417261) (lf 14698586323) (lf 69826438225983) (lf 123157516910646))) (node (node (lf 40133315338247) (lf 101717107875993) (lf 6510338139) (lf 3326257)) (node (lf 83418980840616371454885892) (lf 125908377215173) (lf 1892455) (lf 3440993)) (node (lf 125906229436549) (lf 14027432133) (lf 1728691) (lf 85772107743256)) (node (lf 3288719399) (lf 14765695186) (lf 141304359002361) (lf 126458065109076))) (node (node (lf 92919001325703) (lf 16845889723) (lf 123710025162959) (lf 3375425)) (node (lf 153933305774088) (lf 56630687883271) (lf 136904835916005) (lf 3457383)) (node (lf 127005875314855) (lf 7449731143) (lf 8389615707) (lf 100066027552796)) (node (lf 3288703017) (lf 6241869851) (lf 3416479) (lf 139653010145376)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 68725987057693) (lf 3522841)) (node (lf 26939175837705) (lf 8523341879) (lf 1153045214564942032) (lf 3195211)) (node (lf 990895282853224588) (lf 1477224663142154248) (lf 139104127393965) (lf 3473785)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 141304224768221) (lf 100067638165556))) (node (node (lf 882795696314450053) (lf 4228309031) (lf 139103322218701) (lf 3375401)) (node (lf 15944596496389) (lf 46734412161093) (lf 1603340847750594596) (lf 3424599)) (node (lf 10773132750418941878276) (lf 14631420108) (lf 1007715) (lf 3506559)) (node (lf 7315234853) (lf 14698569875) (lf 1720444884026638398) (lf 136351656640566))) (node (node (lf 22541666164741) (lf 136901614280873) (lf 69825498701903) (lf 3424565)) (node (lf 204807) (lf 125907840311429) (lf 1612349146651181094) (lf 3162467)) (node (lf 1368103) (lf 14832738501) (lf 3080313) (lf 109961363914776)) (node (lf 7449468967) (lf 1761367) (lf 141304291885280) (lf 139652204838996))) (node (node (lf 92919001325701) (lf 103916399665309) (lf 140202699579599) (lf 3522881)) (node (lf 12349284488) (lf 113812943986823) (lf 136904835915945) (lf 3244397)) (node (lf 1035927981531660455) (lf 14966989007) (lf 8255135803) (lf 123155772080156)) (node (lf 11215841098488869093392) (lf 14832853147) (lf 3383707) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 1387137825643986964) (lf 68725718491165) (lf 3359007)) (node (lf 7674638256168252850316) (lf 69823216672815) (lf 1153045214564843680) (lf 3342667)) (node (lf 123705863938201) (lf 1044949476249747652) (lf 69826438291535) (lf 3219847)) (node (lf 385069) (lf 1008921229322191048) (lf 141304224522429) (lf 126455917625396))) (node (node (lf 319495) (lf 855785096552530086) (lf 121510330736797) (lf 3506473)) (node (lf 46730922074117) (lf 55530236715013) (lf 130307766132901) (lf 3178845)) (node (lf 95119098552453) (lf 7315529805) (lf 811059) (lf 98965710602256)) (node (lf 12685025453) (lf 51132995510293) (lf 141304358756543) (lf 125357748158536))) (node (node (lf 40133852274697) (lf 1116994424628740264) (lf 6376087639) (lf 3359031)) (node (lf 5838675975) (lf 1026937276964839556) (lf 128108608413863) (lf 3391845)) (node (lf 56628540203047) (lf 14832738445) (lf 141303956185273) (lf 125354526933016)) (node (lf 12819226791) (lf 122060220809414) (lf 3187075) (lf 136353804124246))) (node (node (lf 110512261243017) (lf 139100905971885) (lf 1144037465621446862) (lf 3293509)) (node (lf 3959660571) (lf 127008023109831) (lf 128108474212521) (lf 3285391)) (node (lf 26940786663461) (lf 13893165199) (lf 16980598971) (lf 136349911810076)) (node (lf 3691421747) (lf 9224371956933029675162) (lf 3178765) (lf 138553901154406)))) (node (node (node (lf 2483200005) (lf 846777897163571364) (lf 139103322218715) (lf 3260709)) (node (lf 12013756563) (lf 105015844192430) (lf 194620404039779) (lf 3375445)) (node (lf 123156108116112) (lf 1044949476249747592) (lf 1648386740299874350) (lf 3416479)) (node (lf 1433773) (lf 5704933395) (lf 1153060609606779068) (lf 139650057355316))) (node (node (lf 13355835527) (lf 104465887019174) (lf 9298154428528259072156) (lf 3244331)) (node (lf 46732801187861) (lf 11953940561512800755716) (lf 1062977070778040484) (lf 3342685)) (node (lf 125905424130181) (lf 5167947789) (lf 2056403) (lf 125353990062096)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 1153061709118554302) (lf 138551887888456))) (node (node (lf 79791760533807327459983364) (lf 11585104751532957909018) (lf 8523604055) (lf 3506487)) (node (lf 712711) (lf 56630687899719) (lf 1071984270166999206) (lf 3539301)) (node (lf 100617059377319) (lf 5436465223) (lf 16712007864) (lf 138548666662936)) (node (lf 1450033) (lf 122060220809414) (lf 3260675) (lf 126458870415456))) (node (node (lf 86321394720901) (lf 1135011022429913260) (lf 1585320401457348688) (lf 3342663)) (node (lf 119859250954395) (lf 1035941177416278150) (lf 1941613) (lf 3359091)) (node (lf 10920688686960707141640) (lf 8781650092566125265038) (lf 2072701) (lf 100066832859176)) (node (lf 3691405331) (lf 53332555816989) (lf 3178773) (lf 2080894))))) (node (node (node (node (lf 1106053) (lf 12550856883) (lf 53332555767837) (lf 3424537)) (node (lf 9961593105863934074886) (lf 8523341883) (lf 141302345490653) (lf 3490121)) (node (lf 1279072873654468628) (lf 1477224663142154308) (lf 139104127590605) (lf 3408249)) (node (lf 101716168335525) (lf 12396576851988690042896) (lf 1711436586065690716) (lf 136350717116456))) (node (node (lf 11074117765) (lf 1499191) (lf 123709890928845) (lf 3227943)) (node (lf 29139004465171) (lf 21475344432) (lf 55531981545509) (lf 3539285)) (node (lf 55528088969221) (lf 1695949) (lf 139654017630414) (lf 3383707)) (node (lf 3288703013) (lf 14295916691) (lf 1720444884832075870) (lf 125356540198966))) (node (node (lf 22541666164743) (lf 136901614297257) (lf 53332690001999) (lf 3309875)) (node (lf 204819) (lf 117111478853765) (lf 56631493189671) (lf 3490145)) (node (lf 810742502202318980) (lf 14832771277) (lf 137454121795762) (lf 92369177608216)) (node (lf 4228259887) (lf 14295908548) (lf 141304359002337) (lf 1736788))) (node (node (lf 110511187370119) (lf 12550824091) (lf 140202833862871) (lf 3408193)) (node (lf 101165808427144) (lf 12027736546106405347334) (lf 128108608659657) (lf 3539303)) (node (lf 127005875364007) (lf 5302181903) (lf 8389615675) (lf 109961632350236)) (node (lf 26941055115281) (lf 6376087635) (lf 3449251) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 68725718556749) (lf 3326235)) (node (lf 10035389090457605750796) (lf 516143) (lf 1013431976714698912) (lf 3244363)) (node (lf 778303) (lf 1477224663142137864) (lf 130307430383788) (lf 3506553)) (node (lf 8560118005452542083208) (lf 123709085556937) (lf 139105067180253) (lf 109963242962996))) (node (node (lf 73735) (lf 1396149973036711974) (lf 123709890863261) (lf 3408169)) (node (lf 29139004497941) (lf 55530505183301) (lf 1603336999258325028) (lf 3473751)) (node (lf 10773348923201055662084) (lf 1679437) (lf 1007699) (lf 3539327)) (node (lf 7315234829) (lf 981902380739747986) (lf 141304358985967) (lf 138550679928886))) (node (node (lf 40133852209157) (lf 136901614280857) (lf 6510338127) (lf 3473717)) (node (lf 450585) (lf 125908377182341) (lf 1612345298024710182) (lf 3309923)) (node (lf 56628003282983) (lf 15906480325) (lf 3080313) (lf 116558433779736)) (node (lf 7449600047) (lf 52232641470535) (lf 141304291852512) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 139100906021045) (lf 1008928926708973774) (lf 3547567)) (node (lf 101165808427144) (lf 127008023060679) (lf 128108608430249) (lf 3309933)) (node (lf 1035923583082487942) (lf 16040730831) (lf 13946306041455445753914) (lf 125354795368476)) (node (lf 97318390276241) (lf 16846151899) (lf 3178761) (lf 139653278580836)))) (node (node (node (lf 4630585349) (lf 169328347742228) (lf 105181121531399715726917660) (lf 3522847)) (node (lf 7674638256168252850312) (lf 8523341879) (lf 1153045214430625952) (lf 3178833)) (node (lf 123705863938193) (lf 936859236700815496) (lf 69826438291503) (lf 3309947)) (node (lf 483373) (lf 1728595) (lf 139104127525053) (lf 1474612))) (node (node (lf 581639) (lf 104465954169010) (lf 139103053717661) (lf 3522857)) (node (lf 46732801155093) (lf 55531042086981) (lf 128108474179749) (lf 3195229)) (node (lf 125905692598437) (lf 5436448781) (lf 679987) (lf 109960827043856)) (node (lf 15906250925) (lf 1531274456545771588) (lf 140204578824415) (lf 126457259802696))) (node (node (lf 40134926016521) (lf 1116994424628641944) (lf 8523604059) (lf 3408183)) (node (lf 5838921753) (lf 1630279) (lf 127008828350631) (lf 3424613)) (node (lf 56628540137479) (lf 15906480269) (lf 17181909224) (lf 126454038577176)) (node (lf 11745419407) (lf 14899929298) (lf 3195139) (lf 138552827412566))) (node (node (lf 6198790635083801870468) (lf 139100905971869) (lf 1144036915530088654) (lf 3342661)) (node (lf 6107144219) (lf 127007486173319) (lf 136904835670185) (lf 3309935)) (node (lf 22542605918217) (lf 16040845519) (lf 17114816731) (lf 138548935098396)) (node (lf 3959857203) (lf 1810525) (lf 3326221) (lf 139653412798566)))) (node (node (node (lf 4630683653) (lf 103366442524850) (lf 123709890977949) (lf 3309861)) (node (lf 14161240211) (lf 139650796044462) (lf 15504023779) (lf 3391829)) (node (lf 1351717) (lf 1044949476249731208) (lf 140203773452495) (lf 3441021)) (node (lf 1532077) (lf 6107619411) (lf 1139548160517701820) (lf 109963377180726))) (node (node (lf 13356032135) (lf 101717107974313) (lf 1826911) (lf 3309867)) (node (lf 46732801122309) (lf 11953940565911115702276) (lf 1044961022799544484) (lf 3318163)) (node (lf 99517413499013) (lf 7315628109) (lf 2056371) (lf 1179664)) (node (lf 15906349229) (lf 1531274456545656852) (lf 1153061709118423230) (lf 139651399532616))) (node (node (lf 79791760605864921497911300) (lf 12819341499) (lf 8523604047) (lf 3522871)) (node (lf 712759) (lf 47833655336967) (lf 1044962122311188646) (lf 3359079)) (node (lf 96218610196615) (lf 6376005711) (lf 140754200363192) (lf 139648178307096)) (node (lf 3288719401) (lf 1794139) (lf 3293443) (lf 1835104))) (node (node (lf 95118293082253) (lf 1135011022429847708) (lf 193520556818524) (lf 3375433)) (node (lf 119859250946194) (lf 1035945575865442438) (lf 68726792429645) (lf 3391859)) (node (lf 1333091880732508196) (lf 1712209) (lf 68727732019293) (lf 109962437656616)) (node (lf 11289668611578937106450) (lf 68725718605909) (lf 3227925) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf4a402c28b0549 0x111c1e9480785ba 0x1c2c362480985c6 0x11fc406c6071017) (w 0x4fc1398224901f 0x20461008236827f 0xa5c409c5630b55 0x160429783b6852f)) (q (w 0x205e29785aa902b 0x2066033806f0019 0x84a40dc71d0da9 0x207e0fa881d816e) (w 0x1aa2410c46d07a9 0x1c9c32a48238e4e 0x209e38e871a904b 0x150c26e48298d86))) (q (q (w 0x20b629e85ba9057 0x42c086826101fd 0x166429e83c481ff 0x20c62b88598905f) (w 0x1c92419c3990771 0x16ac38c88358e4e 0x20de2b1845d0b0a 0x20e623282e907b5)) (q (w 0x20c241dc2c7078d 0x1c9c382483d8b8a 0x157a41fc54f0e4a 0x1c9c34e484189ee) (w 0x1c7433348438d52 0x211e38a868c908b 0x1b02424c5710b39 0x120c425c7250e4e)))) (q (q (q (w 0x17b437e8538909b 0x15c413a859c8dfb 0x17142ab484f8b8e 0x214e385864c90a3) (w 0x215637286fb0d5d 0x12ba42bc8250c91 0x1c7434f48598a66 0x1d6a42ec6c310b7)) (q (w 0x217e3a6875509e2 0x1b1a430c4f50975 0x219633588638d92 0xa84433c8450c95) (w 0x21ae17783d890d3 0x169a436c70b0d41 0xf0a437c3d30a5e 0x15c42cd48718582))) (q (q (w 0x21d617883da90e7 0x199243bc28d0b55 0x171c42448798e4e 0x21f6412866490f7) (w 0x21fe3348853042d 0x4cc0d148818542 0x221616083ca9107 0x1572443c655045d)) (q (w 0x17a4308488989ee 0x153c2f4870e8c23 0x1afc34946c78d8e 0x222e0cd83250c7e) (w 0x32446c205043d 0x178c320488f85e2 0x1c7438346418336 0x224e2a788918c96))))) (q (q (q (q (w 0xf4a44ac3a30789 0x14d42574897902e 0x226e13b859c9133 0xcb244ec4370789) (w 0x1e3244fc423086a 0x1df2450c77b048a 0x2286450824b0482 0x228e18d83450639)) (q (w 0x192a452c1b30345 0x1b2432848a78e3a 0x22ae10a88a98d4a 0x1bec35148ad8776) (w 0x12bc1dd88af8db2 0x22ce42e84849163 0xb0445ac4350795 0x22e6104800c916f))) (q (q (w 0x68a45dc277043d 0x21e439242998532 0xefa45ec2a710f3 0x1b2435248b39166) (w 0x19a43858708917f 0xa9c461c54d1183 0x231e42d8706918b 0x3a2464c46110e9)) (q (w 0x1c9c36f48cb822a 0x23362b485aa8dbf 0xfd2467c5450471 0x109419648d18ae6) (w 0x235629b83ba91a7 0x226a31fc63f0335 0xd3419648d78862 0xfd21f4c3e911b3)))) (q (q (q (w 0x152a07dc3ad01f6 0x103408443f5918e 0x22ee10088ba91b7 0x1c7a43ec87d0549) (w 0x227c1e2485390a6 0x237e385871e91bb 0x85c470c8530b09 0x23961a9832c91c7)) (q (w 0xf12473c07301d1 0x151a1f4c3c707d2 0xa34117458d8b1a 0x23ae33282a491d3) (w 0xa3443ec87d045d 0x2116422871a91db 0x1c7431748ef854a 0x19a2479c64b11e3))) (q (q (w 0x144247ac6310e16 0xb1425f48f7869e 0x23ee470821091f3 0x94a47ec5370425) (w 0x211c37948ff8462 0x225a423c51b064a 0x179c2f4872b0d62 0x112411786590cba)) (q (w 0x1c2c356465d851a 0x21dc1e9872b0d5b 0x112432e85310a6e 0x225e38586828cbb) (w 0x120c18689018d8a 0x24162b885ba9207 0x1966395870b0cb1 0x1762483c5ab045e)))))) (q (q (q (q (q (w 0x1431e89098e06 0x12fc0de85109217 0x9d40d1490d8976 0x2424347490f84de) (w 0x602484c325000a 0x20a42c249118042 0x244e167890c9053 0x1a3a48ac1f50421)) (q (w 0x80411049178e06 0x246e22483d29233 0x247634f871d0d01 0x12ea443c5ed110d) (w 0xa34153491f8a0e 0x248e28384bc9243 0x68a492c1f5045d 0x234a138c27104f2))) (q (q (w 0x49425748d38872 0x24a642585aa924f 0x2822f0c5e30bc1 0x1c4c34545e3840a) (w 0x23da495c3250bea 0x12f40c984bf036e 0x12aa496c24d0276 0x1a7c36a83b70a66)) (q (w 0x81c2a346d58bca 0x1ac636486b0925f 0x1014498c6c108fd 0x17b435483d29267) (w 0x24ce1cc8933126b 0x68a10cc21911fd 0x17b449848ff840e 0x24c61e986a98d52)))) (q (q (q (w 0x249249bc5630b01 0x15cc2a34939851a 0x101c05e83b89277 0x24fe43282a4927b) (w 0x217423f494188fe 0x25161cc83d29287 0x16124a3c4d50aad 0x219c152494991de)) (q (w 0x11fa4a6c2131297 0x3443e948299052 0x25462bc81a2929f 0x23b24a9c8450b05) (w 0x1b2434348ed83ea 0x183231ac6350d0f 0xac41db460d8bd6 0x255e058876292ab))) (q (q (w 0x1c7a4acc24d0f2d 0x14bc1dc486d90da 0x1c7c352895b8b0a 0x193432885e70bd2) (w 0x176c2ec80048bd3 0x179c35083b88bb3 0x1614109871f0a6e 0x181407245db8bd2)) (q (w 0xee4421891a8c9b 0x23c434f46a18732 0x23c615883bf0302 0x3924aec5370771) (w 0x90c3cb480f901e 0x12f447b84be92bf 0x2586228847e91ef 0x1aa622486a91235))))) (q (q (q (q (w 0x1ee2499c4491265 0xac0a3496385de 0x259e02c830a92cb 0x25a63c782b10f25) (w 0x1be24b5c0b70bb5 0x1c542eb496d8c82 0x113428d80050de6 0x25be43b85a901a6)) (q (w 0x25c63d382b10f3d 0xa9a4b9c33b0b01 0x80410e497583ba 0x18c64058630843b) (w 0xe140c1880b890a 0x18de2f5863692ef 0x3232fc5eb0cbd 0x11e42e64979840a))) (q (q (w 0x25ee2d189470afa 0x194a4bec2b10f71 0x242c0cd45eb8bd6 0x242e0a0821c8ca7) (w 0x12fc012834f05a1 0x24b609d892d097a 0x5ac4bfc2430ab9 0xca42a3857b0342)) (q (w 0x3416883ab040a 0xfc25d84bd0056 0x260e12189189303 0x5f24c2c9010909) (w 0x1cfc0f583851016 0x24c3c287b900b2 0x68c0ebc1d703a2 0xd442a389810af2)))) (q (q (q (w 0x1e41d58205068a 0x4ec0a0800d05a2 0x12ec25e802b023e 0x75a405c03f029a) (w 0x14440d183570692 0x151c3fe814d0af2 0x3403c83ab040a 0xfc08f8141028a)) (q (w 0x67428840798afa 0x12fc1a7898302d6 0xfc405892d00f2 0x17a410940798afa) (w 0x2dc2f4c53103af 0x24b6202880b92d6 0x13544bd80790f2e 0xbbc1d8875909ae))) (q (q (w 0x202c3ac4079880a 0x18f40cd496b880a 0x25ee06787aa8c7b 0x39402c878502ca) (w 0xefc34f85e50c0a 0x260620287e90562 0x1ee24c3c86d0771 0x12aa4c0c2ef1302)) (q (w 0x1a3c19249898a5a 0x1e44c087588d1f 0x9cc13681a29303 0x87c09c897884db) (w 0x21142c44979844a 0x25e413687729317 0x25e601f8161049a 0x1c6c1db852f0b09))))))) (q (q (q (q (q (q (w 0xf5a4c6c5e50d3e 0x11fc1cb898f887e 0x179c34f86c5076e 0x259c34086830bca) (w 0xc1a2f3c7e90562 0x1e12341c4851202 0x25e420287b90bce 0x1e5c05882ef05ae)) (q (w 0x1d6403c896b1302 0x179e2e287fa80f3 0x1b162ab869f8ffa 0x1b12480c19f0539) (w 0x1c7430246c589aa 0x61c10c49798c96 0x16405888f08433 0x234c3f487850ee6))) (q (q (w 0x86c0dc814891e3 0x1a2431b81808293 0x11cc1eb498192ce 0x1e436285a308f2) (w 0x135c2a3857305ea 0x2c43b949918432 0xfdc47887b89327 0xac25d81490b3e)) (q (w 0x264429e83ab001a 0xbd426b84d5007e 0x1d64177811f030e 0x206c3174149829a) (w 0x16415881810962 0x141c3dc87850fd2 0x162c2a383a9065a 0x61c10c814909fa)))) (q (q (q (w 0xbd417784d7029a 0x5264a3811f0eb2 0x26020c3c1b9043d 0x86602c87e90562) (w 0x52626a81490ab9 0x1eaa478c0b70429 0x1b140b2814d11da 0x1572476c79700f2)) (q (w 0x23b626a88ed049a 0x255a342c6fb0d09 0x2741054957816e 0x247648e83ba813b) (w 0x1c94474853110ed 0x1b042f689818caa 0x90c10e49918906 0x265e1218810932b))) (q (q (w 0x8624ccc5090979 0x1e5c10cc7e9024a 0x90c19689230f0a 0x266e16b83a90aba) (w 0x151c2c584bd0431 0x90c11887850f2e 0x266c0a685570aba 0x135c26a814d05ae)) (q (w 0x14c42d5421985ea 0x24224cec8e91337 0x29405a80d307f2 0x180c36080e508fe) (w 0xe0c1c089810bda 0x1e1402c898f1322 0x258c10c814d0f56 0x52447680790d8a))))) (q (q (q (q (w 0x7f44b7498f8eb2 0x195439288e90a62 0xa344b3867f0bda 0x1fa43d587850562) (w 0x34196800f1246 0x70c4c783ab0752 0x23b44b1821902d6 0x53426282d70292)) (q (w 0xbd426b84d5007e 0x5263ac80790d8a 0xeda0fec85b0c09 0x174c00242198806) (w 0x5243fd44d78baa 0x9b410f407980f2 0x174e37d86328293 0x101c23f45d58c12))) (q (q (w 0x19562f588f08c67 0x1e63ac8079129d 0x181a33fc57d0d3d 0x1b1633486078e16) (w 0x24f2392c5710b79 0x25b2476c4071286 0x16ac0e7851b050e 0x11243fe451b8b4e)) (q (w 0x1e603c87c69287 0x258e21984210659 0x23aa4b3c3a307ad 0x17b614689810bda) (w 0x12fa475c2930549 0x1643dc496d859e 0x260606b87d292df 0xbd41d183e907ad)))) (q (q (q (w 0x263e015800c87d3 0x26460df826304fd 0x267e2b1828d1291 0x16124d0c07f0129) (w 0x269610989a38a62 0x17962f2864b0e36 0x1e1238dc6670549 0x7cc11b41938326)) (q (w 0x26a616783ca934f 0xa9203cc3e900f1 0x253c3ac43e9821e 0x151a03cc0791357) (w 0x26924d6c3a70412 0x12124d2c7210ca2 0x93c3cb486590ca 0x13542ae8079135f))) (q (q (w 0x26ce26a855c9363 0x12ea4dac2490ab9 0xea4196496592ca 0x26e61458924936f) (w 0x8420ebc0bd03ad 0xa4c2d5494b9296 0x26f6128855c9377 0x9a613482670a8d)) (q (w 0x21f60fa828b10f9 0x1a9635286c91349 0x9f24dfc44b1261 0x1d4078427d84c2) (w 0x270e0f582a89383 0x1eaa4e2c14d10f9 0x1e44e289b30492 0x26ce127855c80f3)))))) (q (q (q (q (q (w 0x1e44d849c58f2e 0x26c60dc827e80f3 0x192c38e86571371 0x26e615583ca8c97) (w 0x1ff44e3c5c90fbd 0xf1a4a3c079128e 0x104c0eb49c98746 0x26ee22e89ba83af)) (q (w 0x272e10a85350959 0x20ca4e6c0590305 0x104c1dc49cf8826 0x3d407b888a93a3) (w 0x139424f84de93a7 0x1b5e46f86d693ab 0xf624ebc201043d 0x261c2c249d98756))) (q (q (w 0xfc11c49878826 0x10f621e848c93b7 0x4324eec3730a55 0x145c44549df8376) (w 0x14cc26749e18a2a 0x279624f84dc93c7 0x125a4f3c4eb0ab9 0x161a4f4c42d071e)) (q (w 0x1b6a4f5c3bd10da 0x22bc25549ed8d92 0x1b9637d86e4915f 0x27be230841f0921) (w 0x27c61ec84d50471 0x1b624f9c14d0471 0x13942ae46d98df6 0x87c12f89b08df7)))) (q (q (q (w 0x237c38449b18442 0x237e2a585850e13 0x20fc40949f58ac6 0x1de03b831c93ef) (w 0x231e2a588c70771 0x27e63e982dd0f71 0x882452c1d31149 0xd2424b49fb8a86)) (q (w 0x17862f0800493fb 0x13024ffc46707b5 0x15c1874a01836e 0x28160b482389407) (w 0xa7a503c0df0f55 0xa4c41b429f84be 0xa6614d8298906f 0x882504c1a104fd))) (q (q (w 0x76411a4a0b828a 0x15c414d85bd141b 0x20440ea8238941f 0x21e42d64a118402) (w 0x285624d84cc9427 0xa7e4088a11053d 0xe6450bc3f513a1 0x61e0c382209433)) (q (w 0xc2a50dc46707ad 0xa0411d491d923a 0x1cfa50fc14d143b 0x19bc3364a2183d6) (w 0x288e14c88108cdb 0xb74512c49b099d 0x80414f821e944f 0x28a62b18584853f))))) (q (q (q (q (w 0x28ae1008a0f121d 0x182a516c2c50295 0x1c2c37149ed93da 0x1c2e21f84908dc7) (w 0xf1a517c0bd13a1 0x19bc30b4a31804a 0x28ce2b185a88c2f 0x19ca51ac5631375)) (q (w 0x245e15e8325122e 0x1fea51bc53b0981 0x1fb251cc77313a2 0x52a51dc7bd0562) (w 0x27251ec0270376 0x16444c8409d84ce 0x264612189d684cf 0x124ebc2471111))) (q (q (w 0x175c00245df8bbe 0x162ee80048baf 0x66a2eec6390335 0x190c0d8419b8c76) (w 0x7fe32381fe8363 0xc9212ec66104b9 0x1a3419246398d16 0x190e34883248c77)) (q (w 0xc92323c6930649 0x1b4424e43258d2a 0x1a2e367849c8cc3 0x14e224ec6cd0939) (w 0x1c0429c468d8dfe 0x15be38b856e8a73 0x97230ac7270c29 0x1c740d8425d8e4e)))) (q (q (q (w 0x1a3638e868c8363 0x184a305c6c90c15 0x19bc2fd46138cde 0x188e38986228bf7) (w 0x18e22eec7130bb9 0x1c4c24e46398e26 0x186e38a861a893b 0x1baa337c7150d6d)) (q (w 0x1c542eb46918e2a 0x66e38a819a8baf 0x17fa31dc7150c75 0x1c0c31345ff8e06) (w 0x19ce38186728c4f 0x187233dc7030cf5 0x1bd4002461d8dea 0x190e37a8642800b))) (q (q (w 0x1a6233ac6bf0ce9 0x1afc2ef46938d7e 0x191e35f86468bbf 0x18822fcc6630bf1) (w 0x198c30746218cc6 0x18ae331862a8c1f 0x17da2f9c6630be5 0x198c32245f78cc6)) (q (w 0x198e09289ca8c8b 0x84234ac8c30551 0x3234cc1251132 0xf141e583a7058e) (w 0x1a9451746b78852 0x194a352c0bd0826 0x48c35fc1f903ee 0x52a364c2170426)))))))) (q (q (q (q (q (q (q (w 0x1b3611081870046 0x1a66453881b0d31 0xcb2367c16509bd 0x1672368c46308d2) (w 0x14f4375c50f037e 0x20bc1e283cb069e 0x9fc10f46f58852 0x1bfe29f8579030e)) (q (w 0x1c062a688910425 0xa92381c299046d 0xa4c389c54f1182 0x6ac19d888a8e2b) (w 0x1e5238bc4ad095e 0xa7238ec78f05ba 0x15c448285bf03b6 0x1fbc15887be8e4f))) (q (q (w 0x224646188048f2b 0xd3c375c6eb0b31 0xaac1e448c18786 0x272e2b588769187) (w 0x43251fc6710575 0x242251ec225147a 0xefa520c39d0736 0x2c40fec0e503fa)) (q (w 0x26141874a43880e 0x89408f84ae930b 0x216c40d83b70a66 0x216c46a8212948b) (w 0x17a42ed4a47914e 0x53c0a986528bb7 0x29262b885be8bd3 0xf62466c4431199)))) (q (q (q (w 0x54450a4a4b8a7a 0x293e222847e949b 0x1782528c3f90649 0x39405a80a501a6) (w 0x2334425847e81a7 0xeda425c3f90886 0x110c23f4a5387f2 0x293a52bc3f914ab)) (q (w 0xd4c2874a5987f2 0x20d440b83b894b7 0x11fc36186c110b6 0x297e235832c94bb) (w 0x2952002c0050c01 0xac1694a5587fa 0x298e21f85aa94c3 0x1672532c151099d))) (q (q (w 0xba44104a6786a6 0x29ae219887094d3 0x16a2536c5670b09 0xe1a537c1c70392) (w 0x80412b4a7183d6 0x60212bc2250446 0x29ce31b8047006a 0x29d631c86e90a09)) (q (w 0x29d253bc1ab066a 0x7c2584a798356 0x29f60d5850494f7 0x7c15d85e10ced) (w 0x1c4433683e894ff 0x7c07243e98aa6 0x218c1f4847e9503 0x133a541c5530e1e))))) (q (q (q (q (w 0xadc36a4a858a6a 0x140624a8789fe 0x2a2601b84ce800b 0x2a2e0e481c51429) (w 0x2a3602680b501c9 0x154425686d90e19 0xadc5204a8f8936 0x132a548c3b9077e)) (q (w 0xaea549c36306d2 0x1433b80e500b2 0x1345404a958bc2 0x2a2601a8a889503) (w 0x8ba54bc60d0e21 0x126c2554a998502 0x29ee0938a7a9537 0x2a7619c833f0961))) (q (q (w 0x2a7e111853f0b39 0x16aa550c33f14f1 0x12551c2870ad6 0xbbc26d4aa5819a) (w 0x2aa624d8a88954f 0xa92555c3a30791 0x176431e8aad850a 0x7940ef8aaf819a)) (q (w 0x39404c81270cda 0x154c388860d02f6 0x2abe0638aae9563 0x154c388866d03ca) (w 0x188c0ad4ab383be 0x12bc53e849b0dd2 0x13454081810962 0x2ac45398a9d1566)))) (q (q (q (w 0x18dc30681df1506 0x154c383881b0e22 0x13f42cc4623819e 0x120c1b085a6953b) (w 0xa1c1524ab1889a 0x15fc25286fc9567 0x26264c485828aff 0x49c07280991549)) (q (w 0x1c44306820d02f6 0x5ee202840d0aa6 0x2aba552c0990009 0x2abe2a987110cda) (w 0xa9431282850335 0x604257849b02b6 0x19b4557804d1502 0x1c1c40d86370c1a))) (q (q (w 0x2a062a9871114e6 0x5e429a8283045d 0x177c07284af0c7e 0x7940ef8aa5152a) (w 0x8b415241798192 0x2a040bc804d0302 0x8340ef81e514e6 0x183432f866d0812)) (q (w 0x1c1c40d87110c6e 0x5ec202840d0aa6 0x5e63f48a830c46 0x16220bdc01d0301) (w 0xe8c435422d8356 0x29ce14782a68c47 0x1a52540c66d0551 0x17540c2417982f2)))))) (q (q (q (q (q (w 0x1a1c38745d581ca 0xe1c2fb869a9507 0x16a219bc33700f6 0x1b9438645f78ad6) (w 0xcd440a470d8aa2 0x31c48448158662 0x2a565468a59019a 0x2a9632386ef0a05)) (q (w 0x2a3406680c70ca5 0x77c336860d155a 0xd7c4454aaf83ca 0x11fc52c8a6d102a) (w 0x1a9c3658723090a 0x10140f281df155e 0x11fc54086ca955f 0x79431f4ab5880a))) (q (q (w 0x20d42d54ab783be 0x19a41544ab98cca 0x60a54aca950c0e 0x20a255dc2a711ea) (w 0xf6255ec56308a2 0x19b41524abf85e2 0x2b0e1d183dc9583 0x222a55ccab90549)) (q (w 0x1b140724ac59546 0x284e50982a6958f 0x1fe2564c5750b3d 0x1b5c255417982f2) (w 0x2b2e27f83310b02 0x126c5268365099d 0xb5c1ed4acd82a2 0x2ad65578ab4959f)))) (q (q (q (w 0xf141e3834d05a5 0x23be4778a2895a3 0x19ac54ac8631529 0x2614153844f0706) (w 0x2b4e2028aaf156a 0x3340638a8d0bb1 0xf1446c83c695ab 0x2526206894891b3)) (q (w 0x191a4a9c9530549 0x297256bc44d0886 0x294a56cc4070162 0x221c3164a538736) (w 0x267641a899c8c5b 0x1fea56dc5c510e5 0x265a56ec2431176 0x1dcc56e8ad30502))) (q (q (w 0x1fa43d582b11486 0x27c427d4a4382f2 0x1eac10082430aba 0x290c0b987c70746) (w 0x33c0bc896f0f72 0x290e202847e92df 0x882569c40d08fd 0xb5c1ee4add8a7e)) (q (w 0x394406848295bf 0xf742a084de901b 0x2b8e174832c95c3 0x225416084230659) (w 0x29a43b983a3078e 0x22743b94ae58746 0x2ba6121897a95cf 0xe8c41d4aeb82f2))))) (q (q (q (q (w 0x262e4c582a89077 0x5aa576c2ef07b5 0x5ae26f84db03b2 0xc52577c2430f55) (w 0xc52578c31d004a 0x276400642d585aa 0x2bcc18883c695e7 0x157441d83a3157e)) (q (w 0x25be4b7817915d6 0x179a579c3a307b1 0x2a52557c7c7155e 0xaa4333866b150e) (w 0x179c2028ab5089e 0x5e455787e90f8e 0xa4c56c4a9592de 0x1f1c3fe877308a2))) (q (q (w 0x21741dc4aaf9176 0x11e455785cc90bb 0x25ec4b78aeb152a 0x2a56574855a92df) (w 0x2414557c1db0a51 0x299c56d4ab59492 0x2b662878ada94cf 0x5e64b78a9502f1)) (q (w 0x169a4b7c3ab0019 0x28ac4c84a958ac6 0x1f4a574c2431323 0x1714574417982f2) (w 0x11441498a1295d3 0x2bae1b7852a9427 0xe0418383630905 0x78e0f18a7295eb)))) (q (q (q (w 0x121257bc6c708fd 0x2a2c1534af98d8e 0xabc27f84aa95f7 0x2a4e549848295fb) (w 0x140c15e86750ddd 0x1b6c45f83b695ff 0xa240aa822e9603 0xd841ae84ca9607)) (q (w 0x120a549ca93160b 0x57411a444f889e 0x2c2623583d4960f 0x153a096c1ad0259) (w 0x2d41df4b0b8e0e 0x14bc46f4b0d8572 0x2c464a384dc961f 0x1c3a589c5a309b6))) (q (q (w 0x1ba42814b1590c6 0x120a58cc5dd162f 0xa341524b1b870a 0x2c7e1c58494963b) (w 0x156a590c5cb0ab5 0xe644634b238b92 0x2c9e21f83d2964b 0x2c2a594c4290795)) (q (w 0x27aa585c2b1131a 0xef24f5c52d0a66 0x12ac29786db117e 0x3b21dec9eb0b0e) (w 0x120a4f5c2390072 0x20a258ac54b162a 0x13640b74b2b8a5e 0x201a26cc03f03b2))))))) (q (q (q (q (q (q (w 0x233c1ec4b2d9046 0x2cc6033800c965f 0xf641eb837105f9 0x10c0764b338756) (w 0x2cde03480ec966b 0x2ce601584b70295 0xaf2516c2c71459 0x52a338c4d70ce2)) (q (w 0x201a59dc221030e 0x1e426e49e393c6 0x112c241407989b6 0x201c4218954967b) (w 0x161429684ce9087 0x1aac35788270dca 0xb742028399100e 0x139424f84ba967f))) (q (q (w 0x28360ed8a0c9683 0x2752516ca2d0795 0x24a423f4b4382d2 0x139424f80789253) (w 0x2d1e0d68a74968b 0x2d2606580d50bc1 0x28344a84b4b864a 0x170614c85c10b7e)) (q (w 0x242a5a6c2c50785 0xac41df490b84e6 0x2d4624d84ac969f 0x16a2116c22d0551) (w 0xee25a9c563107e 0x151a1f3c3e107ce 0x7d41094b55893e 0x2d66209899e96af)))) (q (q (q (w 0x263a5adc85b076d 0x2d76112821f040a 0x18ca5afc5131689 0xb1c1e546338892) (w 0x20e04180fe96c3 0x2a0e2a78a830615 0x2d6e2a78b5b0e0d 0x51a5b1c0bd0425)) (q (w 0x12e41e44b65837a 0x2da616283c696cf 0x222216acaf105a9 0x172c46b4af184a2) (w 0xe361c6849496d7 0xf625b6c5eb0db9 0x87a5b7c3d706e2 0x19241094b71849e))) (q (q (w 0x10cc44a4b738dfa 0x2dde03880e696eb 0xf1a5bcc4eb0aad 0x12ba5bdc3c5069a) (w 0x20825bec64f0db2 0x11b41eb4b7f85ea 0x2e0e0f582a69703 0x155a5c2c4e50aad)) (q (w 0xd3c2874b878b92 0xf6c1b689b69713 0xe418e88a307b2 0x2e3608a84909717) (w 0x20bc59484b30aad 0x16ec55785be8967 0x2ca632f88e8905f 0x1972483c151120d))))) (q (q (q (q (w 0x5b4020465d82a2 0x2e3e1d18a6a82db 0x16825c8c53d07ad 0xe3c2474b9393fa) (w 0xe3c1618316972b 0x158c41f8876972f 0x2e6616283ca907f 0x2e6e10283ab0141)) (q (w 0x232641c88c90659 0x23225cec3a70789 0xbc603382f1172e 0x2da2464c1c10a21) (w 0x6fc2884b97874e 0x2e861d483d6973f 0x21aa5d1c7210b11 0x2e2c26f4ba58756))) (q (q (w 0x2e2e27582ef02d6 0x2e2a5d3c84d0b59 0x1d43664b8b893e 0x2ea614082a48d9b) (w 0x12ea5d5c44b08fd 0x2d962a084bf16ca 0x156a5d6c11501d5 0xfdc54e4baf8b8a)) (q (w 0xfdc57b4bb18956 0x10a42e388309767 0x2ede0b28238976b 0x26d2012c02501d9) (w 0xfdc2cf4bb989e2 0x1c3638684ce9777 0xa8a366c6cd01d9 0x6ec0a34bbd84b6)))) (q (q (q (w 0xe243498628977f 0x2f0e11f821e9783 0x2f1611f813b1231 0x25ba035c06b062d) (w 0x25be1ed83d705f2 0x2c0c14180990ca5 0x5dc1854653845e 0xc920bbca2705ba)) (q (w 0x5625e3c33f07c2 0x56626584cf039a 0x2b22367c49f0d9d 0x1782564c1a304e2) (w 0x26325e4c0ab017e 0xe9c2f14bcb880a 0x2f3e1c7832c979b 0xa643924bd18716))) (q (q (w 0x6fc12f81a297a7 0x1f1a5eac59d0b32 0x2bc05b8773086e 0x1afe35f821297af) (w 0x1302584c3a91611 0x50c1668bd98a16 0x2f6e2bb8951065a 0x21c2367c4e90d9d)) (q (w 0x3842ef4871884e 0x6b42c44bdd8c7e 0x2f7e41388a70422 0x15ba5f0c35d05cd) (w 0x10344144be38c8e 0x153c54b80e497cb 0x2f9e1408712952f 0x12b24f2c16713c9)))))) (q (q (q (q (q (w 0x14c0724be989fa 0x2fb6214889497d7 0x1aca5f7c5450441 0x5044cc4bf19652) (w 0x2fd61d18b6897e7 0x156a5fbc33b060d 0x19642d44bf9849e 0x170c29e83dc8cb3)) (q (w 0x158c22485a697f7 0x2ffe281858297fb 0x11ea600c3850909 0x1940734c038606) (w 0x301e123855c980b 0x2c82604c5eb0421 0x224c1084c0b8492 0x303603a80e89127))) (q (q (w 0x10621b6c36d092d 0x14bc48d44198666 0x1612558cab106ba 0x1242607c5630e46) (w 0x10b45c94c1188ce 0x304e56784ce9727 0x2e02464c3571191 0x9146024b818746)) (q (w 0x1bfe2b886fe980b 0x2cca543c40f150d 0x15c45334b338016 0x2b2e1998aca94cf) (w 0x11d25edc53b17b5 0x299a238c4710656 0x103c40a44758b8a 0x2f2452883b6902b)))) (q (q (q (w 0xe0c1c0804b1482 0x294605f83070616 0x299e1fc84030649 0x2d9a60ac49b124d) (w 0x16742d08a9f0a7a 0xf225b3c277086e 0x168429e81bd1712 0x10dc13b889b153e)) (q (w 0x154452387069137 0x305e0fa8c08953f 0x2a2c0e7862d02fd 0x177a316ca4d02a2) (w 0x12bc00f8a890132 0x18bc453881b042a 0x2936092849b03ea 0xaec2b2839d0a71))) (q (q (w 0xc1419d8a7d0bbe 0x12bc2568717002e 0x5fc0188c170dba 0x19d43748a4d0302) (w 0x133c566863f0bba 0x7d4316849b02a2 0xe8429c439d824a 0x290429c43a18ada)) (q (w 0x29d433985670576 0x28fa15dc33b0d1e 0xe8429c84d70736 0x6ac1ce82bb0ada) (w 0x12bc25683050676 0x5fc5668c170dba 0x54426781810062 0x4ac10a40318936))))) (q (q (q (q (w 0x54c02381808577 0xe862e389048737 0x85a29cc2470ab1 0xfdc1dc862d9152) (w 0x5dc25746738b32 0x1a8c36f86850db2 0x126c1cc89550d3a 0x1c5e121855a82ef)) (q (w 0x28fe1dd8bc914cd 0x2df410a4a4d92aa 0x161443689d0959b 0xb4a4e8c5310a6e) (w 0x132a169c02b096e 0xe5c46144b785ba 0x1c1441183d3060e 0x151a461c70f0d0e))) (q (q (w 0x25cc1db4b7d8ae2 0x25ce413885b081e 0x305e26b85fd0181 0x1f6260cc1a70261) (w 0x1ee260dc4510896 0xdb42484c1d870a 0x307e23383dc86db 0x124e1c584690925)) (q (w 0xf6a5e1c2011785 0xb1c0354c21807e 0x178433e82e680d7 0x20760fb881c9847) (w 0x3096241833308fd 0x301a613c3811115 0x13cc3f34c2989e6 0x14543f84c2b89da)))) (q (q (q (w 0x11444cd894c985b 0x9143d74c2f8526 0x190c35d4c318eba 0xcc2f04c338832) (w 0x2e408180a70222 0x3e40198110986b 0x30d420c80ab1792 0xc9431c860f0d6a)) (q (w 0x11fc2418c2506c2 0x19ac43186650c2a 0x233440985ad054a 0xa4c22885ab0ad6) (w 0x7a44454033985e 0x13dc4fc87f081f3 0x9244f3441989da 0x59427484dc8c1f))) (q (q (w 0x2b043974615893e 0xce1498033119b 0x17c2f7c4d70bdd 0x2b0622c85ac80bf) (w 0x2f8a52ec44914b9 0x216c3468a9107c6 0x30be1ae890897c7 0x7c15b8099006e)) (q (w 0xee41db83d308f6 0x1cb442d86ad10c6 0x11241cc87290e56 0xaa41418ab6986b) (w 0xb641834c37854a 0x19644924c398702 0x5560aa8517052a 0x85214ac3ab07ad))))))))) (q (q (q (q (q (q (q (q (w 0x2bc3b44659824a 0x7040df810c9877 0x30fe1208a10987b 0xb7416f8bc90cc1) (w 0x6740d0827a9883 0x311611f821c9887 0x1a3a60bc099182d 0x23fa623c4470882)) (q (w 0x23fe11d870302ba 0x170a624c2411415 0xab44844c4b8532 0x313e0928184989b) (w 0x3146347867b05cd 0x12aa629c1511249 0x115c4f049ed93da 0x245222bc5a91026))) (q (q (w 0x3156092862f114e 0x5da42ac855100d 0x259425e41778562 0x315e1fb8af892cb) (w 0x316610082410441 0x2cea62dc11301d1 0x267262ec2010482 0x267638887050cbe)) (q (w 0x233c1eb4c5f8a9e 0x20d440b8806919f 0x2f245e348179046 0x160c51481570a2a) (w 0x24942d488770426 0x209441a88a7104e 0x7d415186650cce 0x17a20abc563051a)))) (q (q (q (w 0x23a2630c1f703f2 0x1c4432f8151150a 0x3052542c7050dbe 0xa0411e4c638562) (w 0x278e16e89e298cb 0x16022f7c5ef00b9 0x1cba633c56507fe 0x1640c24c699812)) (q (w 0x208c36f89e298d7 0x31b601f82fc93c7 0x18a2637c5630b05 0x252a638c1590bbe) (w 0x14cc25b4c7383ea 0x1cac35686e3100e 0x291a25bc44917fa 0x11bc41746e3816e))) (q (q (w 0x21b6436895498eb 0xee263bc1250421 0xf417e4c79872e 0x31f615883ba98f7) (w 0x12aa63fc4051615 0x842096c4af025a 0x7ec11744ab83ee 0x113428a85a69903)) (q (w 0x320e220847e8b4f 0x321605b82b1148d 0x133a554caa90bbd 0xae42574c878bd2) (w 0xb945124c89824e 0x11643474c8b82a6 0x1212646c5d908a6 0x323e1c1830f0672))))) (q (q (q (q (w 0x17da54fc0b7153d 0xe4c24745f7850e 0x15941f085809923 0x32562b385829927) (w 0x121264bc4a90421 0xa1c31f4c998806 0x4843644c9b8522 0x14b42664c9d842e)) (q (w 0xa8c0ba8924993f 0x72c0e784cc9943 0x216615888589947 0x14dc49e4ca592aa) (w 0x2fc2ec4ca796c6 0x32ae01b8c169953 0x1c14411839907a6 0x49c0c24cad8aa2))) (q (q (w 0x171c5244caf8026 0x7fc12c82a29963 0x28941b2851c83ff 0x29f45478175142a) (w 0x96654586f10df2 0x105a37cc3651529 0xa82321c6430d76 0x159446f46bb8396)) (q (w 0xfe434748df87fe 0xf4c612847f06ba 0x160a53ec3990906 0x7140ad4a8b8a02) (w 0x105a659c181030a 0x159c5ff4cb58d6a 0x18e444586e917ff 0x56a65cc3ff196f)))) (q (q (q (w 0x30640988183032a 0x18ac65941319966 0x18e465c8cb49977 0x1a545568ab6996b) (w 0x187c0984cbd8bbe 0x32fe2eb85df0c4a 0x30660c08c190305 0x330600b83050ce1)) (q (w 0x2a8c661cab70d29 0x331e0928216998b 0x29f2664c0b70f2d 0xd742414ccb8bb2) (w 0x333e0948216999b 0x1c141f188351375 0x191c6624cd18aa2 0xd941498ac0998b))) (q (q (w 0xce441a8cd1198a 0x1c1441183d30772 0x1544383885b0776 0x9640ff4ac18732) (w 0x1bf404d85df0bc2 0x56a0ffc6df0936 0x7ac12cc17f0d76 0x17cc2538cb300ba)) (q (w 0x26c33e86fd0c56 0xdc0ff8c2305ce 0xce441183d303ff 0x17ce55b82a0894f) (w 0x126c37e822903f6 0x129c06d85df1846 0xffc41183d3006e 0x3441cc832307c6)))))) (q (q (q (q (q (w 0x1c4431b866d0e0a 0x8a615882b90aa2 0x2852253c0d10eb1 0x29e428e8a8f02ea) (w 0x66412d82a302eb 0xb9c24d86fd17c6 0x178433d86f30136 0x19b4192868f0c76)) (q (w 0xce438286df0e22 0xac415c80370772 0x1544383885b0776 0x90451141998732) (w 0x18ee42787ab05cf 0x1ff233dc24101d5 0x3d42f9463b8c76 0xa0435a84170222))) (q (q (w 0x36440885df09ae 0x19b431d87af0482 0xce41fb87110c2e 0x1c1441183d3006e) (w 0x8a415c83990aa2 0x129c0cc836701be 0x216c1dc83bb0452 0x208c1e98ac10e0e)) (q (w 0x6661cc85510e0a 0x904100818705cd 0x1e9231dc7e50453 0x18ee31d867d81be) (w 0x1e5c2538ac10332 0x19ee08a867a8333 0x1dca35dc2731479 0x1e5c06f87ab0cf6)))) (q (q (q (w 0x19ec31d87908cf7 0x2b042538199139e 0x6662a8870710b6 0x1a3c30c86270261) (w 0x364338463b8c72 0x2856231832c8cf7 0x3062547c2411175 0x4c2115c6fd0456)) (q (w 0x127433086190c56 0xdc19c867a8263 0x1bf41f1863a893b 0x26e65f809b0262) (w 0x198430f83e30455 0x17842ef83250263 0xc1416e809b01b6 0xce41cc849d05b2))) (q (q (w 0x90411c422b806e 0x1bf40f987ab0c77 0xa14088467b87c6 0x17e420b808713a6) (w 0x18e4192888b0d6a 0x131c65d8660810f 0x3d408844c78302 0x19bc0cd8417050a)) (q (w 0xd9c1718cb30c4a 0xe64263867b010e 0x6040a681c5006e 0x37c0c281e503d6) (w 0x8ac00b80210f2e 0xce438886170c6e 0x1544382882307a6 0xffc65a40878732))))) (q (q (q (q (w 0x1a445ff819a8457 0x8ac1718cb30c4a 0x6140c081c503ca 0x131e19c80170042) (w 0xb6418282dd0135 0x1c141cc84c7093a 0x1c1c41387110c6e 0x127601b83390aa2)) (q (w 0xb740a889110ce1 0xb6448444c79982 0x37c24e45f98566 0xee41dd8087139e) (w 0x208c1e9870710b6 0x1d641cc85510e0a 0x4c2043c0d10332 0xacc2fc85e10bbe))) (q (q (w 0x36c2638cc10732 0x222a098c339006e 0x79455181df199a 0x12766668c508333) (w 0x218c41a81990d29 0x1c1441183d30e1e 0xce41fc83990aa2 0x314437b81748333)) (q (w 0x1ec20bac1df0c8e 0x2cf2263c779151e 0x5d60ba866186ba 0x191c0ff8bbd0add) (w 0xdc36f81750cc2 0x5d406d8cca82eb 0x218c38886370cda 0xf4c01b83390e1e)))) (q (q (q (w 0xe642a887051046 0xac415c840507f2 0x26a0bac0d10332 0xacc16c83050262) (w 0xce44118399100e 0x29c40c2409b806e 0x1a5c00b8021167a 0xfe419c8639122e)) (q (w 0x5d404d86610263 0x1c3c43187110c6e 0x1544382882307a6 0xee41dd80870732) (w 0xe642a8870710b6 0x26e0b484de810f 0x2ec20084111211 0x5ee009817a82eb))) (q (q (w 0x666009801d0309 0x7fe3ae82410f5d 0x1e943b285c711ad 0x80431d456f8ae2) (w 0x18ee10082388c73 0x1d643d5814d0c71 0x32b4009801d0302 0x19862a887110c6e)) (q (w 0x2adc0c1808f00b9 0x444147828502b6 0xd741b382d905c6 0x177c2f8862502ea) (w 0x2ec08281030bae 0x185c31b80990cc2 0xf4c01b87110bf6 0xe642a887051046))))))) (q (q (q (q (q (q (w 0x40e263875e811f 0x4163ac86390f55 0x85a088c1e10c79 0x15a4192415b8242) (w 0x7862d685ab06ca 0xd9600f82b1197d 0xd9e18282dd1965 0x29ca263c1f90425)) (q (w 0x7dc2d5c63d156e 0x17e434583e30dfa 0x17642ef867105ba 0xce41cc8123024a) (w 0x19b40ad8217006e 0xee41dd87110bd6 0x208c1e9870710b6 0x3641cc85510e0a))) (q (q (w 0x17642d545fb810e 0xffc34745ab8bbe 0x79c0884617881e 0x1f7c21887728223) (w 0x2adc0d885aa83cf 0x6020d8c5df03ee 0x18f408881c50bde 0xa3c31e41118bb2)) (q (w 0xc141b245ab850a 0x28ac10f436585ba 0x7dc55b82588bdf 0x16ac15242598422) (w 0x19be2ec81210cc3 0x19ee01b8099017e 0x2adc2d581f704b9 0xf8c1f2869503ca)))) (q (q (q (w 0x84212ec5df0bb2 0xd0419f81b18362 0x1c1c33d825d082e 0x1c442f5866d0e0a) (w 0x2f2435e80bd0a96 0x97604c8037017e 0x140c1518c95156d 0x48412c43418b56)) (q (w 0x103c19282e30682 0x18dc336825d11be 0x1c1c41387110bd6 0x1bc42ef85d90a96) (w 0x2fc2eb86251792 0xed434c8099006e 0x17ca12cc54b0e0e 0x1bf42fc85ab0ada))) (q (q (w 0xab41b38121041e 0x177c2ec83991882 0x97605f85d70c4a 0xcf40d880990cdd) (w 0x2fc12e86710676 0x330a0d8c0370132 0x6c4092821103ee 0x1c141cc8259076e)) (q (w 0x1c442f586370cda 0x177c2a5870710b6 0x17ec04c8037017e 0x152c382882307a6) (w 0xccc5e041b18732 0x6641878cb303d6 0x5d46568013003a 0xb6416e8365076e))))) (q (q (q (q (w 0x79434a42598732 0x19b404c8cbc84bb 0x208c1e980370e22 0xcf61cc854b0e0a) (w 0x1e3c39a811911cd 0x7ac04787910e92 0xcf400f8199076e 0x17ec04c80d104b2)) (q (w 0x1c1c42d87110c6e 0xf4c01b870f0d0e 0xe642a587051046 0xce4338408f8362) (w 0x6120d8c3b90776 0x96c37e4259860a 0x37c047425b845e 0x28fc1818482811f))) (q (q (w 0xc0e16c80370732 0xe641818c03076d 0xeec26385f88607 0xfe42018a671792) (w 0xc0a19ec2d90732 0x1c1c42d870f10c6 0x1544382882307a6 0x333409843038732)) (q (w 0x1c3c43187110c6e 0x1544382882307a6 0x29f2098c3030732 0x2fc2ec870f10c6) (w 0x208c1e980370132 0xd061cc85510e0a 0xdc04c80bf1995 0x208c1b2c39907a6)))) (q (q (q (w 0xeec38788630e0a 0x1c1c42d83990262 0xcc423d41318aa2 0xedc04c80bf0ce2) (w 0x1c3c43181310772 0xf4c01b870710b6 0xe642a887051046 0x30da098c08f0606)) (q (w 0x54424e82d90c8e 0xf4c0a68797020a 0x18dc41188630302 0x4009801d0cda) (w 0x32b438887050e1e 0xfe406883990a9e 0x21c04784070806 0x7c65541058262))) (q (q (w 0x216c41183b707a6 0xe642a587070e0a 0x23c0828af68263 0x17ac1a08cc6820b) (w 0x4142a8808f0e22 0x29ec6668a788607 0x100c2038cad195e 0x41404780d107f2)) (q (w 0x1c4431b8303010e 0x1c3c43187071036 0x1544382882307a6 0x2bdc04743418732) (w 0x237c61743418682 0x2a1c1db847b0572 0xf4c01b8341080a 0x26442d882310c6)))))) (q (q (q (q (q (w 0x154438387050e1e 0x21c082808f0732 0x48c10b40878606 0x36406e83250bc2) (w 0xa64524408f88b6 0x15c42cc87ab0a12 0xc0e2e387de820b 0xf9c38885eb011d)) (q (w 0xe641dd83b90672 0x23e2a8870710b6 0xd0615682df0bf1 0xc0c3f481e70209) (w 0x41622580bd087e 0x79e19280dd1791 0xd9e22d8455055a 0x21c04781050ff5))) (q (q (w 0x4162b9832c811f 0x79a047c08f0ff9 0xadc0f3c45b08aa 0x331c2a887070d32) (w 0x21c2a887110bd6 0x1174043408f811e 0x9c5df408f811e 0x17a426640278982)) (q (w 0xf9e0fc85e087cb 0x198c10a82b9178e 0x116c09283b90776 0x1694268449d8732) (w 0x23a2b6c15118a6 0x135c58b408f81be 0x7e410b812302b6 0x77c2ee45a58426)))) (q (q (q (w 0xd428181830dd2 0x7dc2c185a5005e 0x103c0ad82130a62 0x1c442f586370772) (w 0x1544383885b104e 0xcec0f341838732 0x161e29883b50b0e 0x16961db840f03cd)) (q (w 0x1c1c42d88270b0e 0x161e0c183990aa2 0x17ee2c4833b0a05 0x1544383882717be) (w 0xed42c38bc90de2 0x21c04780dd0306 0x2f2422d83248b0f 0xb7c025830a8cc7))) (q (q (w 0x103c0ef8cb885bf 0x161c2d2466f8d2a 0x216c04780870306 0x60e1cc85510e0e) (w 0x2a1c06e81e70939 0x1c442f580870306 0x1544383881b10b6 0x544268408f811e)) (q (w 0xaf433a861e8307 0xbc01a830d1832 0x79e000836306be 0x187c02580351831) (w 0x40f38647122e 0x8040c38a228097 0x1ebc40181ff03cf 0x12c48441ff8f36))))) (q (q (q (q (w 0x7c04c845508b6 0xaf612085ee8097 0x1eac18182010eb2 0xc0e3cb81ff0ffa) (w 0xc0a0bac0a902e9 0x23c04380d108ba 0x51a181c0870896 0x37c181449d8a12)) (q (w 0xe8428f832c8607 0x96e0fd825a8b0f 0x187401a802f1831 0xc00080c10c02) (w 0x169622580868007 0x12e2c4833b0095 0x21c1cc8413076e 0x216c3888637011e))) (q (q (w 0x1c3c3438707104e 0xcec2c445ef8aa2 0x23c02580868c03 0x1c3c34387110c6e) (w 0x1c1c42d83b7104e 0x19ba025c3990aa2 0x23c60b461d84ba 0x116c115466f81a2)) (q (w 0x19bc0cc81df03ca 0x21c025840f0006 0x1c4431b80d1011e 0x16942a88707104e) (w 0x116c30e40038bde 0xc1dc8087104e 0x1544383885b0732 0x12e144863e8007)))) (q (q (q (w 0x305a001c0030605 0xae4068808f01ba 0x152c383885b076e 0x32ca0ccc0030732) (w 0x4c00e8c890936 0x2c92009c0c10002 0x283462540c18332 0x1e4462c87a48333)) (q (w 0x3742ec422b8ea6 0x36422d868f0607 0xc3838a870572 0x21c06083e10aa2) (w 0x17fc31380128bdf 0x4c22d86168027 0xe642f783bb0132 0x1c4431b80d1011e))) (q (q (w 0xc383881b10b6 0x4e04380c10aa2 0x23140bf81cb0c79 0x140406e81110bb2) (w 0x162405480bb0952 0x29b450c8955076e 0x3441cc80130826 0x216c38886370006)) (q (w 0x37c2a88707104e 0x12b429685828027 0x4460ba83ba8183 0x167c1ab8c3d0a1d) (w 0x4c3fd4175821a 0x16641c7850e8bdf 0x171c2b8884f091a 0x312c506890e871f)))))))) (q (q (q (q (q (q (q (w 0x9042b88187043e 0x143e3d287e50402 0x107421685870f51 0x2a42ec838f1916) (w 0x128c21f856f0f3e 0xee42d287050dbe 0x116c34782b912aa 0x1c1c42d83b7056e)) (q (w 0x115400183990aa2 0x61c2e0438f810e 0xe3c10082410b0f 0xe3e043843f0b8e) (w 0xe3c08180a90605 0x115434787590a1e 0x21c21f80d108b6 0xadc15c83b90b4a))) (q (q (w 0x1544383885b076e 0x1e5c2f780030732 0xe043845d011e 0x15c442782990b7d) (w 0x1d7c3ae874b0b8e 0x1c9a081c7490ea6 0x1ec42e3887b04de 0xb9a1c7c3f7087e)) (q (w 0x170230ec7fd109e 0x90410085c7109e 0x1f7c30e838e8b83 0xc1fb81030bde) (w 0x21c21f80130b4a 0x23c3cb80d1011e 0xe06f808708ba 0x4e13b857102e9)))) (q (q (q (w 0x1074043c42d0659 0x5d629d85ba811f 0x1e743af80b7118d 0x107642d8954871f) (w 0x1c9a216ca2b1785 0x2dc3a5453b8406 0x8b431f45a58f1a 0x2a240ac45ef94da)) (q (w 0x1a540e382a48c3b 0x14c410845ef8bde 0x19c612084a68cdf 0x1eaa2f7c5df0bdd) (w 0xc3c2467b9122 0x1d4c05b87908d23 0x1af664b85888d6b 0x1762374c66f0b09))) (q (q (w 0x7c34780dd0132 0xedc22d84550c02 0x1c1c413839910b6 0x2d2a300cb250a96) (w 0x2c3415b845b08aa 0x1544383885b076e 0x1d407644558732 0xc3c48a3b0e4f)) (q (w 0x11543ae8b5b0ce2 0x19ec30083990946 0x11545e287ec88ab 0xc30087890cf6) (w 0x27041b387bc88ab 0x1d746188777022a 0xee41db80b7017a 0x152c3cd870710b6))))) (q (q (q (q (w 0x18043c487e308aa 0xe64225867b044e 0x37c3a544558006 0x1cd606f877c8c03) (w 0x1c9c4b848038006 0x128c40180df0496 0x126c2574803894e 0xe644018b5a918f)) (q (w 0x4ec29d82209007 0x1e9445087a70b8e 0x83400187b10efa 0x10fc22588031122) (w 0x66229dc4a708aa 0x61c4878c1b0ae2 0x80421f83cd043e 0x171c2c341998ce2))) (q (q (w 0x804001878b0f06 0x171c21645878ce2 0x161c33882270a1e 0xedc36687948a1f) (w 0x19c41cc8bc507ea 0x6642c3850f0402 0x115421f84a70a76 0x14ee66487588333)) (q (w 0x255c3a280bd0e91 0x1e4c05b87548b0f 0x1c4433688048e93 0x1c1c42d83b90b4a) (w 0x16961cc81990aa2 0x1d9408a84310921 0x1e343d280bd0b8e 0x1c1c42d83b9087e)))) (q (q (q (w 0x16941cc81990aa2 0x169606f844b08aa 0x16943c9c0df0f61 0x10c413888488b4b) (w 0x292414d87958b8e 0x2c942c386b50b8e 0x235e08a87729007 0x2702484c0bd0fbe)) (q (w 0x1e14488c7b9048a 0xee41db890906ce 0x1e5c2a8870710b6 0x112c40180030732) (w 0x10fc22a81990b4a 0x27041b387be88ab 0x1de460d87e5022a 0x216c1dc83b7017a))) (q (q (w 0x1e7412285510e0e 0x169422a878b071e 0xc1cc83cd0332 0xd9e22587de8333) (w 0xe3e22580d10ea5 0x38c11581331445 0x112c0018783071e 0x8ae33d8671044e)) (q (w 0x2c1a1c7c90b0d75 0x2f0c139826d0532 0x19c434884558402 0x3443a245a58cf6) (w 0x16960cc84130b4a 0x1d9a35dc67108a9 0x1dc451282dd0e4e 0x1dbc31c814d02ca)))))) (q (q (q (q (q (w 0x152c38286df178a 0x104c34885a50d76 0x169633d86710332 0x19c62e38a2b10f5) (w 0x40e11380d10205 0x1704071822703fd 0x112c11585a50206 0x19ec21f819907ee)) (q (w 0xa6c5ea41038f2e 0x8ae2e385710b7e 0xeec15c84c70bb1 0xa3c44545a590b6) (w 0x1a5438981f7034e 0x1c442f58b63042e 0x4ba2e0c0bd0a96 0x116c2e0478b8c32))) (q (q (w 0x78c07c86948b83 0x1dda07cc40f155a 0x1cc422d80f90456 0x10fc08a81190eca) (w 0x1c4433683e107ee 0xacc1f3479d8aa2 0x37433183bb0426 0xf9e22d83250732)) (q (w 0x24443998c910efd 0x1c1c42d840f07ce 0x19b422d80f90bd6 0xfdc1f085510e22) (w 0x129c3ce8003087e 0x1eac0cc810306ce 0x3e411587fa81f3 0xd9c1fb843f0f56)))) (q (q (q (w 0xf842e040f98332 0x66407c84110206 0x4ec62240f981be 0x3e607c87fc8207) (w 0x2924392837708dd 0x8ae14c88fe8333 0x1ebc3bb84550f35 0x1dea1b3c8a10f12)) (q (w 0xf9e3be8761151e 0x11be3cb88bb0f55 0x288c13a81331889 0x11bc3b287630b83) (w 0x37c450836707ce 0x2bdc20384050006 0x1fa21b3c0f9094e 0xdfc18c84f50b4a))) (q (q (w 0xf4c16b848314fa 0x216c1cc83bb0556 0xdc1b287b900ea 0x1c3c431839907a6) (w 0x17ac383885b067a 0x208c1e980370e22 0xd9c1cc854b0e0a 0x1a4425380f915ee)) (q (w 0xcf6068875c8633 0xee404c80bb0bdd 0x1c1c413885b0732 0x4c42a587110cda) (w 0x1c1c42d80e30772 0x1c1441183d3006e 0x1e92098c3990a96 0x1db412580df08aa))))) (q (q (q (q (w 0xb743b843658f06 0x80435d8bb70ece 0xe3a1b3c7270f56 0x1df43b08a23022a) (w 0x228420983f706ce 0xc1b280df0006 0x152c382882307a6 0xd9609884130732)) (q (w 0x1c7403688b9176d 0x1e34602872701ce 0xd9e08a877b1142 0xd943c8876301be) (w 0x208c1e981310826 0xc1cc854b0e0a 0x19f412585c08263 0xd9600187830fc6))) (q (q (w 0x213c2348463010d 0x1df43c48a230a1e 0x13a425f40878006 0xb7409d87a913f6) (w 0xe3e155879f12e2 0x208c1db83d303ce 0x152c383870510b6 0xc45087270732)) (q (w 0x37c00188a1010e 0xc64253813106ca 0x1c7449a408781f2 0x13042a5849f0e0a) (w 0xaac4b481370a12 0xc3bd8399076e 0x1dec11583f50f36 0x22843c687270006)))) (q (q (q (w 0x21c06f80030ef6 0x3e418c84a70262 0x1df43388788810f 0x38c0ff41e78006) (w 0xb641c7811083ff 0x37442d882307a6 0x1e7c2a587070e0a 0x7fc2e3842d0ade)) (q (w 0xfdc0f383990e4e 0xc64098808706ca 0xc25388a101f2 0xd04088413181be) (w 0x446200839905b2 0x1d8c08887270f1d 0x216c41183d306ce 0xe642a587070e0a))) (q (q (w 0x36400188a10ef6 0x21c098879101ba 0x37c07c8319094e 0x160c25481b0810f) (w 0x14c40fc80210682 0xe6410982170776 0xc643ef411191be 0x79e05b87588263)) (q (w 0x7fe51d86cf0fe9 0xb641a08617076d 0x7a42d543658732 0x239a1b3c695054a) (w 0x1d843bf8733022a 0x45408c8730871f 0x1cdc1228b7687cf 0xe3c1f38c0d0f3e))))))) (q (q (q (q (q (q (w 0x69c154438f86ce 0xd9406f838e87cf 0x44405580bf0bb2 0xc1cc86a511be) (w 0x216c38885eb0cda 0xdc2a88707104e 0x137c0b082708223 0x10c4274849f10f6)) (q (w 0xc3c199838882c3 0x25541b380e300b6 0x1ea40b087a712e2 0x1d943cf82dd05b2) (w 0x19b400183990f5e 0x1a1c383885b0e22 0x2f416b85510e1e 0x17c45e4869b0bb2))) (q (q (w 0xd9605580bf0bae 0x171c2188c3d1061 0xd9e1b387428713 0xb741048bb70ee1) (w 0xd9c1c48767001a 0x8ac073806d00e2 0x30341b28245180a 0x19b4001878511ae)) (q (w 0x2f408885510e22 0x2ac01b80bf0bb2 0x1c1441183d301be 0x129c07c83990aa2) (w 0xe18c80870262 0x17640d88ccf0cc1 0x7e410b83410042 0x19b446b8b630802)))) (q (q (q (w 0xee401b87110bd6 0x1c1c42d83990776 0x27043de43658aa2 0x28521b3c0e31862) (w 0x171c249849113d2 0x9141c4822a871f 0xfdc1b3838f0f3e 0xe3c3b383990772)) (q (w 0xe641dc83f706ce 0x7fe0ff87ae8713 0x5864b881610f51 0x91411b8a0f17a9) (w 0x5843b243f58ae2 0x1a2c37e81f307ea 0x7fc2e380d90bbe 0xac4159864307c6))) (q (q (w 0xe2418082dd05b2 0xce41fb803705ae 0x5861cc83bb0772 0xb8c1228bb70f6d) (w 0x17641c7868f0f3e 0x85c1a0802106ce 0x2d8c20081f303f2 0x17ac1b2869102c2)) (q (w 0xf4c08880370e22 0x129c07c87051046 0xce41fb83190262 0xe6400183bb0772) (w 0x21c2a8870710b6 0x1c442f5800316ae 0xe3fe80870aa2 0x30945a4835d0649))))) (q (q (q (q (w 0x112405a848314ae 0x3e613581a2810f 0xa088c2b31899 0x2d42f040038e2a) (w 0x29bc15140a5814a 0x586313868e8263 0x1ff20ffc333060d 0xb8e0ae82350536)) (q (w 0xc66100821f04da 0x1ac4431808707a5 0xa4c52e40878732 0xd9600187f88667) (w 0xe64319840710b9 0xe262b1898686cf 0xc6618c85a3053d 0x284410f890f1361))) (q (q (w 0x8041b28319132e 0x171442443198f2e 0xf8e3618baa871f 0x26621fac4ed0ab1) (w 0x8fc3cc442d826e 0xc660018319048e 0x161222ac5090345 0x3842f0446f90da)) (q (w 0x26fa249c809064a 0x11dc246450f85ba 0x166419383290692 0x11d456c44778dd6) (w 0x15be58084ae88eb 0x1f7a18cc319140d 0x104c3b945a59642 0x17be06b87588b83)))) (q (q (q (w 0x35c3aa46178f56 0xa4440946438f4e 0x89410188828cc3 0x35c3d54663843e) (w 0x107c217832c8ce3 0x1a4645783b68d17 0x1eb234dcbb1076d 0x1c842c046a581be)) (q (w 0xedc34888bf0a5a 0x243227fc4ff056e 0x76c138469185a2 0x1bf659187fc8d77) (w 0x83c257471d8fbe 0x216c40d868d0776 0x1afc1488130841f 0x17ac10b8ccf0256))) (q (q (w 0x291c33387290d4e 0x22fc5d141318776 0x1dca257ca2f0826 0xeea346c0bd175a) (w 0x1ca442d89c112fa 0xe243b981151376 0xc643fe83990d1a 0x1a342b187fc8d1b)) (q (w 0xac406a81308d1b 0x22243dc41318732 0x17243fe85630262 0x83429d87590632) (w 0x4c62e4868d0632 0x4c412382510c2d 0x1cc616b83d28263 0xc6c18f836b05fd)))))) (q (q (q (q (q (w 0xd9409887fa8e67 0x1d245d6876e8263 0x1ed23b1c20d017a 0x27041dd83d30bf2) (w 0x103c1ff885b0d5a 0x36406e87290e56 0x4544dd883708ba 0xe641c4876f0ac6)) (q (w 0x117606887548713 0x17243f787630712 0x37c3d343898632 0x91c12886428bf3) (w 0xd9409887ed0712 0xe2622c81108263 0x281a321c021148d 0x4c61b281311852))) (q (q (w 0x2f243408c390649 0x11bc0708bcb0aca 0xe6420284ff0562 0x209c35e8bca8d5b) (w 0x1af60fa8405114e 0x2ac1cc8c830925 0x2f8423d4493817e 0x1742395cc47128a)) (q (w 0x4c42e647638262 0x8ec2d9882a8ecb 0x1fc22d9c165176e 0x5cc27684190c3a) (w 0x1fc44fc861c8833 0xc9431584190b66 0x159434086e11872 0xac42378bcb0a5a)))) (q (q (q (w 0x89c0b983cd0602 0x10661cc840509fe 0x11be12887270f71 0x10663ef82510832) (w 0x1f9a3b6c50f1855 0xe643b685b30a1e 0x1c9c3da450f84a2 0x101412884190a1e)) (q (w 0x4c43b28a070fbe 0x4c43ef44198ec6 0x4c44b583188263 0x276c00644198832) (w 0x16ce05e83668a1f 0x1d92393c3991085 0x1d8c20c87658bce 0x1db64548b628833))) (q (q (w 0x10663b18c290831 0x2f2a0b8c1d102e1 0x1b0c06c85650682 0x112c52188291262) (w 0x2bc420283990f3e 0x4c4496860101be 0x1d943b183190832 0xffc44541318ec6)) (q (w 0x1db451741d1881e 0x18062ec85aa8833 0x175c2ec86790e55 0x1aac361849301c2) (w 0x2ac1cc86bd09fe 0x124e20285db017e 0x2c9a27fcac70549 0x13cc29c467985ae))))) (q (q (q (q (w 0x13cc34687e88a73 0xd9409882510abe 0x944591455f8eb2 0x157c3ac83650d1b) (w 0x1d74128855a8abf 0x3441b281310abe 0xfd612383f48abf 0x1f7c202844b0e4d)) (q (w 0x4c41fa87b90fe2 0x91c098884106ca 0xd9429c87e906ca 0x156a1fac55f0262) (w 0x1ab42ed4539848e 0x1ab618c87ab080a 0x19f435684930f3d 0x94442046ad8632))) (q (q (w 0x1d4c249874a8d7b 0x4c435683010d7a 0x1562249c31906ca 0x1d2c3d384f304a2) (w 0x124c1b2813101be 0x1fec1fa855f01a2 0x6c401083ba8263 0x86453885b042a)) (q (w 0x662025c2830095 0x167428484250532 0x172c3ef41b190e6 0xc6401983650262) (w 0xd94098857d0d3e 0xd9429c8a068263 0x30d40f041318262 0x83c2b0869a83c3)))) (q (q (q (w 0x31d2107c85b1036 0xc6637583270652 0x83e24d82b1041d 0xae41fac6df0061) (w 0x315410a8acd0c92 0x8560fa81250936 0x208c36f856d07a5 0xac44564493904a)) (q (w 0x22ac1dc455f824a 0x18c631881848adb 0xfd234dc3851405 0x12b436e86d30c6e) (w 0xfd60fa849b024a 0x292212dc82504b5 0x1ab62b885bd06ee 0x144c21f88550305))) (q (q (w 0xb742b885bd1492 0x1af64538cc68b7b 0x157c393c5351161 0x85a2afc1250562) (w 0x13c42ab472b8bd6 0xc8419181e08e97 0x78605f8bc91846 0xc8625d849d097d)) (q (w 0x174c3728c890061 0x126c32b865b1036 0x85a191c1f5024a 0xb0c48f449d92f2) (w 0x246c60486b28587 0xa34092856d03c2 0xe640fa844901c2 0x17ac66341e181b6)))))))))) (q (q (w 0xc8c629465b8d4e 0x1ea23a9c28d0647 0x215c62941e183c2 0x7d41468b630ec7) (w 0x13f436c8b508ecb 0x49410b86730c9e 0x8f414088808ce7 0x177c55b817f029a)) (q (w 0x174c06a81f903ee 0x158432782b916e6 0x19cc10b88b10a7e 0x2dc1cc81250936) (w 0x2ff 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,25389360799403214108672004),(9,77078356079875580388180125),(16,69288037731723697356539949256733245446),(18,108314244620421),(19,71335072983970160288530573),(24,59488956659663841706005026728650768388),(25,8523620405),(37,222105577119788),(47,21762140573662811898560516),(53,7859249834636969386117),(59,4706034071859358359526735292186756),(60,9187550532977523703905),(65,66498963782546637051805829),(67,1062190940680720776838831611925),(71,139103322218702),(77,8560329705973257527431),(78,100067639189659),(82,1842018978516606982),(96,14021128846213328445476),(105,15090697706923012333576),(124,75564874335436931207626906),(125,9224371956933029240979),(127,8117549265122436989068),(129,1031427681043259561),(130,139105066926284),(136,27203967239142594794635270),(150,881501563282706316697627066372),(152,11342110805),(159,828761848849604741),(164,828761849185288349),(170,4686022490505305563183),(171,38388006922700398239588400),(172,886453927976544622506294968326),(173,1387137825308483604),(176,162184005533772),(181,70126220951332925597876358),(182,569512266614744412131691659399),(184,1035927981732978822),(186,1153061708313157854),(187,31133566511758590756855849),(188,8412530502476195242009),(189,1333088032240345093),(191,42540427767864219750477504687586484249),(193,13208364209364596613161),(195,101167217918125),(201,8560118009300698333224),(204,77380661434347724711051454),(205,216057927548972),(216,42540468506039465300625975636292722845),(232,37782363340203724858834988),(235,562996686222671901),(240,2564833444497703593436328672165191353352233001),(241,21475221521),(243,83568588398613),(254,3394583752915957219336),(255,12101482989454908506180),(263,8458398706491219256301528717795381),(266,31133566480215799031472148),(268,12544222866021097775172),(270,846777897297813668),(276,140200014946457),(277,1148519072331563177),(278,1711543788650594349),(299,9150431836806961201304),(300,89463204195910830438817828),(301,15237452002731508555814),(302,8120541225),(307,138004615635100),(308,124258908332187),(310,103915996954781),(312,139100905914525),(318,1135011022027194523),(330,14899929235),(331,1720444885033271351),(332,140200551833772),(335,139650326257845),(349,11363649242107861958661),(350,77380661434325182239359129),(353,9335097462319832735945),(361,1049450876786745509),(362,70126110207823587592184006),(367,12101455965657785245703),(369,6789226075725204103294),(371,1148518522441531545),(376,8449622213886123122823),(385,218258896732164),(396,5192928284428645671086118613516502),(400,626467786025566774630070681732),(401,31133566480219647456485417),(402,224306412503116),(409,4685909894469455093780),(411,24483625863555102978187268),(414,138548666662999),(416,27204041057644087159070738),(434,16643711061),(435,4685909891720541347860),(438,1153045214430617760),(452,2576101255475267423737618771361798),(454,9445746397715132317841),(455,1148557009912299708),(461,10920936384940078211079),(462,886396201694690895436865437737),(464,1148557009174143198),(478,940872212773703600151911235604),(497,228704928890967),(498,7261375016049396473581712483434500),(499,21475205157),(500,991327),(506,32644797613767974375989252),(524,4612068869479248314397),(526,15385039471619370270793),(534,9335097462319832473769),(542,5192920848324896149781944565596316),(551,193520556703823),(554,1139541013222080686),(555,7748194943148349920961368431214636),(558,125354526933079),(567,136900540309576),(568,139653010940118),(570,9408979025202096079020),(571,633902076238838756264248049878),(585,8376949634211168329559221912117289),(590,154484940767252),(595,1245271),(597,169328750534692),(599,4612172453921891459101),(601,77380587629359780612243669),(603,38388006954235494054682697),(611,169328347611155),(619,213856219611140),(620,131404995559591),(639,34086538346504),(647,7342632904285098229892),(653,115457101795687044351639596),(668,140754199961769),(669,98966247743509),(687,30528513261097222461005844),(694,27808430166953311500271636),(695,30528992921485734199197732),(703,1022576255403432186992226877477),(707,810733705034899477),(710,9482765988852080984242),(722,139104932528224),(723,14093884496543895789647),(725,26575626284),(729,4685909891720541544477),(734,42540468506021326764135183899429363753),(736,85770296336469),(745,3481897),(746,1771072098453726330888),(747,216055242866692),(748,218254266122244),(749,563000536660877332),(750,213858904293420),(751,222652312633348),(752,224851335888900),(753,115460868882579),(754,1878069770264682516),(755,141304358969468),(756,31131979875570177766735876),(757,3547445),(758,69825297047590),(759,10201260087),(761,1819630175479349289),(763,210015244632123),(764,125356540198999),(765,114861382656080367327944748),(767,3252501),(768,283750966988161028),(771,3449113),(773,3514649),(774,3547417),(775,1121523314298642585),(776,3514653),(777,3547421),(778,1071983720276615337),(779,12215058519),(781,3219749),(782,108209708004949294739537960),(784,3350821),(785,127008023158985),(787,3252519),(789,3350823),(790,187470289600532),(792,1589797059492610056),(793,12987079838376353505309),(794,2695465),(795,3547433),(796,100617462005913),(797,101167352160422),(798,217707194990636),(799,222105241501740),(800,224854020571180),(801,15384967392581633867781),(802,3350833),(803,222657145061452),(805,169878237913126),(806,228700096462856),(809,6287802009404685512048074960191492),(810,15975263202941212065817),(812,11363649242107862130708),(813,1535783001827647508),(814,38387195238940657773371433),(815,3547447),(816,1720444885033271343),(817,846777897163538601),(822,3547457),(823,169333045501988),(824,12214525977),(825,42540427933748185014709452675546947604),(826,3318085),(828,1540353681462583378),(829,1491065),(830,123157516910679),(831,141304224751742),(833,3579082725450735730756),(834,3481929),(835,3514697),(837,123709890871453),(838,1148554809278013593),(839,217709342736460),(840,623991905946996022877976330372),(841,3318097),(842,991280),(844,1878056574514536489),(845,12101501001654058950673),(847,141303955308668),(848,38386973855493776128655380),(850,136351656640599),(852,4685909894469455069254),(854,1153061709319626942),(856,3514711),(858,8264952076524132671509),(859,1139534415078695046),(861,1139542110183596189),(862,1878056573507805204),(863,93089243672388033121927172),(866,2629913),(867,2891897),(868,93089243672388034531328006),(870,8412620622303874924697),(871,1040457421293019305),(872,140202833862860),(874,15385071001765033975876),(875,3121509),(876,3481957),(879,3383655),(881,1878047778421514265),(882,3481959),(884,14020912673430140526628),(885,9445872513899271258316),(890,1153060608130425045),(892,14093884498192559104071),(893,136904701681848),(894,136904298659966),(895,1148555906038276252),(896,66524010659860),(897,1148519072331612332),(900,3121529),(901,1153045214430232671),(902,544992186337902630),(905,991294),(906,1040505),(907,140754199961781),(909,3407934),(910,136901546721376),(914,1153061709319880894),(915,30528513261094473547677716),(917,238047824478228),(920,1540340480276619346),(921,70126184003803232857030790),(922,100066833129512),(932,8412526029114077519893),(933,140754200338633),(937,38387195256953955764576297),(945,11400551742402673942569),(946,38387195184879868917915677),(965,14315123785353289572356),(969,139650191573079),(970,1148557008301310109),(1026,2621495),(1027,12618036868861838114889),(1028,12618036870511105556559),(1029,563000536660877337),(1030,3579091732646768836616),(1031,3579091739243838603272),(1032,104465954169013),(1033,1720444885033271358),(1034,14021056788617746849869),(1035,124826276812127629019258942),(1036,110511187443849),(1037,3416421),(1038,1387155418434150425),(1039,1387155418165714969),(1040,1148536116574019782),(1041,3383639),(1042,3383607),(1043,3416445),(1044,563017030140936284),(1046,1153061708313116883),(1047,9445881521098660233422),(1048,1153061709319864540),(1049,1531274456680013844),(1050,3383679),(1051,69827377725527),(1052,123709488226505),(1053,118211795820677),(1054,1148557009912430812),(1055,572025880273731639),(1058,3121473),(1059,4095636601008770613294),(1061,572010485097603134),(1062,210562987049040),(1064,140204713124072),(1065,3121461),(1068,13134536690778379984932),(1069,3416405),(1071,8596867351469420511256),(1072,8707894651363880632489),(1073,3514721),(1074,176478126571600),(1075,2629941),(1076,20737146928),(1077,127008023134409),(1079,115465033918161135642271814),(1080,1013427028241260745),(1082,122060220735623),(1083,1720444884831944759),(1084,3137857),(1085,1148557008301686972),(1086,3691421734),(1087,176475173322772),(1088,279252317176627220),(1090,120960574922953),(1091,1860020734655873062),(1092,136902688047273),(1093,3320765255823988736044),(1094,103366442524819),(1095,968384434159108228),(1096,991287),(1097,66524010659876),(1098,14765711573),(1099,3449161),(1100,1603336997244919844),(1101,9445872501803636400285),(1102,139102516822173),(1103,121510330744989),(1105,1044947826982305928),(1106,105015844151461),(1107,3416373),(1110,25692699239112873404039188),(1112,30528992889958886600376340),(1113,3579082728199984545812),(1114,117111747281053),(1115,117111747322013),(1118,25703202864),(1119,3514709),(1120,633901773896644841369205645522),(1121,933473288399991893477915435078),(1122,8120680496),(1123,1603338098971279396),(1124,16913375373),(1125,123705595469960),(1126,3137598),(1127,999917327125766310),(1128,9335052421375286984858),(1129,139103053660317),(1130,1531270607113969684),(1132,119861063336142),(1133,10478313637148706897932),(1134,117112082907293),(1136,169882936098908),(1137,4612235508163019046932),(1138,130306960736462),(1139,110511657263249),(1140,1396185707164614694),(1141,2621567),(1142,3579091735399373381661),(1143,69827377725502),(1144,11363577184513824161817),(1145,2531625),(1146,2629929),(1147,9298203974172413362340),(1148,8560320698775009566884),(1149,4612235508163019161636),(1150,169330361147412),(1152,105015575691437),(1153,3579091732649990471688),(1154,1153061709319880926),(1155,314473646016437487651898409001),(1158,9298203974172413624516),(1159,139100905971886),(1161,76170886956420413016080517),(1162,169328482099236),(1164,101167352160420),(1166,25692699261640218597556232),(1168,175930383720496),(1169,9335097462319832735908),(1170,1396149973036736550),(1171,13134536697924198768681),(1172,4686022487209388245054),(1173,147890354372684),(1174,563003285439946777),(1175,1126024165750956215),(1176,3579091739247999860806),(1177,4686035998007800537158),(1179,1711437685778645084),(1180,1396185707164639270),(1181,1139534965237235890),(1182,12544222866021097578525),(1183,2891838),(1184,53332622934078),(1185,139644487065687),(1187,1121523314164293758),(1188,563017030140674077),(1189,34088417640484),(1190,34088417640468),(1191,1753113),(1192,140204578291884),(1193,68727664902206),(1194,12544240884268099321929),(1195,810733700538114069),(1196,136901614182452),(1197,14021056788618216644628),(1198,1531274456545517588),(1199,136901614297140),(1200,193522570109020),(1201,139103053717710),(1202,71335183677961894102401192),(1203,14899929301),(1206,8560320698775009263749),(1207,127008492937348),(1209,15385147574503101579341),(1210,21476286526),(1211,240188175608655739887695306760),(1213,1490969),(1215,136904768413877),(1216,14361747481),(1217,136901480063140),(1218,3579082725450735714312),(1220,14021128846213328445508),(1221,68726725247024),(1222,1878069770264944708),(1223,108312969494662),(1224,77380661434361466324443317),(1225,85767611424789),(1226,1121499673590669476),(1227,136901949841589),(1228,9335097462319832473764),(1229,1720444882952634419),(1230,13909417040410885677094),(1231,69827377725495),(1232,62870636653085369849487502),(1233,208915598639155),(1234,1927609366165757972),(1235,104465954168883),(1236,125908847075461),(1237,1753240),(1238,1126024165952250003),(1239,136901614051380),(1240,9298019301845659697308),(1241,136904768397465),(1242,136904768413849),(1243,118211661643980),(1244,14765695045),(1246,136904768299161),(1249,21475172369),(1250,136904768167988),(1251,141304358969440),(1252,14430150852),(1253,1720444882952609847),(1254,10920801280799883444249),(1256,4612100396325772959764),(1258,1121523316177813670),(1259,136902688039081),(1260,14430027923),(1262,139654017376430),(1263,8117414164280978440349),(1264,38387490413869084560539692),(1265,15237474527328594370598),(1266,8781695141208258961583),(1267,136904701452472),(1268,9445872500153832251552),(1269,828762948696744071),(1270,1265570875697807428),(1271,9445746396066401747101),(1272,70428452356703584194584754),(1273,101167352135719),(1274,69827377963100),(1275,572025880273731646),(1276,117661166788679),(1278,9445800442560800989344),(1279,140202833797318),(1280,8449626707038779580580),(1281,12101424440460393652241),(1282,1040432681274720391),(1283,1491031),(1284,1135011021691650204),(1285,1031425481885761669),(1286,1076461478293684399),(1289,69826371133488),(1290,1148541615004565708),(1291,4612231000717047078932),(1293,140202833797330),(1294,101167352037439),(1295,101167351193639),(1296,9664077865),(1299,13208332683068834390054),(1300,208915733127260),(1302,8117526769665295319205),(1304,117112082342021),(1305,1720444885033402430),(1306,210015244755031),(1307,1130533264211607716),(1308,12544920962996204355604),(1310,564567155771016743521914978461),(1312,3136320334185749331972),(1313,1585335794821480533),(1314,1032498819066746063026261762116),(1315,1878047778421514260),(1317,16846086342),(1318,56494238584414953737772551930726752262),(1319,193520556802139),(1320,56498842691394982334881363083191984149),(1321,1531277205727518788),(1322,1585336894333083677),(1323,1585336894333083733),(1324,193520556793941),(1325,130307430523052),(1327,1148540514956067020),(1328,1026932878649893029),(1329,1720497661725851710),(1330,13208332681418425950249),(1331,1837521980522930254),(1332,1148536116574019785),(1333,1139527817807634633),(1334,208915598639163),(1338,4575283472122610548780),(1339,4575283472122811891761),(1343,25390246441303524251942918),(1344,3547184),(1345,544975691784421384),(1346,13909417045359224873001),(1347,1878069770868924493),(1349,1711436586065633325),(1350,1261054627659587589),(1351,1139511323186667673),(1352,841829755485587614731245502468),(1353,13209454080476299665487),(1354,1720444885033402462),(1355,66522131365896),(1356,1396220891536703526),(1357,1603340847884836932),(1358,1153060609606778989),(1359,544982288719847449),(1360,4575283473772683313201),(1361,210015244501051),(1362,4021840617514677665836),(1363,8781695141208057897161),(1364,14943475045002962419716),(1365,120960709206212),(1366,2621499),(1367,131407076245695),(1368,945892588104301574292467490895),(1369,21475876923),(1370,9445881522747927675086),(1371,222105241526313),(1372,69827176415294),(1373,279249567927812104),(1374,69827377766492),(1375,118211594494087),(1377,122060220833990),(1378,945824576877196547209141010476),(1379,176473294143496),(1380,9335115471767049961629),(1381,4612235513113841639501),(1382,30528992813381748808515604),(1383,14899929159),(1384,1026937827123331204),(1385,1585335794821480477),(1386,1788082989398564889),(1387,1824027674583752780),(1389,1148557009912430780),(1390,138001058799780),(1391,122060220809287),(1392,8560329703775375245478),(1393,981902929958609095),(1394,1148536116775297052),(1395,139102516822044),(1396,1148557009911996597),(1397,139654017458350),(1398,127008492937417),(1399,136901614280758),(1401,14430150854),(1402,12987985061900918005828),(1403,66526963810396),(1404,66526963794000),(1405,13209309965288424849455),(1406,13134644785966536564809),(1407,32946918275626545650696196),(1409,1396172513025081391),(1410,1612345298024800335),(1412,140202431144134),(1413,4612231009513811648585),(1415,68727597662291),(1416,75264413966151874183225470),(1417,9408961004756541432034),(1418,66526963810384),(1420,4021840609816753848364),(1421,1585320401457192977),(1422,21475876919),(1423,9445746397715132653728),(1424,139104932864184),(1425,140204444491960),(1428,1950128461331185702),(1429,563003286044246099),(1430,15237474527328594444361),(1431,968382783885336742),(1432,905307647540011140),(1433,126458267238547),(1434,12349284361),(1435,101165338599557),(1436,1049447026616762533),(1437,8412544059460740776068),(1438,193520556761168),(1439,309516143240291881925116239910),(1440,1121526065091354820),(1441,9187519006128649724039),(1442,1121527164602982497),(1443,4575283472122610548773),(1444,224855966556164),(1446,1031445275242807497),(1447,12544240884268099248148),(1448,1603340847884836900),(1449,572025880273862718),(1450,1126026915805282482),(1451,169328482099220),(1452,572025877857493021),(1454,887312493034512518),(1455,1121523316177100897),(1456,120960574890117),(1457,1387155418031472669),(1458,70126147096801536703266948),(1459,9445872502353392214173),(1460,125908377288905),(1461,9335178538108174377117),(1462,2924853),(1463,14430126287),(1464,1121499673456427161),(1465,4501446951832146821140),(1466,139102651064525),(1468,140754200355017),(1469,14295908557),(1470,1148557008368713906),(1471,1148544913002610895),(1472,140202162692303),(1473,175926021529617),(1474,140754200355045),(1475,140204444549345),(1476,130307430326444),(1477,75264155698215245596508328),(1478,9445746397716004708505),(1479,1139528917520589001),(1480,16846143703),(1481,9445872500153832145056),(1482,8302034753246612496544),(1483,125908377215123),(1484,125908847075529),(1485,118209647952019),(1486,14765695123),(1487,138554371571901),(1488,14899962071),(1490,127008023060627),(1491,4685968444013859700798),(1492,2621631),(1493,193520556802135),(1494,123707407442073),(1495,140204713124024),(1497,121504155836510),(1498,1148557009039925461),(1500,1121522214787014809),(1501,1139548160517439581),(1506,125906363785385),(1508,1842018980395655174),(1509,1878069770600489028),(1510,117110136324243),(1511,1013429776953229513),(1512,123709689569481),(1513,9445881522748464226476),(1514,9445872513898734149806),(1515,1139532205316579349),(1516,8449626711987856973988),(1517,9408970007006248550533),(1518,26296276646654006083600388),(1519,15385147558008279416877),(1522,563017030140936221),(1523,1564793),(1524,1603411766250586148),(1525,1261030437329993745),(1526,139103322169557),(1527,116010826244260),(1528,1544804494867841062),(1529,9335097462319832539309),(1530,125908511531209),(1531,12101555048698482335814),(1532,140754199945369),(1533,9408911456363406213310),(1534,14093884498193632993367),(1536,1585320401322975249),(1539,136904768413865),(1541,1139547610023387289),(1543,237503035449436),(1544,9445881507354093740192),(1545,13208868674097728208934),(1546,13134545706772720951337),(1548,732948758531360015135107252228),(1550,109957673000977),(1551,1148541614467727558),(1552,122060220457095),(1554,193520556818509),(1555,240187571441019956135555612716),(1556,136904567087273),(1558,126452360929359),(1561,307037240588872628475169177628),(1563,222122824097833),(1564,12101501009351378804804),(1565,7822122094977765023765),(1566,1067474069577007261),(1567,100617462079641),(1569,103915929854108),(1571,1783478785128718412),(1572,8449433044008532385925),(1573,9408965508355497320620),(1575,10920927384338698674184),(1577,11437445230550093045801),(1579,121504155836496),(1580,100617461989529),(1581,86321931624584),(1582,8412539555860442194052),(1583,4686017981958345646118),(1584,31131795439656287464644612),(1585,107598198429891477224464425),(1586,100617260679231),(1587,1711436585126027349),(1588,210560033898532),(1589,10920801280799883427865),(1590,1035941177416278183),(1591,208915733127276),(1592,7261357683376656168054850616082436),(1593,34088551882788),(1595,1387164214124494889),(1596,1531339877957410836),(1597,1035941177416278159),(1598,12544240880419607224340),(1599,4612231009514147192905),(1600,1396149973305188390),(1602,15385039467770274029593),(1603,7261357683376656186071449692422148),(1606,38386900045993431342825476),(1607,12987985061900783788040),(1608,8302034753246343725201),(1609,1711436585126060123),(1610,208915598770235),(1612,1585320400853270605),(1613,222109872152620),(1614,11363433065476853497862),(1615,1612356293946564646),(1616,96725502829749450922336293),(1617,1612345298024652847),(1618,107606942186586264648097828),(1619,12545173132139743846429),(1620,14647097629632178044934),(1624,1148557008301703358),(1625,732949363068065805943653335046),(1627,940872212478506147679471779884),(1633,222109469458473),(1635,1387164214124421140),(1639,1387164214124453908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b723b6c8791335 0x1df65a8877b8e56 0x2c0c06d828317b9 0x484091865f18a6) (w 0xe641dc856d0d4e 0x6cc25e477f83ea 0x7dc643478992ca 0x1e36109853503f2)) (q (w 0x17ac2b785350421 0x29342f086a714ce 0x1a643408c3905be 0x2fc1cc81250562) (w 0xb7432e456f8156 0xe642b7855e8cbb 0x32c64683d28adf 0xe6434e882301aa))) (q (q (w 0xf4c06a83888f1f 0x84c0fc83410732 0x181430188a71046 0x4121a0c40101ca) (w 0x37c3d4410586da 0x100c1fc8ac48713 0x1e4622486a102b6 0x1e4410985310b4d)) (q (w 0x1e765bc87be8f23 0x1ee23d4cb790f69 0x2fa456d480396f2 0x4942b685350ffa) (w 0x15b61dc86a30db2 0x1e9c415c2490ab5 0x15b43f387550efe 0x1f7c199839901a2)))) (q (q (q (w 0x70c17286c88667 0x1f9c2f48271099e 0x49429a81f903ee 0xccc10b82130246) (w 0x1a742f586df02b6 0xb961cc83b90d4e 0x1d5c2ad82490711 0x78441587568667)) (q (w 0x1d6441587aa83c3 0x7842b6c7530713 0x20ac3d241e1816e 0x7843ee86b50ea6) (w 0x1d2441585f883c3 0xcce05b83328d3b 0xe2435682810645 0x2dc19987fd065a))) (q (q (w 0x109421c880305ca 0x1f6a191c7e907ee 0xb9419181e10066 0x1fc20f0c3f71006) (w 0xb963fe85710ce6 0x15c418c43238732 0xc661e683230fde 0xc64199c0330fbd)) (q (w 0xfd218cc1e11006 0x1fc41c48571153a 0x19ce05b80bf0ffa 0x1a740f083191006) (w 0x15b43f841e18632 0x7843f480b70adb 0x1fa20f0c3191006 0x24f43b743198cb6))))) (q (q (q (q (w 0xe6418c83230fb6 0xc660f088030666 0x78418c80bd0ee5 0x2f4c06f879e83c3) (w 0x21ec3ca82790a42 0xb942188b790f7e 0x45422e42e58732 0x1fbc2b886eb13d2)) (q (w 0xb9621882e50f6a 0x15b410a817f0f55 0x856172817f8fe2 0x3443d38c0b0ea9) (w 0x200c10a80df05cb 0x14a4392421583c2 0xc8e40183228633 0xc62172c77f05c9))) (q (q (w 0x1bac621832717aa 0x15c417283f710f6 0x200c19187e70fde 0x200c0bf87e885cb) (w 0x5fe0f0821505ca 0x8562cc89fd0dd5 0x1e743a68571022a 0x412172c43116f2)) (q (w 0x1d7c08a847713d2 0x217a082c4310f7e 0x13ec4f481150ce6 0x4142b88b870dd6) (w 0x5fc05b83cd05ca 0x21da082c1e10862 0x158421f81f518d2 0x302c23b84910f3e)))) (q (q (q (w 0x1ea43a68125022a 0x168c21880b716f2 0x1d2460585f885cb 0xf3408282e50ada) (w 0x1dcc0f0817f016e 0x1cd2082c17f017a 0x41406887471056 0x5fe02985d4820b)) (q (w 0x7862e583330cfd 0x1d2c3dc4105820a 0xc8e2ba845485cb 0x1e4a172c2e50209) (w 0x1efc068875f1772 0x115608282e50b8a 0x16620d8c5710361 0x124222ec5070872))) (q (q (w 0x129a23bc36d142a 0x2d7c3f845299772 0x195c3948c530b5a 0xa3407080db0042) (w 0xe6429487ab03ea 0x1ee43c284490946 0x19f2010c5cb0fbe 0xcc35a87b31772)) (q (w 0x115417285cb0042 0x1e32010c797020a 0x1b940ad83bb0566 0x1aac35785eb10b6) (w 0x1fc416e88070d66 0xe642af87e9170a 0xb9602c880c820b 0x11565c2856f0fd1)))))) (q (q (q (q (q (w 0x14a62de828118a5 0xf7c26881530221 0x2f4c1c081990a26 0x9c413c847d0536) (w 0xed429487ab0362 0x1b9436087e914a2 0x197c42d820f0d0a 0x1acc35586af1046)) (q (w 0x11543f882dd100e 0xe641e687fd0ee6 0x41405580bd08f2 0x1fa2082c7850896) (w 0x6c61cc855f170a 0x10c408a8b850429 0x83e05e853b0ee6 0x168210ac115092d))) (q (q (w 0xc8e138859d0646 0x37c3d58c0b094d 0x1ab418c44558fbe 0x9ee12f827a8633) (w 0x1fa2082c10508a9 0x1e4222ac3990abe 0x17ac39683230386 0x1a8435986b107ee)) (q (w 0xe643f882dd100e 0xe642af87e90892 0x1f7c2d981b10ee6 0xb441904529820a) (w 0x291c1a088328643 0x164072860510b6 0xc821a0c7730eb2 0x114c596455f8012)))) (q (q (q (w 0x20cc64e84170c92 0xacc2ec878f0d72 0x247406a80cb055a 0xc8c16e80590386) (w 0x15f41cc87f10eb2 0x11e4218810108aa 0x7d40a88bf081ab 0xace3f887ab100e)) (q (w 0x302c08a8491087e 0x3561cc843101aa 0x7d4249864916c5 0x1fc43b987ab05ba) (w 0x7d45b144178732 0xd04605841688a7 0x41429481b101aa 0x6c6199810481ab))) (q (q (w 0x280a199c53b01a9 0xe4434c873f0d02 0x8541b6837f065a 0x15cc21881150562) (w 0x2f410787730fd2 0x6c406a8333170a 0x10c408a870a841f 0x14ec60587730566)) (q (w 0x35405e81b1041e 0x7843c281050732 0xc8a010c0210f2e 0x14844f240d58862) (w 0x6c63b6894c820b 0x20b20f0c0210ff1 0xfc41d7420f8a3e 0x24bc135809f813e))))) (q (q (q (q (w 0x804624426b840e 0xc8e20989d08567 0x2232018c1250061 0x6f45c4433384ee) (w 0x167c2a283c90972 0x89421b821f0a7e 0x2d9c44d434184ee 0x105e57487fc87e3)) (q (w 0x172c5bc44558042 0x12e61278b228927 0x1dca22ac455140d 0x3443ac8a8f06ce) (w 0x115401082430b4a 0x19743f84367940e 0x4c41b344558fbe 0x15602a80e486cf))) (q (q (w 0xc636f85d30061 0x2c7a1b3c36706c9 0x80415e452988d2 0x6c60d882a4857b) (w 0x8430b8243053d 0x92414f80208adb 0x23aa2b6ca070ada 0xd9c3ad80870cd6)) (q (w 0x2a8c2f940878892 0x20d401b85df0526 0x1b2c36086a90cda 0x2ec0548633080e) (w 0xd9c1cc8a8f0eea 0x21c0f086a50892 0x15b43c387e11002 0x21e4c98758806f)))) (q (q (q (w 0x37c0f08ae90f55 0x3a201bc7f9006e 0x2bbc10f406980d2 0x21c5b582770a7e) (w 0x7862e58556810f 0xdc1b380df010d 0x302c3d540218042 0xdc010808781be)) (q (w 0x198a010c1310ff2 0xc0104037921e 0xd9e2a182368043 0x14fe3ac80750f71) (w 0x6c22b6cc650549 0x127407241b18526 0x15be01087c6893b 0x12ec0de85931459))) (q (q (w 0x12ee16288f90aae 0x2a5a2d2c3a71139 0xa044d345b380b2 0x17560b381a28b7b) (w 0x13022f9c1231965 0x301a2fcc5070596 0x74c0d1461789da 0x84c0f9856c83a7)) (q (w 0xaec15a88988adb 0x7dc10946338256 0xf9e1f382168cb7 0x185416b851310dd) (w 0xb2c19646158d9e 0x172c5c286f48cbb 0x5f6090817c8cc7 0xaa41528287156d))))))) (q (q (q (q (q (q (w 0x19f61138a068ce7 0x19fe2148b990de9 0x2eaa342c51f0cb9 0x1a861fb869d8d8e) (w 0x30e26b85fd0185 0x85a26bc9b90d31 0x31da2fec18511e6 0x7d463b46a590d2)) (q (w 0x85c0fc8a7e8d53 0x1ac637685048d5f 0x2402359c3a50a8d 0x9ec23a46b5833a) (w 0x17ac0bd865888eb 0xfd45a886dd0c6e 0xfd60a881f5024a 0xf2a35cc0af0939))) (q (q (w 0x15c441886eb069e 0x1b260a88a268d8f 0x1b3e36f89f3144d 0x1b9621483a50789) (w 0x12341b7882d0789 0xe2c246470b88d2 0x1b94385832c8e4b 0x1cd609286b88e17)) (q (w 0x2fe441586b508e9 0x10a425944758d5a 0x1ab63b186a88967 0x7c55b80dd0bbd) (w 0x1a6410b81f703f2 0x1a543a3c12518ee 0x153c38885eb0e0e 0x1d563238ab68e93)))) (q (q (q (w 0x102e1c1840b0909 0x330a3b1c1df054d 0x1dfe52a876d8c8e 0xe7c2b488070a35) (w 0xc3c53b81848a37 0x177c09380510962 0x49e32382af05be 0xf1407483a71661)) (q (w 0x126c549418596c2 0xb7e1488762855f 0x1cc1cb8731062d 0x1d1c3cb430f94d6) (w 0x1c1c3c285698fd2 0x1c4433682a90bd6 0xe0409347318aa6 0x1eac3dc8c3701b6))) (q (q (w 0xdfc2be82bd061e 0x129c15487e91442 0x20c41fe86eb069e 0x1e143fe87730ae2) (w 0x206c31b847f0906 0x1a1c38288230e0e 0x1c44336870f10c6 0x112c39883f10aa6)) (q (w 0xfc43b940db8d42 0x2ac43c285690efe 0x1c1c1548483184a 0x218c38885eb0cda) (w 0x112455188230e1e 0x36c2a98705106a 0x49e0da81f081b7 0x222c1c08b4d0f71))))) (q (q (q (q (w 0x6641ef83a5050a 0xa942418c250502 0x77c0f2866d10c6 0x153c34a87110e1e) (w 0x2ecc3c280db079a 0xe1a06dc7fd0896 0x2ac434986470a36 0xa942418c251936)) (q (w 0x19b4411883510c6 0x1c1438781e503d6 0x11242a786950e22 0x36e3ef80db0f0a) (w 0xc0a009c4370025 0x317400780d981b2 0x31dc35786988333 0x19b461b41f1824a))) (q (q (w 0xf1215ec54f0e22 0x6643d54303872e 0x191c3a48797057a 0x309423f83fd0d1e) (w 0x6662a7870f10c6 0x6641ae830307a5 0x120c3c287051046 0x1c3c431847f07ee)) (q (w 0x96434c41998a9e 0x1e5c2b487b9024a 0x1c1c3b98013030a 0x153c38885eb0c6e) (w 0x61651086948027 0xe7c1e980130226 0x208c010857d1866 0x10dc58a854f0e0a)))) (q (q (q (w 0x1c3c4318bab0ee6 0x36c2a485cf0a9e 0x30943c2819908f2 0x4e2a7870f10c6) (w 0xf4c3b983971139 0x6640098b1506ba 0x4e2a787051046 0x4a0ccc1df1189)) (q (w 0xaa2009c4a70896 0x4c3f4425983ca 0xaf6273831e8027 0x14cc265814f0a39) (w 0x208c40382dd13c6 0x31643cb414f8dbe 0x32cc08f81230607 0x3640008051029e))) (q (q (w 0x191c34786290dee 0x112c2d187ab0f0a 0x2cf41fe83810b9e 0x11e42a480df1756) (w 0x102c38287110c6e 0x53e2a9870f10c6 0xb74187c5330c39 0x53c06d43f1900e)) (q (w 0xff423f414f88f2 0x53c3dc440b8882 0xb5c5988316829f 0x2d845a6839707a6) (w 0x11fc24183f706fe 0x1c3c43187051046 0x146e2258b97058a 0x53e0098553029e)))))) (q (q (q (q (q (w 0x18404481690081 0x1f4040800d065a 0x44c50389ad01fe 0x201c16b87f1093e) (w 0x1cfc1ef839f07a6 0x30941c283811866 0x842be847f0906 0x1c3c43187051046)) (q (w 0x1dcc21b87b90ae2 0x53c2a980130896 0x11e406d85490b9e 0x129c2a980130a36) (w 0x10605c86328027 0x1a3a01bc24b006d 0x1e5a020c04101b2 0x102c0204037806e))) (q (q (w 0x1dcc08980e68083 0x23ac10082e280fb 0x19b40208797006e 0x1c1c40d87110bd6) (w 0x120c1c08c25048a 0x1f42a9870f10c6 0x1eac39f824500e2 0x120c00983850fd2)) (q (w 0x37c2a9870f10c6 0x14fc12280ec806f 0x37c01b80e30f56 0x8ac3fe40378026) (w 0x127c2748615085a 0xc9431583f10fe2 0xe041fe87ab048a 0x5cc241847f184a)))) (q (q (q (w 0x1c1441a86df1046 0x4c2a9870f10c6 0x1f2020c0df006e 0x1eac39f824500e2) (w 0x37c0208483070a 0x154c38788630026 0x1f627a831e8083 0x38c29f87b9058a)) (q (w 0xb1403a807c8103 0x120c1bf808080fb 0x154c38788630026 0xafa009c041006e) (w 0xde1868307002e 0x4e3ac844b0025 0x10629983cf0995 0x23e2009c0d10025))) (q (q (w 0x2bc2b6408189ea 0x4e00987de8173 0x1ff421485c70d8d 0x31c206dc7150026) (w 0x3242065c2dd0196 0x171c38540ff822e 0x1ff45da85070852 0x4e38a80db0026)) (q (w 0x130206dc5b30f71 0x1aa20a7c145059e 0x1b24373822b8bd6 0x1e1c3f9879905c7) (w 0x155c00987bb0fd6 0x1e1422a869e879f 0x15f41e787f90f72 0x4c3fc43cf8026))))) (q (q (q (q (w 0xf7c4da87aa87bf 0x32a1e7c4fb079e 0x12402786c10dbe 0x32e16e89030906) (w 0x24c21e7c3cf094d 0x2d24192839f07fa 0x172c3fc43f1815a 0xff42ab83de87fb)) (q (w 0xf3c00983fd89f6 0x1dcc1f880e4879f 0x1b3c1c083830c06 0x105a1f8c2dd1206) (w 0x102e06b87ab0892 0xd0420583f10fd1 0x1643d582430402 0x26cc3ac87df01ae))) (q (q (w 0xf3c27d83df0f0a 0xa1c44543418fe2 0xff41a087b8879f 0x18c424143418026) (w 0xfc60f5838500ae 0x2adc64d81f71295 0x11d419643fd83ca 0x1b1c21b84210866)) (q (w 0x219c63b440b87be 0x102c3fe44178552 0xa34639440b894e 0x1e5c3d581250853) (w 0x129c41587850fd2 0x129a205c40b07be 0x102e1ef840b17f2 0x15141e38b7b14c1)))) (q (q (q (w 0x882216c22516e2 0xf141e585451672 0x10b621682750b2a 0x26ca22ac0330f2d) (w 0x1a7a216c24f085a 0x129c216857d08aa 0x102e1ef840b0fbe 0x1fe420586630681)) (q (w 0x16e427043418026 0x14dc458440b95c2 0x10b609282b1159a 0x153222ac06f01d9) (w 0xa4c4a944758e12 0x138647e83b88997 0x160a28dc4eb09b5 0xd0c03d453f89fa))) (q (q (w 0xd7c29983d280f7 0x171c55a4343960a 0x845d087d28ad3 0x15b437287c68adb) (w 0x173e01f823c8adb 0x2a6a30ac2e907a9 0x6ec4b246298562 0x119430a462b897a)) (q (w 0x127c2ea84e28c2b 0x18c61b5832c8bab 0xe32319c3910659 0x11842b6438d88ca) (w 0x147c17a84da8cc7 0x1a862338cb08d27 0x1abe24f84e509b5 0x14f42b08a6307ad)))))))) (q (q (q (q (q (q (q (w 0xeac10480a08ac3 0x1e8c01087a08143 0x1b2627284be8d8f 0x47c298853f0985) (w 0x1f0a29fc2170426 0x1e5a367c0210026 0x5243cb46e5830e 0x10b42998c7c8293)) (q (w 0x1bde2368a5e8dd7 0x7d4384c1251295 0x1cc62e283188e17 0x1d1e1cf83e107a5) (w 0xe820ffc33903fd 0xb6c183433988ce 0x141c2604307960a 0x1d262178b948743))) (q (q (w 0x1d8e1ba837b17f5 0xbf23bfc0ab1951 0x2dc37542fd86d6 0x1e1e29887008dd7) (w 0x7d432480310c9d 0x1e3621583ca8063 0x27723c7c46712cd 0x13944ea84dd170e)) (q (w 0xd1e1a384908f23 0x1e4e2098b0f142d 0x16123cac42b1129 0x764295479987fe) (w 0x5aa3cec4df09b6 0x13c448647a189d6 0x8042c687168f53 0x6e60dc89de8b1b)))) (q (q (q (w 0xf4a0d9c1b31401 0xf5a3d9c39f1926 0xfcc19647bb88ca 0x1f0e24f82f50a8e) (w 0x5140a78b9f04ad 0x130212bc49f178a 0x9a2133c21b04ce 0x1aca3edcbcd074e)) (q (w 0x18400646b38aee 0x126c6518afa80c3 0x125c2318bce8fbb 0x1f9e2e4849106da) (w 0xb5627582eb05a9 0xb4e5bd82d3078d 0x209c37442eb844a 0x209c4d18c768dd3))) (q (q (w 0x229c37447eb914e 0x1fce29685848dd3 0xeda259c4b30de9 0xede42d881b10b2) (w 0x1bd61c184090909 0x2d92401c02b0795 0x270a406cb69058a 0xf1a418c38510ca)) (q (w 0xf52419c3a30056 0xf6a1eac4db06ee 0x1a52420c37306ee 0x2bc10b48438356) (w 0x213e1d383c69093 0x43242ac1f51125 0xafa085c10b04fa 0x11845d0410d8662))))) (q (q (q (q (w 0xafe24f86c884fb 0x12fa198c4230789 0xb142788b690a82 0x127c58886ae8d93) (w 0x1bc15e82fe8d5f 0x7d44a642bd800e 0x122c0754857851a 0x122c1e54859878a)) (q (w 0x61c11080eb1672 0x27fa245c8590a8a 0x134e23385bb09a6 0x134c42cc53d1435) (w 0x2b5c31f44d38b92 0xdbc16a485d85be 0xb5628d879d064e 0x1194246836b07b5))) (q (q (w 0xca421780828a37 0x10be14988ee8107 0x138a107c5c9041d 0x218c36d417582ea) (w 0x2d4c0878a9490bf 0x219645e8812821f 0x17621f7c3ef0a8d 0x2082433c04f0092)) (q (w 0xdbc1b58869905a 0xb142a087a890db 0x15141ee47a996d2 0x139c0ec84de90df) (w 0x149c29582ef093e 0x15a623385688a4f 0x8e210cc2ad0431 0x10fc48142ad8412)))) (q (q (q (w 0x21ce1ec83d705ae 0x20ba0e6c1cd0c7d 0xb3c55548778aee 0x2f540ed890490f7) (w 0x113a441c5710b7e 0x44c042444f8702 0x2622042c093012e 0x14aa04bc81b104e)) (q (w 0x24041489383b6 0x50448c4083822a 0xb42173c24105ce 0xd0a44cc02906a2) (w 0x6d40e9434386ba 0x9c1ac41d384be 0x208c18783d2804f 0x4c3fd430f8dbe))) (q (q (w 0x31c066860086b3 0x1c4433682a903ca 0x17621aec5510e26 0x17721e9c0c7019a) (w 0x26a300c28f050a 0x224c26e489b85e6 0x9ac10f82330532 0x76c11e48a18402)) (q (w 0x22a60b389e503b7 0x8f41b9825f1141 0x67c100849f09be 0x22861d583a70a7a) (w 0x80412f8233043d 0x9bc10d88f68467 0x67c24f826b1022 0x9ae1d583a70a7a)))))) (q (q (q (q (q (w 0x9ac11988a109b9 0x9a42f14233893e 0x88a119c49f0466 0x9a60a084bd037e) (w 0x8cc13488a90345 0x14aa119c201093e 0x137c26e82f71152 0x3424f820102d2)) (q (w 0x243c111426b8466 0x80413581451152 0x1f34001880084d7 0x144413781a285ef) (w 0x12f416682690446 0x5a40068145097e 0x80424f84dd13ca 0x243c07c45e38466))) (q (q (w 0x15c42908299013e 0x127c5f9826b16fa 0xb4207cc5e30402 0x12f40a2898f1136) (w 0xebc1948511121a 0x80424f89510a8e 0x9a2135c0f90466 0x137a44dc201093e)) (q (w 0x178c24f816913ba 0x226c1358233001a 0x12f4166851084d7 0x127c1358145097e) (w 0x804454889b01f2 0x5144b6800c81f3 0x13740b4826b801a 0x178e07c8233093e)))) (q (q (q (w 0xa62450c1450019 0x22a411e89dd04d2 0x127c135816909be 0x178c07c82330402) (w 0x9a602c8a8281f3 0x144204dc2f90135 0xb3411184bd04de 0x9ae24f800d131e)) (q (w 0x68c13588a1097d 0x80426f81671136 0x127c07c809b0466 0x151c2c8851084d7) (w 0xb34111832d0752 0x340a284bf097a 0x26c11982011136 0x3e413582f5093e))) (q (q (w 0xeac3e180a081f3 0x28610082f9001a 0x142c28382990af5 0x1ff2119c32904ca) (w 0x20d41408b7d0ac2 0x8041d585510e0a 0xca4050426b8ff2 0x25440a084c08143)) (q (w 0xcb42bd82330536 0x9a4155826b0142 0x8f42a3875904ca 0x3415683ab0482) (w 0x135416b8201093e 0x13a43c282f505f2 0x139c3dc84e50ff2 0x26dc2a340a181f2))))) (q (q (q (q (w 0xa6c14c8bdb0a16 0x9a415584c1047a 0x135416b8201093e 0x139c3dc814505ea) (w 0x13943fc82b30eb2 0x8ce07c84e90f0a 0x209c26084fd18dd 0x153c13487070556)) (q (w 0x127c3fd82330ffa 0x51427387b905ae 0x13943fc82b30eb2 0x8ce07c84e90f0a) (w 0xe82132c3a91275 0x994135c32d059a 0x127c05081450466 0x9aa050c2f50402))) (q (q (w 0x23d46354233828a 0xe8627287f884d7 0x2843e383650fa5 0x129a050c0f909ca) (w 0x1f4c07c84d50c72 0x53c1f588e486cb 0x10d407e43eb90f6 0x1f0c1f982cb0792)) (q (w 0xfac0068bcd0fb6 0xbe417a83a30a8e 0x80424f80a106ca 0x2e7a17cc9d90143) (w 0x53c111858f06a6 0x224a1b2c87b028a 0x138c11e83770b6e 0x321bbc16907ba)))) (q (q (q (w 0x151c1bb836505f2 0x284100849f0746 0x50413a822285f3 0x17540b381da86cb) (w 0x76e05082010346 0x504111827301f9 0x2f343ed83f303b6 0xdde24f89ad0402)) (q (w 0x98c0d18a0d0ba9 0xfce2fc832c87d7 0x14aa26fc2d30445 0x1a12285c57b0656) (w 0x5a4271850b0aee 0x6fc133814f001a 0x67c0a0822304e6 0x284100849f033a))) (q (q (w 0x98c26f41bf86ee 0x151c07c84e703b6 0x88a0edc49f0402 0x6fc0ed42639142) (w 0x6fe24f82010a8e 0x197419684330791 0xd942ea81a30a46 0x2840df85730aea)) (q (w 0x6fe24f82010a8e 0x6fc0c383eb043d 0x284100849f0a8e 0x9fc45a8b9e837f) (w 0x197410d84c107e6 0x10cc2cf41db874a 0x2d4c19e87d68437 0xcb41d0821b0526))))))) (q (q (q (q (q (q (w 0x76c11184b50ffa 0x148450685230482 0x127c2ea81a30a26 0xbe405080f90402) (w 0x6fe0df83a50a7a 0x2f620edc2f91355 0xa6411e421b8282 0x8040b484e30a56)) (q (w 0x6fc0d083270142 0x86e24f82cb0436 0x86c00682b303b5 0x2d4c3fd41db86ee) (w 0x4c3e9421b8ffa 0x16a210dc21b04cf 0xa4c10d427f917a 0x138c28987f90ffa))) (q (q (w 0x139417c80a1093e 0xcb210dc16901f2 0x138c10d851f0d66 0x8040ed80a102d2) (w 0x9bc0df421b893e 0x53c12b82230a12 0x86c00682b3028a 0x1394100849f03b6)) (q (w 0x320dfc37701f2 0x76e1008a0b140a 0x86e1008be70479 0x1dcc2ee841314d9) (w 0x88c60c826d0c32 0x47c0d381df001e 0x5a40c089cd001a 0x804106814d02ce)))) (q (q (q (w 0x18dc251821b00b2 0x154438388270e22 0x9043ac81bf0f8e 0x139c3dc84e90f0a) (w 0x27643fd81db01f2 0x2843e380030fa6 0x1c0c14f400f837e 0x61e1008181830e)) (q (w 0x76e12082e7053d 0x3e4272800f0ff1 0x1d3c0108750801f 0x86e01087d281f3) (w 0x3e410d80d10f81 0x6fc0ed89d901f3 0x8f212bc00f0142 0x340b484e31126))) (q (q (w 0x76c07c82650466 0x80400780a1037e 0x98a137c257093e 0x138c0b38169121e) (w 0x76c07c826f1082 0x80400780a1037e 0x8f2131c257093e 0x5a4137c4e30b72)) (q (w 0x9942368233001a 0x2840df81db01f2 0x95c24f8201001e 0x76c07c83db04c6) (w 0x3e05081bf001e 0x2860eb80bd0645 0x1dcc3e983990831 0x1f5207cc7c70ff6))))) (q (q (q (q (w 0x4720dfc7c90042 0xd2c01341d78126 0x9e1aa835706a2 0x76e3e385871471) (w 0x2292119c5c90e2d 0xcd44454257840e 0xaa41528589038e 0x1aba131c22d14da)) (q (w 0xfec61342e789ca 0xbe6612847f0906 0x10c4191c5c71105 0xa8c0d58582867b) (w 0x24dc19a8bf68697 0x1a1c383882703fe 0xeea0ffc54b0e1e 0x211451443518c5a))) (q (q (w 0x1ea1aac28d0546 0x118c2b6407b835e 0xd961bc876286af 0x83a1bbc5cb0965) (w 0x11b4436420f88d2 0xe862e2899086f3 0x21a21e4c2f507a9 0x127c3c843d588da)) (q (w 0xede15883b687d7 0x7c20bfc1eb02fd 0x2dc3cd41f1914e 0x30f408543f38eba) (w 0x674504410b9192 0x93612688888833 0x12ce2b283e10b09 0x23aa191c4670645)))) (q (q (q (w 0x326225aca3510f2 0x3242f044df8706 0x326069804f0092 0x12fa069c1a70959) (w 0x2e32256c4e70592 0x109c196441f883e 0xe34319849689c7 0x4c3e2438d93de)) (q (w 0x10c41c645218042 0xa4c55c4523822e 0xd8e1b186f88ac3 0xd861b0835f1529) (w 0x72e0e581cf09a1 0x436186810d0615 0x31f20e7cbf90f2d 0x14d432a430b816e))) (q (q (w 0x494375842d0d4e 0xbec3ce430d816e 0x15d639388ac8adb 0x32822c7c74915c5) (w 0x5aa2c8c65f0cda 0x7ac55d42fb85f6 0x2b442a28b3a8b6f 0x278a2dcc9e70df6)) (q (w 0x17562248817143e 0x29022f0c3ab1435 0xac41df8c7d067e 0x16440743bf8c52) (w 0x794280898a8bc7 0x186622486608bf3 0x155a1aac41306a9 0x2742a3462d8b9a)))))) (q (q (q (q (q (w 0xa4c2288928813b 0x19561d18ad08c67 0x191a039c07318b5 0x27c04e46618812) (w 0x27e36184de813b 0x27a342c0c90649 0xb6c341409f950e 0xe7c49846838702)) (q (w 0x140c633439f8882 0xf6a357c6f1064a 0x102a359c2f508ca 0x1034242440b85de) (w 0x68c4a8892e8dd7 0x39406680a48df3 0x31c192868f10ce 0x1c9e1c084828d1f))) (q (q (w 0x7140e48c9f0b01 0xa3c3ee88c50a06 0x1bbc556822d1116 0x113c347422d8c8e) (w 0xc92347ca5909be 0x98c24247498686 0x8b23a7c40d04c7 0x1c1c41387110cda)) (q (w 0x8b62a987050dbe 0x23140e281c909a1 0x154c38286df0396 0x11ec19a8580838b) (w 0x190435741c98812 0x14cc56f84ce8397 0xa242ee447b872e 0x133e224883e8513)))) (q (q (q (w 0x21da268cacf1509 0xdd463d45818656 0x1c4433688ea86eb 0x9f43dd832c8bbb) (w 0x160bd80048d5f 0x61a3b1c4070f95 0xda455247918482 0x1c8c40985a90b06)) (q (w 0x1e6e32485eb106a 0x16462f585911229 0x160237fc6ff0f2d 0x4c2b747bb88d6) (w 0x11ac07d888e8adf 0xcec57f40fb8aee 0x15de2358ba08677 0x27223e1c4271109))) (q (q (w 0x227c5b047c596ba 0xfc01c83168f97 0x1f6e2158772807f 0x30ea23ac47518dd) (w 0x1f323eec79712ae 0xc3b4480f8006 0xe411d48138ed6 0x5a426c8076907f)) (q (w 0x13660d6821680ef 0x2116202840d0ed1 0x1f3a290c5210fa1 0x214c10b46cf8d9e) (w 0x6744b247d18b06 0xe0417248538a56 0x207416f885d1116 0x1b2c0ad84df14ae))))) (q (q (q (q (w 0x182c30688a70cd6 0x16405b80e50c0a 0xa544d687c085cb 0x127c04d87d28f83) (w 0xd4c5a0485d89ca 0x127c4d48913059e 0x343e3886789ca 0x16bc2d887c110ba)) (q (w 0x1734272849f00f2 0x1e5c4968479170a 0x24b43e347c1801e 0x1f0606887c090bb) (w 0x127c4d688670019 0x1d643e087fa90d3 0x25923e0c4e5136a 0x21743fd486d8a22))) (q (q (w 0x41437c485d8eb2 0x21e6272885090ef 0x30a43dc82e50f09 0x149a172c00f0f2e) (w 0x21e43fe82e51082 0x129c3e987590f8e 0x1f04272849f00f2 0x86c3e342e58f56)) (q (w 0x13944da82e48a4f 0x26a400642e58f56 0x25942c58593135a 0xe8c1e4852b033a) (w 0x3c61485570136 0x26ac428849f09ca 0x127c03c82e5136a 0x1e63d587c109ca)))) (q (q (q (w 0x263c10483ab16a9 0xb96272849f0136 0x51c19380070ad9 0x2d0415f890d037a) (w 0x1f421e4c4e5093e 0x1f1c3fe853b0ac6 0x51c41987fb0f2e 0x13f415f811f037a)) (q (w 0x3c27289b51682 0xcb433187de8adb 0x162e17a8b410a0e 0x251c3e0c5450479) (w 0x168c08286f90532 0x139424f858b0ada 0x15b65a082bf037a 0x136c5c285b107b5))) (q (q (w 0x1e722c5c49f09ca 0x15b426d858b1082 0x17322b6c4e5093e 0xcb22c5c26504fa) (w 0x172c23942cd859a 0x151c4b2819f0af6 0xb444b783ab069e 0x162c32e82cd001a)) (q (w 0x26c5c286fb0462 0x1374553856d001e 0x139426d82f51626 0x16bc4ee42d1893e) (w 0x2594172819d1496 0x3c272849f097a 0x6744ee42e5970a 0x172c5c3886d0f3a))))))))) (q (q (q (q (q (q (q (q (w 0x2104172834f0fbe 0x127c2b682d1170a 0x1eac03c800f09ca 0x1f1c257877285a3) (w 0x1dc04a81170f2e 0xe5c1d780090d22 0xcac1bd88690a8e 0x2bac2858b430462)) (q (w 0x6dc4ee83eb0a56 0x2324436819d033e 0x1bec24f85cb0ff6 0x2e1400784e5136a) (w 0x129c3e7423189fa 0x8c61a7823085cb 0x1d643cb87dd0939 0x1dc0218095022e))) (q (q (w 0xdec4348691063a 0x2bac2858b43064e 0x67c4ee83eb0a56 0x18ac08f802b033a) (w 0x8c43c484bd12ca 0x2e1424f82e50b96 0xae00784e5136a 0xaa03bc5310b05)) (q (w 0xf22015cb85138e 0xd241d7831f10ee 0x127c48688670652 0x51c011800909ca) (w 0xafc0078b41037a 0x129c2e587ce8013 0x1fec25a87d28047 0x8c004802b05ce)))) (q (q (q (w 0xb4427289b5170a 0x132a004c7ab00f2 0x30a400440238ac6 0x185c3d540098f56) (w 0x147c17a83d48057 0x2561c8849680f3 0x8c634d8a810d11 0x2722129c20d04a5)) (q (w 0x279c0048655004a 0x1de03b8212804b 0xafe35e862f189d 0xb463b480210ed5) (w 0x1f4c1868bed0f8d 0x124c25387590f72 0xb963cb87e91816 0x1ff414986990e35))) (q (q (w 0xb9e12487851646 0x1ee418682b10eb2 0xe463c287e90f2e 0xe4c24786790629) (w 0xee439f83f7022e 0x182c45f8beb03b6 0x192432882ab1046 0x1d6429d821706a2)) (q (w 0x1fa409283990c1e 0xb943cb84eb0f8e 0xb542a0886a83b7 0x1f4c1778b8705ab) (w 0x1f1c1c884eb03b6 0x17ac42441db8f0a 0x10ac51487730e46 0x28d438e431587ee))))) (q (q (q (q (w 0xe8c3e984790492 0x135c39484a706a3 0xd421c8c3a30fa6 0xc543f587590e52) (w 0x109c196820f0ffa 0x4941d2839107ee 0xf5c51a87d2841f 0xaac1734315890e)) (q (w 0x1e1410783150786 0x20ac12484790e3a 0x135c1fb87ea841f 0xb9c394820e85cf) (w 0x199c475420f8f0a 0x2e1c269894e862b 0xd4418a87fc86a3 0x1fec0ed820f0eb2))) (q (q (w 0x1fa43cb878505ca 0x135c42487da86a3 0x83c3ac8351114e 0x49417287fb03b6) (w 0x76e3c287e90f2e 0x76c1218233053d 0x76e3d5802b0012 0x60610082430301)) (q (w 0x843e389e70681 0x290c3f586c2841f 0xbe2121c44b080a 0x2ab415481e503be) (w 0xb9c33386c305cb 0x90c3e389e70f72 0x1e143ef87e90896 0x1eac0ed81810f2e)))) (q (q (q (w 0x24015820f0ff6 0xb9622582e4841f 0x193c36c84051949 0x27221a8c651117e) (w 0x161429689270556 0x193c36c820f0fa6 0xd443e385eb0e46 0x1eac0c08797024a)) (q (w 0x76c3ef802b0f0a 0xf141fb80090fd2 0x151463b83510f8e 0x1e5c09287df03e6) (w 0x1e143d581db0302 0xd4600487e90056 0xe462ae83a313e1 0x1dcc1c9c11301d5))) (q (q (w 0x101441880a10e7e 0xd441c887c710ba 0x1f7c10787d30f0a 0x76c0c087970ff6) (w 0x1ee21a8c02b0f56 0x1cfa1a8c35113ce 0x3421f83f1166e 0x276459783db02d2)) (q (w 0x5a61868759024a 0x8ec0f982811295 0x26d40b484d50472 0x1ee4092830d0eb2) (w 0x1cd4573416993ce 0xe8c012875900b2 0x279c3dc81690f8e 0x1e143ef87e906a2)))))) (q (q (q (q (q (w 0x1eac0ed81810f2e 0x83c3e980090056 0xbbc42882d4804b 0x129c3dc87d309d6) (w 0x1fa43e3885d061a 0x5a612487590f2e 0x1cd43b98b6f113d 0xf1431187b900b2)) (q (w 0x5a44a783a30fd2 0x1e5c01282490eb2 0x243ef87850302 0x260ed87ab0056) (w 0x1e5a012c05910e5 0x14cc2ba402b82f2 0x21fc4e14169885a 0x323c56b4179816e))) (q (q (w 0x4940b4418185f2 0x2bac18e41698562 0x27543d081d90072 0x76e24f8009044e) (w 0x88a107c4b30e9d 0x18c00642d5840a 0x3a4034806080c7 0x13b44de875880c3)) (q (w 0x86e10d87fa80d3 0x2217cc3470929 0x1a94281431d8516 0x211c377819503be) (w 0xf8419f83690c8e 0x6562c182970b52 0x4640efca210541 0x1e1438487e88543)))) (q (q (q (w 0x172c0e78b8503ea 0x37c3e943478012 0xa84248846706a3 0x1fa435488a70cce) (w 0x28a21c8c0090b92 0x1644391872f032a 0x5d20cac1f50ac6 0x3e20bac51f06d6)) (q (w 0xcb420f841b04fa 0x5d624a82f902ea 0x119c17cca070fa5 0xa84492814d02ea) (w 0x192445388250cce 0x89c1c887e90d52 0x6543fe85c903ea 0xc7403483470ff6))) (q (q (w 0x1d643ef84c50012 0x6543fe85c9170a 0xd1c3fd8009098a 0x1a43ac831d0fbe) (w 0x1dca0bac0690f0a 0x46408a8a2106aa 0x122c3c287c701d6 0x93c4d98bf90e3a)) (q (w 0x1fec00481750f2e 0x1d6418e87df068e 0x1f143cb417580d2 0xe540eb80f0832b) (w 0x49c00380290116 0x2dfc46e8a310832 0xe8c17585b9069a 0x5d423c8069112a))))) (q (q (q (q (w 0x2f40b440299366 0x49e1d283308117 0x220b4c4051579 0xa44e442a186a2) (w 0x2fe42e6824f13ce 0x5d423c857d0542 0xbae20285888053 0x12f43e3882709fa)) (q (w 0xa9408f88670cce 0x16c40fa894b12de 0x2e144d985cd0f2e 0x11e424f84e5168a) (w 0x5d4004828b0afa 0x1d52150c2a10eb2 0x2ab41538af514b2 0x2f2c33386810d86))) (q (q (w 0x1f1c3dc82b1013e 0x1e5c127802913ce 0x1e1415087e90e16 0x24034828b0eb2) (w 0x179c5c2402982ea 0x1fea150c0290fd2 0x6ec4cc42a790a2 0x7745108093010a)) (q (w 0x5ac01c80071426 0x1fa424f84e513aa 0xdcc1b787fb0f0a 0x1a4113851306f6) (w 0xa843fe80090052 0x216193875902ea 0x5d40428b450fd1 0x127c4d98852810b)))) (q (q (q (w 0x1734283816b89ca 0x2d14150847900d2 0xcb43ac8b8502ea 0x2432042c0850fd2) (w 0x6ee19482c50976 0x27423c847111a1 0x164c00482270ae6 0x1fec5bc832b02d6)) (q (w 0x127c27289b30376 0x1d641508029010a 0x5d43f48b4500d2 0x12b408f894a813b) (w 0x7d404e83ad001a 0x76c4d982f30f2e 0x1ff4004828d00d2 0x127c04287590542))) (q (q (w 0x5d43f48b4509ca 0x6841058b54813b 0x15cc190852b074a 0xca41958009044e) (w 0x1f5a0ddc4e5093e 0xa44d981bb01be 0x5d45a287590542 0x27417d80070016)) (q (w 0xcac3f4849f09ca 0x241138069010a 0x22542af820a813b 0x99429585930342) (w 0xca419582a102d6 0x5d45a2849f010a 0x1a400482271716 0x2745c284e51366))))))) (q (q (q (q (q (q (w 0x2e142e687e90eb2 0x5d423c82a10fd2 0x27601487fa810b 0x1ff40b5c5c51105) (w 0x6860ba843f08a2 0x6ee12782771479 0x44c0dd870b0f2d 0x2c6c23f873f07ee)) (q (w 0x24fc14587850946 0x214004828b00d2 0x1e419641bb82ea 0x1ff434f84250872) (w 0x1ee40dd84510342 0x1e604e802902ea 0x68651082310e7d 0x1a7c14684511281))) (q (q (w 0x1dcc203808b039e 0x5d43c287b90f8e 0x214014800900d2 0x2dbc196407980f2) (w 0xe8c44a8b750842 0x1e604e80790117 0x149c25183410fa5 0x1e404e808500d2)) (q (w 0xcc0ba40698eb2 0x1e5c5bc85c50ffa 0x1a427587591366 0x2332014c0290ff6) (w 0x1a621f8297051a 0x2600480cf0051 0xa61e2880317dd 0x12541be80890235)))) (q (q (q (w 0x21608b809480f3 0x2aea04ac1170719 0x307439f409d9442 0x1b6439180c082eb) (w 0x6ee108864f0bd6 0x1e6c33387230695 0x103c1ff88a70bd6 0x76e1468563103e)) (q (w 0x1a2a042c08508ed 0x82e2e487e70a52 0x16fa118c5c90a71 0x33c3a6424f9722) (w 0x13dc118879f0d1a 0xdbc21e4231970e 0x160441785bb064e 0xa5e60387aa84cb))) (q (q (w 0x6c2126c24d0f2d 0x1a414b42a1816e 0x8c43dc87fd09ee 0x13dc2ab40698ff6) (w 0x1a603485cb0f72 0x1d6214bc2ab0a7d 0x8c43fe42f388de 0x225420d8ae28463)) (q (w 0xc762158b9c85f7 0x1eac5ab81db11c1 0xf5a0edc563016e 0x4c45b987d3072e) (w 0x1fc43d5849b03ea 0x76c2b180b70012 0x275c03482f30462 0x13dc0f087b90ff6))))) (q (q (q (q (w 0x1f1c3dc824d0f72 0x2b0c43882fa8263 0x267c3d541db8746 0x275c4c087aa8463) (w 0x1ee409882f303b6 0xa0c144406980d2 0x1ccc003880c8263 0x13c400488191366)) (q (w 0xf12003cb97058a 0xe8c30a41db8842 0x242318580849b 0xae40958acc8513) (w 0xbee32e8aaa85e7 0xdcc482432192c6 0x1e5a194c46d1042 0xec17e421f843e))) (q (q (w 0xdd403f89a10122 0xb74187407f83ba 0xc3e1fd839e8123 0x1e5a195c4470e4d) (w 0x2cac4984205840a 0xd0612489ea8663 0xd1e2b283fb1051 0x19ba1a6c0af07cd)) (q (w 0x210c1548583034e 0x1a9c391895a834f 0x9ce139879686ab 0x1e5a099c1330f2d) (w 0x4fc3cb42218442 0xdae4088796827f 0x1e5a111c2230f2d 0x92c3cb4225844a)))) (q (q (q (w 0x4e609c87968497 0x1e5a11fc23f0f2d 0x8043cb42418482 0x80e10187968403) (w 0x1e5a09dc13b0f2d 0x5143cb41418282 0x9561068254828b 0x1e5a0a3c20d028d)) (q (w 0x9d43cb427784ee 0x87610e879684eb 0x1e5a1b7c9950f2d 0x260c3cb426d84da) (w 0xdee4d8879686eb 0x1e5a1bec90f0f2d 0x282c3cb429f853e 0xe465228796871b))) (q (q (w 0x1e5a1cac9970f2d 0x1b343cb439f9736 0xebe5e68796875b 0x1e5a1dcc9190f2d) (w 0xacc3cb43c3987e 0xf261068c428567 0x1e5a1eac20d0b0d 0x22343cb41038206)) (q (w 0xcce199879687c3 0x9ea114c2290f2d 0x53c3cb427b841a 0xe861d08796829f) (w 0x1e5a1f5c7170f2d 0x8cc3cb43f18b1a 0xfce10683f28467 0x9a0c3c1870f2d)))))) (q (q (q (q (q (w 0x18e43cb4027841a 0x3e0078796883f 0x1e5a085c20d0215 0x2b743cb420d8c76) (w 0x10965f787968843 0x1e5a216c97f0f2d 0xb543cb44398f22 0xa6014879685ab)) (q (w 0xaea21ec4b90f2d 0x23c215cc2b911aa 0x5c00a83bb0a6e 0x2fc3218216802f) (w 0xaee38885eb0e0e 0x11b4349854107b9 0x20e42b442f585ea 0x1fec1bb852688c7))) (q (q (w 0xce41b989fe88df 0x1fec23784718ad2 0x23c191446f8012 0x118c047c3390a3e) (w 0x1ffc2e3867f037e 0x1ea43fc432388de 0x118e3e183230afa 0x80e2bc82030a8d)) (q (w 0x1e4044852502d9 0x80c07e83af001a 0xb1c1e083110626 0x1254392842b0236) (w 0xc5a03cc4690716 0x20b41b9806b00c6 0x1e4031c3c7109e 0x1a400482530236)))) (q (q (q (w 0x12542ab855b0602 0x11a4392842b0716 0x17243e18289065a 0x1252035c0090942) (w 0x1c94215838b0236 0x1f0c144832d08d2 0x2db442440798b92 0x1fc43b98125182a)) (q (w 0x18c15587850fd2 0x10ac03583eb00f2 0xcb4234838b0e4a 0x242e480690512) (w 0xc043e184630ff2 0x216413240638eb2 0x242be89ab08ce 0x1ae19180630b92))) (q (q (w 0x1cfc09280530bf9 0x1e1405b8a210fd2 0xa2c55d40798f8e 0x1eac39f815100a6) (w 0x1e140048a210fe2 0x82c08b80790466 0x1d64180806900d6 0xfb407e406980c6)) (q (w 0x2a6c36b83bc80d7 0x2261d18a6880f3 0x2f9207ec24106d5 0x209c03b411b8a5e) (w 0x158c22b4077914e 0x106c126832c82db 0x34a101c895084e 0xfec55240d38356))))) (q (q (q (q (w 0x16142c185a70812 0x843fd41ab8ac6 0x229c42d84e08043 0xe6c31a810c8417) (w 0x16433a85df05c2 0x19cc1fe826a821b 0x127405980a3021a 0x209c0d540a380b2)) (q (w 0x4363328667106a 0x16142c1833f0a05 0x225c43181808357 0x1bc40d5871f0e42) (w 0xb7c3398ab30c82 0x1640518121021a 0x192c5b140a38ac6 0x1e2a086c15103ea))) (q (q (w 0x1b6446341318262 0xb7c12c83ce8303 0x165c288424d854a 0x966520830a84a7) (w 0xb212ac25501d9 0xb60a184c10382 0x1fea0a1cc4b04a9 0x1444260811f0dd2)) (q (w 0x1f4c2a687070026 0x20dc3ff41c187ee 0xcc3f0425587ee 0x1f5440082550d6e) (w 0x50c5cc83270382 0xdc40068541005a 0xc7c278837305da 0x206403e82c5062e)))) (q (q (q (w 0x50e29e83a3172e 0x5140a782530445 0x345cc802d0286 0x15042a2832705da) (w 0xb145cb8819062e 0x11fc223820e805b 0x50e3c087830ec2 0x30dc22384b30c8d)) (q (w 0x1f4c3d587df08fe 0x19b441388630286 0x153438887070e1e 0x10d421987fb0ff2) (w 0x107c5cc87c307ee 0xcb419784f100fa 0xb417f803f074a 0xc5c18f84e70746))) (q (q (w 0xfe5cb8819058a 0x13040a381b303ad 0x10d4213835301d2 0xe8c17f803d057a) (w 0xb1418b831f09ce 0xcb401f80271032 0x15045cb83a5005a 0x1442013cb9900fa)) (q (w 0x20443081370692 0xb60138541058a 0xb41d180070ff1 0xfdc57c87de800f) (w 0xe940138bd106fe 0x10342f24007800e 0x1e0038b98805b 0x150418d82c30c61)))))))) (q (q (q (q (q (q (q (w 0xe8c13387f8807b 0xb14003803d09e2 0x2e5c1d280271032 0x257c1d0400796d2) (w 0xf60a08222804f 0x123201fc3290641 0x2dc02a407d97a2 0x2dc14b86e280ab)) (q (w 0x2dc10b4081904e 0x202074c7110bd6 0x153c38887070bd6 0x2c641b485f68103) (w 0x13c40f04143954a 0x53e2788b86828b 0x16245e584a90dd1 0x16820d9c827080a))) (q (q (w 0x171c19c86a10d76 0x2fc15c41c18862 0x171c1ab807c83af 0xf242ce407d88ce) (w 0x1a8a107c5710632 0x6065a782b10302 0x88e2cd8a5b0b39 0x1e62081c1030f09)) (q (w 0x15c2db42538aca 0x119c41683d684ab 0x210455742658b92 0x1dda132c00904ca) (w 0x1932133c8450ec6 0x13424e420b8416 0x19b413140b38166 0x218c38388270e22)))) (q (q (q (w 0x25cc0e542638e1e 0xd3c1a483168397 0x4ee09d878484d7 0x882144c545043d) (w 0xe144594205840a 0xa241ec42978562 0x230a01dc0ed0076 0x1c1441a845906c2)) (q (w 0x19603287848513 0x166215cc0091665 0x63c3c242bd9182 0xb0e1d9857e831f) (w 0x2b8a060c1250181 0x76e1d18b8f03b6 0xaa414381e50c81 0x1afa143c2df054a))) (q (q (w 0x17ac152834d038e 0x1a54388802f0cda 0xb16057854f152e 0x1ce2176c0b10f25) (w 0xbfe39d87410006 0xc2e3b580131025 0xd72144c2d90511 0x1b1a056c5b3015a)) (q (w 0xd1a16cc7a30026 0x24cc01043118966 0xc5e00487308627 0x20ba18dc46d15d9) (w 0x290c010431f8012 0x21608b80848643 0x8208bc0bf05e5 0x44c03042f3967e))))) (q (q (q (q (w 0x1a62a4806880c3 0x1e1200bc0b5002d 0x7bc3c240b584a2 0x4d609a878483df) (w 0x1e12099c1330f09 0x13dc3c2425189e6 0xc9e27487848647 0x1e121a3c4f50f09)) (q (w 0x91c3c2434989de 0x1c60388784848f 0x1e1203ac0750f09 0x4e43c2406d80da) (w 0x91612287848273 0x1e1211fc23f0f09 0x57c3c2415d82ba 0x5960b2878482bf))) (q (q (w 0x1e1209bc1370f09 0x6243c2413d827a 0x58e0b187848313 0x1e12125c24b0f09) (w 0x6343c2434d92b2 0x62e0c58784831b 0x5ba0c8c1910f09 0x5cc0a5416f82e6)) (q (w 0x51e0b981468297 0x293a0b9c17309f5 0x2d42ae435387f6 0x1534173870686af) (w 0x804120821e86c3 0xc608b803086d3 0x3a607484a9153d 0x98a08bc0dd03e1)))) (q (q (q (w 0xd7c38388270966 0x7c63878863090a 0xab4006436b95ee 0x8e21b9c24500da) (w 0x14d4380437f848a 0xe6e26385d68717 0xe6c312838b02b1 0xfcc54b804f0092)) (q (w 0x1c442f5822701c6 0x1ebc2a887050dbe 0x154438885eb103e 0x1c4400a872a8093) (w 0x2bc2a782c5152e 0x5660b1800c809f 0x1e620982b100f1 0x36400080510be5))) (q (q (w 0x7409740518c4e 0x66c0fb84ab0426 0x4dc56440d98c36 0x320cdc5071246) (w 0x2b8a162c83b109e 0x2bcc250820907de 0xb0431183d7001a 0xb061d18abf058e)) (q (w 0x1f2c584842301f5 0xa6c0b740898112 0x2e9410482ad046e 0x1bc03a8067001a) (w 0x9bc1ed406781da 0x21ac17785450a82 0x3ee0b2837e80df 0x31b411d85b50ab5)))))) (q (q (q (q (q (w 0x241eb824907b2 0x5cc05a426f96de 0xb1e004855b0aae 0xa6c2da8c2102dd) (w 0x26d411c823704a2 0xe2e00482491056 0x5ba1cdc25106ad 0xb2c1e543a190ea)) (q (w 0xd0400642cb886a 0xfa1a0c545074e 0x5bc11a403f8746 0xda44f5837b0832) (w 0x29921b4c2410402 0x17ac36f87230fe6 0x2a642e1437b8c92 0x60c53285130a6a))) (q (q (w 0x60e0a888250dbe 0xd36191834d0ab9 0x2672160c2c10589 0x31b2162c4d1087e) (w 0x1dec631437186e2 0x4e411243a5824a 0xc0c1a082d2874f 0x143c57942d3885a)) (q (w 0xece191855c875f 0xe8c55f8bf50581 0xef612383b28583 0xa7a1e0c16506e5) (w 0x7540b743c98482 0x75610482ad046e 0x63a159c2b305a5 0x6420b8c19302e2)))) (q (q (q (w 0x64611d823904ae 0x81c11d815d0345 0xee20d1c7030532 0x81400642078276) (w 0x626032806d0312 0x1c1441183e9100d 0x12c64042578a9e 0xe52169c1e5156e)) (q (w 0x63a1cac1330532 0x145c51943b98322 0xc1c5a342918522 0xf2e24d8629118e) (w 0xa521e7c11f0315 0xdcc00689d906e2 0x88a1b8c06500da 0x88e14e86b504be))) (q (q (w 0x3dc00c892b00f5 0x1c3200cc1070212 0x16d40a683dd05ae 0x150424c836706fe) (w 0x12f212fc2450a86 0x2df214ec509026e 0x321b3c2090756 0x64a1b9c06500da)) (q (w 0x39a0dbc1b7037a 0x9141b380e786e6 0x1eac2a485d104be 0x9e45dd41bd8fe2) (w 0x14240ba811d15f2 0x21bc17e8092823b 0xb3411b846d06ca 0x3438985770502))))) (q (q (q (q (w 0x4740f7818b02c6 0x15242e883710ae2 0x226412281a3026e 0x4dc1b384c10fbe) (w 0x15242e884f90a12 0x24e12f82450346 0x4760c8813502b1 0x7bc2cf817518ad)) (q (w 0xd9c08e8193036a 0x9140d181b70ae2 0x1f7c2a485d104be 0x6f43f883710126) (w 0x91407540938f56 0x5d459e87d2823b 0xb4465387c6826b 0x1c442f581350226))) (q (q (w 0x1c3c431870710b6 0xb6408e86cf0aa6 0x24e2a485d10126 0x61a08ec1330439) (w 0x24e04987ab0496 0x18343ac868f0f71 0x154c38788630e22 0x24c099c7df0f8e)) (q (w 0x8fc0b1820c8127 0x8fc13a811c826b 0x6745f38318823b 0x24c3d582450346) (w 0x101422782628127 0x1c1c41387fb04a6 0x1ee42a9870f10c6 0x24e3ef80930f8e)))) (q (q (q (w 0x4ca0acc0030fa5 0xdaa049c8910126 0x4c2099c553080a 0x69c152804b1552) (w 0x2f9c350404b90aa 0x15145f382368263 0x119c3d783d7048a 0x117436841318262)) (q (w 0x5d62b885c7067a 0x24c00181310fa5 0x1fec0ba87728263 0x152c38885eb08a6) (w 0xce429282228323 0x171c2b885690d42 0x1f4c11381910ff6 0x4c604980030262))) (q (q (w 0x4543d5824501dd 0x17841b980a10ee6 0x2d5c055804a81df 0x19b415d80ef0fe2) (w 0x1c1c41387110bd6 0x1f4c2a987050dbe 0x12e09880930006 0xc141dd8397183d)) (q (w 0x1241f982d7152e 0x1c1c42d81750eba 0x75c1df40ef8aa6 0xfcc3f682e105b6) (w 0x1c442f5875d0092 0x154c383881b10b6 0x13f431487e88093 0x206c07780490382))))))) (q (q (q (q (q (w 0x24c02585530e0e 0x3be5d486a08093 0x3bc3ae804f0eed 0x154c388866d0092) (w 0x1263f880930096 0x2162e384310109 0xbfc042804f0615 0x1243a887fb00aa)) (q (w 0x183404980030a92 0x12602585530e22 0x4bc31086f10355 0x1dc3c38217035a) (w 0x1c442f58759016e 0x154c38388270576 0x13c6428758809f 0x12c02485530e0e))) (q (q (w 0x3bc3fd40498f72 0x1f4c2a987110cda 0x742025c0930006 0x126c58580d3060e) (w 0x81c14287e90562 0x8fc34a8713038e 0x1b7c40d87f10f56 0x1c1c38786870e0a)) (q (w 0x1c4433688050aa6 0x1ee402580490aa6 0x91403340498f8e 0x12e44887ab0092) (w 0x177c02f81e30c7d 0x2a5c1f380cd002e 0x1d640f3881d018e 0x216c38885eb0cda)))) (q (q (q (w 0x13e18085530e0e 0x18f2024c04b0092 0x3341e9805f03c6 0xf5463c404b818e) (w 0x1f4218861507ee 0x1243e3405f8ad2 0x196c58c80768093 0x1f1c024815880fb)) (q (w 0x87c0ae837c8093 0x8fc08e8299046a 0x2163fd87ab0402 0x111411640938092) (w 0x2be423f835f102a 0x209c42d87df080a 0x152c38788630e0e 0x24e44887f10126))) (q (q (w 0x8946258a0d04d9 0x34e100813f0842 0x22443d584390eb1 0x4e406940ef8092) (w 0x4d411f8295001a 0x1fec17687730cf6 0x12423880ef08ce 0x45407840498126)) (q (w 0xc02487d28127 0xf041dc40498f8e 0x127c04d8165048a 0x12c204dc759064e) (w 0x231453a81dd079e 0xac4529844f09be 0x6943dc87e90366 0x8ec0d183730502))))) (q (q (q (w 0x206c42d8245055a 0x154c38788630e0e 0x1240b2809b0eb2 0x66a04dc67b0fbe) (w 0xcb442e877311a6 0x19b42f585770172 0x41407185530e22 0x127c0b2832705ea)) (q (w 0x1f0437c40b98092 0x41424f829d0532 0x1f8a069c165064e 0xc9c06980b90102) (w 0x2bd412c40818092 0x1ee43f484df0562 0x2dc54b8017005e 0x1c1c42d87110bd6))) (w 0x154c38788630d0e 0x19ec04d87df0102 0x1782b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,6003801232325042848530973300244486),(3,125908377215129),(4,2040039),(7,127008962437172),(9,139102516093015),(11,631417127703762633136819052584),(12,5760474226173810498806831674195984),(16,8322211925),(17,8523849836),(18,64987510873690425371467801),(19,1148557009911996468),(20,990909028358987828),(21,8412152194057900466201),(22,15385147560757058314260),(24,6267519613705451839280372053852201),(25,8523620405),(27,812186592452325406393152118854),(29,7932946729590391365684),(30,1031427680707649588),(31,77380661434350473490129109),(32,13208364209366274596947),(36,1148544363044741160),(37,792303387947416932186406854660),(39,7416275731300758233128),(40,983013855466771065168961380393),(42,10330559527381406785553),(47,56497362461775037189403384487797760053),(48,86321931632785),(49,9408852904619508170872),(50,84121834545192),(51,9408807862025024102553),(52,9408960999258513285272),(53,121508518396059),(54,84121834528808),(55,9408879927316784275622),(56,84122371432488),(57,110511455936657),(58,110511187370024),(59,1878069771338424340),(60,309517654618958853193173540884),(61,1207024624592855044),(62,8458527413569567915109957092343828),(63,569512871704839009955736592433),(65,1013422626637553797),(66,1148486078324703272),(67,1139547610023141463),(68,9408825884122061283485),(69,16980304085),(71,1148557008704381143),(72,1022627332297918447693813170216),(73,1013411081765462152),(74,9445746396616157536401),(75,1878069771338817604),(78,648552433953587208),(79,4612140935321771155529),(80,68725181423645),(81,21104029989331870758476325651032121369),(82,1842018978516606982),(86,544975689837944857),(89,238713322655129605),(90,136901614051368),(96,114861087508179586625478697),(97,25388475337673277540712452),(100,15090697706924220538905),(101,17115798362060730315556576779221401625),(106,9445872502354197463197),(108,118788325421875824381231144),(109,900786448679247892),(115,828750302635245608),(116,113945723101692527852822553),(124,9298122900028573261874),(125,1040432131183157288),(126,104465886814260),(127,8302034753246343700625),(129,1031427681042202664),(133,9298226487218318581813),(134,3800412115392620994589),(135,1720444885033492590),(136,27203967239142594794635270),(139,1032472521351064231632966164521),(141,563003286044172317),(147,14698586269),(150,881501563282706316697627066372),(153,68727597703253),(154,100614374064168),(155,125905692565544),(156,90718635196456),(157,125905154768936),(158,125905155432488),(159,828757449729155124),(160,125905692565556),(161,7748194938311834949742509013975084),(162,1139547610292166857),(163,774709854475821097),(164,828760199649271860),(165,1026915284114505769),(167,1148554809546907849),(170,4686022490505305563183),(171,38388006922700398239588400),(172,14362288213),(173,1387137825308483604),(174,100617059360808),(175,96218475716648),(176,162184005533772),(177,100616522227752),(178,127005875298344),(180,69827377766485),(181,1148557009912316124),(182,945824578020953225473837973548),(183,1035923583015108649),(184,574473698252265853157117050920),(185,1049465172316979241),(187,31133566511758590756855849),(188,3136185205853278904337),(189,1333088032240345093),(190,89462466222551896017911816),(191,184667377609375761),(192,31133566511757490439618580),(193,1022615550695096432278163087401),(194,9664667689),(195,12349530164),(196,8597011484801921089576),(197,6789194543930004275240),(198,8560118009300832780328),(199,8560118003803140194344),(202,7933059321782179250228),(204,66524614615081),(208,648571677554802729),(209,1148519072331563048),(211,114859760166774358537576493),(216,69825297031188),(217,15385147562959034818613),(220,990887036851585181),(221,4612172462716038299684),(223,1139547059529613432),(226,66527366266927),(228,114860939934234693262360653),(229,567654128889528428613198018008348772122668),(230,1819515276245696551),(231,140754199715892),(233,12819341489),(234,8486331036853009956905),(235,12545173134338767101957),(237,1139528917520556231),(239,175931524628521),(240,139104932921569),(243,83568588398613),(248,1697925785505751132),(254,3394583752915957219336),(255,4686036011201268883526),(256,12282388532),(257,123709488275657),(258,101166076813364),(259,1031425482018947112),(261,3394583744669620011016),(262,101167352037428),(263,633902378470203583528598470709),(266,9445746396615687774361),(268,12544222866021097775177),(269,14362312789),(271,103366442500148),(272,101167016476724),(274,103366442385460),(276,140200014716980),(277,1950114167680049193),(280,100064081977436),(281,1148554809278128180),(287,101717106917416),(288,101717107744820),(289,37782658542157049354428457),(290,101717107744808),(291,136901614297128),(293,101715093651496),(294,11806488213810047451177),(295,1153061707239317694),(296,136904835899432),(297,208915598630997),(298,328796860410282001),(299,544992185599803465),(301,15237452002731508555814),(302,8120541225),(305,13909408034862911930446),(306,1148554809278390463),(307,1135023664799686749),(308,4464440867097980248089),(309,1067465825119158408),(310,103915527053364),(311,77078208447370699273068697),(312,139100905914525),(313,103915459944500),(315,139100905775156),(317,860291444220592181),(318,15101288663),(319,572024230267830320),(323,224871603757097),(324,933473288400140533156809400393),(328,1720444885033345071),(330,14899929235),(331,30528956027997586175721489),(332,140200551833772),(335,139650326257716),(336,572008835427246105),(339,140204444549244),(342,101167352037523),(343,13209454080476500992079),(345,75264081839173109174968372),(348,136903627702419),(349,207263646523397),(350,77380587633862830148198610),(351,3726481020060610756616),(352,118211795820727),(353,8376944684264916475841971847733269),(354,933471774069917913164477177894),(355,1153058409106964633),(357,125908377247901),(358,1031444175261311109),(361,14906365357681660993574),(362,103365100068916),(364,1139528365683712054),(367,175930383654953),(369,31133566489232894025179177),(370,106397278605297827061506089),(371,15385543892920651128873),(373,1711436585126076501),(374,563016479579283481),(376,8449622213886123122823),(377,31133418946813200335183910),(379,1144050659022061655),(380,1753270),(381,8449599697538193727694),(385,100616321048628),(390,3726625148993387438105),(391,563003285842878534),(392,208915598680155),(393,572010484829167686),(394,3407999),(395,1148557009912053934),(397,1148544913002586313),(398,123709353599123),(399,9445881521099935301838),(400,1585320401457307733),(401,136904835670056),(402,224306412503116),(403,128108608659496),(404,9445881522746920943823),(405,1585320400987480137),(408,4612122919274464075846),(409,1139511871331786804),(411,24483625863555102978187268),(413,4021840607618468773892),(416,9187437931438745526404),(417,13209409044479287631951),(419,128108474212392),(420,128108608430120),(421,14020966716627682312237),(422,136902686965800),(424,1753143),(425,193522435891291),(426,1945623764675502100),(427,136904768167976),(428,117106310848599),(430,66523205148676),(432,7858875991880922210345),(433,1720444885033148487),(436,76170812962240048384081961),(438,1153045214430617760),(439,1121499673590530100),(441,84122438541352),(442,136901479923764),(443,139104932864213),(444,1153061706769506511),(445,93394131715169874986065961),(446,139100905914420),(452,140754198904856),(453,77078208510423841694433433),(454,1031425481684066356),(455,1148557009912299708),(456,1032498819066385770107799896116),(457,101165607100561),(458,9408960974515473907752),(461,136904566841384),(462,886396201694690895436865437737),(463,118207835955252),(464,69521425950594337068081193),(466,31133566480225694636122132),(467,846777893941313576),(470,8412620622303673393204),(471,64987621946024667106132100),(473,136902688047144),(475,15385039471619370197028),(478,136902688038952),(481,100617059246132),(484,139650258903092),(485,487343506729533698696953833369639345266756),(487,6789194543928124440613),(489,26642423812),(490,702645110458195989),(495,139104865656919),(496,103366442246196),(497,228704928890967),(498,7261375016049396473581712483434500),(499,1441321209106374676),(501,140754199961652),(504,76473745587109028571832372),(506,3984960646211910934569),(517,77077581330132536032485542),(523,454892702778392617),(526,15385039471619370270793),(530,116010826104884),(532,69822679785508),(534,136904768413748),(535,8523849820),(540,12282175540),(542,1148554809277882420),(551,193520556695625),(554,110513267875973),(558,9445872513899338244253),(568,1148557008637272279),(570,69827377963116),(573,13208868674097728086054),(590,238710573137821704),(595,1245271),(602,8523849815),(603,38388006954235494054682697),(615,4686036011202611175479),(620,1387168612170965012),(623,1585320400853246025),(625,1013431426824708302),(639,34086538346504),(653,1153045214430683343),(656,1139537163924217958),(657,9445872500154502979729),(671,940927525705320017646215143444),(688,8523825246),(695,16979533911),(699,17114554583),(711,557140121105158536195325821085),(712,1950092727203307561),(722,139102516387987),(723,14093884496543895789647),(725,26575626284),(729,544975689837912084),(734,101167351193651),(736,85770296336469),(743,896320791733747847),(745,3481897),(746,1022594089789506724770444140617),(747,216055242866692),(748,218254266122244),(749,563000536660877332),(750,3088511),(751,222652312633348),(753,29319919527911915526496276),(754,1878069770264682516),(755,141304358969468),(756,31131979875570177766735876),(757,3547445),(758,69825297047590),(759,10201260087),(764,563005484932898857),(765,114861382656080367327944748),(767,3252501),(768,26105864236),(771,3449113),(774,3547417),(776,3514653),(777,3547421),(780,14093884498192760496175),(782,108209708004949294739537960),(787,3252519),(788,13134568225872584286281),(790,1144052860529213664),(793,69827176439900),(795,3547433),(798,217707194990636),(800,224854020571180),(802,3350833),(803,222657145061452),(809,6287802009404685512048074960191492),(812,11363649242107862130708),(814,1031444175731146949),(815,3547447),(816,14942425702990713929806),(817,139103322202327),(822,3547457),(824,12214525977),(829,1491065),(830,712759),(833,3800466178930859647044),(834,693273625967052098187840380953),(835,3514697),(841,9408884439714182652111),(842,991280),(844,1878056574514536489),(846,66526963794007),(847,141303955308668),(852,1387164214258737193),(854,3800484176835083935785),(855,123709488251084),(856,1783493629475127340),(857,127008694264015),(860,238710573406298120),(862,1878056573507805204),(863,93089243672388033121927172),(866,2629913),(868,1121522215592468644),(874,15385071001765033975876),(876,3481957),(879,3383655),(882,101167016550452),(884,1878069770264682532),(885,1585335794821365789),(890,1585335794821341257),(891,140202699579596),(894,136904298659966),(895,1148555906038071348),(896,66524010659860),(897,1148519072331612332),(905,991294),(906,1040505),(910,136901546721376),(931,1540282205959020614),(932,1010267283535762680291636420684),(933,140754200338633),(937,38387195256953955764576297),(946,38387195184879868917915677),(950,4464517432690229067817),(957,196266382622740),(958,3984960646211776577556),(959,1787975784867209222),(966,123709353918621),(967,140202833797333),(970,123709488275613),(985,114860570999345522087223366),(989,1153061707776221399),(1013,15385147562958699012137),(1026,2621495),(1027,12618036868861838114889),(1028,12618036870511105556559),(1029,563000536660877337),(1031,1144030862041358423),(1035,124826276812127629019258942),(1036,110511187443849),(1037,3416421),(1038,1387155418434150425),(1041,3383639),(1042,3383607),(1043,3416445),(1045,140754199961753),(1050,3383679),(1053,118211795820677),(1054,1148557009912430812),(1055,855785096552194183),(1059,4095636601008770613294),(1061,572010485097603134),(1062,210562987049040),(1066,66524144902180),(1067,69822679785492),(1069,3416405),(1070,1135023664531251253),(1071,2924897),(1073,3514721),(1074,572025878461530160),(1077,127008023134409),(1082,122060220735623),(1086,3691421734),(1088,279252317176627220),(1091,1860020734655873062),(1093,3320765255823988736044),(1095,968384434159108228),(1096,991287),(1098,14765711573),(1102,139102516822173),(1105,1044947826982305928),(1107,3416373),(1115,117111747322013),(1119,3514709),(1125,123705595469960),(1127,999917327125766310),(1129,139103053660317),(1132,119861063336142),(1133,10478313637148706897932),(1137,4612235508163019046932),(1139,110511657263249),(1140,1396185707164614694),(1141,2621567),(1142,3579091735399373381661),(1143,69827377725502),(1149,4612235508163019161636),(1155,314473646016437487651898409001),(1168,175930383720496),(1174,563003285439946777),(1176,3579091739247999860806),(1180,1396185707164639270),(1185,139644487065687),(1188,563017030140674077),(1189,34088417640484),(1190,34088417640468),(1191,1753113),(1194,12544240884268099321929),(1198,1531274456545517588),(1199,136901614297140),(1200,193522570109020),(1201,139103053717710),(1203,14899929301),(1207,127008492937348),(1209,15385147574503101579341),(1210,21476286526),(1211,240188175608655739887695306760),(1213,1490969),(1218,3579082725450735714312),(1222,1878069770264944708),(1231,69827377725495),(1234,1927609366165757972),(1236,125908847075461),(1237,1753240),(1238,1126024165952250003),(1239,136901614051380),(1242,136904768413849),(1249,21475172369),(1250,136904768167988),(1253,1720444882952609847),(1254,10920801280799883444249),(1264,38387490413869084560539692),(1270,1265570875697807428),(1274,69827377963100),(1275,572025880273731646),(1276,117661166788679),(1279,140202833797318),(1283,1491031),(1294,101167352037439),(1296,9664077865),(1299,13208332683068834390054),(1300,208915733127260),(1306,210015244755031),(1307,1130533264211607716),(1315,1878047778421514260),(1323,1585336894333083733),(1324,193520556793941),(1331,1837521980522930254),(1334,208915598639163),(1346,13909417045359224873001),(1349,1711436586065633325),(1350,1261054627659587589),(1352,841829755485587614731245502468),(1355,66522131365896),(1360,4575283473772683313201),(1362,4021840617514677665836),(1366,2621499),(1369,21475876923),(1370,9445881522747927675086),(1372,69827176415294),(1373,279249567927812104),(1377,122060220833990),(1379,176473294143496),(1381,4612235513113841639501),(1385,1585335794821480477),(1386,1788082989398564889),(1389,1148557009912430780),(1393,981902929958609095),(1394,1148536116775297052),(1398,127008492937417),(1401,14430150854),(1406,13134644785966536564809),(1410,1612345298024800335),(1412,140202431144134),(1415,68727597662291),(1420,4021840609816753848364),(1422,21475876919),(1424,139104932864184),(1425,140204444491960),(1428,1950128461331185702),(1434,12349284361),(1447,12544240884268099248148),(1448,1603340847884836900),(1449,572025880273862718),(1451,169328482099220),(1452,572025877857493021),(1456,120960574890117),(1457,1387155418031472669),(1463,14430126287),(1469,14295908557),(1472,140202162692303),(1473,175926021529617),(1475,140204444549345),(1479,1139528917520589001),(1480,16846143703),(1481,9445872500153832145056),(1486,14765695123),(1487,138554371571901),(1490,127008023060627),(1491,4685968444013859700798),(1492,2621631),(1494,123707407442073),(1495,140204713124024),(1500,1121522214787014809),(1508,1842018980395655174),(1509,1878069770600489028),(1512,123709689569481),(1514,9445872513898734149806),(1515,1139532205316579349),(1519,15385147558008279416877),(1526,139103322169557),(1530,125908511531209),(1534,14093884498193632993367),(1536,1585320401322975249),(1541,1139547610023387289),(1543,237503035449436),(1544,9445881507354093740192),(1545,13208868674097728208934),(1546,13134545706772720951337),(1550,109957673000977),(1554,193520556818509),(1558,126452360929359),(1571,1783478785128718412),(1583,4686017981958345646118),(1584,31131795439656287464644612),(1595,1387164214124494889),(1599,4612231009514147192905),(1602,15385039467770274029593),(1610,208915598770235),(1613,222109872152620),(1619,12545173132139743846429),(1625,732949363068065805943653335046),(1627,940872212478506147679471779884),(1633,222109469458473),(1635,1387164214124421140),(1639,1387164214124453908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f42bb82cd097d 0x127c193869312de 0xbe00b84670092 0x215404b82c31319) (w 0x23c15887fb16ae 0x1ee43d587e903ea 0x1c4438387050bd6 0x5c024802f0aa6)) (q (w 0x25e64287e88103 0x20600180810fa5 0x119c3ac8245119d 0x25c383409b82ca) (w 0x204017809b0aa6 0x2a5a04bc049002e 0x1ed40eb8ccf0096 0x26c05b881d012e))) (q (q (w 0x1c1c33685eb10b6 0x12401785530e22 0xc3e980170102 0xc6c451832c802f) (w 0xbbc1a480751612 0x5640248017009e 0x1e9a017c085002f 0x12e3d2879f18fe)) (q (w 0x892027c20101f5 0x12f425f834f173e 0x12c24f83270276 0x12e2be824b009e) (w 0x1d6409f82ed0ee5 0x20611a800d0532 0x8fc0b282ad026a 0x12402587ab0402)))) (q (q (q (w 0x8d2017c02f002e 0x80411f81650816 0x12401783490f56 0xbe0ac8891002e) (w 0x124017808f0ff5 0x4d40278080805f 0x80411f8165055a 0xbc02480170f56)) (q (w 0x1f1c00187d31122 0x1c4c1428cc2802f 0x296426f844f0c8e 0x154c38788630f72) (w 0x12e00b87df005f 0x13e00b80730309 0x56c31e85ab0331 0x1d640f3881d15aa))) (q (q (w 0x216c6538773009e 0x1c44383860d0bd6 0x1f7c02580170aa2 0x14f416b81828097) (w 0x5ba027c3d707b6 0x173c2e1823d03b2 0xa8c03f873e8103 0xa6408a8b830b1e)) (q (w 0x28404087730502 0x1fec29e85450752 0x1eac23889ff07ae 0x13e233804f08ce) (w 0x1d643fd805f01b5 0x1464266405f83ce 0x2a9429a8c6100fa 0x94c380840f01d2))))) (q (q (q (q (w 0x17c40580770576 0x216c38885eb02b6 0x1c1436f8707104e 0x13c0f387590aa2) (w 0x154438887050cda 0x1f4c3f8804b002e 0x1dfc35f404b8006 0x9c4469859e809f)) (q (w 0x59c476826b0ee6 0xe5c40c843f065a 0x2bb4584831b00de 0x15c41778ba510d6) (w 0x1f7c0258017005e 0xa2c2c8402f8ff6 0xbc3d5854f0e22 0x16ac389402f802e))) (q (q (w 0x19b42f585d907ce 0x1c4406380cd009a 0x79c3ac8553152e 0x1f7a017c017005e) (w 0x1dca017c02f0266 0x15dc19680830142 0x119c4b787fb0d66 0x136025802f011e)) (q (w 0x291c2d981250675 0x1dc0ad82bb042e 0x1d6438885eb0e0e 0x1fec026855303ce) (w 0x12c00b802f011e 0x9cc01e402f82b2 0x1834546835c807b 0x10e43ac85510e22)))) (q (q (q (w 0x1f1c33d802f002e 0x2f7c19d82ea802f 0x209c2fd8bca805f 0xec0ca404b880a) (w 0x2b0a026c8950b2a 0x17e5c786f703b6 0x7c2037c967002d 0x1c3c4318ad3081a)) (q (w 0x22445b8ae280ef 0x65c5528c9480fb 0x1de03b874480ff 0xd4c556844f0ed9) (w 0x218c37a87110cda 0x2dea040c5510e1e 0xcb400b80858746 0x1be037846d08d6))) (q (q (w 0x2262a985dd0ff9 0x23e226828714cd 0x25e22183830499 0x156a04dc1f71299) (w 0x10143fc869f048e 0x28611380330f56 0x33c3ac80b5175d 0x31e01987fc8173)) (q (w 0x2843d587f90172 0xe0428a8ba68143 0x1b641e540b9889a 0x291c32786810dc2) (w 0x1f1a069c2b10426 0x2861fb88950142 0x1bdc107850d04f5 0x20f40b5838f0b8a)))))) (q (q (q (q (q (w 0xfdc44a40db8012 0x3be20287c681d3 0x9442ac40fb81d2 0x28407d87fa820b) (w 0x4943bd8c148143 0x4be44a87c6823b 0x1bda098c279028d 0x15c40b585c508ba)) (q (w 0x4d612480ea8267 0x1fe409ec0090fe1 0x5661fb812e827f 0x13f43f483f50f55) (w 0x1a7c41e81331056 0x2dc1fb87fd0eb2 0xabc533415b8ff6 0x19b436f8863050e))) (q (q (w 0x305436e86d30db6 0x44c0d04167876a 0x5ae5dc81350f72 0x16b44f081e50545) (w 0x1994397808f1396 0xa3449c88250cbe 0x1fa40b587ab02a2 0xfe40ad875902ce)) (q (w 0x1dcc05b83b50806 0x1514137408f880e 0x1df20adcbb90716 0x4cc27e87e9024a) (w 0xfdc3fd87fd107a 0x101c3b98033011e 0x1fe407d80a102b2 0x2fb43ef408f827e)))) (q (q (q (w 0x3ee21f81b08143 0x12341bc8b91063d 0x3042099c5c908ce 0x23c3ef413f8b92) (w 0x18f40a9804e82cf 0x229c2e9881d139a 0x181430481210246 0x1ee40e1805502fe)) (q (w 0x1cfc510814501aa 0x1fa2027c5cb012a 0x1d64029804f057e 0x254510873f03ce) (w 0x4c451b404f8b96 0x141c22e83451726 0x2f4419682c70106 0x13c08a82150a36))) (q (q (w 0x1d6202ac5cb0cc6 0x256123808392f6 0x2c8402a80d5816a 0x241fb87f102ce) (w 0x2c0ea405582b2 0x3fc39f400b8012 0x1d641d281790f72 0x4c609287f103ce)) (q (w 0x5ae21f82a10eb1 0x1ee44758059158d 0x209c164853e82df 0x21d4333800d114e) (w 0x13c451082a9052a 0x1d6405b816f01fe 0x4c43f4416b82d6 0x5ac3ac80b701f6))))) (q (q (q (q (w 0x4cc3fe40fb8012 0x1fec1fb80fb0263 0x3ee0b3815900aa 0x1eac0fa828b120d) (w 0x222c3a9807e82d7 0x164422f81e50e46 0x5ac145815702aa 0x243f885630f56)) (q (w 0x45409a840f07fe 0x1fc09f87fc80ff 0x5641fb80fb022a 0x1fe0b380550ff6) (w 0x20d445384d902d9 0x23ac04d86650cce 0x8e0f382930046 0x26e09880090fe2))) (q (q (w 0x39a07dc07501e1 0x45405a80fb0572 0x103c0b3807f0136 0xfdc0ac80550ff6) (w 0x31844f084cc80ab 0x1b7c5b1881d0a6a 0x48c3028603114e 0x16435c80e50242)) (q (w 0x2b543588b5080ff 0x193c30281e50db2 0x49466386bd1102 0x1fc3dc81450fd2) (w 0x1dcc20084110526 0xf5400487f10eb2 0xfdc3fd80db0ffa 0x34a03fc5c10fbe)))) (q (q (q (w 0x1ee4200841103ea 0x1fc43b987ab0fd2 0x91c128832307aa 0x243fd8b2103c2) (w 0x1de203fc07f0fbe 0x104c20787710046 0x4bc3ef813300fe 0x154004808f07ee)) (q (w 0x1dcc3b287aa8047 0x17043fd407f9816 0x1fc43ef807f0137 0x4343d8407f8012) (w 0x1fdc20987fb1816 0x4cc004807f0ef2 0x26a03fc3f70fbe 0x1f7c03f80b51642))) (q (q (w 0xfdc02a8023025e 0x1fea011c7f9011e 0x21342d3405581de 0x119417d407f8702) (w 0x257432c408f88c2 0xf9204dc8a710b6 0x305424d89e10036 0xaf4194896281a7)) (q (w 0x23bc2de8b6281b7 0x39e51487230bd6 0x3dc07a80f301a5 0x2d440838109035e) (w 0xadc36f86d90c22 0x474324864f0ca2 0x2f609280bd042e 0x25a069c15110f9))))))) (q (q (q (q (q (q (w 0x178c07283810d8a 0x20e1138082812f 0x2b6c19782710875 0x13f4282831717aa) (w 0x68c3768629033a 0x5409483d30db2 0x2d3c0c081fd0d46 0x91c08287e90562)) (q (w 0x15f43e380830f56 0x1fc42e287bb0ae2 0x2dc3e340158012 0x2dc02c820a8107) (w 0x9442ab40b78f8e 0x3ce5eb889481df 0x36e2b883a301b5 0x3bc06d80830029))) (q (q (w 0x11e43fc80230b8a 0x2dbc46c4015818e 0x15dc00a885d0746 0xfa00ac759018e) (w 0x25c012403f8b8a 0x3cc3fe83a300b2 0x942bb803e804b 0x3cc24e4025816e)) (q (w 0x1fa4092830d0f8e 0x1fc2012c059004a 0x128c1d880090146 0xf1c5c0865c807f) (w 0x1fec01f87fd0aee 0x5cc316403f8746 0x2e0446c40838012 0xfc0418577012f)))) (q (q (q (w 0x9442e84790746 0x1fe401180150eb2 0x25459040158f72 0x9600a87f90fbe) (w 0xfe3fd842f0ff9 0x8c01f878f0fbd 0x1f1a041c025002a 0x1fec01187591016)) (q (w 0x23a012c083004a 0xfa041c46509c6 0x2dc00a80230142 0x1ee43ac8023004a) (w 0x5600a87de804b 0x119c2e48265049d 0x563fc8025002a 0x62012c0c70fbd))) (q (q (w 0xdcc07640198c26 0x1fe405a82b9007f 0x1644607408f802a 0x148c39f4095851a) (w 0x1f1c3b28b830ee6 0x199414685cb06ee 0x1fc40a888e9104a 0x1fea050c1f50012)) (q (w 0x23c01180a1012a 0x1fea04ac7f90ffa 0x2543d58c0b085e 0x5401187fd004a) (w 0x34c3f840958ff2 0x56c0b989b48143 0x2405040a38012 0x5404a80a30f56))))) (q (q (q (q (w 0xc5200ac08f0ff2 0xef44bd408f8bca 0x2563fc80150eb2 0x1f7c0a2808f0ff5) (w 0x1dcc218804e811f 0x1f1c00487f1017a 0x158c471404f8406 0x1fa4092804f0ff6)) (q (w 0x80c3e381e7011e 0x5404a80230fbe 0x13e3fe80c70ff2 0x1d2c2e28bf510b9) (w 0x6ec00d807a811f 0x238c308853111b6 0x49405789a5023a 0x6e3f586671386))) (q (q (w 0x2b9203dc07d15e5 0xa9430085f50036 0x1fa42fc87eb0cce 0x2402f87fb0fe2) (w 0xba423683da8037 0x11f45828a9080fb 0x1b0c3708047117e 0x26c24e80b30ca2)) (q (w 0x126c09281e7042e 0x10fc3f887e90f8e 0x242e2807d156a 0x6c42e808f0036) (w 0x53c3ef401b811e 0x1a43ef40478036 0x13c3ac801b008e 0x1fe400a8023012a)))) (q (q (q (w 0x11e05a83b28037 0x2ee43f880d30f55 0x5400d80470012 0x39c3b9404f8ff2) (w 0x3ac60581150ff6 0x1f1c3a987ab0492 0x1fa401987df0406 0x6c023813d0ffa)) (q (w 0x13c01187f9002a 0x1aa401887c68067 0xc60fa849b00be 0x140437085670739) (w 0xc43fd87eb11f6 0x11c09281f507ea 0x1eac12480668063 0xcc09e87e90062))) (q (q (w 0x8c00a801b009e 0xe8c04b40158ff2 0xdec354401b8aee 0xf4412d839c8047) (w 0x8c32486e10a02 0x1aa43f583f50936 0x7342d6402382a2 0xd42b588350bbe)) (q (w 0x19940958129014e 0x252c42b85ed1572 0xc614681f5163a 0xce206811b1261) (w 0x209c4c681b3005d 0xbe20285db017e 0x26aa01ac31d00c1 0x5417c404f802a)))))) (q (q (q (q (q (w 0x942e2804f1056 0x543e940258ff2 0x27e42258032809f 0x5402787f10ff6) (w 0x1dcc01287f90012 0x1b243f440258fbe 0x1f1c2148031023e 0x944a187fd0f56)) (q (w 0xc63fc804f0042 0xe72019c323054d 0x105c373828303ca 0x1d2c3f4822b0d5a) (w 0x240fa87f10bce 0xc43d587f90066 0x179c1c44031804a 0x89c3fc80c701a2))) (q (q (w 0x1ff2018c04f0062 0xd5c3ac40338462 0x17e33887f90646 0x8c3f4800701f1) (w 0x1fc43d5875903ea 0x9400a867100be 0x13c018840d0afa 0xcda011c7f90012)) (q (w 0x2340d48011088e 0x39423f86eb11b6 0x181436186110552 0x2bc01689a50cce) (w 0x6ea008c40d0602 0xe1c56583350a62 0x18042408697160a 0x1b8415289c30896)))) (q (q (q (w 0x17e43f586670d86 0x1fa424d83bd024a 0x443f887591772 0x9418087f90012) (w 0x8c018840d009e 0x253a008c7df0ee6 0x1c40784023802a 0x21c3fd40258232)) (q (w 0x12d438e402d8ff2 0x13e00a83508063 0x924018c4790061 0x1d64016804f0f56) (w 0x54016c0230fa6 0xd02008c0110ff2 0xfa027c3c516c2 0x26a40b9405f816a))) (q (q (w 0x244da804f0682 0x227402f8a0700c3 0x10dc01187590b4a 0x8400887fb0f8e) (w 0x17e00a87f90fa6 0x1861fb80610789 0xfdc01fcb9d007d 0x17c05a844b0662)) (q (w 0x243f889f90eb2 0x8c3ef87d30ff2 0x1841984067802a 0x19c06987ab0896) (w 0x1f4c00487f113f2 0x1d6400a87df00be 0x1cfa030c0230ff2 0xb9c33389c300e6))))) (q (q (q (q (w 0x18400387e9008e 0x443fc80230eb2 0x2d45d6402380be 0x12f40dc8146808f) (w 0x26a432e836d0aaa 0x10ac1e28541024e 0x11e02385ee80c3 0x11c3d582470061)) (q (w 0x4401180150fa6 0x1fa2018c05f0ff2 0x92403087ab05c6 0x4543c68bad0216) (w 0x1ee401880d10eb2 0x8c215805f0afa 0x1fe400487f10022 0x1ff2018c0150fa6))) (q (q (w 0x11e07184b500c6 0x11c3ac804f140d 0x8c21587d30062 0x17c00887f9002a) (w 0x16c1c183088023 0x30042208c470222 0x1aac36188071012 0x175c2f883990d02)) (q (w 0x6cc5ef804a8047 0x2f243bf86f10046 0x2ac49681f501c2 0x4dc0d14023817e) (w 0x25543f482510986 0x2f2c17582ab09fa 0x1eac1f1885b104e 0xc4c3fe85db0046)))) (q (q (q (w 0x243f889f90f72 0x1f4c3e3839900aa 0x21743fc80b5002a 0x4402f857d0fbe) (w 0x8c03a80ec8047 0x1f7c42e87f9016a 0x8e008805f0afa 0x2a942f4844705e5)) (q (w 0xbac53682530242 0x216c41386e90432 0x176c05f80ab0732 0x1b0c172403182ee) (w 0x1fc43dc80310cce 0x1f1c02a87f90012 0x15f43ef80150fa6 0xc6011801100be))) (q (q (w 0x194c169805d02f9 0x195c31785f11386 0xbc2ef85d70cce 0x24b40fa80e102a2) (w 0x1fa2017c0bf0156 0xbc3d58bb90486 0x8c2ed80310602 0x1f7c3e3805510ba)) (q (w 0x2400a87f10fa6 0x4402f857d0ff2 0x463fc8015005a 0x14843fa40158e2a) (w 0xb61ac87d28047 0x42017c15d0469 0x1bc3d840319122 0x1bc3f240478f46)))))))) (q (q (q (q (q (q (q (w 0xb643d7404b8f9e 0xdc3d98748809f 0x1c1c41380031632 0x1a1c38286df1046) (w 0xb7400885510e1e 0x1ff201bc6410cee 0x1763e9805b80de 0x1f1a02fc011002a)) (q (w 0x17a030c7b90406 0x1bc3b54063894e 0x5c3e640678ef2 0x111c1a1848280e3) (w 0x1fac19f811680e7 0x1c1c413881b0182 0xf3a03ec0110a9e 0x7cc104821106e6))) (q (q (w 0x77414085eb046a 0x153434a87130e22 0x18c3d5824502ca 0x21e02f867d0022) (w 0x174008408d8fe2 0x25626787fa811f 0xa92047c67d011d 0x5343d58245143a)) (q (w 0x1c443368063144e 0x442a687050dbe 0x69c20a8036812f 0x95c55681c7161e) (w 0x17ac3368695054a 0x153438388270e22 0x147402040378022 0x244008825708b6)))) (q (q (q (w 0x71406c86250de6 0x19b416e8097034e 0x1c1436f87110bd6 0x442a68707104e) (w 0x106047808d0f72 0x30943a3832b02c1 0xb74225869d0122 0x1c3c43187051046)) (q (w 0x1872046c0110aa2 0x7a429985ab0c4e 0x1d0c34a82a504ae 0x1b7c04687df004a) (w 0x154438887050cda 0x13c3de824505ba 0x21c03180410046 0x4e0088013011e))) (q (q (w 0x18a011c08f0f55 0x18c122807501da 0x42009c0230026 0x4c02e402386b2) (w 0x1f4c01184b50022 0x4c024880e8027 0x1f1a009c011010e 0x1c5400940238042)) (q (w 0x4402d87d30022 0x3740614013802a 0x1a6410b81f9056a 0x18c071812518ee) (w 0x153438885eb0e0e 0x1eaa00ac0110026 0x1c3f740258062 0xd6402f40318f7e))))) (q (q (q (q (w 0x1f439e40418022 0xc0318301000e 0x1534388866d1386 0x126008801300be) (w 0x218c02482e50e6d 0x1c4433689c30e1e 0x17c2a687df0082 0x1ee2024c0110026)) (q (w 0xb94031804f800e 0x1c3c43187110cda 0x17c2a687df0082 0x1ed202dc0110026) (w 0xc009807d11ce 0x18c089801100be 0x1c44336805b05ca 0x1f7c020870f10c6))) (q (q (w 0x44009805f0a9a 0xb943b340498092 0x19b43878863000e 0x1f7c02080490e22) (w 0x4c02f854d00c6 0x5403e405b8022 0x4402f80030026 0x12402d876e802b)) (q (w 0x77a00ac041002a 0x232c01c823d0502 0xf1400680350a8a 0x1e34215831d059e) (w 0x1534388866d004a 0x18c00a80110026 0x441b087e90ee6 0x1fa200ac0410026)))) (q (q (q (w 0x1c1c02082e7009e 0x18c00880130a9a 0x794028863c806b 0x1c4c34a8285051e) (w 0x18dc0128227006e 0x5417380350e22 0x17c009854d0e0e 0xc3e380410022)) (q (w 0x154a008c01100be 0x4e1468151058a 0x13200ac08b0ff5 0x9600881cf135e) (w 0xaca016c0150059 0x1eac01ac011000e 0xb43e987f901be 0x8fc103402d802a))) (q (q (w 0xb60168758806f 0xeba01bc011006d 0x441a6400b8016 0x1f4c068802c8073) (w 0xa244234015802a 0x10644887f8805b 0x812024c0610fa5 0x44002404d8022)) (q (w 0x4ec18187aa800b 0x11a027c7590022 0x441e440478e2a 0x1bc023875900a3) (w 0x1eaa023c0410fa6 0x1984131405b8082 0xc4438980311936 0x504381825d00e6)))))) (q (q (q (q (q (w 0x1c18182410f6e 0x209c100800f0946 0x1c1436f88230e0e 0x542a7870f10c6) (w 0x1e02787590022 0x7241fb83fb0059 0x186422485d513ea 0x1c1c413856317fa)) (q (w 0x1c3c4318705106a 0xb600882410a9e 0x50401687030ff9 0x80400a83030482) (w 0xc3c65b402d8022 0xd6c37a825d038a 0x128c1658127065a 0x1c3c4318707104e))) (q (q (w 0x1d5c16e80150a9e 0x1c007804f005a 0x1c01680770022 0x10402d854f0fbe) (w 0xda2003c015008e 0x442be8241175a 0x16c00780070eb2 0x44020804f002a)) (q (w 0x63c0e9883e800f 0x440b1823f031a 0x1ee45fa87d2801f 0x32cc264810e805b) (w 0x7c00e817b04d2 0x17fc31380c50002 0xb7c559863d0132 0x18dc33685b304ba)))) (q (q (q (w 0x154c38288350e22 0xec4000c01100b2 0xb401b8101002a 0x54040804a803b) (w 0x16c01b802d003a 0x1200fc0070082 0xa6411e80cd029a 0x26400f87950fb2)) (q (w 0x4041d8801d0b66 0x1c4431b8201007a 0x16c01b802d0aa6 0x1600880070082) (w 0x763dc82c10fa5 0x74056800100cd 0xdc00a83b1000a 0x344020800700b6))) (q (q (w 0x11442b04001800e 0x43fc40058ac6 0x1d7c2e681ce8003 0x1abc2e640078022) (w 0x168c3ac81cf010a 0x41d180150afa 0x6c003401d8022 0x400e80150afa)) (q (w 0x9f40418966800f 0x281c4bd87d3000e 0x134007800c800f 0x8041c6813b0206) (w 0x944008800112be 0x804005400f8002 0x3c3e9801112be 0x44af8201071a))))) (q (q (q (q (w 0xd42538011000e 0x5c2000c0070002 0x1fe2003c00d00da 0x2ca4365400b802e) (w 0x3e31989610a62 0x5602b81eb12ed 0x25243328531110d 0xf6200dc28b100a)) (q (w 0x5c044401d911e 0x63a00fc7f90002 0x295c342402d82be 0xd64e287588063) (w 0xd201bc01104a2 0xf6008803589e2 0x3a023c0010f8d 0x1cfc1c98773080e))) (q (q (w 0x5443fe828d04aa 0x1fc43dc89af175e 0xdc3fd80090eb2 0x4400f8047007a) (w 0xd400f400f8f56 0xdc00f40358022 0x6e00d8772807b 0x54400a873f0726)) (q (w 0x1ee402a89af007a 0xd43ac87ab0fe2 0x24000800f0afa 0xc2007c011003e) (w 0x181c431801589be 0x3a018c6690cd6 0x44112400f92f6 0xf60088220806b)))) (q (q (q (w 0x802027c011043d 0x4413b40558022 0x166008836e80af 0xdd202fc01104d9) (w 0x444e240618022 0x19e00886e480c7 0xe42036c01106f9 0x4437f406f8022)) (q (w 0xae008802a80e7 0xe7a03bc0110291 0x440e7407d8022 0x20e00883ac8103) (w 0xf82042c011053d 0x4419940878022 0x22e00882288113 0xfaa013c011004d))) (q (q (w 0x441f8408d8022 0x2460088232811f 0x4b204bc011030d 0x4410640998022) (w 0x28600884248137 0xb52053c0110859 0x4412040ab8022 0x2be008895e815b)) (q (w 0x26ba059c0110879 0x4401440b58022 0x2de008813a8053 0xea05ec0110495) (w 0x4409c403b8022 0x3060088438817f 0xf0a061c011047d 0x440c440c58022))))))) (q (q (q (q (q (q (w 0x33600883a6818f 0x3f2069c0110729 0xbc400340118022 0x2dc05e804d068e) (w 0x1b4032802c81b3 0x2f40268035000e 0x25d40c54007816e 0x304a016c28d029a)) (q (w 0x8bc62f8535087e 0x2dc05e828d005a 0x1b7c388865f0cda 0x1c06385510e0a) (w 0x1f4c3fc8759017a 0x843fd84c5006e 0x2d45904007808e 0x1f4c009802d8ff2))) (q (q (w 0x3c00387df0eb2 0x1e02380210ff6 0x1d643fe80b30ff1 0x8400387df00ba) (w 0x72a003c047001e 0xd8c1a5853703f6 0x2a1414688e90522 0x197c336856302a2)) (q (w 0x20d438388270e22 0x50a009c54d0e0a 0x1c1c413847504a6 0xd62a68705106a) (w 0x7fc4b984c908f5 0x10fc28b834b006a 0x2d4c33688270dbe 0x1c44383870513ee)))) (q (q (q (w 0x1742a68563051a 0xe6c06c87f90f72 0x1f7c26284a3079a 0x1fe400187d3001e) (w 0x1d6400380470736 0x5c00987fc8007 0x272009c0010946 0xd604983930086)) (q (w 0xd43b984130065 0x1c7414687df1646 0x4c3fc800f016a 0x1c3ac800302a2) (w 0x240204003808e 0x1eac06780030fe2 0x1e03887c88007 0x1d7a007c0bd1759))) (q (q (w 0xa009c75b002e 0x1c543fc4017812e 0x1fe41e6805d0067 0xc0578016806b) (w 0xde2e68080802f 0x1a00bc0170069 0x1fec01081bf0e2a 0x1e00b87d30002)) (q (w 0x1cb443183210f8d 0x1f4c2258001146a 0xbda01ac0170fbe 0xd4009808b0002) (w 0x5c3e98001000e 0x2bc04b40078006 0x1e00180070027 0x1f4c01ac4b50041))))) (q (q (q (q (w 0x600087c7002e 0x400180af0df9 0x1f4c0688007003e 0x52c0554001802e) (w 0x1f4035819f04c2 0xf2001c001112a 0x30c04b4007817e 0x7e30f8098802f)) (q (w 0x18cc361852f0839 0x129400f403d92c2 0x206c1db86d50bbe 0x1b0c05d80a9008a) (w 0xe146008297130a 0x26a00fc2b1080e 0x2b40628aed0742 0x10e066800c8083))) (q (q (w 0x217c37a4045810e 0x354042404795fa 0x18143618014809b 0x43f4401580de) (w 0x173406a855a80cb 0x1d62035c0330b46 0x1f4c3d580cf004a 0x9603580170066)) (q (w 0x299c55089ed0191 0xc449080150562 0x1f1c15880b91096 0x15f4146849b0f72) (w 0x224021803b0eb2 0xe4012806500ae 0xcc06a806b0fa6 0xcc2d1804d0f56)))) (q (q (q (w 0x5601980090fe2 0x1f1c3b984070079 0x9403280390f72 0x563ef80150066) (w 0x2d4012c02b0eb1 0x11442f640318002 0xcc00487f102a2 0x154041403b802a)) (q (w 0x1d6401d803d8f56 0xcc00a80310056 0x18a018c7b90002 0xc0401dc00902e6) (w 0x10e01980150002 0xc402180250029 0x29427f40158002 0xc620783ff064a))) (q (q (w 0x25200ac0150fbd 0x10e00a87f90ade 0x1d6405e80970f55 0x1b402240438086) (w 0x116061815d02c6 0x10e00a80d10085 0x1ee201fc0d5007d 0x1b0440b80ed00ea)) (q (w 0xa3401f83f708fe 0x2422487f10eb2 0x35c00a804301aa 0xf3410d87c7002a) (w 0x11411c403f802a 0x3543fd87ab00aa 0x1d6201fc043007e 0x15f402185a3006e)))))) (q (q (q (q (q (w 0xde00a80d7007e 0x1c644328a8b03d9 0x307419288170c8a 0x1fc18782810a2e) (w 0x8dc25b80cb008e 0x20ac3dc89f90eb2 0x173424d8055077a 0x168c3f487f10f56)) (q (w 0x2400a8449079a 0x158c2be804301aa 0xde0008037007e 0x17b201fc1690f8d) (w 0xf7c3fd404382a2 0x1c543e44045802a 0x8600a8021008a 0xa4c2b184491571))) (q (q (w 0x52a010c021002a 0xf142a280a100ce 0x23a022c00116c2 0x1fc402187ab0682) (w 0x112405a804508aa 0x1d6400080090942 0x37c05387aa8087 0x10c000800902e6)) (q (w 0x8401b80150ff6 0x52c2ca80288087 0x1540308067009e 0x1eac000808d015e) (w 0x5402187fb01ae 0x160028021006e 0x54002803f0045 0x3043d540058fbe)))) (q (q (q (w 0x8644880158eb2 0x8e002802d0ff5 0x1f24014c0e9133d 0x14007877516b2) (w 0x2d6401487c6801f 0x18c06380930ee6 0x3e00280bd001e 0x2f400780850f55)) (q (w 0x1dca007c0230b46 0x3ac3e3811516b2 0x18c05a81730406 0x8c00287f90012) (w 0x1eb2011c001001e 0x102014c5a300a2 0x1eac0b980eb0912 0x240408063016a))) (q (q (w 0x1400780230052 0x843e987590002 0xc2010c0cf001f 0x843d5402380a6) (w 0x1c543fc85a3009a 0x172c046897a8043 0x2aec0a980228053 0x1cfc13f8053185a)) (q (w 0x158c00487f11442 0xa43fd87950f8e 0x3c3e982930042 0x8e38a87f9000a) (w 0x8c07f843f1571 0x29c0b9856307ee 0xa43fd80cf0f56 0x24002800f0526))))) (q (q (q (q (w 0x401087150ff2 0x3c01487fb085e 0x8600287150ff2 0x10bc1fb8413025d) (w 0x843b980290ff6 0x1fe43e98005001e 0xddc019400f8e2a 0x12d40074005800a)) (q (w 0x1f1a002c0050ff6 0x160078005006a 0x3600680731359 0xba007c01700b5) (w 0x5e06180550536 0x8e2010c0050ff9 0x1c03b800d02c6 0x1e00b80c300aa))) (q (q (w 0x3600780d501d9 0x8e00780390f71 0x60403c801906a9 0x34063855c8033) (w 0x363ac800f01aa 0x32014cb230fbd 0x82006c7ab019e 0x1f1a014c0d50052)) (q (w 0x34c02c4007800e 0x3400b800f00be 0x12840038020802f 0x4006800f0012) (w 0x1d645d48010800f 0x99c158898d0cce 0x9c1d880170ff6 0x3c0108065001a)))) (q (q (q (w 0x62016c023000e 0x7c341802d0162 0x1fc43b982b1013e 0x1fec133800900ca) (w 0x1c1d88023002e 0x3c0068021004e 0x1c014800e800f 0x20ec001801c800f)) (q (w 0xbe400383a300f6 0x30401087c70f72 0x401540038eb2 0x1f7c0018a07000e) (w 0x3e068802a801b 0x5e00080070006 0x12c001c0d10005 0x1fe200bc005002e))) (q (q (w 0x3600680170026 0xe00680030091 0x1d6402e803b0ff1 0x37c00280070002) (w 0xaa006c0030602 0x1c3ef800d01ae 0x3c00a400d8002 0x400387df001a)) (q (w 0x17240b98556801b 0x3e00380010012 0x17433d80c1094d 0xc043fe800f0ff2) (w 0xe002800d0006 0x16010800b0762 0x2e00381510035 0x44c5108b351575))))))))) (q (q (q (w 0x1405a828b0016 0x243f8800702a2 0x3ac3d587df000a 0x1405a8baf0ff6) (w 0xf34012400b8042 0x1f7c0008007001b 0x16d4020400b8016 0x1c04080a30022)) (q (w 0x1f7c0008007001a 0x2e01080050016 0x2cc004806902e5 0x14010800b170e) (w 0xd44005c001000e 0x1405a803c801b 0x26aa000c00d0002 0x1ee2000c0010016))) (q (w 0xc202806502ee 0x86c3e987df000e 0x1fc400180010016 0x1eaa000c0050012) (w 0x400280210122 0x1a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h74 h79 h108 h120 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4166,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 Z1265 121),Z2336,Z3417⟩,⟨Z288,Z1553,(R (R Z2459 u16 16) u64 64),Z3653⟩,⟨Z671,Z1818,Z2771,Z3841⟩,⟨(R (R Z1013 u28 28) u52 52),Z2016,(R (R Z3179 u58 58) u64 64),Z4024⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1338 u74 74) u122 122),Z2361,Z3496⟩,⟨(R (R Z455 u74 74) u75 75),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3710⟩,⟨Z894,(R u37 Z1873 37),Z2850,Z3878⟩,⟨(R u85 Z1066 85),(R u57 Z2083 57),(R Z3210 u122 122),Z4054⟩⟩,⟨⟨(R Z139 u75 75),Z1423,Z2383,Z3525⟩,⟨Z480,Z1749,(R Z2592 u122 122),Z3758⟩,⟨Z927,(R u37 Z1914 37),(R u121 Z2942 121),Z3915⟩,⟨(R u85 Z1112 85),Z2148,(R Z3262 u123 123),Z4114⟩⟩,⟨⟨Z172,(R u85 Z1481 85),Z2409,Z3589⟩,⟨(R u11 Z532 11),Z1775,(R Z2645 u123 123),Z3786⟩,⟨Z969,(R u37 Z1961 37),Z3105,Z3943⟩,⟨Z1188,(R u37 Z2278 37),Z3327,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1277 121),Z2343,Z3436⟩,⟨Z333,(R u32 Z1558 32),Z2471,Z3660⟩,⟨(R (R Z697 u16 16) u30 30),(R Z1840 u44 44),Z2797,Z3860⟩,⟨Z1031,(R Z2035 u56 56),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z68 65),(R u11 Z1353 11),Z2367,Z3505⟩,⟨Z466,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2560,Z3716⟩,⟨Z901,(R u101 Z1891 101),(R (R Z2855 u117 117) u120 120),Z3882⟩,⟨(R u21 Z1079 21),(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64),Z4058⟩⟩,⟨⟨Z150,Z1430,Z2388,Z3563⟩,⟨(R u11 Z515 11),Z1754,Z2613,Z3763⟩,⟨(R Z931 u81 81),(R u101 Z1934 101),Z3052,Z3923⟩,⟨(R u21 Z1133 21),(R (R Z2168 u74 74) u122 122),Z3296,Z4121⟩⟩,⟨⟨Z178,(R u85 Z1493 85),Z2416,Z3616⟩,⟨(R (R (R Z613 u74 74) u75 75) u108 108),Z1796,Z2677,Z3810⟩,⟨Z982,(R u37 Z1972 37),(R u57 Z3117 57),Z3950⟩,⟨(R u32 Z1196 32),(R u101 Z2304 101),Z3337,(R (R Z4144 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2347,Z3456⟩,⟨Z400,(R u32 Z1562 32),(R Z2484 u108 108),Z3666⟩,⟨(R (R u15 Z748 15) u16 16),Z1847,(R (R Z2803 u117 117) u120 120),Z3864⟩,⟨Z1040,Z2052,Z3193,Z4041⟩⟩,⟨⟨(R u1 Z92 1),Z1369,Z2371,Z3510⟩,⟨Z472,Z1726,(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨(R Z908 u17 17),(R u37 Z1906 37),(R u57 Z2925 57),Z3896⟩,⟨(R Z1102 u30 30),Z2117,Z3245,Z4064⟩⟩,⟨⟨Z157,Z1440,(R u15 Z2392 15),Z3569⟩,⟨(R u15 (R u11 Z519 11) 15),(R Z1760 u97 97),(R (R Z2619 u52 52) u59 59),Z3774⟩,⟨Z945,(R u101 Z1938 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3930⟩,⟨(R u85 Z1156 85),(R u11 Z2185 11),(R (R Z3316 u96 96) u120 120),Z4126⟩⟩,⟨⟨Z184,Z1536,(R Z2431 u79 79),Z3632⟩,⟨(R (R Z617 u74 74) u108 108),Z1800,Z2687,Z3817⟩,⟨(R Z988 u81 81),(R u101 Z1995 101),(R u121 Z3132 121),Z3954⟩,⟨(R (R Z1230 u96 96) u120 120),(R u101 Z2320 101),Z3352,(R (R Z4150 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1316,Z2354,Z3488⟩,⟨(R u11 (R u1 Z408 1) 11),Z1592,Z2488,Z3694⟩,⟨Z821,Z1867,Z2825,Z3873⟩,⟨(R u21 Z1050 21),(R u57 Z2067 57),(R Z3205 u122 122),Z4047⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1391 u75 75) u123 123),Z2375,Z3517⟩,⟨Z476,Z1732,Z2586,Z3745⟩,⟨Z923,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3907⟩,⟨(R u85 Z1107 85),(R (R Z2140 u44 44) u58 58),Z3257,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z161,(R u21 Z1458 21),Z2399,Z3575⟩,⟨(R u15 (R u11 Z525 11) 15),Z1770,Z2639,Z3780⟩,⟨(R Z957 u17 17),Z1957,(R (R Z3100 u122 122) u123 123),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u85 Z1168 85),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3321,Z4132⟩⟩,⟨⟨Z191,Z1546,Z2435,Z3644⟩,⟨(R Z643 u5 5),Z1811,(R Z2694 u120 120),Z3825⟩,⟨Z995,(R u101 Z1999 101),(R u121 Z3144 121),Z3960⟩,⟨(R u57 Z1245 57),Z2330,Z3390,(R (R Z4162 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4167,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 Z1268 121),Z2340,Z3432⟩,⟨Z291,(R u32 Z1554 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3654⟩,⟨Z678,Z1819,(R (R Z2776 u53 53) u56 56),Z3854⟩,⟨(R (R Z1014 u28 28) u52 52),Z2022,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4025⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1339 u74 74) u122 122),Z2362,Z3498⟩,⟨Z462,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2541,Z3712⟩,⟨Z897,(R u37 Z1879 37),Z2851,Z3879⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2093 121),Z3211,Z4055⟩⟩,⟨⟨Z141,Z1424,Z2385,Z3528⟩,⟨Z481,Z1750,(R Z2593 u122 122),Z3759⟩,⟨Z928,(R u37 Z1915 37),(R u121 Z2943 121),Z3916⟩,⟨Z1129,(R (R Z2164 u108 108) u122 122),(R Z3263 u123 123),Z4115⟩⟩,⟨⟨Z174,(R u85 Z1482 85),Z2411,Z3613⟩,⟨Z565,Z1782,(R Z2646 u123 123),Z3787⟩,⟨Z970,(R u37 Z1969 37),(R u57 Z3106 57),Z3944⟩,⟨(R u32 Z1190 32),(R u37 Z2284 37),Z3328,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),Z2344,Z3437⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 (R u15 Z1559 15) 32),Z2477,Z3661⟩,⟨(R Z719 u74 74),(R (R Z1842 u44 44) u52 52),Z2798,Z3861⟩,⟨Z1036,Z2042,Z3186,Z4033⟩⟩,⟨⟨(R u65 Z71 65),(R u11 Z1355 11),Z2368,Z3506⟩,⟨Z469,Z1712,(R (R Z2562 u52 52) u58 58),Z3718⟩,⟨Z903,(R u101 Z1895 101),(R (R Z2856 u117 117) u120 120),Z3883⟩,⟨(R u21 Z1080 21),(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z151,Z1434,(R u15 Z2389 15),Z3564⟩,⟨(R u11 Z516 11),Z1755,(R (R Z2615 u52 52) u59 59),Z3764⟩,⟨(R Z932 u81 81),(R u101 Z1935 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3924⟩,⟨(R u21 Z1140 21),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3302,Z4122⟩⟩,⟨⟨Z180,Z1496,Z2420,Z3618⟩,⟨(R (R (R Z614 u74 74) u75 75) u108 108),Z1797,Z2681,Z3811⟩,⟨(R Z983 u81 81),(R u101 Z1985 101),(R u57 Z3118 57),Z3951⟩,⟨(R u32 Z1199 32),(R u101 Z2310 101),Z3339,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2348,Z3458⟩,⟨Z402,(R u32 (R u15 Z1563 15) 32),Z2485,Z3668⟩,⟨Z814,Z1860,Z2806,Z3866⟩,⟨Z1041,Z2055,Z3198,Z4042⟩⟩,⟨⟨(R u11 (R u1 Z99 1) 11),Z1372,Z2372,Z3512⟩,⟨Z473,Z1727,Z2579,Z3724⟩,⟨Z920,(R u37 Z1907 37),(R u57 Z2926 57),Z3900⟩,⟨(R u85 Z1103 85),Z2124,Z3246,Z4105⟩⟩,⟨⟨Z158,(R Z1441 u96 96),Z2394,Z3570⟩,⟨(R u11 Z520 11),(R Z1761 u97 97),Z2626,Z3775⟩,⟨Z946,(R u101 Z1939 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3931⟩,⟨(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3317,(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨Z185,Z1543,(R Z2432 u79 79),Z3635⟩,⟨(R u15 Z619 15),Z1801,Z2688,Z3820⟩,⟨Z989,(R u101 Z1996 101),(R u121 Z3137 121),(R (R Z3957 u56 56) u120 120)⟩,⟨Z1235,(R u101 Z2322 101),Z3359,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1325,Z2356,Z3489⟩,⟨(R u11 (R u1 Z420 1) 11),Z1597,(R u57 Z2490 57),Z3696⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1868 u108 108),(R (R Z2829 u53 53) u56 56),Z3874⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),(R Z3206 u122 122),Z4048⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1392 u75 75) u123 123),Z2377,Z3519⟩,⟨Z477,(R Z1734 u33 33),(R Z2588 u122 122),Z3746⟩,⟨Z924,(R u37 Z1911 37),(R u121 Z2939 121),Z3908⟩,⟨(R u85 Z1108 85),(R (R Z2141 u44 44) u58 58),(R Z3258 u123 123),Z4111⟩⟩,⟨⟨Z162,(R u21 Z1462 21),(R u15 Z2400 15),Z3577⟩,⟨(R u11 Z528 11),Z1771,(R Z2641 u123 123),Z3782⟩,⟨(R Z962 u17 17),Z1958,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3937⟩,⟨(R u85 Z1170 85),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3322,Z4133⟩⟩,⟨⟨(R Z270 u5 5),(R Z1547 u96 96),(R (R Z2456 u44 44) u64 64),Z3645⟩,⟨Z651,(R Z1813 u97 97),(R Z2696 u120 120),Z3830⟩,⟨Z1001,(R u101 Z2000 101),(R Z3155 u117 117),Z4017⟩,⟨(R u57 Z1248 57),Z2332,Z3399,(R (R Z4163 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1271 121),Z2341,Z3433⟩,⟨(R Z298 u69 69),(R u32 (R u15 Z1556 15) 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3656⟩,⟨Z689,Z1822,(R (R Z2777 u53 53) u56 56),Z3858⟩,⟨(R (R Z1015 u28 28) u52 52),Z2029,(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1340 u74 74) u122 122),Z2365,Z3500⟩,⟨Z463,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2548,Z3713⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2852,Z3880⟩,⟨Z1076,(R u121 Z2096 121),Z3231,Z4056⟩⟩,⟨⟨Z148,Z1428,(R u15 Z2386 15),Z3551⟩,⟨Z484,Z1752,Z2594,Z3760⟩,⟨Z929,(R u101 Z1932 101),(R u121 Z2944 121),Z3918⟩,⟨(R u21 Z1130 21),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3291,Z4117⟩⟩,⟨⟨Z175,(R u85 Z1488 85),Z2413,Z3614⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1785,Z2675,Z3789⟩,⟨Z971,(R u37 Z1970 37),(R u57 Z3111 57),Z3945⟩,⟨(R u32 Z1193 32),(R u37 Z2285 37),Z3331,Z4140⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,Z2345,Z3439⟩,⟨Z365,(R u32 Z1560 32),(R Z2482 u108 108),Z3663⟩,⟨(R Z723 u74 74),(R (R Z1843 u44 44) u52 52),Z2799,Z3862⟩,⟨Z1037,Z2046,Z3187,Z4034⟩⟩,⟨⟨(R Z87 u74 74),(R u11 Z1358 11),Z2369,Z3508⟩,⟨Z470,Z1723,(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨(R Z904 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),Z3885⟩,⟨(R u21 Z1083 21),(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64),Z4062⟩⟩,⟨⟨Z155,Z1435,Z2390,Z3566⟩,⟨(R u15 (R u11 Z517 11) 15),Z1757,(R (R Z2616 u52 52) u59 59),Z3765⟩,⟨Z936,(R u101 Z1936 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3928⟩,⟨(R u21 Z1142 21),Z2170,(R (R Z3314 u96 96) u120 120),Z4123⟩⟩,⟨⟨Z181,Z1532,Z2425,Z3619⟩,⟨(R (R (R Z615 u74 74) u75 75) u108 108),Z1798,Z2682,Z3813⟩,⟨(R Z984 u81 81),(R u101 Z1986 101),(R u57 Z3124 57),Z3952⟩,⟨(R Z1205 u56 56),(R u101 Z2311 101),Z3341,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1312 u28 28) u58 58),Z2349,Z3460⟩,⟨Z403,Z1571,(R Z2486 u108 108),Z3670⟩,⟨Z816,(R Z1865 u108 108),Z2823,Z3868⟩,⟨(R u21 Z1044 21),(R Z2058 u120 120),Z3200,Z4043⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R Z1389 u123 123),Z2373,Z3514⟩,⟨Z474,Z1728,Z2580,Z3742⟩,⟨Z921,(R u37 Z1908 37),(R u57 Z2927 57),Z3901⟩,⟨(R u85 Z1104 85),Z2135,Z3247,Z4106⟩⟩,⟨⟨Z159,(R Z1442 u96 96),(R u15 Z2395 15),Z3572⟩,⟨(R u11 Z521 11),(R Z1763 u97 97),Z2630,Z3776⟩,⟨Z954,(R u101 Z1940 101),Z3096,Z3932⟩,⟨(R u85 Z1166 85),(R (R Z2217 u108 108) u123 123),Z3318,Z4130⟩⟩,⟨⟨Z187,Z1544,(R Z2433 u79 79),Z3639⟩,⟨(R u15 Z621 15),Z1808,Z2689,Z3823⟩,⟨Z990,(R u101 Z1997 101),(R u121 Z3138 121),Z3958⟩,⟨(R u57 Z1239 57),Z2325,Z3372,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1336 u122 122),Z2358,Z3493⟩,⟨(R u65 Z449 65),(R (R Z1600 u79 79) u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3707⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1869 u108 108),(R (R Z2830 u53 53) u56 56),Z3875⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R Z3207 u122 122),Z4049⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u75 75) u123 123),Z2380,Z3521⟩,⟨Z478,(R Z1735 u33 33),(R Z2589 u122 122),Z3749⟩,⟨Z925,(R u37 Z1912 37),(R u121 Z2940 121),Z3910⟩,⟨(R u85 Z1109 85),(R Z2142 u58 58),(R Z3259 u123 123),Z4112⟩⟩,⟨⟨Z163,(R Z1470 u30 30),(R u15 Z2401 15),Z3578⟩,⟨(R u15 (R u11 Z530 11) 15),Z1773,(R Z2642 u123 123),Z3783⟩,⟨Z967,(R u37 Z1959 37),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3938⟩,⟨Z1182,(R (R Z2222 u75 75) u123 123),Z3323,Z4134⟩⟩,⟨⟨Z284,(R Z1548 u96 96),(R (R Z2457 u16 16) u44 44),Z3651⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1814 u97 97),Z2753,Z3833⟩,⟨(R Z1010 u28 28),Z2009,Z3158,Z4018⟩,⟨(R u57 Z1251 57),Z2333,Z3412,(R (R Z4164 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1274 121),Z2342,Z3434⟩,⟨(R Z323 u5 5),(R u32 Z1557 32),Z2464,Z3658⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z1839 u44 44) u52 52),Z2796,Z3859⟩,⟨Z1017,(R Z2034 u56 56),(R (R Z3183 u30 30) u58 58),Z4031⟩⟩,⟨⟨(R u65 Z67 65),Z1341,Z2366,Z3501⟩,⟨Z465,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2551,Z3715⟩,⟨Z899,(R u101 Z1889 101),(R (R Z2853 u117 117) u120 120),Z3881⟩,⟨(R u21 Z1077 21),(R u121 Z2100 121),(R (R Z3232 u59 59) u64 64),Z4057⟩⟩,⟨⟨Z149,Z1429,Z2387,Z3560⟩,⟨(R u15 (R u11 Z513 11) 15),Z1753,Z2610,Z3762⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3922⟩,⟨(R u21 Z1131 21),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3293,(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z176,(R u85 Z1490 85),Z2414,Z3615⟩,⟨(R (R Z612 u74 74) u75 75),(R Z1788 u33 33),Z2676,Z3792⟩,⟨Z980,(R u37 Z1971 37),(R u57 Z3112 57),Z3949⟩,⟨Z1194,(R u37 Z2287 37),Z3333,Z4141⟩⟩⟩,⟨⟨⟨Z35,Z1296,Z2346,Z3449⟩,⟨(R Z377 u16 16),(R u32 (R u15 Z1561 15) 32),(R Z2483 u108 108),Z3665⟩,⟨(R u15 (R u11 Z743 11) 15),(R (R Z1844 u44 44) u52 52),(R (R Z2802 u117 117) u120 120),Z3863⟩,⟨Z1039,Z2048,Z3192,Z4038⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R (R Z1363 u28 28) u59 59),Z2370,Z3509⟩,⟨Z471,Z1724,(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨(R Z906 u17 17),Z1905,(R u57 Z2924 57),Z3886⟩,⟨(R u21 Z1086 21),(R Z2112 u97 97),Z3239,Z4063⟩⟩,⟨⟨Z156,Z1436,(R u15 Z2391 15),Z3568⟩,⟨(R u15 (R u11 Z518 11) 15),Z1758,(R (R Z2618 u52 52) u59 59),Z3773⟩,⟨Z943,(R u101 Z1937 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3929⟩,⟨(R u21 Z1144 21),Z2181,(R (R Z3315 u96 96) u120 120),Z4124⟩⟩,⟨⟨Z182,Z1533,(R Z2430 u79 79),Z3620⟩,⟨(R (R Z616 u75 75) u108 108),Z1799,Z2683,Z3816⟩,⟨(R Z985 u81 81),(R u101 Z1987 101),(R Z3129 u53 53),Z3953⟩,⟨Z1220,(R u101 Z2316 101),Z3351,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2353,Z3467⟩,⟨Z404,(R u15 Z1572 15),(R Z2487 u108 108),Z3689⟩,⟨Z818,(R Z1866 u108 108),Z2824,Z3871⟩,⟨(R u21 Z1046 21),Z2064,Z3204,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R (R Z1390 u75 75) u123 123),Z2374,Z3515⟩,⟨Z475,Z1729,Z2583,Z3743⟩,⟨Z922,(R u37 Z1909 37),(R u57 Z2928 57),Z3906⟩,⟨(R u85 Z1106 85),(R (R Z2138 u44 44) u58 58),Z3251,Z4107⟩⟩,⟨⟨Z160,(R Z1445 u96 96),(R u15 Z2398 15),Z3574⟩,⟨(R u11 Z522 11),Z1765,Z2636,Z3778⟩,⟨Z956,(R u101 Z1941 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3933⟩,⟨(R u85 Z1167 85),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3319,Z4131⟩⟩,⟨⟨Z188,Z1545,(R Z2434 u79 79),Z3641⟩,⟨(R u15 Z622 15),Z1810,Z2693,Z3824⟩,⟨Z992,(R u101 Z1998 101),(R u121 Z3143 121),Z3959⟩,⟨(R u57 Z1242 57),Z2329,Z3380,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1337 u74 74) u122 122),Z2359,Z3495⟩,⟨(R u65 Z450 65),(R (R Z1603 u79 79) u96 96),(R u121 Z2516 121),Z3708⟩,⟨Z883,(R Z1870 u108 108),Z2849,Z3876⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R Z3209 u122 122),Z4053⟩⟩,⟨⟨(R u65 Z130 65),Z1422,Z2382,Z3524⟩,⟨Z479,(R Z1737 u33 33),(R Z2591 u122 122),Z3756⟩,⟨Z926,(R u37 Z1913 37),(R u121 Z2941 121),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),(R Z3260 u123 123),Z4113⟩⟩,⟨⟨Z164,(R u85 Z1475 85),(R u15 Z2402 15),Z3579⟩,⟨(R u15 (R u11 Z531 11) 15),Z1774,(R Z2644 u123 123),Z3784⟩,⟨Z968,(R u37 Z1960 37),(R (R Z3104 u108 108) u122 122),Z3939⟩,⟨(R u32 Z1187 32),Z2276,Z3325,(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z287,(R Z1550 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3652⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1817 u97 97),Z2770,Z3835⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,Z3166,Z4022⟩,⟨(R Z1256 u17 17),Z2335,Z3415,Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
