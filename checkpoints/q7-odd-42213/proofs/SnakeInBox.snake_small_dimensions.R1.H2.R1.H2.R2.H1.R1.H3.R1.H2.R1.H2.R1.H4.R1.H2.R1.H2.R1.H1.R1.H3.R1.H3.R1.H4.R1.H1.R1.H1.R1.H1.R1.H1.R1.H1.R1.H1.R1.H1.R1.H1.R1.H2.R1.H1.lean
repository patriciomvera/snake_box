import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539313) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 110016824868412175078228012)) (node (node (lf 92918464454789) (lf 1335326) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 62128917192781) (lf 8389615707)) (node (node (lf 47830836387863) (lf 105565196386356) (lf 47830836387863) (lf 47830836387863)) (lf 1396146124410372118) (lf 14967070931) (lf 3350935)) (node (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405495) (lf 1603340847750594628) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 13503521126143666798638)) (node (node (lf 9887797121270329483268) (lf 11274616867) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783057) (lf 132506252353737) (lf 141304224653533)) (node (node (lf 118209782145159) (lf 13423263798) (lf 118209782145159) (lf 118209782145159)) (lf 12685107355) (lf 15101305037) (lf 3326229)) (node (node (lf 319523) (lf 15772450916) (lf 319523) (lf 319523)) (lf 106115691323553) (lf 1612349146651181094) (lf 3195211))) (node (node (node (lf 1006706695) (lf 10939990040) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 7315497029) (lf 13577312605488510795824)) (node (node (lf 26939175837705) (lf 15033172003) (lf 26939175837705) (lf 26939175837705)) (lf 8855301943827497320592) (lf 14698569875) (lf 140754267390142)) (node (node (lf 10268885128) (lf 126456722931776) (lf 10268885128) (lf 10268885128)) (lf 33538661785629) (lf 53332689936415) (lf 3326245)) (node (node (lf 99517413531813) (lf 138554572243056) (lf 99517413531813) (lf 99517413531813)) (lf 1614019) (lf 132506789404841) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 10469269532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 7449731143) (lf 811059)) (node (node (lf 945853788618670227) (lf 98967321215016) (lf 945853788618670227) (lf 945853788618670227)) (lf 33538661720085) (lf 122060220809414) (lf 141304224686305)) (node (node (lf 51131384569877) (lf 1925187) (lf 51131384569877) (lf 51131384569877)) (lf 103915996946589) (lf 1585320401457348688) (lf 3391797)) (node (lf 30239321546759) (lf 8412634141899923931268) (lf 1925227) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 128107132035271) (lf 139104396091597)) (node (node (lf 110512261111941) (lf 548894) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446959) (lf 123709085573321) (lf 16980599003)) (node (node (lf 30238650327059) (lf 117659824472116) (lf 30238650327059) (lf 30238650327059)) (lf 104465887019174) (lf 1810525) (lf 3383707)) (node (node (lf 123705863938193) (lf 15772336214) (lf 123705863938193) (lf 123705863938193)) (lf 12953575599) (lf 1603340847750348836) (lf 3522881))) (node (node (node (lf 4630618117) (lf 100065222246416) (lf 4630618117) (lf 4630618117)) (lf 1044931881915941000) (lf 1925325) (lf 132507192058031)) (node (node (lf 95118293082253) (lf 12214255651) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 8855446076609906966728) (lf 1153060609606910140)) (node (node (lf 963870385950048390) (lf 126456051843126) (lf 963870385950048390) (lf 963870385950048390)) (lf 35738222026805) (lf 123709890863261) (lf 3473689)) (node (node (lf 1368227) (lf 15435915366) (lf 1368227) (lf 1368227)) (lf 141300197728417) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 4764917767) (lf 105563317338136) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 14832771277) (lf 132507192107185)) (node (node (lf 6493974569610265067656) (lf 15435874339) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 1720516) (lf 17249050865)) (node (node (lf 32437673631771) (lf 16644571200) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187765) (lf 15101321435) (lf 3424553)) (node (lf 125906229469349) (lf 1613893) (lf 136905372803301) (lf 3375457))) (node (node (node (lf 13745036271621) (lf 100066027552796) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 16040730831) (lf 2056403)) (node (node (lf 15944596496389) (lf 13087604776) (lf 15944596496389) (lf 15944596496389)) (lf 11363464594523139899412) (lf 999917328870719638) (lf 141303956250817)) (node (node (lf 10478164998020038557708) (lf 2031811) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 9298023808194401632412) (lf 141302345474209) (lf 3522869)) (node (lf 56628540137479) (lf 56630687883271) (lf 1941739) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 1044949476249747652) (lf 139104127590573)) (node (node (lf 110512261243017) (lf 15033171998) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 123709085573265) (lf 2072701)) (node (node (lf 47832447049751) (lf 12080472116) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 68725987057741) (lf 3326217)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 1062977070778040516) (lf 3293509))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 1794243) (lf 16040911055)) (node (node (lf 918820095555379332) (lf 548899) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030833297) (lf 6107619411) (lf 17249034479)) (node (node (lf 153933305790484) (lf 16644489270) (lf 153933305790484) (lf 153933305790484)) (lf 68723570860085) (lf 16980353181) (lf 3293467)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 3342673))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 7674638256168252850312) (lf 1335403) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 47834326425623) (lf 17249018081)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 14967070935) (lf 3162411)) (node (lf 125906229436549) (lf 112713432342661) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 9740061023700435124228) (lf 123155772080156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702671) (lf 13893165199) (lf 1728691)) (node (node (lf 10182728842672787832836) (lf 125355600674856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12617949362) (lf 8255152219) (lf 3162371)) (node (node (lf 990895282651873420) (lf 15034024032) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738356244511) (lf 9445746397716005126304) (lf 3506487)) (node (lf 127005338443943) (lf 127007486189767) (lf 1941613) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 1044949476249747592) (lf 9298226494919463764140)) (node (node (lf 1155085) (lf 1925150) (lf 1155085) (lf 1155085)) (lf 91882494649641645491191824) (lf 114912724066449) (lf 1711436586065690684)) (node (node (lf 100615582834823) (lf 138550545711156) (lf 100615582834823) (lf 100615582834823)) (lf 8254906427) (lf 12839492372788972978204) (lf 3457297)) (node (node (lf 1008911880453062808) (lf 131956428636256) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3260743))) (node (node (node (lf 13221601413) (lf 138548129792016) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 5436448837) (lf 1974385)) (node (node (lf 113809185431687) (lf 1638435) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607889) (lf 1794259) (lf 17248805055)) (node (node (lf 88520954929289) (lf 13423345728) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311925) (lf 53332690034775) (lf 3408159)) (node (node (lf 55528088969221) (lf 2031851) (lf 55528088969221) (lf 55528088969221)) (lf 565315) (lf 128108608659657) (lf 3490135))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 5436465223) (lf 1007715)) (node (node (lf 1812111379) (lf 2031651) (lf 1812111379) (lf 1812111379)) (lf 6863008549520194945170) (lf 1540282755446259734) (lf 17248821441)) (node (node (lf 51129237069845) (lf 15301640259) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472885) (lf 53332690051153) (lf 3309867)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 132506789159081) (lf 3391845))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 16040452263) (lf 8781650092566125265038) (lf 2097401)) (node (node (lf 30238247673875) (lf 131952670539816) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 14967087323) (lf 3252619)) (node (node (lf 52231030431771) (lf 1925320) (lf 52231030431771) (lf 52231030431771)) (lf 34638576148511) (lf 15504023779) (lf 3277119)) (node (lf 100617059360903) (lf 127007083520135) (lf 68727060930637) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 8486322021408760414342) (lf 8486466157489704943750) (lf 139104396091621)) (node (node (lf 110510650499205) (lf 11274616862) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 53331750395921) (lf 8389615675)) (node (node (lf 30238247673863) (lf 12080144436) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 16846151899) (lf 3416479)) (node (node (lf 106113677893785) (lf 125358687682646) (lf 106113677893785) (lf 106113677893785)) (lf 12953575611) (lf 1603340847750594596) (lf 3440961))) (node (node (node (lf 2483101701) (lf 10939924496) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 86321394720901) (lf 11275624488) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607919) (lf 123709085524113) (lf 141304224522429)) (node (node (lf 819738705199775878) (lf 117659958689846) (lf 819738705199775878) (lf 819738705199775878)) (lf 16845889723) (lf 16980386013) (lf 3375385)) (node (node (lf 417827) (lf 131956697071716) (lf 417827) (lf 417827)) (lf 141300197744801) (lf 1612345298024710182) (lf 3244363))) (node (node (node (lf 2617319431) (lf 92369177608216) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 5167947789) (lf 1657386792661942320)) (node (node (lf 44533509398537) (lf 15033720928) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 14832787653) (lf 140753462083774)) (node (node (lf 87971199107208) (lf 12885778496) (lf 87971199107208) (lf 87971199107208)) (lf 68723570810925) (lf 52232909938719) (lf 3227943)) (node (node (lf 95119098552453) (lf 16913465468) (lf 95119098552453) (lf 95119098552453)) (lf 1630403) (lf 136904835915977) (lf 3211615))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 7449862223) (lf 679987)) (node (node (lf 15944596496403) (lf 100066832859176) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125476) (lf 122060220809366) (lf 141304224686273)) (node (node (lf 51131384569869) (lf 16107044931) (lf 51131384569869) (lf 51131384569869)) (lf 139100905971885) (lf 193520556818512) (lf 3424565)) (node (lf 56628540153895) (lf 1630279) (lf 893035) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 114912455614601) (lf 139104396091565)) (node (node (lf 92919001391241) (lf 1597470) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605737) (lf 132505178595529) (lf 16980598971)) (node (node (lf 47832446984211) (lf 123157382692916) (lf 47832446984211) (lf 47832446984211)) (lf 104465887019158) (lf 68725987057755) (lf 3490055)) (node (node (lf 123708011454621) (lf 131955757547606) (lf 123708011454621) (lf 123708011454621)) (lf 12819325111) (lf 130307766132933) (lf 3547567))) (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 1695939) (lf 16175194319)) (node (node (lf 112710479126669) (lf 12215148598) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833321) (lf 8265082710607389065360) (lf 1153060609606779068)) (node (node (lf 1253401) (lf 12214689846) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 139103322218653) (lf 3490073)) (node (node (lf 1466531) (lf 15772467302) (lf 1466531) (lf 1466531)) (lf 869299194305052832) (lf 1071984270166999238) (lf 3178833))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 15906513101) (lf 141303419347121)) (node (node (lf 7674566190327676371080) (lf 15436374118) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959873587) (lf 14765670596) (lf 17249050849)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187741) (lf 123710025162959) (lf 3457321)) (node (lf 125905424130181) (lf 1459208065340948484) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 14027448463) (lf 2056371)) (node (node (lf 29139004497941) (lf 13423149096) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 1794139) (lf 141303956119745)) (node (node (lf 121508719763613) (lf 16912449603) (lf 121508719763613) (lf 121508719763613)) (lf 9298010295745849426076) (lf 1153045214564942032) (lf 3359031)) (node (lf 88859811120685952352403462) (lf 12027664488512300269574) (lf 1958123) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 936859236700815496) (lf 9298240007368016167116)) (node (node (lf 6198790635083801870468) (lf 15301640222) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446953) (lf 132505178595473) (lf 68727731888189)) (node (node (lf 47832446984199) (lf 15772057652) (lf 47832446984199) (lf 47832446984199)) (lf 4228358203) (lf 53332555702301) (lf 3178765)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 1441187619047702576) (lf 1062977070778040484) (lf 3342661))) (node (node (node (lf 11074084997) (lf 125353990062096) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1925339) (lf 16040911023)) (node (node (lf 918828892453732493) (lf 1597475) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751733905) (lf 5839151123) (lf 17249034463)) (node (node (lf 1261021641035644936) (lf 138550679928886) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860061) (lf 139103053652125) (lf 3490077)) (node (node (lf 55528357437477) (lf 16107044971) (lf 55528357437477) (lf 55528357437477)) (lf 1153027620231053472) (lf 1071983720075411622) (lf 3359063))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 15906480269) (lf 9445818464107209818288)) (node (node (lf 7674638256168252833928) (lf 1925283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 1540282755446358086) (lf 17249018049)) (node (node (lf 119859250954395) (lf 14362894422) (lf 119859250954395) (lf 119859250954395)) (lf 139100906021021) (lf 14967038159) (lf 3195179)) (node (lf 6641602578041397330052) (lf 15369576645) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 125354795368476) (lf 84122371432583) (lf 84122371432583)) (lf 16040468655) (lf 16040845519) (lf 137454121795762)) (node (node (lf 10182836931262867980292) (lf 126455112319016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148162724) (lf 6376087579) (lf 3187075)) (node (node (lf 990895282853224588) (lf 15302459492) (lf 990895282853224588) (lf 990895282853224588)) (lf 35738356211759) (lf 1153045214564843680) (lf 3522871)) (node (lf 100616656707719) (lf 113812943986823) (lf 68727060930661) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 1044949476249731208) (lf 1957999)) (node (node (lf 15944059559941) (lf 16107044894) (lf 15944059559941) (lf 15944059559941)) (lf 106114751783081) (lf 132506252353741) (lf 1711436586065559612)) (node (node (lf 118207768879239) (lf 105565330604086) (lf 118207768879239) (lf 118207768879239)) (lf 8254873627) (lf 15101305051) (lf 3522833)) (node (node (lf 1008911880453062800) (lf 16644833376) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 175926223028272) (lf 1892455) (lf 3293511))) (node (node (node (lf 13221798021) (lf 85772107743256) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 6241787981) (lf 62129722499121)) (node (node (lf 113811198713999) (lf 1638563) (lf 113811198713999) (lf 113811198713999)) (lf 7084346957107568115856) (lf 1728659) (lf 16846282975)) (node (node (lf 87971199107208) (lf 117660629778496) (lf 87971199107208) (lf 87971199107208)) (lf 35738221912093) (lf 53332690034719) (lf 3490079)) (node (node (lf 55528894341157) (lf 16912449643) (lf 55528894341157) (lf 55528894341157)) (lf 581699) (lf 128108608659625) (lf 3539287))) (node (node (node (lf 11208417415) (lf 16644243480) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 6376005711) (lf 1007699)) (node (node (lf 10403111059) (lf 2031779) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 12617996332616565440534) (lf 141304224751857)) (node (node (lf 51131384569883) (lf 15302418532) (lf 51131384569883) (lf 51131384569883)) (lf 106115557073053) (lf 1585320401457348688) (lf 3326251)) (node (lf 1368103) (lf 13758931077) (lf 136904835670185) (lf 3424613))) (node (node (node (lf 110511187370119) (lf 16644276252) (lf 110511187370119) (lf 110511187370119)) (lf 12819226767) (lf 1712209) (lf 2040040)) (node (node (lf 47830433718291) (lf 16644374568) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 14832853203) (lf 3260675)) (node (node (lf 10551960965571011592206) (lf 16107765872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 34638307647519) (lf 8634112179769926238370) (lf 3309887)) (node (lf 127005875364007) (lf 127008023109831) (lf 68727060930605) (lf 3457393))))) (node (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (lf 8486322024707295297670) (lf 128106595147973) (lf 132507057823949)) (node (node (lf 92919001325701) (lf 12214255646) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622121) (lf 62128917192721) (lf 8255135803)) (node (node (lf 47830433718279) (lf 13087703092) (lf 47830433718279) (lf 47830433718279)) (lf 11437260579116744491030) (lf 14967070875) (lf 3514795)) (node (node (lf 123705863938201) (lf 126458199326806) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372719) (lf 13134568224772871192612) (lf 3473729))) (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (lf 1044928033423917192) (lf 1679555) (lf 16175194343)) (node (node (lf 95117487743109) (lf 12080021539) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849681) (lf 132505178546321) (lf 139104127525053)) (node (node (lf 963853893275631750) (lf 123157516910646) (lf 963853893275631750) (lf 963853893275631750)) (lf 9224227824150620029082) (lf 15101304989) (lf 3408153)) (node (node (lf 811043) (lf 16644866148) (lf 811043) (lf 811043)) (lf 106115557105825) (lf 13208364209366475784230) (lf 3260747))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 7315496973) (lf 1657386792527724592)) (node (node (lf 10035389090457605734408) (lf 15301640227) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3691421747) (lf 14765670596) (lf 137454927200446)) (node (node (lf 10738671752) (lf 15772155968) (lf 10738671752) (lf 10738671752)) (lf 68723570810909) (lf 12913148743045081579550) (lf 3375401)) (node (lf 125905692598437) (lf 1728707) (lf 136904835915945) (lf 3293535))) (node (node (node (lf 13745036271623) (lf 92369446043676) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 14027448519) (lf 1666398938913718322)) (node (node (lf 29138736029715) (lf 105564391079976) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 118211594469526) (lf 141304224555201)) (node (node (lf 10478164998020038606868) (lf 16107724912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139100905971869) (lf 193520556802128) (lf 3473717)) (node (lf 56627600613383) (lf 56630687948871) (lf 909419) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 128106595147913) (lf 132507057627309)) (node (node (lf 110511187435657) (lf 1638430) (lf 110511187435657) (lf 110511187435657)) (lf 62125695672361) (lf 114912858284177) (lf 2056411)) (node (node (lf 30238650327047) (lf 125356405981236) (lf 30238650327047) (lf 30238650327047)) (lf 100617260679318) (lf 53332555816989) (lf 3178761)) (node (node (lf 106113677861009) (lf 16644751446) (lf 106113677861009) (lf 106113677861009)) (lf 12819292335) (lf 130307766132901) (lf 3178821))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 1794255) (lf 16175194287)) (node (node (lf 112711552868493) (lf 12885426211) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766673) (lf 8855446076609906966672) (lf 1139548160517701820)) (node (node (lf 1261021641035644936) (lf 15772074038) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311931) (lf 16980353229) (lf 3522841)) (node (node (lf 1859747) (lf 131956831289446) (lf 1859747) (lf 1859747)) (lf 1153027620231151792) (lf 1071984270166999206) (lf 3211601))) (node (node (node (lf 79187223900077411688054791) (lf 13423018008) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12685025453) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 7674638247921714299016) (lf 876579) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 1802436) (lf 17249050817)) (node (node (lf 50029859659795) (lf 1638467) (lf 50029859659795) (lf 50029859659795)) (lf 139101174472891) (lf 15101321431) (lf 3506473)) (node (lf 125906229502117) (lf 13758963909) (lf 132506789388457) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 14966972615) (lf 1859795)) (node (node (lf 29138736029701) (lf 117659019165736) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995749) (lf 6376104027) (lf 141303419248833)) (node (node (lf 846764701413228684) (lf 16913031292) (lf 846764701413228684) (lf 846764701413228684)) (lf 1564735) (lf 1013431976714698912) (lf 3408183)) (node (lf 100617059377319) (lf 12027736546106338197510) (lf 1925347) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 8560226109437932765320) (lf 8855504637150434525356)) (node (node (lf 7379382255801213173892) (lf 15435874334) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695639569) (lf 123709085556937) (lf 68726792364093)) (node (node (lf 100615582834835) (lf 131953475846196) (lf 100615582834835) (lf 100615582834835)) (lf 8254890043) (lf 68725987057693) (lf 3293453)) (node (node (lf 864779649611399312) (lf 15033262176) (lf 864779649611399312) (lf 864779649611399312)) (lf 1441187619047702576) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 918828892453707908) (lf 1335363) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607913) (lf 6107586579) (lf 17248936159)) (node (node (lf 153933305790472) (lf 12885450816) (lf 153933305790472) (lf 153933305790472)) (lf 35738221977645) (lf 9298167940976811278492) (lf 3522845)) (node (node (lf 29139809902597) (lf 16108052592) (lf 29139809902597) (lf 29139809902597)) (lf 1153027620096835744) (lf 132506789404901) (lf 3408215))) (node (node (node (lf 13355786375) (lf 10201423896) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 8707854109071898083468) (lf 9445818464106941382832)) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 1540282755446358038) (lf 17248952545)) (node (node (lf 119859250946194) (lf 15033172035) (lf 119859250946194) (lf 119859250946194)) (lf 106115557138605) (lf 1008928926708973774) (lf 3244331)) (node (lf 8412490009117514285188) (lf 13490495621) (lf 136905372803273) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 14966972559) (lf 17181909224)) (node (node (lf 1237015) (lf 11275165736) (lf 1237015) (lf 1237015)) (lf 103366241173668) (lf 8255135771) (lf 3195139)) (node (node (lf 34636696870935) (lf 15436677222) (lf 34636696870935) (lf 34636696870935)) (lf 35738356211743) (lf 1153045214430625952) (lf 3522875)) (node (lf 127005875314855) (lf 127008023060679) (lf 62129722662989) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 745549) (lf 62129856897103)) (node (node (lf 24740957921293) (lf 2031646) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 123709085556881) (lf 14020088513050138345532)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665754) (lf 16980353243) (lf 3178773)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 175926223011888) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 882795696314450053) (lf 10200793112) (lf 882795696314450053) (lf 882795696314450053)) (lf 1417261) (lf 7315529805) (lf 1657386792662171728)) (node (node (lf 113259362508934) (lf 14362001443) (lf 113259362508934) (lf 113259362508934)) (lf 8855301943827497320616) (lf 14698602707) (lf 140754267521246)) (node (node (lf 87971199107208) (lf 123158187999296) (lf 87971199107208) (lf 87971199107208)) (lf 68723839311917) (lf 53332690001999) (lf 3227941)) (node (node (lf 55528894275589) (lf 16913358972) (lf 55528894275589) (lf 55528894275589)) (lf 680003) (lf 136905372803303) (lf 3359067))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 7449747535) (lf 1007667)) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (lf 33538661834773) (lf 122609976631447) (lf 141304224751841)) (node (node (lf 33537050976269) (lf 15435874371) (lf 33537050976269) (lf 33537050976269)) (lf 139101174472877) (lf 1585320401457348688) (lf 3178801)) (node (lf 30239724216359) (lf 125907840311429) (lf 9150666052579048063144) (lf 3457381))) (node (node (node (lf 110512261111943) (lf 138548935098396) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 62128917192783) (lf 17181909224)) (node (node (lf 17044108140551) (lf 138549740404776) (lf 17044108140551) (lf 17044108140551)) (lf 1396149973036711974) (lf 16846135515) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 2031816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 11732417495893935505438) (lf 1876069) (lf 3350935)) (node (lf 127005875298439) (lf 127008023044231) (lf 68726792429645) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 110514274869385) (lf 132507057823917)) (node (node (lf 110511187370117) (lf 12885426206) (lf 110511187370117) (lf 110511187370117)) (lf 62125695688745) (lf 12396716465226540220432) (lf 2072827)) (node (node (lf 47832447000599) (lf 13423247412) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 106113677893777) (lf 14362173526) (lf 106113677893777) (lf 106113677893777)) (lf 12953575607) (lf 1603336999258325028) (lf 3506497))) (node (node (node (lf 1409392645) (lf 98965710602256) (lf 1409392645) (lf 1409392645)) (lf 1044931881915957384) (lf 1794253) (lf 132507192058063)) (node (node (lf 112709673787525) (lf 12080930868) (lf 112709673787525) (lf 112709673787525)) (lf 106114751766697) (lf 132506252353681) (lf 1153060609606910172)) (node (node (lf 963870386017198226) (lf 125356540198966) (lf 963870386017198226) (lf 963870386017198226)) (lf 1548349) (lf 139103322218701) (lf 3424537)) (node (node (lf 1351843) (lf 138553766936676) (lf 1351843) (lf 1351843)) (lf 141300197728433) (lf 131407277777063) (lf 3293515))) (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 14027432133) (lf 141303419363565)) (node (node (lf 97317584773257) (lf 15302156388) (lf 97317584773257) (lf 97317584773257)) (lf 3959857203) (lf 1802450) (lf 17249050873)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 68723570745373) (lf 123710025195735) (lf 3408169)) (node (lf 99517145063557) (lf 1859779) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 98966515908636) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 14966989007) (lf 2056419)) (node (node (lf 29139004465171) (lf 11274838056) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 122060220711062) (lf 141303956250849)) (node (node (lf 10478164998020038606860) (lf 2031683) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100905906333) (lf 141302345474257) (lf 3506485)) (node (lf 56628540203047) (lf 56630151012359) (lf 1007723) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 128106595131529) (lf 139104127590605)) (node (node (lf 110512261177481) (lf 14362001438) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 132506252353743) (lf 2056379)) (node (node (lf 47830836371463) (lf 126455917625396) (lf 47830836371463) (lf 47830836371463)) (lf 104465886920854) (lf 68725718605853) (lf 3211529)) (node (node (lf 123705863905425) (lf 138552827412566) (lf 123705863905425) (lf 123705863905425)) (lf 864796144299327662) (lf 128108474179749) (lf 3227973))) (node (node (node (lf 4630814725) (lf 13422952464) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 1925327) (lf 132507191861423)) (node (node (lf 95118293049477) (lf 12886237248) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607917) (lf 1728595) (lf 1153060608667254972)) (node (node (lf 1261021641035644936) (lf 131953610063926) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33539064504349) (lf 14832738461) (lf 3277083)) (node (node (lf 1351717) (lf 16644882534) (lf 1351717) (lf 1351717)) (lf 1153027620231151776) (lf 1044962122311188646) (lf 3244369))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 7674638256168252850316) (lf 1925155) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405043) (lf 1761367) (lf 17249018097)) (node (node (lf 10404369013426501148690) (lf 1638595) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399665309) (lf 15101321423) (lf 3522857)) (node (lf 125905692565637) (lf 125907840344261) (lf 136904835899593) (lf 3473761))) (node (node (node (lf 9739988966106397196292) (lf 13423050780) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819243183) (lf 16040714439) (lf 1859763)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173668) (lf 6241869907) (lf 9482761497348356702400)) (node (node (lf 990895282853224602) (lf 14362935382) (lf 990895282853224602) (lf 990895282853224602)) (lf 35738356244535) (lf 1153045214564941984) (lf 3473719)) (node (lf 96218610196615) (lf 118211393167559) (lf 2056427) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 1044945627757707400) (lf 9298240007368015970476)) (node (node (lf 7379454313395251101828) (lf 876574) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446929) (lf 132505178579145) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 16644472884) (lf 118207768879251) (lf 118207768879251)) (lf 4228341787) (lf 68725718491165) (lf 3326221)) (node (node (lf 1008894837687255184) (lf 15772418144) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 175926223028284) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 11074117765) (lf 16644177936) (lf 11074117765) (lf 11074117765)) (lf 1433763) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 43432789794823) (lf 1597603) (lf 43432789794823) (lf 43432789794823)) (lf 132503030800529) (lf 1761491) (lf 17248936127)) (node (node (lf 153933305774088) (lf 13087801408) (lf 153933305774088) (lf 153933305774088)) (lf 35738221977629) (lf 1826911) (lf 3359007)) (node (node (lf 55528894308389) (lf 2031723) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 136904835916005) (lf 3473751))) (node (node (node (lf 10134610055) (lf 15771828248) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 1695823) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 16107462768) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 1540278906820018198) (lf 17248952513)) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 1843297) (lf 3260715)) (node (lf 8412526037914533249156) (lf 125907571875973) (lf 136905372803241) (lf 3375461))) (node (node (node (lf 110510650499207) (lf 10469859356) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 16040714383) (lf 17181909224)) (node (node (lf 17044108140563) (lf 15771959336) (lf 17044108140563) (lf 17044108140563)) (lf 12617949348) (lf 104576584825608357357961242) (lf 3227907)) (node (node (lf 52228882915351) (lf 1638507) (lf 52228882915351) (lf 52228882915351)) (lf 35738356146207) (lf 6913040483) (lf 3211583)) (node (lf 127004935774343) (lf 118210990497927) (lf 62129722662957) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (lf 792726454291169416) (lf 745551) (lf 62129856897071)) (node (node (lf 42333143965709) (lf 16912449566) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849705) (lf 132505178579089) (lf 1711436585126035516)) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 14832853149) (lf 3277077)) (node (node (lf 303139) (lf 126459138850916) (lf 303139) (lf 303139)) (lf 106115691421857) (lf 1612349146651181126) (lf 3162443))) (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 5436448781) (lf 1657386792662171696)) (node (node (lf 113261375774854) (lf 14362632278) (lf 113261375774854) (lf 113261375774854)) (lf 8855234388183685070992) (lf 14430134419) (lf 140754267521214)) (node (node (lf 10738671766) (lf 125357211287616) (lf 10738671766) (lf 10738671766)) (lf 68723839311901) (lf 53332690001951) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 16644964464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 811075) (lf 132506789404873) (lf 3490139))) (node (node (node (lf 13356032135) (lf 10469228572) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 6375989319) (lf 811091)) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (lf 29140480991253) (lf 122609976533143) (lf 141304224751809)) (node (node (lf 51129237020685) (lf 15436636262) (lf 51129237020685) (lf 51129237020685)) (lf 139101174472861) (lf 193520556818524) (lf 3375413)) (node (lf 56628003282983) (lf 15369543813) (lf 8855486620552901755048) (lf 3506533))) (node (node (node (lf 84122371432581) (lf 286750) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 53331750412305) (lf 2056315)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036711958) (lf 14832853147) (lf 3326211)) (node (node (lf 10551960982613777367054) (lf 16913072252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 11732412989545260630046) (lf 59930162274341) (lf 3375425)) (node (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 68726792429613) (lf 3506545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x134a4e2c375072d 0x21ea4e3c3e50a7a 0xc9c19b86ad0a62 0x1c9c40687cc9393) (w 0x272e167830a8f9b 0x27361c183890475 0x1fdc3ecc8170fb1 0x1c243d984d8939f)) (q (w 0x274e09a89d18e46 0x14fc26c49d58a7e 0x27661ab82f093af 0x1eca4edc55309c1) (w 0x20843b549dd9042 0xbfc4f0c72313bf 0x20524f1c2c50262 0x279e3e589e5902e))) (q (q (w 0x27ae2af89e98d2e 0x1a4f6c5fd0a22 0x16b24f7c06700d6 0x19a435e49f18cde) (w 0x27d625c84c693e7 0x27de26a89dd0e45 0x131a4fcc66309a9 0x27f635389fb8cd2)) (q (w 0x27fe08882c505fd 0x19a4500c3d50991 0x281607582e49407 0x275a503c663066e) (w 0x15dc2cf49d78202 0x1a1c36686aa9413 0x283640b87809417 0x283e36986c71295)))) (q (q (q (w 0x1aaa508c8110f41 0xd645054a138d0e 0x285e41087c8942b 0x200e38488030cc9) (w 0x19d250cc5c30cf5 0x20343b14a1b8d8e 0x270c36689488ec7 0x1ff43db4a1d941e)) (q (w 0x277c3af4a1f8fd2 0x288e2ed867c9443 0x213442885cf10b5 0x289e2e98590944b) (w 0x134c3d9ca170f65 0x1f463e987d0942f 0x28ae2b18a298f0e 0x53a516ca0d0ec1))) (q (q (w 0x158218dc4f50636 0xfd427244f58f96 0x28c61e684c4945f 0x284a519c6870d51) (w 0x277c3bf4a358d96 0x28e62ea867c946f 0x133251dc2a70475 0x1dac17e4a3d879a)) (q (w 0x29062508574947f 0xe6a521c5db0cf5 0x1c143994a45946e 0x1cce3e485628e0b) (w 0x10843ac87c70f4d 0xb4c1784a47845a 0x292e1fb801a9493 0x1d6e11687010eb5))))) (q (q (q (q (w 0xc2a526c4b7098d 0x19842c34a4f85ae 0x294e1b286aa94a3 0x131a52ac36d0735) (w 0xb3c1784a578a62 0x296e514839a94b3 0x297620b84470831 0x1d8252fc24b0475)) (q (w 0x25a400d4a61902e 0x1f4c3b3496991b6 0xf3429784cc94c7 0x299e0f6830e94cb) (w 0xe72534c38b0475 0xf0c5254a6b945a 0x69c0d482249497 0x29be2f886ae94db))) (q (q (w 0x1f5c3f1c8210fc5 0x29ce338830c94e3 0x28d23acc7590459 0x113c3264a758a46) (w 0x13040a8850694ef 0xa9c0e0822882a3 0x16c14d82268a0f 0x37416881290476)) (q (w 0x6a283c50714da 0x5a2445c8811116 0xc344554a798a2a 0x89a53dc1a90356) (w 0xe5a53ec5d9056a 0x1dac1804a7f946e 0x1d8c40c476b8e12 0xd1434d82e50ec7)))) (q (q (q (w 0x2062540c0eb0a2a 0x1d8c34d4a83901a 0xbaa542c2eb0ec7 0x29ae0db829314d6) (w 0x138a543c4fd0ce5 0x283440a4a89896e 0x1d1a545c397141b 0xb8c1078761102e)) (q (w 0x1e0a546c1b70526 0x1652547c749101a 0x1d8c1714a9187a6 0x2a4e29f883c8ec7) (w 0x1af254ac3751079 0x202c37b4a978d0e 0x185a54cc0070eaa 0x2a6e2c8859504ae))) (q (q (w 0x185c12882570451 0x2a7e1b1823a953b 0x1fe43a4c80d0e91 0xd461a88a9e9543) (w 0x17e428889e90ab5 0x1c0c40a869a93d3 0x2a8e4f3869a953f 0xb8a552c3df1535)) (q (w 0x19642c14aa7858a 0x2aae16782f29553 0xbf2556c60f0b21 0xd9c11d4aaf858a) (w 0x6dc2c34ab186a6 0x1bfe38086fe9567 0x19ca380c2d301c1 0x1f4c3dc4ab585aa)))))) (q (q (q (q (q (w 0x83a55bc7710f73 0xb5411d4ab9836e 0x2af64f385649577 0x157a55fc381075d) (w 0x17cc4974a17942e 0x2a2c34d4ac1924e 0x28b651683969517 0x183421a4ac385ca)) (q (w 0xf0c32a864f08ca 0x2b16551855e8c1b 0x2b1e32a82510c99 0x1862564c7b30abd) (w 0x8ea565c64d158e 0x283434c4acd8d1e 0x2b4619c839d159f 0x1364569cab70601))) (q (q (w 0x275256ac107058a 0x1c1c39649d58202 0xa4c2f98ad08e5b 0x2b66242856295af) (w 0x2b6e37c86f7000d 0x4da384c709147d 0x9b41d64a3f8e4a 0x112c30c4add84ea)) (q (w 0x25ea56fc64f0caa 0x4d2570c9730be6 0x1d6c3f94ae380da 0x2b9e19e832d15cb) (w 0x6a40fd8abb0615 0x2bae16782ee95d3 0x1dca3a7c7070e9d 0x1c1c3b447738e0e)))) (q (q (q (w 0x2a6654c822c95db 0x8b2577c1cd15d5 0xdb436247558eaa 0x2bce32d869695e3) (w 0x108257ac6590b01 0xd2411d47a38f46 0xd841a7823a95ef 0x2bee506869e95f3)) (q (w 0x1f3c3fdc7fd0ff5 0x2bfe2b2864515fb 0x2c0636386cf1381 0x2c0e3b088170e49) (w 0x1d1a582c2931571 0x1c1c4004b078fb2 0xbc2383c7890c8a 0x12144174b0984a6))) (q (q (w 0x1be437b89ee9617 0x1be630885928def 0x1a4f7c9e10269 0xe72378c6f30de2) (w 0x1ff43a546f38f02 0x135a586c7290e97 0x17bc5664b0f95a6 0x2c460818134959b)) (q (w 0x1e0c393c80d0e4d 0xe6c58ac1311627 0x2c661ba8302962f 0xc0258dc6870d7d) (w 0x14242634b1d858a 0x2c862d4867a963f 0x135a591c3df0b29 0x2c4c09a4b258cc6))))) (q (q (q (q (w 0x4da593c39d1627 0x29fc5574b2981da 0x2cb632e869a9657 0x1d8440a8b2f85ca) (w 0x9dc05f47038e06 0x1d8619c8b2a84ef 0x20563958a6305c9 0x298e26c87b30ac5)) (q (w 0x1332595c1011119 0xb5c3394b3187be 0x1d9c5974b338976 0x28a42b24b2f903a) (w 0xdd45574b358736 0x28b651682e2966f 0x1a5a59cc3451589 0xd0c34c4b3b8be6))) (q (q (w 0x28443e14b3d8bf6 0x5123e1c5450842 0xa5c1cc4a118122 0x2d06148839c967f) (w 0x2bda5a1c34510d5 0x94c1b44af786aa 0x288651082e4968b 0x2d1e1cd8a370605)) (q (w 0x2d262ca844f0b25 0x8525a5c3c90999 0x1d3c1074aa19542 0x2c5658a839c969b) (w 0xe725a7c4b70991 0x19842c14b51867e 0x1f6c5aac2e716a7 0x20643c5880d0ed2)))) (q (q (q (w 0x112c3274769903e 0x4c0924b578caa 0x197c2cf4b59802e 0xebc1508af696b7) (w 0x52c5234b5d8766 0x1bac33c41498292 0x2d86373867696bf 0x240924b638b7a)) (q (w 0xb3c0934b658016 0x75412982f105a6 0x49e5b28b5903ae 0xebc139824d057d) (w 0x2a0c3ed42bf8766 0x2d662a584e09507 0x2d9e08f84bf09c9 0x25a25b4c4b709c9))) (q (q (w 0x2db602d8b6b823e 0x2dbe1da824b05ed 0x8ea5b8c06d105d 0x19ea1a5c34b06b6) (w 0x4044434b738b9e 0x17402f830c96eb 0x2de632f85a296ef 0x1fe25bdc5790b59)) (q (w 0x16843f3863f101a 0x1fe602981428fcf 0x2df60a2803305e5 0xd2a5bfc2a30765) (w 0x2e061d983b5070a 0xa8c11d834b157d 0x15d255fcb81055e 0x149e2938b83892a))))))) (q (q (q (q (q (q (w 0x1fa23edc80d0fb5 0x123c2b947e98ffa 0x2e160438144901b 0xc325c3c5f30d31) (w 0x1f725c4c4e50b52 0xd426447dd8ffa 0x2e362db867a9717 0x2d125c7c5bd0cf9)) (q (w 0x2d1617982f1063e 0xe041c282af0475 0xc225c8c3af076a 0x2de426b4b9383f6) (w 0x2e561f185a296f3 0xc225cbc3810475 0x16c3fc4b99870e 0xc1c02d81fe8ff3))) (q (q (w 0x180c3544b9b84ea 0x297e1378a5e973b 0xbba5cfc0550b5d 0x19bc1794ba18cde) (w 0x2e9613986be9747 0x2e9e2e584a10ca9 0x52237fc6ff000d 0x2760b28169013a)) (q (w 0xc325d4c2a315ed 0xe1457b4bab83fa 0x226a5d6c3b50766 0x29a25d7c92f0222) (w 0x8e41b44a69871a 0x2ece0e882f29763 0x1afc5dac2790611 0xc325dbc687071a)))) (q (q (q (w 0x9d616789cb04ea 0xbca5dcc5770b41 0x240944b099612 0xa4441a4bbb8016) (w 0x15a40a24bbd8526 0x1e263c58788977f 0x272a5e0ca691395 0x2edc1a84bc3870e)) (q (w 0x2b3435f4bb7859e 0x13241e981d4978b 0x16c1844bc785e6 0x69c0d582f29793) (w 0x2f3629184c69797 0x2f3e1ae834d0475 0xdae117823906d5 0xe625e8c5790b55))) (q (q (w 0x251a5e9c5f315f6 0x2f5e4158bd5852a 0x2f66499833f10d1 0x1b0c360862d1599) (w 0x25fc19f886e97b7 0x2f7e1b686c097bb 0x2ea65d68ba91721 0x2eb61aa82af0769)) (q (w 0x2f8616782d30251 0x2f8e01b825503a9 0x2e6a02cc05904ed 0x69c5f142778352) (w 0x80e0d482029737 0x100a16cc1ab05b1 0x17ac31b44038786 0x10061e184008c6f))))) (q (q (q (q (w 0xffa2bdc3c70af5 0xf041f043ff8786 0x7fe0d481fe87c3 0x802102c1a90409) (w 0x17a430942018352 0x18562f486148c27 0x186230bc5e90c2d 0x69c0ea46198bd2)) (q (w 0x74e0d381d283ab 0x7620ebc1a703ad 0x69c52f41d9834e 0x1b9e3738a3894bf) (w 0x7aa300c5e30c01 0xeec1f541eb8342 0xfb61dd83ec87d7 0xf2a310c5e50c41))) (q (q (w 0x179431143cb8772 0x6fe0cf81be8c47 0x183251cc1111631 0x17a454e4235846a) (w 0x2a7628a8b388c1b 0x1a37ec6fd000d 0x1bec00346f58dea 0x136385804c800f)) (q (w 0x8b237dc7510459 0x1d5c116470b8ea6 0xc763ba831c845b 0x10823a8c79f0841) (w 0x1e9421047538f42 0x1dd63d384208eaf 0x13da210c7a90841 0x1efc27b479f8f7a)))) (q (q (q (w 0x1e86402866489ef 0x19923d2c8090cc9 0x208439b4665900e 0x1e7e410879e8e6f) (w 0x1c623d0c8170f41 0x1f4c39547198ffa 0x1cee3e9873a8e57 0x13da026c7d30099)) (q (w 0x1e2c39a44f78fa6 0x1c6e3c5871a8e6b 0x1bea18ec78b0639 0x203c3a846fb901e) (w 0x1bd640886f48ea3 0x1d4a385c8110e15 0x202c39e47539022 0x1d0e40587428e7b))) (q (q (w 0x1e5a3c5c80b0f1d 0x1fc43cc478f9016 0x1e3f880068f2f 0x1d5a116c7f10459) (w 0x1f1c38a47578fe2 0x1cc63e387308e2b 0x1e6a3c8c7c70f21 0x1f1c3e247998f8e)) (q (w 0x1bf63e386fc8f37 0x1d023bac7c70ee9 0x1df438847418efa 0x1c863be87208e23) (w 0x6a38bc77d0e2d 0xf1400d442b8856 0xf061e0801a878b 0x6a3bec8b30035)))))) (q (q (q (q (q (w 0xf0c00d43b7876e 0xf1e1e3801a8787 0x6a212c4250035 0x23a400d44318862) (w 0x1ea64ad801a8f4f 0x6a3dec94f0035 0x25b400d47bf926e 0x1f1e4b2801a8f8b)) (q (w 0x6a3e9c9530035 0x257c00d47f1923e 0x20164ab801a8ffb 0x6a403c9050035) (w 0x6421a401b905a 0x202645b84348033 0x10d2007c00f0869 0x234c4044015802a))) (q (q (w 0x15ee0d6857a886b 0xeda3bec19d0ef9 0x6b41e343b7916a 0x1e9e45187a6878f) (w 0x1ef23d4c8c70f51 0x22bc3df47bd9176 0x1f1646f87c48f7f 0x1f4a3e3c8d70f8d)) (q (w 0x22ac3f847d3917e 0x1ff646587fc8fe3 0x201a402c8c31009 0x208c00d4807914e) (w 0x2026574830e8037 0x2d52283c2cf0a0d 0x3c1e2480b836e 0x27cc315880f802a)))) (q (q (q (w 0x17c42cb48118976 0x1324284866d0d3e 0x28dc1c94817899a 0x1622410c37513fe) (w 0x29441714823836e 0x153c407482d836e 0x12e42f486091022 0x148c26389fd0976)) (q (w 0x172c1e9841a901f 0xcc0ea48118942 0x20b2459c2f31612 0x25a2416ca610fb2) (w 0x26e400780150032 0x234e3ec8582916f 0x2b5c1ce86590f02 0xf02474c1b70be6))) (q (q (w 0x25a2482c119022a 0xb8a48fc119022a 0x206457687db16a6 0x6dc2f98699103e) (w 0xdd408882fe926f 0x254e0fa85ae929f 0x255e2a4854f0029 0x18544adc25b0d55)) (q (w 0x1334227866912bf 0x148c4b2c9fd098e 0x2c241b482f092db 0xbca528c66b0d1e) (w 0x2ba60e48ad785a6 0x132259cca690615 0x9f41c74b558792 0x2f8e3438a970d82))))) (q (q (q (q (w 0x105a5f2c2c5129d 0x45408c89050786 0x2fa60e382f297cf 0xcfc4334beb859e) (w 0x257c3534bed8672 0x2fbe25d83c092bf 0x24825f8c4cd098e 0x257a5f9c88d06ea)) (q (w 0x1a1c5fac4c5089e 0x20825fbc52313fa 0x4544034821866e 0x7d42d64bf98232) (w 0x1f742c14bfb8c4a 0xb8c5fec6590eca 0x2ffe2f981b7126e 0xeca600c0ff1139))) (q (q (w 0xab45cb4c038712 0x2e5e1da83af0542 0xa84602c3850765 0x23a2603cb97179e) (w 0x2ffa474c2930672 0xe7249bc9370cba 0x1e341e54bff864e 0x160c2c087510372)) (q (w 0x1964340851108fa 0x1fec5c3869f0c8a 0x1e043c287d913ca 0x302614985f3073a) (w 0x302e17b8b9b02e5 0x27942c186590d2d 0x120457f4c0d8fb2 0x95c30a4c0f8bea)))) (q (q (q (w 0x2a62609c4511823 0x1b0260ac1df03ca 0x19ac1784c178d0e 0xb441784c198d56) (w 0xab4150823a9837 0x307607c8ada855b 0x307e23e84810841 0x2ee2610c0e9026d)) (q (w 0xbec10a4c2383c6 0xa4c1ce42fb826a 0x178c2f2863e984b 0x6840cf820e984f) (w 0x20c03b89689853 0x1d3c39682fa9857 0x1dd43f7860085f7 0x1ac03386fe8c03))) (q (q (w 0xb2c07c82fe8fdf 0x7840ee875b0dfe 0x85c10a81b90366 0x30be16682fe985b) (w 0x1fbc6164c3181f2 0xe1c44247ef9862 0x30ce2288614985b 0xbfa61ac551116d)) (q (w 0x6bc17a4c378cc6 0x1c7e003871e9873 0x30c401580f30206 0xbec09b8135042e) (w 0x30c63a7872d0ee6 0x4c261dc0ff0269 0x1d5261ec0f901c6 0xdbc1b982fb0dee)))))))) (q (q (q (q (q (q (q (w 0x1e241ce833b0736 0x1cb461e874f1852 0x1bde0f185a285f7 0x1aaa61fc3f30825) (w 0xfbc4ed4c4188a2 0x114428e88b69887 0x31163438a330d56 0x131a623c52d1461)) (q (w 0x311c45b8c498a3a 0x25f4625c4b71886 0x1bf2627c98d189b 0x643df4c5181c6) (w 0xc02629c00f002a 0x20c0694c5583c2 0x1b3460b4c578146 0x316e240856498b3))) (q (q (w 0x67c0d285831189 0x30760818c1c98bb 0x25ac62fc5f30b01 0x31861dc83bf12b2) (w 0x178c2f386991375 0xc543ad8c1e98c7 0x1a7c34b85650d02 0xdf4116877898cb)) (q (w 0xdb41d84c678626 0x31ae2f3869698d3 0x18ec2b24c6598ca 0x1ac1e54c6598ca) (w 0x1a6a636c2170b12 0x31c61998c6f8d06 0x14bc45b8c4312f9 0x12dc43d8a4d0a3e)))) (q (q (q (w 0x59401380a098e7 0x1c5c3ad833302ce 0x227429d8149183e 0x207c23e84810e6a) (w 0x2364632855f0aca 0xa1c14a8967136e 0x40c4984333851a 0x38c07a8adb1786)) (q (w 0x6e43aa8137026a 0x27946068c71041a 0xccc3ea87cb0e5a 0x259c4db88d918e6) (w 0x270c4d285f3131a 0x25241468287189e 0x142452643338526 0x15dc5aa858098cb))) (q (q (w 0x31d625b83f5135e 0x263425b853709c1 0x22dc1e684c898ef 0x310c63cc4e10aa2) (w 0x2634632833298f7 0x147c29788b68667 0x31f625b84c71886 0x196430f81df0fcd)) (q (w 0x31d463b856098ff 0x1fdc3ff87d90fa2 0x31e263bc98d0c8a 0x1d6c63f89af07ea) (w 0x259c4db88d9183e 0xd1c63b84b71886 0x1a0418a8c7d10f6 0x17cc4c6869f0d2e))))) (q (q (q (q (w 0x2dae0908b6a862b 0x20643ed8c7518f5 0x263425b897d062a 0x313c4e189a50be6) (w 0xc564c68c650666 0x194a199c6cd1465 0x1bec3ae4c4f8c36 0x1d443d542998532)) (q (w 0x1bfc3c9475d890e 0xee40168c758796 0x31e63648a9698ef 0xe1c1d6835517b5) (w 0x98c17e4c7b8dae 0x31ae2f18c6a9903 0x31ba641c2410d3d 0x2bd434b4c85865a))) (q (q (w 0x32262fe8439190f 0x168a079c71f01e5 0x9845dc40498092 0x118c2cf426584ca) (w 0xd6452c446388be 0x11e02380488e3f 0x1952024c4390795 0x15dc2c04bb98c4a)) (q (w 0x32361ac8a329917 0x121a647c35915d5 0x146220fc41f083a 0x1d5c56d87c101c6) (w 0xfd42d54c918f46 0x132a649c6250b7e 0x90434c4c95896e 0x2bd434c4c978bfe)))) (q (q (q (w 0x326e01d83c09933 0x32761968371072d 0x325e2ff8aa9192d 0x84a588c0671621) (w 0x543d44c9f8056 0x320a650c00f0032 0x18943774c83848a 0x85a651c6c10d8a)) (q (w 0x28ba652c1b900d6 0x8241804ca7896e 0x1bf463682cd01f2 0x30a437d87590f1a) (w 0x1d2c10a4c6d994a 0x2c3410b4ca98e52 0x18942d84cab826e 0x326e0d38c9a995b))) (q (q (w 0x1ec2629c94518a5 0x10fc05084870e2e 0x1ec607f83008e2f 0x14d2657cc4318a5) (w 0x2a5a658c4c9089a 0x182c5194cb38c56 0x222a65bc363196b 0x32ba65cc0150032)) (q (w 0x32be25b851f0a5e 0x104a60dcc1b0475 0x1b245094cbb80ee 0x32fe00c83c2997b) (w 0x161a660c7cd0269 0xa2c3ac4cc38372 0x7ec2d64cc5850a 0xabc5ed46298c52)))))) (q (q (q (q (q (w 0x31ee36b838718f6 0x6400780150fa5 0xe141d64cc79312 0x332e632898c9993) (w 0x3272666cc7d12f9 0x291c3e18c85141a 0x3346666898c999f 0xc5c2a2879b1989)) (q (w 0x1cd41cb816702f2 0x10fc34f881f0f12 0xcfc22d841d0bfa 0x21ec63e898c82f3) (w 0x1f543c4839d067e 0xdfe3bc837e883b 0x1894274866d0b55 0x2daa2a2c5bf07ea))) (q (q (w 0x25f425b8a891402 0x1de64988537131a 0x19443cdc5bf12f9 0x1b142a888b7093e) (w 0x12dc339857b0c4a 0x17c42fe8a4708ae 0x1a7c33f868106da 0x259c4dc8ac5072e)) (q (w 0x1f543c48931059e 0xa1414888370506 0x157c3e589e5190a 0xa2c46c89b7134a) (w 0x334c19f8c7299a7 0x1de418a89bf131a 0x25f420e855e99a7 0x85220ec77919a6)))) (q (q (q (w 0x10723bcc39b151e 0x31ca20ec9491996 0x3a40b24c738a2a 0x1a0439886fd029e) (w 0x30f4642869b198a 0x1cd44f289c51622 0x1f543e587890e5a 0xb2c18e4c3d867e)) (q (w 0x1a6c385881f06de 0x121c34084f30f5a 0x159422d8179199e 0x31f443d833f187a) (w 0x259c4db88d912fa 0xa2c1428291131a 0x333461e887a82f3 0x31cc18a8178850b))) (q (q (w 0x26944c68949083a 0xc7663e887a82f3 0x259c4db87d505f6 0x1f0c0ee87b085f7) (w 0x197434085ff199e 0x2794644869b0d3e 0x1dfc3c089df0fb2 0xc72279c45b073a)) (q (w 0xbec2b284f3067e 0x259c4db88d912fa 0x26940bc898d18e6 0xa120bcc41d1292) (w 0x157c4b389b711b2 0xbec4be428598e6 0x5e4639855f050a 0x5e620e8949131a))))) (q (q (q (q (w 0x16ac13b86670d89 0xfd43128cad0a8a 0xb4c5848bc6850b 0x48427242fb9402) (w 0xf34209441d87ee 0x154402888b7092e 0x12dc62184e109ca 0xd4460d44f387ee)) (q (w 0x194c22486a68a8b 0x154c13788b70c12 0x18b454b86bf0aa2 0x1a1c3648cb70a8a) (w 0x15164e189b911b6 0x1eb63938783072d 0xc544df81790a89 0x27345ed4179931a))) (q (q (w 0x27345e245458dae 0x1f0e36b82af0546 0x22da5e2c35714b1 0x31ec4984bc78a5a) (w 0xa1260dc53711b6 0xdec14c42858b7e 0x17c46274c3d86f2 0x1f643f485831846)) (q (w 0x30f4181876d0ede 0x30f60f18577041a 0x18ac3468437116d 0xdec36186c1148e) (w 0x26dc46c836d06f2 0x19ac1774c4f92ce 0x308c0d7861b0d7a 0x1dbc3a587e9041e)))) (q (q (q (w 0x30f4627830318e7 0x227407f853b0a82 0x23640368837094a 0xd5411e8391136e) (w 0x26e429b8545055e 0x78c4df86d711b6 0x27be4f783029913 0x3fc29d8541189e)) (q (w 0x8f436b8c89113a 0x78c46d89b90a8a 0x81c29b8285135e 0x306e4c689bf1836) (w 0x1a5c627ca830b01 0x2692644c5fd0872 0x25f40bc83151836 0x125c45984129837))) (q (q (w 0x137c5b688b707a2 0x2f0c5cc85510aa6 0xf4646d82cf18f6 0x15dc61184610b45) (w 0xdec54c44df83c6 0x1ec418182cb059a 0x30f46398b6d81fe 0x19c0368837094a)) (q (w 0x259c4db88d900d6 0xabc1aa823d0722 0x236c4dc854503c6 0x30f607f89bf0dae) (w 0x1ec410982c31871 0x27ba61cc7730e9e 0x308c30d86c306da 0x3fc61e8c390fda))))))) (q (q (q (q (q (q (w 0x26e42a283550dae 0xa144d781e311b6 0xa1644e8207137e 0x30e62df862516ad) (w 0x6cc10782450b05 0x1dcc3a787d916da 0x19925b6c7ed0fca 0x1a04285814d09ee)) (q (w 0x1d4c4e182cd096a 0x194c3ca86090dea 0x168c26f861b07d6 0x26dc46c8b6d1846) (w 0x78c2bb843712ce 0xae461c89af029b 0x1ac033806d106e 0x30e227bc4970dae))) (q (q (w 0x199636b86250f86 0x53405b83e70099 0x85410982830372 0x137c3f687eb0e9e) (w 0x2b92026c1e301fe 0xb2c1bd86210366 0x1ec41818c230426 0x1ca44ef87e30e96)) (q (w 0x1340f180ff0e46 0x13dc33289af026a 0x227445b80ff092e 0x24c414285510aa6) (w 0x236c10386d707a2 0x26944dc89b711b2 0x5e418a89bf131a 0xfaa026cc1b12fa)))) (q (q (q (w 0x125c45b414d8f3a 0x1b3c33c41798916 0x132422683e0850b 0xf460058315898e) (w 0x48a1f3c68b0d51 0x138c270805d07a2 0x1b3c33a44f7896e 0x1e56142804c8c43)) (q (w 0x326a3f5c5bd0cf5 0x3c1f04b6d802a 0x30e636d86789837 0x131c264844d1835) (w 0x4ac17c84f6987b 0x1af433385aa89ef 0x31ee3b987ec98e7 0x2a2e28a833f1515))) (q (q (w 0xc0a665cacf072d 0x1c243a24ccf93c2 0x334e1ba88928e13 0x28ca66aca290abd) (w 0x2c3409a4cd78d8e 0x132266cc215161b 0x2e240908aab1936 0x12dc33d83d10bbe)) (q (w 0x1341038921059e 0x3640794b898f2a 0x5f4098855f02b2 0x1e1c39b87270fa2) (w 0x3fc1cd877f0f06 0x13dc29b888d06ea 0x22e4033806b05b6 0x24e44bd8293129a))))) (q (q (q (q (w 0xe6c07f8b1282b3 0xa4c17c8bf3111a 0x5660ac893912f6 0x2e2227bc5f30c89) (w 0x12a20acc79502b2 0x14542af479588ca 0xabc151823a9627 0x6ac0d382ee855f)) (q (w 0x32de65b89cc9713 0x19e266dc66b05e5 0x1340ac8cdd8da6 0x337e3e6856282b3) (w 0xed2670c35705ed 0xd5c5c44ce38572 0xfdc65f4ce590c6 0x147c65c4cbf87de))) (q (q (w 0x293462184c9089a 0x217c44c84b71402 0x32e619f8c0890bf 0x339e00c80150781) (w 0x22ac28f852f0992 0x12dc434892d149a 0x6400a87c69157 0x27946434ce9936a)) (q (w 0x17cc1cd87810fb2 0x142428f8ce90526 0x132452683c9079a 0x188a643c4b71402) (w 0x78c0ee847d15ca 0x1fec18186450c7e 0xe6c3bf878513be 0xa4c2f9832d067a)))) (q (q (q (w 0x21b443088791812 0x3fc1ba8c8710ee 0x21ac6578a4c90c3 0xf3428f8ce690db) (w 0x21f44de84c9149a 0x21de25b8a0111be 0x29341e6851f1941 0x21844d088730992)) (q (w 0x310c455886d10ee 0x218625b8a010d8e 0x302423e8ae70c45 0x191431f81e303ba) (w 0xc0c6308c5d184e 0x1e144ef87d90ff6 0x17cc1cd877f0f02 0x277c17f486d8526))) (q (q (w 0x22ae32e88778efe 0xcfc5458ae5872e 0x24744958cb895cf 0x246c4938933125e) (w 0x32865738b00990f 0x32be3228afd0ac1 0x1a5a673c4b71401 0x2bec1ce4ceb8d02)) (q (w 0x33b619e85fb15f7 0x17cc28a833f15f5 0x16ac13c81fe99df 0x321c4304cf18b5e) (w 0x56402686cf0d8e 0x1b3c430885e990f 0x106452e84ac90bf 0x21862338418895b)))))) (q (q (q (q (q (w 0x10422bdc5ed0af5 0x2f52679c419006a 0x1acc3394bd58522 0x1ace5b384e1078e) (w 0x1acc67ac4050991 0x339c25b82cf083a 0x1acc64388848d67 0x1ace0ac804d0cf6)) (q (w 0x321e44d83751941 0xdd4650c1e3168d 0xc0a67bc89f1362 0x334c3bf81e313be) (w 0xcfc677839d133e 0x1b1c643829319ee 0xf3465d8424990f 0x20ac62982fb0932))) (q (q (w 0x154407a8c87115e 0x175410384e109ca 0x310c673867b0b86 0x19ec42f8cf5096e) (w 0x32ba629c2f9096e 0x251c2f98515090a 0x3d4643893f1296 0x2f5427084e50a6e)) (q (w 0x170c42f8cf50d8e 0x314c2ea82f9096e 0x564026867b0d66 0x1ace25b8cf482b3) (w 0x2a5c42fc27d0c6d 0x310466b4bd5982e 0x3fc1ba886c98a7 0x1340ac867890db)))) (q (q (q (w 0x321e25f83c482b3 0x5660268cdd02b1 0x1afa65dc62b1595 0x14b44fe4cd38c5a) (w 0x5644b74cef8c12 0x2ede5db8a5899eb 0xbc2093c1271555 0xc9c1784cf795f2)) (q (w 0x17544c58c0919f3 0xb3c4c389510cf6 0x24ec67a8923131e 0x33ee0ac804d1306) (w 0x22fc5dbc6c7176d 0x33ec0ac804d1312 0x13267dc1591246 0x115c6634cfd8c42))) (q (q (w 0x133421084b9079a 0x1424288850b098e 0x223a663c98712a2 0x33ec67e898b10da) (w 0x5644c1898f1276 0x1f6c5888c6c90db 0x1dcc396874f1862 0x1a0434b881f1032)) (q (w 0xb6c6638c0f0842 0x22f43ad85f312a2 0x1f9c30e861f130e 0x15dc0f1832d067a) (w 0xa4c2f98cb91812 0x17542e1898b130a 0x261c4a8804d10da 0x263c49d8cfb19ea))))) (q (q (q (q (w 0x132436c1591306 0x335a588c86d1436 0x1fb42f8878917fe 0x15dc1498c230fce) (w 0x1fbc0a647ed83c6 0x277c3f187490b46 0x1de43bf878300ce 0x187458d836d0736)) (q (w 0xa4c36387ed0c36 0x262c4c281e30aee 0x21b458885d50b86 0x13449d8cf519f6) (w 0x260c4c38951117a 0x1b7c33c414d82b2 0x134369814c82b3 0x1382026c04d0cf2))) (q (q (w 0xbd20a6c4b70d66 0x9941cd46b3864e 0x1fb61ba889c8ef3 0xbfa3f7c5fd0b01) (w 0xf82436c0ff06ea 0x118c2b14b11889e 0x27144558a8a88c7 0x5fa455c0ff06ea)) (q (w 0xbf20bfc0ff06ea 0xc02607c37303ce 0x1bf460e8c3183d2 0x167a60ec7590eaa) (w 0x118c2cfc45d08b2 0x31b62a0856288c7 0x138265cc1ed0611 0x16fc2d54cc78aa2)))) (q (q (q (w 0x17045fd4cf58c4a 0x2c6607f8b1897f7 0x33ee2d58b210b59 0x100267ec3390d31) (w 0x14fc5624cff88de 0x340e1e981d49a03 0x2d2682c51513d5 0xc606780d10062)) (q (w 0x19e2683c4830ac1 0x1b4433c4d098dba 0x11d402b80be9a17 0x343e23684029a1b) (w 0x1b644e6835516dd 0x344629184cc96df 0x3012689c6030d4d 0x2e441a68bcf055e))) (q (q (w 0x162e2c5895e9723 0x2df401a86710991 0x345e3fd86429a2b 0x4fa68cc5f31931) (w 0x18943e14d1b823a 0x347602a84008f87 0x195a5cfc053173d 0x279c2b04d1f8c0a)) (q (w 0xc3402981409a43 0x346619c8d189a47 0xce42f98c4f0d3d 0x157c3d984d49a4b) (w 0x34a635c830e9a4f 0xcca695c11d09c5 0x18b45e783ad0c92 0x196c56246499636))))))))) (q (q (q (q (q (q (q (q (w 0x34be3668b1a9a5b 0x5125c8c6e31721 0x12143224d3180fe 0x34d603d83c49a67) (w 0x2bfa69bc53f1a4d 0x34e614b8aff890a 0x138c69dc46d0801 0x159269ec4bf09ca)) (q (w 0xeba69fc64315fa 0x3326a0cbad139a 0x163c0ea4d43891a 0x2a0c34f4d458076) (w 0x4fc02881449a8f 0x5141d482f69a93 0x349a6a5c0350076 0x353e5628d4d8cb6))) (q (q (w 0x1a7a681c3d51a05 0x2c240ea4abd957a 0x14fc2b14d5185e6 0x35564ee84d49aa7) (w 0x1b3c6abc5c90ced 0x16dc2bc85909ab3 0x2ed613e8bb49ab7 0x3406693865b1a01)) (q (w 0x272a6aecd030999 0x355a5e4c2cf1792 0x32dc3244d578db6 0x357e02d82008c93) (w 0x35861af85311415 0x358e2db857919f5 0xeb26b2c5b70ced 0x15dc62f4d6784a2)))) (q (q (q (w 0x35a639e87a298bf 0x131250fca1f0b45 0x128432b4d6b87a6 0x301e0c98c069adb) (w 0x2da21b0c36115dd 0x15dc2c14d6f8242 0x35ce2588d269ae3 0xe726bac50b0a72)) (q (w 0x15ca641c33d1906 0x68c17e4d778942 0x41c26b4d798342 0xbc41698c9a9af7) (w 0x3ac0984d7d85ee 0x360631686c29aff 0x15aa6c1c1111a6d 0xf542664d858942))) (q (q (w 0x36261f885aa9b0f 0x189435e4d8b8c62 0x363e2a786c29b1b 0x95c0e94d918c56) (w 0x205e1e988169b27 0x5026cac35f0d5d 0xeec37b4d978122 0x72417b4d99877e)) (q (w 0x36761e984c89b37 0x1aa26cfc5310d59 0x3686308868706ba 0x1f826d1c5c312b9) (w 0x2bb43f04b4d969a 0x138c23684e49b4b 0x18862ea86209b4f 0x305a6d4c5311499))))) (q (q (q (q (w 0x170c33a4dab8d8e 0x131c22684c89b5b 0x32c665884c69b5f 0x24d26d8c3fb13b5) (w 0x21dc1cb4db399ba 0x36de148839a9b6b 0x13326dcc5250add 0x29c46cc4dbb8a42)) (q (w 0x12dc2704d9998c2 0x138402e84e29b7b 0x37061ba839a9b7f 0x1dc26e1c4b71b7d) (w 0xdd40be8dc58e76 0x526e3c0ff10da 0x13942738467097a 0x14c02d841914ba))) (q (q (w 0x372e02d84e49b93 0x25526e6c5c31299 0x217c3604dcf9a16 0x3664473485f8d7a) (w 0x173c2ea85db12c6 0x374616282e49b33 0xbc26e9c079044d 0x132426686710d46)) (q (w 0x375e25b8c469bab 0x106a6ecc5a312b9 0x371417f4ddb8916 0x28dc4a74ddd82fa) (w 0xf4c2664ddf938a 0xb4c25f80e09bc3 0x12ec2634de3822e 0xf9e30183e69bcb)))) (q (q (q (w 0x185a6f3c26f0ca5 0x12ec6ce4de984ba 0x119c23486c29bd7 0x131433486a69bdb) (w 0x16c26f7c4470896 0x19e44b34df187ea 0x37d612d86169be7 0x368a6fbc4bd1b7d)) (q (w 0x171433d4d999b32 0x37be2248dee9b47 0x19ea6fcc33905c5 0x1a4448e894d1b32) (w 0x366625f8a2e923b 0xfd46788dc90b5d 0x1b1c4b54dc98b86 0x372248ecdf3123a))) (q (q (w 0x2444594dfb8af2 0x37ce3678df29bfb 0x193a6ffc48b0ca9 0x259a700c65708d2) (w 0xf4c208491d923a 0x38161f884189c07 0x1382703c53f0abd 0x10b427c8e098802)) (q (w 0x3252705cdaf0a6a 0x12f42714e0d87a6 0x384608e8a889c1f 0x1642709c66d0b21) (w 0x364e33685951b26 0x259a51ac5251469 0x4646914e158cf6 0x38542e7894c9a47)))))) (q (q (q (q (q (w 0x1b243534e1592ce 0x19e270bc6870c06 0x14fc26d4e198d8e 0xeec18680f51112) (w 0x349270dc91d077a 0xb3c26289030a12 0x168c0ed8e1b0ce2 0x1f5c4ae89dd0fc6)) (q (w 0x25ac63089351b9a 0xee41dd8e190da6 0x247433c8959077e 0x25664b38e150cf6) (w 0x259a6e6c6db0ced 0x25646f9c9631be6 0x25645a7895092b3 0x5024acc9671b9e))) (q (q (w 0x12ec6d74dcf806a 0x170c0fe83e1076e 0xeec0ed85a312ba 0x7f64ac891d077e) (w 0xef41dd853f09a5 0x1ae42718950876f 0x342c4aa8889076e 0x1f8c0fe8a73061e)) (q (w 0x19e463087d713ba 0x24746e789670cf6 0x37cc70a869112b2 0xede6b38a3283fb) (w 0x7f44b58e1912cd 0x24141ea894c83fb 0x256448e88b503fa 0xef62de8dcc83fb)))) (q (q (q (w 0x32ca4a8cdfd0281 0x1d0c0f549558a9e 0x1d0e0e48aaa83d7 0x104a4acc339072d) (w 0x123c65d4a738106 0xc02630c6d50846 0xff46434cb393f2 0xbba643c4e709c6)) (q (w 0x28ea65dc1c905a2 0x1542014a3b8536 0x359e208841b08de 0x1aba6e6c57912a5) (w 0x526e7c35f0dc6 0x2c6a6f9c489092a 0x27e417f4dfd94d2 0x38564ee89df020e))) (q (q (w 0x1a9c12d831f0475 0x3c6744e1b8d56 0x33a6297851f136a 0x3732663c4bd198d) (w 0x31540df4dcd8b76 0x1d5437e873d0226 0x91c34f473d8eb2 0x2794530834305c6)) (q (w 0x387622c83ec848f 0x37e270fc5f30b05 0x2b626fcc19f0346 0xe5252dc29714b6) (w 0xdd45224e218efe 0x388e68588c0948b 0x2ecc0e388a1009a 0x22f4090811f0efa))))) (q (q (q (q (w 0x2b123bec2cf1556 0x2eda712c515067e 0x4c2713c19d119e 0x302446a47ad8f5a) (w 0x176c2ea88c51142 0x19ec46688b10b9e 0xc9c68588c11172 0x389c46e82cf05e2)) (q (w 0x49e26781269183 0x49c33d85cf1171 0x49e103812b0efa 0x296457b83851971) (w 0x230445681271142 0x49e16788cf033a 0x67457b8af91689 0xb3c13a8e27119e))) (q (q (w 0xb3c17881271396 0x4745848bc0824f 0x20fc16788cf033a 0x1a04401419d824e) (w 0x1bc38787530962 0x8443228481090a 0x1f6430e874f0fee 0x31743f387e10fae)) (q (w 0x228446485f30526 0x2dcc52185c3118a 0x19ec0ce88bd1172 0x1b4c36788ad11aa) (w 0xc0d181a10cf2 0x22c40d2819f000a 0x49c71388dd119a 0x492001c8d91c46)))) (q (q (q (w 0xc2419281f301b6 0x36e0fd8b7a800b 0xbca092c06d026d 0x12dc6ce41278ce2) (w 0x68e3128b1a833b 0x7ee6bc837510fd 0x7ea108c67911b1 0x1b1c46c42758ee6)) (q (w 0x9d43f042118422 0x174446285f30b06 0xc45481a5033e 0x67e33d821111ba) (w 0x30a43a289df03f5 0x22a40cf88a10526 0xa1446a40038006 0x22b2001c003033f))) (q (q (w 0x1d1a001c00319ba 0x1b4c45641a591a6 0x846369867683f7 0x236213ac5150ac9) (w 0x64450840038006 0xbee25d82fa864b 0x1c3e36b862515bd 0x2dfa3a9c3491975)) (q (w 0x35045d68af7139a 0x16b423783fe8efb 0x22b466e88d887ff 0xc4528a611bf2) (w 0x21fe1ff8952907f 0x1d12454c62b1bfd 0x112c2c848ad8ed6 0x231458281fa9163))))))) (q (q (q (q (q (q (w 0x68452185cf1142 0x19ec45c8003114a 0x236441f87470cf2 0x29ba001c8d9033e) (w 0x97430a419f864e 0x1b7c33e41a188a6 0xc70c88dc83f7 0x20fe3168bce8007)) (q (w 0x2362450c4670ae9 0x94430a40038006 0x22e608b8d98914b 0x22f60c784a70ae5) (w 0x212a460c4b71799 0x114c6f441fd83fa 0x23163668da09097 0x369a0d1c6c90345))) (q (q (w 0x1a1c52848c9896e 0xbee00b82fa919b 0x314a467c0111a79 0x10bc63048d38d0e) (w 0x203e36a880e91ab 0x180246cc6cb17ed 0x10ec64446018bc6 0x29461438c7e91bb)) (q (w 0x32da3bec6d70ef9 0x1b946034a6f8dae 0x2dee11f8c9695f3 0x19225bfc28f19d9) (w 0x12ec1e846498dae 0x234e36388d287a3 0x20da214c4290cc9 0x25a2332c8fb011e)))) (q (q (q (w 0x323a5d6c8fb00fa 0x15dc5594bf78382 0xc0748c509567 0x2db600c8b6c980f) (w 0x294e29889fb14a5 0x5ca5b8cb711099 0x11c54c4c298342 0xb8c131831301ae)) (q (w 0x2abc180820f05ce 0xb143b9874f15da 0xb8a54cc00303c6 0x2bb454c820f0482) (w 0x9060f182c50e9e 0x9941358709041d 0x1bf2132cc2303c6 0xc04016804701ae))) (q (q (w 0x1f644ef82e70b0e 0xb143a3874514c2 0x6dc2bb82f9123a 0xb9a023c00303c6) (w 0xb1457682410042 0xf2a120c2f9123a 0x161c2c180250882 0x11c10982410fc2)) (q (w 0x15dc0f187590f22 0x17940db82c504ca 0x1e92023c0031846 0xf2a132c685096a) (w 0x110425ac7a30f16 0x1a141328c748d0b 0x160c2208245008e 0x247412087e10b0e))))) (q (q (q (q (w 0x308c2f284df05f2 0x168c1098045041e 0x906001857703c6 0x195a122c1bd05cd) (w 0x32ca132c60b0562 0x135a26fc9df13ba 0xf82342c4b301f6 0x13246d7803b0b1e)) (q (w 0x22cc03c83c48e13 0x1e960d386710066 0x31da54cc6870ce5 0xc09b813501ae) (w 0x314e07d84d498a3 0x1284292818b0ae9 0x30343e54c5d8dda 0x42c166830098c3))) (q (q (w 0x31fe134862298eb 0xd5457b89cd1b01 0x323e0c881449913 0x87c57b81f11c15) (w 0x32c41d284331776 0x340a284c70282 0xd6416780850012 0x28040e382f706ae)) (q (w 0x132a5f4cbe90ce2 0x109421883c10a6a 0x1e960d387a50863 0x2262358c6b10ce5) (w 0x1ecc26c48998a7e 0x12e431a85548f67 0x325e33986bf0d82 0x2e1a659c1ef043d)))) (q (q (q (w 0x2ba41e84cb79552 0x352450888051973 0x17cc6a3858899db 0x32c427c8c891332) (w 0xd641d483c9133a 0x264428481af064e 0x2fc417982f10992 0x4416984bb15d2)) (q (w 0x33b40c188c3132e 0xea433c4ae997d2 0x141c52187089913 0x322417882f70ce2) (w 0x1e40a0811b1336 0x265c6768ae9100a 0x17cc50e4ae997d2 0x15843e587d90b0a))) (q (q (w 0x27341d64ced8722 0x26bc242857719da 0x29f42e3853f137e 0x28ec41b889d131a) (w 0x63408d805b0a0e 0x28440a089b9134a 0xf0428480911486 0x132426383e10792)) (q (w 0xb440d781c11b5e 0x2e2417b867105a6 0x35c21f0cd9b05e2 0x26bc2f985079a8e) (w 0x29f62ec85c7137e 0x19a433684b7192d 0x8ec28a8a7d0e12 0x26e44d289c310f6)))))) (q (q (q (q (q (w 0x5141cf83a91912 0xd641aa8327043a 0x6bc0d383570692 0x2fa457483e105da) (w 0x374c3d24a7d8392 0xd5c1ac8be9044e 0x86c0a247a58392 0x2441e84c89874a)) (q (w 0x32240e482270f4a 0x10b420184ac8f4b 0x9e40f88cb115be 0x8ec25d83d1022e) (w 0x16c33e89b912d2 0x5140a0818d0752 0x29f464487a50432 0xd641aa81a70392))) (q (q (w 0x2ba41f083570692 0x32cc11d44ad97d2 0x10c421980791476 0x6ac33882d31962) (w 0xd241ab84ad05e6 0x2fa41f0835506b2 0x12144bd43e195d2 0x12b6450856e8863)) (q (w 0x202a3d2c6c7152d 0x21dc1ca48a18fb2 0x16c02f84e690ef 0x14402a84e694fb) (w 0x29ce1ea8a7295d3 0x150e080854309a9 0x4d25f4c79d07d9 0x10ec2af4c898202)))) (q (q (q (w 0xc0a44c978ac6 0x276001809c8293 0x1bc260ac0031829 0xc00346f18006) (w 0x1bd600186f4800f 0x2b6a37fc0030dfd 0xc37e4adb8006 0x1d6600187588dfb)) (q (w 0x1d523adc0030eb5 0xc37d47558006 0x1c2e001870a8df7 0x291a116c0030459) (w 0xc6624a478006 0xa6600182989967 0x324263bc00318ed 0xc0794c918006))) (q (q (w 0x319e0018c6681e7 0x1cf260ec0031839 0x13e42aa40038006 0x33162e8867a8e7b) (w 0x1d623abc7570f81 0x27c41864ced8dfa 0x95c12586509a7b 0x1c4378870c8497)) (q (w 0x6fc37e873e80e3 0x1cfe37f84208e1b 0x216a6a0c1870761 0xb9a6a3c6cd0cf2) (w 0x20fc6974d79836e 0x36662248412907f 0x366e11380330441 0x368612e825b02e5))))) (q (q (q (q (w 0x374e338811d0615 0xb8c172802b0e19 0x14f429c87a28e1b 0x2ce40f68aba9bd3) (w 0x29a43624abb861e 0x37fe12e80b29bf3 0xdd417f8a371389 0xb1408382fe9c17)) (q (w 0x1e8c3c783ec9c47 0x38a608e830c9c4f 0x164a715c1e3155d 0x6bc4bc8e2d8b9e) (w 0x17a62f685e9041e 0x17b66e184b71c11 0x1afa704c5fb148d 0x357c1854e2f8da6))) (q (q (w 0x2d342c14e318612 0x272c6af8308969b 0xc941f04d5f859e 0x38ce08384de864b) (w 0x18fa5f4c6ff17d1 0x198c6bd4e358be6 0x12cc3d04e378602 0x38ee1ef85969c73)) (q (w 0x50271ec10b09a9 0x4740a14e3f822e 0x390e1678d509c83 0x291a61bcc371af5) (w 0x44c5bc4e45867a 0x14546574b7987d2 0x392608e830e9c8f 0x34762728d1d0279)))) (q (q (q (w 0x1fca6e5c05f1b95 0x17c2004e4b8eb6 0x393630f8a4680bf 0x3882727c2e10739) (w 0x11a710c9df0526 0xcc40db8d7114e2 0x29c62f989370686 0x13253fca7f1c45)) (q (w 0x1d2418185e9020e 0xe6c3bf878313be 0x144465745e98526 0x1d6c5238537183e) (w 0xdb41b9861d0d8a 0x17a62f487e71aea 0x39461788671098d 0x25e2729c5090999))) (q (q (w 0x23de33d88f70bb6 0xe724dac2851369 0x155442f4cd599aa 0x18e4219842f0bde) (w 0x19ec2e189b50aae 0x10ce29b8cae885f 0x24b40f181070bd1 0xc9c19e832d14b2)) (q (w 0x17bc4748c091226 0xa4c4b085e10bd6 0x15dc66e894511ee 0x17cc2e189ab1312) (w 0x268421786c7137a 0x17a64da867b0b9e 0x1f2c52381b31819 0x11f4341868114a2)))))))) (q (q (q (q (q (q (q (w 0x32bc4f5855f0902 0x17862f989610bc2 0x5043eb80f51aa9 0xf2420784af0b02) (w 0x178428484cd098e 0x215c44c85f30aee 0xa4c36389bd0bd2 0x26d466e894511ee)) (q (w 0x26ac4c485cf1342 0x10be33d842f0b86 0x31942f085370299 0x23dc14986c7137a) (w 0x173c4d085c31356 0x251421786790cf6 0x5364bc89b519ba 0x291a217c1810289))) (q (q (w 0x265a2c0c5f70bea 0xb8a0a6c14d1a16 0x6dc70f45e1836e 0x39460e45e98aee) (w 0x6cc14582168bd7 0x215e03586fc8bdf 0x2b6a44cc4a30ad9 0x2b6a47bc75503c2)) (q (w 0x27e417349138966 0x158c2858c1e925b 0x41437f49458abe 0xcc434c496181f6) (w 0x10c71b49798d06 0x26e24c4c107008a 0x101c2cc414d829a 0x2340684407881a)))) (q (q (q (w 0x4444fc894e881b 0x44c56d49978a7e 0x1bc438e80f09343 0x1c760f48b788de3) (w 0x26ae133826b0b41 0xdf24dac06d042d 0x1b9460c49b98eee 0x1a0c34c49bd86b2)) (q (w 0x2de660a8b0494a3 0x30660db833705d5 0xb3c18681a91781 0x2f061678b09029a) (w 0x302a657c07b0f89 0xcb45284c0b86ae 0xf940ef8a4694a3 0x351e6a3885c9aab))) (q (q (w 0xc2a605c1831815 0x8464f4e1f870e 0x38de2df8cac993f 0x395622c84610c79) (w 0x395e0d8833505d5 0x290272cc6110b2d 0x172c2cc4e5b830a 0xddc3aa4e5d8c06)) (q (w 0xc644014e5f86e2 0x197434b431985fa 0x108422086449cc3 0xe1c62c4441983e) (w 0x399660a85a09cc7 0x399e0d8834105d5 0x1f12734c3870d81 0x16d42c84e6b8232))))) (q (q (q (q (w 0x30be0858c2e9cdb 0x5340c88b6f075d 0x39be30881d296df 0xe5a1f6c1e307d9) (w 0x15e47364e7182c2 0x27360a689cc9cdb 0x2a9211dc14d0475 0x5344044aa5829a)) (q (w 0x2b7e0a68ade9013 0x2a6a558c14d1561 0x53457b4a9b829a 0xd2e0a6834a95ef) (w 0x2e02565c14d1595 0x5345d44b81829a 0x297e0a68a5e9753 0x2f3a534c14d14d1))) (q (q (w 0x5341a84bcf829a 0x2d760a68b5c86a3 0x3a59cc14d1671 0x5345cb400f829a) (w 0xab60a682ac972f 0x6200ac14d0029 0x5344ab4019829a 0x30f60a68c3c92af)) (q (w 0x306a2a2c14d0a89 0x53467b4c1b829a 0x19260a6864899ef 0x2eda157c14d055d) (w 0x5343be4bb7829a 0x29be0a68a6e8efb 0x2e423e1c14d0f85 0x53455f4b91829a)))) (q (q (q (w 0x32fe0a68cbe957f 0x386a57cc14d15f1 0x5346e44e1b829a 0x37f60a68dfc9b93) (w 0x37ea51dc14d1475 0x5346f94dfb829a 0x2db60a68b6c9be7 0x37e2387c14d0e1d)) (q (w 0x53441f4df9829a 0x5360a68aba907f 0xc62401c2cb1005 0xa1c32243198596) (w 0x200a55dc63d0c46 0x1bb45d448038d06 0x39ce00788069753 0x1d6273ac2930c89))) (q (q (w 0x1b5c4cc4e7786e6 0x547394e798db2 0x643d34e738032 0xe0451d4e7b801e) (w 0x301273ec3b5075e 0x39f41a68bcf1476 0x39f61688be2980b 0x53411d82d50009)) (q (w 0x53619c869e800b 0x1d6273fc65d05c5 0x1a6a740c329066a 0x15dc2c34e839cfe) (w 0x16262f985889d0b 0x3a1e3658ab11425 0x3a2614f82ab0475 0x12745c1011afd)))))) (q (q (q (q (q (w 0xe1c1d6829b054e 0x11b423786bc800b 0x11cc2aa4e8d8806 0x1aba747cc171636) (w 0x112c20a4e9184a6 0x12842ec86549d27 0x39ae73589329d2b 0xb8a74bcbcf0759)) (q (w 0xc2a74cc3350376 0x40407a8b75185a 0x31fc1b98aae96eb 0xaac3274c2d8c46) (w 0x39ea63fc5c10c4a 0xe0411d4e7b802a 0x190e30f86428703 0xad42ec8d671d29))) (q (q (w 0x174c51d82289acf 0xe023a9c1c90ea6 0x17340ec4381870a 0x88274ac21f044e) (w 0x229a6cdcd9b03b2 0x16ba74dc1a71556 0xe3470d43ff87fe 0x3a7e29f889c9d3b)) (q (w 0x3a8617883511689 0x19d2751c6c71425 0x127445b4ea58b8a 0x14a445b4ea78922) (w 0x35ea294c54f0a92 0x41c0984a1f943e 0x3aa631786529af7 0x2f4a755c6f90475)))) (q (q (q (w 0x2e847554ead852e 0x8a413683511976 0x61c1d54ba1844a 0x2bd657a8b3a8757) (w 0x32ee04280790f89 0x2002755cadb1bd1 0x29b45d04eaf8f12 0x70411d4ba18392)) (q (w 0x3ac617882f705a2 0x14f423e83e514c5 0x187c0f385a09d67 0x38262fc8e089d6b) (w 0x3ade322845d0c7d 0x22da75cc2890735 0x2b7a75dc5490a9e 0x3af61a5835b0c5a))) (q (q (w 0x100a75fc3f30029 0x3b0620b841b08ca 0x4c2761c9610841 0x2ddc1e14ec59606) (w 0xc041338c669d8f 0x1592764ce2318cf 0x126c2ba4ecb890a 0x60c1a583b49d9b)) (q (w 0x69c0d482209d9f 0xfa41f2873e8443 0x227408889308e7f 0x3b4e14b8d329da3) (w 0x2a5a73bc36f1ced 0x14ac7434ed58c62 0x1634380048a57 0x4c2743c7230261))))) (q (q (q (q (w 0x2ac43554ed78202 0x18f457e85629db3 0x3b763f182409db7 0x214a569cad309a9) (w 0x249a76fc84d1b5a 0x3b72770c9210b9e 0x160c3f087d70e9e 0x3b761628577036e)) (q (w 0x1b04462c8c51399 0x3b961af8a0a9dc7 0xc62293c5270c29 0x11cc60b431993be) (w 0x38c230ac6870d7e 0x39ca56ec30915ba 0x67c4054e7389f2 0x173c33a419f85d6))) (q (q (w 0x3b9e23e8c909017 0x16c2774c2790c6d 0x182c4e64eeb8c4e 0x3bbe58181329ddb) (w 0x3bb60d18eed1465 0x282c22884f9116d 0x18543198bcf1466 0x2b4a60bcc171a5e)) (q (w 0x1652778c11303c2 0x2272737c5911cde 0x7442ca4ef38222 0x16c2d74ef587ae) (w 0x2db424586569def 0x164434482af079e 0x28ec1134b6d8b26 0x199c5b64a3b94da)))) (q (q (q (w 0xf9e3018b9d07ce 0x29b25b6c6331a5d 0x2725cec8bb0122 0x227204ec169013e) (w 0x27345b6409f8202 0xf9a5b6cbcf06ba 0x2fdc1c043e78b96 0x256028809497ef)) (q (w 0x6400780150f79 0x34be0f68d9a8f7b 0x3baa6cdcb0305d5 0x182c63f4eeb87e2) (w 0x2ab61e78aac98ff 0x1e6a77cc60b0475 0x934327479b8b7a 0x189c6c44efb8c16))) (q (q (w 0xd9c3168dfc9b13 0x18bc32643679562 0x3bfe3198dfc9dfb 0x2c6a780c9df13fd) (w 0x9c415e46378c6e 0x226a781c0d30196 0x39cc3554f058a7e 0xc9c6d5861511a6)) (q (w 0x1a1c1cd839d06da 0x39ce033813491a7 0x6045c28bf90285 0x3c1e1638a4697f3) (w 0x1be231bc6150c6d 0x39d2308c6111d22 0x385439146f9939e 0x36e31980da939f))))))) (q (q (q (q (q (q (w 0xdd41bb81eb1cbd 0x393630e8e4c83d7 0x14cc24c80ab08a9 0xe7222ac60f079e) (w 0x6c417145339456 0x3a4631889f29457 0x2eca6ffc4531bfd 0x16fc7754f09859e)) (q (w 0x255636589549dd7 0x150a6c4c5bf1b11 0xeec5f445438962 0x3ac65c48eb097d3) (w 0x389a1b3c6c906cd 0x1b645b74e278776 0x39f61678e7c96df 0x1602704c5e31c11))) (q (q (w 0xeec39f45818bc6 0x39362f28e4c8e7f 0x3a825bac2f916e9 0x1b340024ea19796) (w 0x9060db8240800b 0x3af26aac3bb1aa9 0xee42204ebd8dae 0xd942988e508883)) (q (w 0x34de0808d369ca3 0x110275ec35f1d79 0x1a2c77c4441984e 0x2ac4345c6ab0d5e) (w 0x243c1de89149563 0x1f8c3a582409df3 0x3c3603d84189e17 0x28ca2d1cc7b0b45)))) (q (q (q (w 0x1dac3914a339882 0x188e72586228ed7 0x41c50f8661161d 0x16dc3188cfa943f) (w 0x38543bf4c418af2 0x262409a4cfb8736 0x277c4ee87271313 0x1d6a725c77f0f06)) (q (w 0x1aa2787c28f0512 0x1894534860b1df6 0x3bee34386c90346 0x1b240d18c7f14d1) (w 0x31fc0d68bfa98ff 0x6b431285ac97f7 0x3c1e34c7f8352 0x1c32788c0150032))) (q (q (w 0x27da115c22b0652 0x3c4e44e8ed70202 0x6dc53087d9033d 0x3c5676b889c833f) (w 0x3bea78bc19f0e4a 0xef446d4efb8f36 0xef44984efb9df6 0x14c45094efb9df6)) (q (w 0x29ac193833710f6 0x23ec4d289bf122e 0x27dc0984a138cea 0x3ec76282e693ef) (w 0x3ec4fb4f198592 0x274409849f78966 0x228653088a093a3 0x1d1c1cd82671571))))) (q (q (q (q (w 0x1bf474088a10f02 0x2724033806b0be2 0x29ac3438f191956 0x26944df81b70526) (w 0x26dc4b388fb1e37 0x1b1c48b4f1d8d8e 0x284e77d8a131e3a 0xcdc355853110dd)) (q (w 0x25cc5358f1d864e 0x3c8636e86749e3f 0x25ec34386c71e3d 0x259c78d4f1f8b86) (w 0x23aa78dcf1f136e 0x3c6c47d8f1f8b86 0x245c2e189069e37 0x284e77d8a131e36))) (q (q (w 0xcdc41d85311d45 0x257a751ca6b064e 0x3a8c42c4f1b8d12 0x216c422884310a2) (w 0x3572509cefb1426 0x19d42c882570d42 0x15e4350c3d31522 0x2cac58a4d5d8b6e)) (q (w 0xa4c34386c71e3a 0x284c6ae83bd12f6 0x2ad425c88b69abb 0x3bee25c8ab49d47) (w 0x36c6c58ea30475 0x2a442c882570d0e 0x15e42dc8aad07a6 0x3a8e498897d11b6)))) (q (q (q (w 0x25f478ec3d31a21 0x284c6ae8ea29e47 0x14742968e7a9abb 0x8ec77d8e7a9d47) (w 0x3a8c35386110c1e 0x1a1c06d8c410d8e 0x23ec45188e30b6e 0x36e50985791aba)) (q (w 0x245c2db86a1120d 0x36e509857901b6 0x18461b685371b55 0x216c2db86a11099) (w 0x36e509857901b6 0x170c33a8691141d 0xe1c30a4a1381b6 0x147429687bd1abb))) (q (q (w 0x1c9459581309d47 0x1b7c4b98ea3033e 0x284c48389391242 0x3424485419f81b6) (w 0x3a8e3e681309427 0x3c7c33a4efb8ac6 0x24e278fc8e50dbe 0x7ec2db85790d42)) (q (w 0x36c78f819f0b6e 0x7ee2988d94833f 0x3b7a350cb6d1415 0x166c0cf88490dbe) (w 0x2774496419f81b6 0x4c4392872314c2 0x26940db889d0202 0xe04404492d9d3e)))))) (q (q (q (q (q (w 0x164412b8b651013 0x16e41e98a911cde 0x133c496857912fa 0x216c47d891711b6) (w 0x67c06d89491262 0x252446d86a0925b 0x67c496899b0a46 0x256c4fe40db81b6)) (q (w 0x1f44703419f8d0e 0x15e42dc8a90925b 0x3656080888292b7 0x404737cda31139) (w 0x1f547038e6e9dbf 0x142476f81310e5a 0x8b6116837e9cdf 0x105411183cd1149))) (q (q (w 0x37340d7808f0b8e 0xf8c173883712fa 0x275c4fc847b090a 0x26fc44e853f1aa6) (w 0x1f543438bfb0d5a 0x4c4391872d13ba 0x7d47378da3013e 0x14745e3437f81b6)) (q (w 0xb943318f12914b 0x9be137823a978f 0xc9c6d18e9f178d 0x3c521bfc0db06fe) (w 0xdfc3b3872b1b46 0x368c4cd437f81b6 0x245a1bfc0db06fe 0xdfe06d837f1b46)))) (q (q (q (w 0x24c45fdc6c71d49 0x3a921bfc0db06fe 0x311c45b4dcd8dba 0x27a623c6690d12) (w 0x29845e34e6f9b9a 0x21fa5e3c1310e4a 0x14dc5e3487f83ea 0x1eb41b686870d82)) (q (w 0x25247378a75064e 0xdfc3658dcd122e 0x1b7c752437f81b6 0x236c2678004978f) (w 0x15e443f4005978e 0x28ec697808f00ea 0xd345e783a5032e 0x3014002835f06ba))) (q (q (w 0x133c5e388db03ea 0x161c88691143a 0x2f1c00285c712f9 0x21fe29186a0800b) (w 0x165e388db000a 0xdfc0028bc71261 0x67c77f400581b6 0xdfe29186cb0a56)) (q (w 0xcae195833b0eb1 0x28ee19783410eb1 0x36c0028da310b5 0x36e251841a800b) (w 0x2272602c5c51139 0x3b5c602cc051e42 0x37366e689489cdf 0x1c8c4ef894f1809))))) (q (q (q (q (w 0x30161628dcd1cde 0xcd4175823f0739 0x39be6bd80049b9b 0x3a96162894f1139) (w 0x14737872313be 0x38743cb87c09dbf 0x12c4503804b0a32 0x13642af8c970ac6)) (q (w 0x22446d5853709aa 0x253c1b68c051dbe 0x27743ea8e230602 0x1c8c3968a6113be) (w 0x166c3488e6f0e4a 0x1e5e00282c5020e 0x25242e28a1d0ce9 0x22722e2c6910f2e))) (q (q (w 0x278471147979d16 0x229430a836d0262 0x2f1c46d8a1d0d42 0x41c34885c50722) (w 0xdd453f45c5800a 0x17145fd89168f83 0x3c746bc89a48b8b 0xb143b68a6112fa)) (q (w 0x19024f0cea511f6 0x14f429c8c2d183e 0x19063f982f9123a 0x19042b18e1d09b1) (w 0xa4c1ce89c90be2 0x1d6c3cc8687137e 0xdcc73b81e10346 0x388c180836d06de)))) (q (q (q (w 0x1fec3c387d51cae 0x1cb453089df13ba 0x1c9439187290e56 0x25244f0899b0262) (w 0x41c2cd89b711f6 0x28644b84641858a 0x19ec2e1888c93c3 0x4c439189df129e)) (q (w 0x1432082c5020e 0x286449c4bc78b8a 0x143208bc717f7 0x185445246418b8a) (w 0xdb450e8c16978f 0x1a4439189df1c46 0x41c09888db0722 0x1ef2602c641000a))) (q (q (w 0x1a8430a851d0a5a 0xdb436f8dad1176 0x4c439189df1c46 0x19046028005020e) (w 0x1b1c3c388d28c83 0x3be414981310e56 0x245c083859b1202 0x142e2864111c2)) (q (w 0x16320891702b2 0x216a2e2c437148d 0x14c476c4641800a 0x1b1c6d6884c8f7b) (w 0x16002864111a7 0xf02320c0eb10f5 0xf6421a80150032 0xf142654c0587be)))))))))) (q (q (q (q (q (q (w 0x31438d87d48997 0x30b60828e72982f 0xe0db81b10005 0x6c636e8d6512d9) (w 0x1d2c3c38e4f042d 0x1b7609a87290e56 0xdfa0d8c3bd0361 0x3ac43d899b11b6)) (q (w 0x21c21bfc931000a 0xa43fc86310fe 0xe17c891d058a 0x2c6c44086330a55) (w 0x252453f836d06ea 0x266c51a86cb064e 0x14ae00280eb10f6 0xdfc2958d6110fd))) (q (q (w 0x25b21bfc00501d6 0x14ae36585231bc2 0x14c40cf8eff0f79 0x2d9418847bd8d0e) (w 0x16b41fc83c30d6e 0x19c433684bb12a6 0x1ef40fa85c714ae 0x19c37e431191b6)) (q (w 0xe7409a83771d02 0x1ade3c4872d0736 0x11f45f480670db9 0x1eec3ea89d71aa6) (w 0xa4c44e81010d6e 0x166c267831111f6 0x259c4db80e501da 0x35844a4897d137e)))) (q (q (q (w 0xc461bf80050c82 0x4d4038804513ad 0x1dc439182930f72 0x21b452d8e1519f6) (w 0xb1444e853f06ea 0x25241888931020e 0x19046b08967137e 0xdfc00280e501da)) (q (w 0x325c0228ee68623 0x150c70381350ac6 0xdfe080853f13ae 0x2712320c5091c0d) (w 0x227470a83270efe 0x14dc35589491262 0x14c46b087bd06da 0x1a1c36481a31b1a))) (q (q (w 0x1407588db10f6 0x22ec3de43118622 0x1b1c6d680eb10de 0x108c21385548d6f) (w 0x1ef63638d648dbb 0x1b743de83bd12bd 0x3584355835317c6 0x36b435b886f0a62)) (q (w 0x133c0d886870d8e 0x16188800501d6 0x36b448341b1922e 0x6c600281b10d8e) (w 0x1bc2188c4b109a9 0x12cc71e435383fa 0x234c0d8885a877b 0x44c62a41b18362))))) (q (q (q (q (w 0x1ade5a5882c8227 0x28ec07380ef0df9 0x1ef616285e08de3 0x11a436c5f11db9) (w 0x384c6ce487f8fc6 0x220630183d30b96 0x1b74747851d12bd 0x234e3438e63070e)) (q (w 0x254e17582c918ed 0x90251ac1e309bd 0x1d2c3f48d7901de 0xb143b6876f14c2) (w 0x296e5b68eec9477 0x29fe0988b031ba1 0xeb25a5c3c91915 0x20540984b6d856a))) (q (q (w 0xb1408380eb102b 0x27744fc82e497c7 0x3156392872314c2 0x4c267dc0eb1afe) (w 0x44451a4c5598aa 0x354e0838ae2946b 0x384e4ef89dd132d 0x22da71ec66d098d)) (q (w 0x273441f49f593ea 0x934329483f86ba 0x371a727c4670c16 0xe3a06cc2cd01b2) (w 0x132a1c7c22f0466 0x10d400c800f002a 0x35e2265c60f180a 0x1f843a78aed193e)))) (q (q (q (w 0xb140db8edd1ae2 0x2c0c6bc4c9f83c6 0x371e0758d7f1607 0x27e2581cb030269) (w 0x4043918dc713ba 0x98414c4dc79d16 0xa666cd813684c3 0x3a1a6cdc33701d6)) (q (w 0x197c2d14e5789be 0x287c3318b0f0602 0xc0c63d8c228b47 0x36ac3d2836d0c36) (w 0xf2441147a583c6 0x2c3e6d282ea943f 0x3aa2239c4730ca5 0xd361a68bcf055e))) (q (q (w 0x18ac6fe8e4f152d 0x36ae2a48d8c9b4b 0x1a2a6fec8db101d 0x41c53f468b979e) (w 0x39be1c48d8e9c9f 0x17645b280951d29 0xe0469781ed14ce 0x25611782b515f2)) (q (w 0x69c0d5835905dd 0x2be60808c5494cf 0x78c2d1c1070b45 0x39ce0c884ac9a5f) (w 0x15aa31ac6351cdd 0x12542b54e6f8912 0x28865108e229d03 0x39cc2ba8def13e9)))))) (q (q (q (q (w 0x366a6f7c5230322 0x10d41e24d9b836e 0xdd44e78ed6886b 0x27741f18c36939f) (w 0x76c39185b113be 0x30de08389ef026a 0x118a739c5130ac9 0x1f2470344638aee)) (q (w 0xc2747ce131d0f 0x8ea74ac0cf04b2 0x3a464842a5854a 0x3a9612682bc9923) (w 0x31a276cc08d0835 0x2e244534c698506 0xe5c1478e769713 0x12047394edd873a))) (q (q (w 0x14663ab85189ce7 0x6dc2f089531059 0x254e03589608eaf 0x2822610c06b1841) (w 0x35e276fc61d07ca 0x12cc26b4ee798ee 0xe72776c9610dfe 0x85277cc33b0516)) (q (w 0x19b42cb4eff80d6 0x3c7629f888c9e27 0x158c2af850d183d 0xcac1b98eb89e3f) (w 0x3c863ba8eb99dba 0x241626689050281 0x3b72085c10b1341 0x1234702432b8656)))) (q (q (q (w 0x35fe0838d7e9343 0x3c9607680e50dfd 0x10562e983d30829 0x2db25d0c5d31741) (w 0x2fde1ac8bf70dc6 0x1642793c5d31521 0xf12794c44b088e 0x1b2c4b24f2b801e)) (q (w 0x15420849658a46 0xcdc1cb4f2d8836 0x1bf40858c309e5f 0x30c61b78e770eaa) (w 0x2e5620981db1729 0x3a798c0e513ed 0x1362799c48b092e 0x314a79ac10507d2))) (q (q (w 0x301c1954c538966 0x62444c432b8262 0x8ae163822a9133 0x26d2195c9890655) (w 0x304417a4989852a 0x35c1a949b58d5a 0x38ee0e88e3a9823 0x3cde36d86e31291)) (q (w 0x1bc66bc86f10bc1 0x266a37cc6f91ae1 0xfa44e94f398cf2 0x3c8279dc10500ce) (w 0x38644be4f3d8f0e 0x367c22789b49e7f 0x295c26686690ce2 0x4dac53106ca)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,76473081297118850762317849),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(24,515044718053547161499015979150),(35,886396201694690895436865437737),(36,178126320082948),(38,8412530502476195242009),(44,13825794191),(47,1035941177416278183),(56,19948751844240868136501252),(74,2821372337703397564010645295473709948329017496),(78,386578382959305066761281567924922548912145),(79,136345280520215),(108,28412155085388391460806675),(109,8560302670631463428232),(121,19949194611137382822494212),(133,14647106643980540108804),(137,11437373169107428777991),(146,1261030437329993745),(147,14161453220),(164,2150128559605231334346751075393563),(166,14020088505352482988085),(168,9224371956933029240979),(172,16980582593),(188,1117025213370474697),(191,86441664383096057816621070),(206,15369691337),(207,140754468700333),(208,131957302001805),(209,139104396042430),(210,1337628469735735332),(216,1139537711398584407),(223,10773348923201055662084),(233,810742502202318980),(234,1026915284316102788),(235,1026919682362613892),(236,1026919682631049348),(245,262474118335261271873208705030),(253,1153060608667033757),(254,548888),(255,819750800968704134),(256,1035923583082487942),(257,1035927981128999046),(258,1035927981531652230),(264,16712007873),(272,127555161366691),(277,6247229765882245932743214602797062),(278,32038858770779428822024222),(282,633898146676441616215547707565),(285,102266259734690),(288,7261835529744121302002566739337220),(290,11363649242107861958661),(291,15385147558008279416877),(293,8892402627796626940069),(304,277330607695589446404731625488),(306,77380587593332631719485585),(311,860289795288826018),(314,1585335794821365789),(315,105014636109975),(322,2040049),(332,2213847999418284015624),(338,8892168410377017901201),(342,869296994543485073),(343,1085473625552068770),(351,633897844481704544924962390160),(364,837769598330101906),(381,110513066672275),(392,1540282755714834454),(394,125358420066436),(396,15237452002731508555814),(397,1270082716897075218),(398,136353871896604),(402,905329640121639065),(405,255944016192933683448195731963161951190520345867264022),(409,139104060186812),(421,869298643609600157),(422,5192923329041194462796328870584482),(424,1139514621721690274),(425,1033125766064871882756),(432,1031424932129906845),(435,9335137972723360481437),(437,1135011022027219100),(447,32156849829845669214598772023220833537783253606404),(448,869299743725289634),(455,105565935550637),(469,7121298999746992775313),(475,9445872482560639467693),(478,1540282755446136851),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(485,178125984538628),(488,15302459539),(496,1008912431551160473),(499,633901773564567404400195633314),(501,1468220762757849094),(502,98530332310453589293457414),(511,70126220951341722898841734),(512,1035941177416278150),(513,1035945575865442438),(515,8707894637619850805385),(518,62871559003799853940744334),(522,8449545644995675234440),(526,968389382095954055),(527,1513271053555212304),(528,15053020595190753755202),(530,923326993851793540),(532,8892371087755358773410),(533,932334193106534532),(535,86321931624584),(536,1080973868241920017),(537,67401783894118327093166128),(538,65894242622850078675615876),(544,1010270297401675909507230244912),(554,9335083938325132976273),(561,13209454080476500992079),(569,77380144848951916751347888),(598,1153045214430617760),(602,32039854985043497856811012),(613,9335119980317567041742),(623,15237433991081509568534),(633,1117025213169082503),(634,1873550777609060432),(635,13577366650332836921392),(643,37782916823603376103587876),(652,307041169708493860410606764060),(659,5192923328738999991462707684802720),(660,1117016417613095069),(661,139104328884425),(665,3579091732649453518896),(673,1540281106178498585),(674,1085489568940392610),(701,15436906723),(704,279807395833728110513388732462),(708,13134644792563807584292),(709,5192923331761425261500518847054021),(719,1612345298024800335),(721,3800421130838347137049),(738,507587455961990950708201242668),(752,11363649245956354228265),(756,107599010140683813456879657),(757,28317776302989068642130713966038496449290116964356),(758,1035949974515990728),(759,10920927390935567114248),(768,307042076661112988414421516332),(774,76171182140357687318487176),(776,139104931799103),(777,1135039063399366860),(778,140754468593854),(779,1135039063399170220),(780,1135037413527748780),(784,16712081609),(785,33551602663459632861003820),(788,8892375605650314944687),(794,1153045213558087855),(795,9445872508401847091374),(800,1585388571379556383),(801,13577312601638340788271),(804,1139543209829376162),(818,1117003217700716560),(834,1540278906014343187),(837,77380587593326033643094178),(848,1139537714083274914),(856,1157556511042060466),(857,99517749035069),(859,15385575404921151725609),(878,123160269340877),(883,136905372737737),(888,51177428023221085351112044226535464966),(889,228702781145136),(890,1769950938648330244),(891,13208332681418425950249),(892,279807093676109723846278717476),(893,1751958533056086060),(894,1823994134176776196),(895,1842008532686258180),(896,945855437886111891),(897,15385147558008749203476),(898,3514653),(899,1445717610041311280),(900,128107199135909),(901,1769972931565568044),(902,51177306242105847302383458256748167174),(903,623994626140793147029368209580),(904,3350793),(906,3318029),(907,33852911673054519103692804),(908,3481873),(909,3547409),(910,13209409044479287418887),(911,139101174423733),(912,3350805),(915,3449113),(917,3514649),(918,3547417),(920,3318043),(921,226505905651792),(922,3547421),(923,3383583),(925,3514655),(926,1008928926910300366),(927,262474421489161483201370275844),(928,3350821),(929,125906363785385),(932,3449129),(933,3481897),(935,3547433),(936,14352044320389790793794),(937,69218419633349396719222920),(938,1783483730447679532),(939,1032535083778702085162237501446),(940,1819512527466643500),(941,1842030525603495980),(942,277330608654923736974124138512),(944,4611978786491718869030),(945,37783433282875301464260644),(948,14056905428455328612372),(949,1265541735216627734),(953,3547447),(954,14942340130748496445506),(956,108210667235642776568184879),(958,1085473625216401568),(964,3547457),(965,3252549),(967,3252551),(968,3318085),(970,8855446076609772716231),(971,10331293621817249603609),(972,3318087),(973,16175145191),(975,124826092304153396034289690),(976,1878068121400131634),(977,14610298737421724516418),(978,626472923701491724782770921494),(979,756685010740740136),(980,1026900988382969956),(982,2398355985746165415956),(984,11437229051169768464409),(985,1589822351347335190),(988,3514711),(990,11363649245956488470569),(991,864771401797632064),(992,26296534923593984560586777),(993,1085494516742758562),(994,1134987379439861884),(995,1080944183911415920),(998,2892057),(1000,3514721),(1001,963850593599782998),(1004,3416421),(1005,3449189),(1006,3481957),(1009,3383655),(1011,34156213174254881468710950),(1012,3481959),(1013,16712081639),(1014,136343804436535),(1015,13134644785966536564804),(1016,819735405523927094),(1020,91819959591047),(1021,3481969),(1022,1035908187637710950),(1025,15237573608719084118071),(1026,1008886589873487968),(1027,810728206269186100),(1028,8523265057398753345686),(1029,140754200338633),(1030,9445818456959444705440),(1031,139104395993250),(1032,1085493419378811016),(1034,2213848007114865426452),(1035,14020556930845852540988),(1040,26296534901074886576562205),(1041,13134568224770857803817),(1046,15385039458423552778281),(1055,1139543209829441698),(1061,138554573168781),(1067,122406174390860263425384454),(1071,9445858997602965242062),(1072,8560293666731079549064),(1078,71632655296339765260263428),(1083,19647332235249081641205782),(1087,1022569606016082725675769102377),(1088,139104396026057),(1093,80273342496798),(1100,8302034753246343700625),(1104,15385071001762416369684),(1106,139104865722574),(1108,9445818460806728720560),(1109,309514328670817699280801996825),(1110,1337599329254555670),(1112,8560320698774741164228),(1113,1026920232789541001),(1115,136354073264332),(1116,1040449724912705683),(1118,9445818456959444263057),(1120,16980386007),(1122,1139536612759691426),(1124,14430101654),(1126,138001595670684),(1127,1035946125218201747),(1129,633901773527669425298942206135),(1130,9298244508218461790415),(1132,1139542662422733010),(1134,4612235513113841639501),(1140,4612194980714980483113),(1147,17613609726801645310645872814238875652),(1154,8117391640234722132100),(1161,14647106653327127003140),(1166,1491011),(1167,1116993323170717828),(1174,1932097572630618143),(1179,4612194980714644938793),(1186,1010265462141191375150966882370),(1191,11437373174605322534943),(1192,8412620620654405951638),(1193,123615875086324775648419849),(1194,139104395993295),(1195,123710025072775),(1196,1441220604597878837),(1197,127008962584740),(1199,77380587633869427754893516),(1200,15089828501747556081668),(1202,139104328909025),(1204,136349240836228),(1206,1153060608935756001),(1212,1711436585125765173),(1220,10920981420936351916049),(1227,103374594995273491332653087),(1232,8560329695528098078856),(1237,1612345298024652847),(1242,1139542662422372509),(1244,14462535618802949144606),(1246,1139534415548391605),(1250,1441187618913443871),(1251,12618036870511105556559),(1252,76473782579684604398510133),(1253,104465887043734),(1254,106115691282594),(1255,28412966787176825497002004),(1256,3468379737509561810964),(1257,3468379737509561810952),(1258,3579060201952221798408),(1259,12618009843414641926169),(1260,106115020243101),(1261,118211594543302),(1262,3383639),(1263,3383607),(1264,136904701640800),(1265,2287643992258225815572),(1266,3416445),(1267,3121505),(1268,37783433377471237355864141),(1269,4612235516962065334364),(1270,4612235513113774637133),(1271,2287643984011888607240),(1272,1071984270166614182),(1273,140753462083795),(1274,136354207482060),(1275,423386195406520339),(1276,1540282755446104086),(1277,2056412),(1278,140754468831452),(1279,11437373172956055117855),(1280,14094508165),(1281,16845971589),(1282,11363464594523139842073),(1283,11363568183911840456729),(1284,1612349146651205702),(1285,139102986444988),(1286,3121473),(1287,141303955292224),(1288,110512261300377),(1289,1139547607002775604),(1290,139102986444981),(1291,3579091739247999860806),(1292,16711999689),(1293,16980582632),(1294,17247993920),(1295,13134969048988199067689),(1296,215420307399717210549720915988),(1297,140754200109225),(1298,128103306002456),(1299,8707894651363880632489),(1300,2892097),(1301,11363464594523139973161),(1302,2398355985748044693540),(1303,1040449725517078678),(1304,120960373596361),(1305,1153060609606656188),(1306,124825391327875843876003871),(1307,2629943),(1308,11437373174605322436639),(1309,93997782959210404992327709),(1310,14765629641),(1311,228700096462856),(1312,9445818456959310438560),(1313,16711753897),(1314,1400655221931507743),(1315,262470492037476332793191841836),(1316,12617949331),(1317,7933005284632488460420),(1318,1802455),(1319,104465886789779),(1320,1711436585125814331),(1321,140754468380829),(1322,175934678769712),(1323,16980263069),(1324,12617965749),(1325,9445872508951670038690),(1326,1044947826982305928),(1327,105015844151461),(1328,3416373),(1329,3579091736498750930966),(1330,13758963869),(1331,139101174407331),(1332,105015642783906),(1333,34155880939183128199897108),(1334,127554691555464),(1335,9335137974922920763554),(1336,37783101291044110716018729),(1337,936859236700397701),(1338,16980385980),(1339,77380144857964063808397509),(1340,85838345315539249942134796),(1341,10939973686),(1342,122060220457095),(1343,2213857015963387609108),(1344,37783433305389451108917273),(1345,3121509),(1346,37783433282875301464145940),(1347,1017935026519163058),(1348,14899929238),(1349,4612235510912603635741),(1350,279804976653788186214161260582),(1351,2629929),(1352,1044961022799585444),(1353,684600476050317336),(1354,684582881716527128),(1355,140754468847838),(1356,139103389237426),(1357,76171182117838041390874820),(1358,4612235510914549719069),(1359,1878069772278267964),(1360,1661854653530554376),(1361,1589839396126556220),(1362,76171182117838041390874757),(1363,1387141674270367780),(1364,1603349094557589540),(1365,12282405028),(1366,9335097462319832735945),(1367,1396149973036736550),(1368,77380587593326032367927453),(1369,13134545706772720951337),(1370,1126024165750956215),(1371,2810167),(1372,10920927384338698674214),(1373,911234489795985226393818087465),(1374,4612172460519632535612),(1375,77380144655275139454468253),(1376,8855464076159572877366),(1377,2398355985748044693524),(1378,4612235510914550038588),(1379,9445818464106941382829),(1380,188572754493532),(1381,633901471333153050184327495884),(1382,138000387637410),(1383,1445724208050831420),(1384,4612235516959917514800),(1385,28412966863738020437475350),(1386,28412966809694825110355993),(1387,12148048019),(1388,1585329197751713809),(1389,1787965337157812228),(1390,633894820470041541673359917224),(1391,633901471333153050184327233708),(1392,1080989268317282413),(1393,1261030437330010129),(1394,4538191810197216223254),(1395,37782510824075525693349910),(1396,122060220211335),(1397,103366375415972),(1398,3547445),(1399,1031427681043259565),(1400,137454927200319),(1401,1711436585126035539),(1402,940942028867029695485570678852),(1403,869298644079460514),(1404,28412966764657727848521748),(1405,4612172457769041362992),(1406,3023201),(1407,4169450602750603034641),(1408,141303955292272),(1409,250079908047615778067237208072),(1410,89464680070542517336350758),(1411,2924841),(1412,12148162733),(1413,900799097895395409),(1414,163279154626568),(1415,1607818055877165076),(1416,1067478469435760772),(1417,1585335794821480477),(1418,2398346971949840908308),(1419,2398355979149095649300),(1420,11437274089914821238809),(1421,140754468847806),(1422,1396146124611698710),(1423,1720413),(1424,136904701436071),(1425,1044961022799282309),(1426,1540278906014556182),(1427,2398346971949840908296),(1428,1261037034399662085),(1429,109957001453591),(1430,1711436584052031539),(1431,15790975927630359339028),(1432,15369732229),(1433,137454121574547),(1434,3579082725450198794288),(1435,11437274089915827929119),(1436,824256599887724694),(1437,14020088513050473963612),(1438,14020088513050473570349),(1439,11806425149670295044113),(1440,1441187618913329169),(1441,7084252354570109820981),(1442,9298023809293577765020),(1443,2398355982998929981462),(1444,1044961022799618212),(1445,1603389776487833701),(1446,32644723813277031559643172),(1447,1761476),(1448,1441220604597764125),(1449,1603340847750209572),(1450,1720389),(1451,9445818464106941358256),(1452,1013428127752904902),(1453,1612349146651058246),(1454,77378373754332164943773841),(1455,16711950529),(1456,136905372795105),(1457,136905372786913),(1458,117657945956485),(1459,118210789040275),(1460,14430027926),(1461,1117010917370028164),(1462,9445818439365111021737),(1463,8301904131263621775513),(1464,900803498021822473),(1465,16711983305),(1466,6752310019544418820119),(1467,109413689344135),(1468,27039040427022260400586103174857123343236390338564),(1469,14021128846212858257453),(1470,815249399827603589),(1471,563012082002829357),(1472,77378373722804218773110941),(1473,9445746396615486808224),(1474,110511657263237),(1475,14020088513050473963580),(1476,12617801780),(1477,14093983877),(1478,16711999717),(1479,140754200436967),(1480,9335137974922383736992),(1481,1040435979809603759),(1482,886427939687426152521410601058),(1483,77378373745326065200660625),(1484,106115154460838),(1485,125355601207437),(1486,127554691555481),(1487,1044962122310688903),(1488,9335083936124767641736),(1489,15235195044),(1490,1153058956312453295),(1491,77380144857962415681773744),(1492,72846082535909922618753184),(1493,1040432131183132807),(1494,9150490364358582894632),(1495,1080963973643952151),(1496,9298023808193663434908),(1497,125906229543045),(1498,131403921899695),(1499,1139547607204798626),(1500,9445818460808339390640),(1501,117659959222405),(1502,1080943079768596521),(1503,1157548814124654728),(1504,12282405014),(1505,106115154485398),(1506,106115154485405),(1507,1153060609472569534),(1508,104465887043719),(1509,1482915),(1510,16980386002),(1511,1139516821281816738),(1512,1071984270167023814),(1513,309519165702405851792303161392),(1514,9445872508401847353550),(1515,8855301925678172479529),(1516,9297978754048064987190),(1517,9445818455308029493410),(1518,1135017067729657917),(1519,140754267390015),(1520,963869838073323654),(1521,3210003715043230982169),(1522,11437373174605322559519),(1523,574464933503090080909326614660),(1524,3763487110841554223108),(1525,100617462030469),(1526,810733703222796349),(1527,950367834143244420),(1528,120957151789188),(1529,109963377123391),(1530,633901773896658357116427010258),(1531,76473450290564168848580770),(1532,497707210790505255593497919540),(1533,136904701378624),(1534,1391679912071176228),(1535,175934544551984),(1536,136343133036567),(1537,1153027619291521184),(1538,125908712800453),(1539,14942159953224739758086),(1540,2535581006945598197911548173189161),(1541,68916889154720540321357977),(1542,15385147566807594008612),(1543,11437445232199360462895),(1544,1033125767164584837124),(1545,1080994217999442085),(1546,2150190453584585897409895756611588),(1547,13023761630398553096200),(1548,93091014645392451370721300),(1549,8412697195593711812805),(1550,3456759802610970293228846808983953707041439748),(1551,123314603042287727034376258),(1552,1261030437598470149),(1553,13208364209366676987945),(1554,1441214007528095785),(1555,202317723689008),(1556,72544293960510362747142301),(1557,1117003218305556617),(1558,1261055727171215367),(1559,1396163717401862163),(1560,28317776302992558027903688022702974432708674076676),(1561,1080994217999442092),(1562,1117015317564473548),(1563,589329584920166268654061821960),(1564,16980582641),(1565,1261038134314082312),(1566,1026940575902449864),(1567,7674777890300112208007),(1568,136904701681871),(1569,118211594543305),(1570,1153060609472446652),(1571,1139548711078707401),(1572,16980336850),(1573,139104865673417),(1574,16980574423),(1575,1715930838434857028),(1576,10330518992783858008070),(1577,1540282755445891091),(1578,28412966764657727445843988),(1579,62871559003799854209179781),(1580,139103120662718),(1581,1585329197751697485),(1582,1085491218744877213),(1583,13134644792563942072388),(1584,13023964325372771401764),(1585,208924121587772),(1586,1761373),(1587,51509734930558845013025570053903597590),(1588,9445602263832203878449),(1589,208915598762076),(1590,1585320400517718047),(1591,1711436584052031547),(1592,1711436584052023325),(1593,9445804950009457393862),(1594,1396163716931960851),(1595,342311506240749574),(1596,139104396099806),(1597,2941239),(1598,136353871896733),(1599,132506722295971),(1600,11437229051170506792998),(1601,14020966716625669070893),(1602,1711436584052072507),(1603,8523395679379461947524),(1604,1261055726500126728),(1605,1603340847884836932),(1606,1153060608667033781),(1607,123708011389064),(1608,168797668150216573936684183444274720972806),(1609,1085494518957662409),(1610,14765711556),(1611,193520556818509),(1612,114861087508179586625601596),(1613,108312969494662),(1614,1441220604597854239),(1615,3984960646211910934569),(1616,31132238211059700178690070),(1617,623997346814183088106639982782),(1618,10920927381589449711621),(1619,127008023060630),(1620,1265537886321950728),(1621,1771072098453726330888),(1622,1085495069048881318),(1623,76169742915970285777748092),(1624,1135030266031128732),(1625,14905446628855839596585),(1626,1153060609002537133),(1627,940942028867029695485570416676),(1628,109963310866579),(1629,9297920205609078169724),(1630,139104395952316),(1631,65894390187793823386845316),(1632,194065480204296),(1633,13134536697924198670341),(1634,16711983273),(1635,14698602694),(1636,9445602263833748308143),(1637,4612235516959917588540),(1638,16644759709),(1639,1265545583842869270),(1640,16644284502),(1641,1153058959735111855),(1642,3579091739246523285552),(1643,139104932954300),(1644,1771072099553237975048),(1645,16845807780),(1646,2040001),(1647,154487894032464),(1648,106115020128413),(1649,9445818439364976574609),(1650,106115020120092),(1651,14430052485),(1652,1080985420429500528),(1653,1711436585126035547),(1654,262463237744553761983627837444),(1655,140754468872397),(1656,70126220951332925597876358),(1657,1044949476249747589),(1658,1085494518957547718),(1659,815249400767201437),(1660,12148162621),(1661,28412966764657727714304022),(1662,14020088513050138124341),(1663,1076486768202145926),(1664,309514329740872988338164064278),(1665,905331838540906661),(1666,4612235516962065334301),(1667,12986944728738600427537),(1668,16980582625),(1669,2040033),(1670,122607224676495),(1671,1035950524204638342),(1672,16980385988),(1673,9445872513900143747292),(1674,815239503753060485),(1675,1914091971422060592),(1676,940942028867029691635065167925),(1677,118209782218905),(1678,569517405582639575214889050262),(1679,77380144830940816776732848),(1680,1715924790651093072),(1681,100617260572807),(1682,309519165702432888233877053493),(1683,3579091739247999860758),(1684,1157547712062996630),(1685,999917328870596761),(1686,4612122919274464043068),(1687,3800421130838347161625),(1688,87971199066245),(1689,13577312604388260708369),(1690,63778253305456582278062212),(1691,3579082729299630088217),(1692,4169450602750603173905),(1693,1035950523265114246),(1694,8781695141205171814550),(1695,4169459609949858037808),(1696,77378373754336014173970577),(1697,62569327548887949571621000),(1698,1049447026616762533),(1699,106113073643544),(1700,10738671751),(1701,9482513769128321556613),(1702,4538335942979625869334),(1703,37782510954696409709248534),(1704,1026920232789540996),(1705,10330568524684251570193),(1706,17614360255194815450199064448174727207),(1707,139104932995301),(1708,16712081637),(1709,1121526065091354820),(1710,1153060606720876727),(1711,8486358058453056209064),(1712,16980123805),(1713,136905171460325),(1714,140754200355045),(1715,42540184495352216030265569345459986601),(1716,10810269458237556883522),(1717,125908847050953),(1718,77380144848956865694474416),(1719,118210789040263),(1720,1603340847884836900),(1721,3579091739248268337174),(1722,563003285842878486),(1723,9445818456959444656288),(1724,11363649242107862130708),(1725,1261055728110739476),(1726,108314513285254),(1727,10330568524685056909337),(1728,1153054010657718447),(1729,3579082729299630284831),(1730,9445818456959444811977),(1731,14765596805),(1732,1085494518957596873),(1733,1044962122311262409),(1734,1153058959735447774),(1735,1153052361591742654),(1736,1153054010859184318),(1737,70126147096801536703266948),(1738,756652568838610967),(1739,110512261243030),(1740,8154384229017440518280),(1741,30527775260712291088408584),(1742,15369650377),(1743,1139548160517439645),(1744,1067474069577007261),(1745,16711999657),(1746,77380587593318886549151906),(1747,118211594543254),(1748,16980304029),(1749,9445858998152788189403),(1750,140754200355017),(1751,1720525),(1752,127008023134415),(1753,16710656064),(1754,2398355985748178911254),(1755,1441187619047546897),(1756,1153045214564450461),(1757,15101173956),(1758,14899929286),(1759,122060220809351),(1760,1441187618577842207),(1761,14899929223),(1762,2547999),(1763,250092300902379941463010287641),(1764,75264155684704446714396840),(1765,118211594215559),(1766,11807303351597028188180),(1767,9335137998564367016093),(1768,1387141674270367764),(1769,968389931113570457),(1770,141304224317621),(1771,139102650998985),(1772,13208904638571102101542),(1773,8892375592454497796232),(1774,28412044404934394966654998),(1775,3210026235790281293855),(1776,15369732297),(1777,968373436022988947),(1778,1802387),(1779,77380144857966262831538351),(1780,119687567288493311217205314),(1781,15369576595),(1782,140751515803838),(1783,9445872512799558082713),(1784,8781695141207319584934),(1785,1013429776953188487),(1786,1135039063399170237),(1787,122060489285767),(1788,9224444015624163000482),(1789,75264155698215245596508328),(1790,139104865886433),(1791,130302598054029),(1792,9445818463007429746864),(1793,1044961021591625926),(1794,8560329696078257004680),(1795,1585320401323089951),(1796,309519165997544756919495245870),(1797,2398346975799809400854),(1798,125908847091913),(1799,122060489285782),(1800,122060220588185),(1801,15237447501881062907935),(1802,15237433991081979469849),(1803,139104396026076),(1804,2072825),(1805,77380587633858430155210914),(1806,1468229559052197894),(1807,106115154460822),(1808,11474383756343523115049),(1809,11437373172956055117849),(1810,4612235510914549817373),(1811,32040297760945562395926534),(1812,968374537145335961),(1813,11437445230550093045801),(1814,9187541524128665772196),(1815,1126036812013772990),(1816,8486358058452854882472),(1817,15237433991081509568537),(1818,13577366650333441073200),(1819,1085494517279801510),(1820,15385134050510213890067),(1821,1062975421308903557),(1822,1859804),(1823,118207768846472),(1824,968374535937269896),(1825,1026921332502495364),(1826,20771337592410081520240230993746149422),(1827,309519165960682802766500200477),(1828,968378385771577497),(1829,11843201538727361036295),(1830,279808000370424893023302664236),(1831,3210003715043230949396),(1832,16980025501),(1833,1605725),(1834,1657386792527716423),(1835,28412966742131482971783188),(1836,9335083949869669654692),(1837,77380144799410671112659097),(1838,9335137994714801275044),(1839,14610298723676822274079),(1840,1711436585126035507),(1841,139103120662711),(1842,487302628465916385529092530473523625476100),(1843,11363433064927097757716),(1844,1153058958460068023),(1845,76167972019532010070442038),(1846,1085497268072390852),(1847,9445746397716005118153),(1848,11806335077677747380245),(1849,1585329197751574557),(1850,13577312604387119996969),(1851,14905446628856175190060),(1852,141300197097568),(1853,981897982156013608),(1854,9445872498503692230835),(1855,1387176309222187044),(1856,9445746397716005101769),(1857,114859316620739711664037924),(1858,1603338098971279396),(1859,1855536378965319711),(1860,1085469776657326242),(1861,10330568523584068886553),(1862,9445858992104333172870),(1863,3579082729298489434143),(1864,1153048513099751631),(1865,71637415024765417651994760),(1866,515044718533180521813973803150),(1867,77380587377136757714043042),(1868,11363649248705133297709),(1869,12282257460),(1870,77380587633858430155284642),(1871,136345952182359),(1872,7084410011351044702364),(1873,194065480204308),(1874,8855301950424768430248),(1875,1117016417277452433),(1876,77380144848943670346776751),(1877,2150175607069896720337864199553028),(1878,309519165702405851792303161361),(1879,3023169),(1880,103366241140905),(1881,4169428084752130891798),(1882,13208377720165357772847),(1883,1657386792527716400),(1884,122113314206249757130022941),(1885,136354543165644),(1886,596757225045675537248810188957),(1887,981896882443313287),(1888,70126184003803232857030790),(1889,2150158273491163044391430960373764),(1890,169876224393236),(1891,7342628397935618048132),(1892,3456759799952473744267448106246252182475317270),(1893,1585329197751697425),(1894,9445818456959310471328),(1895,77378373691277921869865113),(1896,136351656370199),(1897,13577312604388260847633),(1898,1153060608331727055),(1899,1261055726500126740),(1900,8560226109437798195345),(1901,4169459615997507649616),(1902,122113314206249757130063927),(1903,13208377720165559361615),(1904,1121524412534521910),(1905,77380587633863380038066338),(1906,139102986444957),(1907,6247232244784786599469680049668102),(1908,1080995317645164711),(1909,1085494517682479270),(1910,1012738318503066872746860396548),(1911,1391626030229389320),(1912,28412966863738020437499911),(1913,136345280765975),(1914,8560320698774204096645),(1915,8560329705973257265287),(1916,1441187617906696221),(1917,3579091732646768853012),(1918,77380144848956864553672879),(1919,10920688686960707051525),(1920,15237402452140222750751),(1921,4868293345967529398097962876371080),(1922,1080925489730412631),(1923,2150158270771006118239079124811820),(1924,125906363785349),(1925,8621046651157975999391358970568708),(1926,8560226109437932413063),(1927,15089945617330784911409),(1928,124809201172684),(1929,1062975420302393508),(1930,1261144240944259092),(1931,42540427928831785937800650734841307156),(1932,3209972179398599802899),(1933,77380587588826833874542796),(1934,109957673115735),(1935,1010265461698437987236542169117),(1936,53171412006152339592386521244270780445),(1937,139104865788129),(1938,15089733919008555704326),(1939,1031448572972048548),(1940,1044961022799651021),(1941,65894242622850079749456006),(1942,1044949476249731207),(1943,1441187619047645213),(1944,423386197285609491),(1945,1085487370991116421),(1946,12618036868861837647879),(1947,141304224686144),(1948,17181704288),(1949,3800452665380647936007),(1950,71115989949248703876587916558055432221),(1951,2072776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ea379c82d0de5 0x1a3c31485ab046a 0x1f0c35f86670d1a 0x8d61c386d70c4a) (w 0x25da314c54d1c21 0x2b4414988f51486 0x1b3c4a189bb1366 0x178c33c8cdd1c32)) (q (w 0x13447a4ad18bce 0x24444bb8b731486 0x26dc685899515a2 0x38644db4ad190aa) (w 0x178c29b89ea9e83 0x26ec7088c650bce 0x2b447a08629132a 0x250a314c9871256))) (q (q (w 0x2f424c3c91119fa 0x33cc1e046278c4e 0x15062a08560932b 0x33f247bc1dd11ed) (w 0x39347324ad18be2 0x28622280a097a3 0x2f32732c349055d 0x6b43394bcd8972)) (q (w 0xd743574f418356 0x152473446af8c16 0x284e50989169e87 0x3d1637286891e85) (w 0x37be3728def10b5 0x1a9c520835d0a4d 0x1b942918f3f0d56 0x1a9c25684ca8a4f)))) (q (q (q (w 0x1b947a285270a46 0x342446d44ad8d0e 0x2fdc04a868a8997 0x3c8a04ac5230dca) (w 0x2544b645279a12 0x3c5c47d40958dca 0x1b9450980eb012a 0x62c43d8523099e)) (q (w 0x216c2ab8527134a 0x26f468484cb095a 0x23044c640958a46 0x322a04ac0951a12) (w 0x11bc32944ad8fb2 0x34240958dee8997 0x19b42d94095812a 0x24091452789c2))) (q (q (w 0x23061a28be28dcb 0x25b631883fb0b55 0x26f6090811f0781 0x1c362fd85f30e19) (w 0x8609a80210261 0x168e0f483e90b45 0x10c0bf8dc51471 0xac406940418082)) (q (w 0x39dc43b417f894a 0x1ab634386ac90ef 0x133426484fb0a69 0x209c046890689f7) (w 0x28ae1a18a2a9427 0x1082520c6711b5d 0x19c42704be38a16 0x371616a82ae97ef))))) (q (q (q (q (w 0x31c434d86811c11 0x2b442cc4def8a2a 0xbac17281af0cba 0xb145104ad18672) (w 0x39de57b8eb09443 0x16ba758c04d11d9 0x22fc1fa81a9035a 0x10446e589948b5f)) (q (w 0x28b245fc3f51172 0xb140db89958672 0x1a1c25b8f40945b 0x3c8e14288da9e2f) (w 0x18da1cac3390729 0x176c5ce46378d8e 0x2dcc3d488e91146 0x1efc70c88df1176))) (q (q (w 0x4c46d8bcb100e 0x3c8c46b8017001a 0x4c1ff48419082 0x1a7a1ffc1ad0352) (w 0x164a5cec4cd0a12 0x1392791c1ad034e 0x12dc08e8e111a76 0xf242bf8b9c9a77)) (q (w 0x69c2e58a908aff 0x33744204b9d835a 0x4c00b800d12d2 0x18ac20084e89e83) (w 0x3d1636086c30cd2 0x2a425c1c5211705 0x231e4638f478b9e 0x2e227a4cbcb114d)))) (q (q (q (w 0x229a5c4c8a706b2 0x69c5a44f4b85ea 0x2d262c98617035a 0x25a23e9cf170fa5) (w 0x3c5e0098017001a 0x6b40d382311691 0x3d361a289369693 0xf2a31bc36d0c6d)) (q (w 0x142c6754f4f8f26 0x4dc01380c499d7 0x1914400872d0e36 0x23c141801b090a) (w 0x176c112822100c6 0x69c009800d002e 0x9e78b88bb0352 0x3a445389d910c5))) (q (q (w 0x1a7a38dc1ab01da 0x33941778515064e 0x2d227a8c1a70356 0x228451f4b498b9e) (w 0x3c5c3488b490f52 0x343d386391176 0x3082450c0170026 0x3d44672881f0e5a)) (q (w 0x1ac38d88a1114e 0x3400b80270f4e 0x1acc60440278026 0x234445a81a70356) (w 0x22ec3488b490f52 0x4c00680170c72 0x23c16046b39e2e 0x176c110c2250442)))))) (q (q (q (q (q (w 0x18e435982c19146 0x8dc0d481a70462 0x5c3df8f171176 0x1a62359c013001a) (w 0x6f43b482eb17fa 0x1acc40380ed0672 0x2d243d480270f7e 0x3400b86390d22)) (q (w 0x9e78b88bb0026 0x1a660d681a7118d 0x18c0358a6d1145 0x1f645a982448d67) (w 0x228a122c1bd14c2 0x2ca403586b30bb6 0x3c5c45d82450e4a 0x6b40d388c701da))) (q (q (w 0x3d1a359cf171176 0x3c5c45d81ad034e 0x13452188a28e37 0x228633d8f168ed3) (w 0x1d1c01687d90b09 0x6e41498ca51956 0x1ff43d3857700d6 0x3c5c45d85c30bb6)) (q (w 0x3400b871b0f52 0x9c46f8a1b0026 0x2e2445745859e2e 0x9c46f86b30b0a) (w 0x335c3c38bfe804f 0x161608380210e56 0x1ace0d681a71c59 0xa4c2c28e9b0fe1)))) (q (q (q (w 0x17c4359876905b6 0x299c3df88bb004e 0x4c00680171e2e 0x8c431c8a670582) (w 0x22ec11b81a9034e 0x17cc46f42c19e2e 0x5c35987a90582 0x3c5c45d8013001a)) (q (w 0x1ea2160c0270be2 0x18e446f8b490be6 0x22ec009800d002e 0x8c411045859e2e) (w 0x176c11b81a9034e 0x8c636f8a228443 0xa4c655471b8442 0x1da40ac88ae8ed3))) (q (q (w 0x6f438d87a700d6 0x3b42c286b30f52 0x9c2f882c1100e 0x4c00680170c72) (w 0x1d92013cf171176 0x566162875f1e16 0xb9c07581fb10c5 0x6c42d741fb858a)) (q (w 0x5640fd42c18b86 0x1e9c34c886d036e 0x201c16087fd0462 0x3400b8a670dbe) (w 0x232a0acc12b0026 0x228a0fdcc9f1b5a 0x3c5a0fdc1fb1446 0x2f2c40381fb0da6))))) (q (q (q (q (w 0x5645a485850f52 0x4c00680170c72 0x5660138f171176 0x5c0ac8b990fe1) (w 0x6a4009800d0356 0x302411088a282b3 0x88c047801a83f7 0x3400b8283052e)) (q (w 0x6e0d481a70026 0x237c46888b503f5 0x22ec78b8b490f52 0x340ac87bf0c72) (w 0x3d2a0fdc0170026 0x237c0fd83270672 0x5643df81a70356 0x6ae009800d002e))) (q (q (w 0xa4c45185db0035 0x228200dcf171176 0x7ee78b88bb0b86 0x234445a837f1dad) (w 0x1e0c393877f13ba 0x222c3e987870fa2 0x1a44009800d002e 0x6c1cd81ab004e)) (q (w 0x4c00680170f7e 0x6ac0fd863702b2 0x3d0478b82370c72 0x6c68588c28037) (w 0x9e29284cc8037 0xe720acc54b1b79 0x6c4b441ab852e 0x6e0098017001a)))) (q (q (q (w 0x7ee16283391b69 0x6c1e283c10991 0x88e1678a988443 0x8c61d78a5f0769) (w 0xe1c734866b0615 0xb062e78a9a846f 0xdfe24282950c89 0x39fa2c2c0fb00e1)) (q (w 0x170e59e83430376 0xda231bc2cf0ce5 0x1a6618f822f0712 0x2e62359c8b11535) (w 0x1b7e1678bc300b6 0x1c6e2bb89ab0ef1 0x1de634f8a0d1849 0x1c2417b47a9867e))) (q (q (w 0x279459685e08f7f 0x279474147d394c2 0x196434d47f194c2 0x3940db8f188ffb) (w 0x113c2c58674900f 0x131c26689fd0cd2 0x218e58682168b17 0x189a436c5110ac9)) (q (w 0x17543df462787f6 0x222e178867b0ce2 0x228628a8c611c0d 0x22be0f185771699) (w 0x13346f0803b03ad 0x22c60f18b1c83af 0x364a45ac03b0999 0x11ac06448bb87a6))))))) (q (q (q (q (q (q (w 0x1fc43e540c981a6 0xa86150834a918f 0x83a45dc8bb1b39 0xa4c1ca48cb8526) (w 0x1dae3b5813491a3 0xb8c511c65d170d 0x1f843ee8aed1036 0x53251fc5f31ae2)) (q (w 0x1322533c5f3103e 0x3012536c4b70076 0x321c27284f908da 0x3bdc6784a99896e) (w 0x14bc28f800e961b 0x2ca61fd8b58963b 0xbaa596c5211d99 0x55259ec0eb068a))) (q (q (w 0x2d260b9815589fe 0x23da5a6c4bb0991 0x17ec34f4b538662 0x319c17f4347868e) (w 0x2d662a38e0e8bf7 0xba2568c9e515a1 0x1f74576881b1446 0x288e2f98d710fc2)) (q (w 0x16525c4c51f098d 0xf4c2e78d9d0cda 0x2ff6292856c9797 0x26725ffc3591be9) (w 0x2b0a630ce191a16 0xd45f74c67858a 0x9c6a48145098e 0x318201ac1850a4a)))) (q (q (q (w 0x1b545dc4bef8aae 0x36b65f6877899cb 0x37d6211842d0a69 0x3a701c5cf1c05) (w 0x36ea65fccbf07de 0x9fc05f4dbb87b2 0x39fe3688e909c5b 0x1afa572cae51995)) (q (w 0x100c6cc42bf857e 0x366650981449997 0x39d2741ce610601 0x386448c4e918092) (w 0x3a1e70a8e869233 0x2d42671c18719c5 0x2b3e4338bed159e 0x156a5f6c4850ac1))) (q (q (w 0x121466f455b9546 0xb2c47b4aa395c6 0x6e40d28ca499bf 0x37166e283ac834b) (w 0x300e0c18c031d9d 0x2e5a74dccdd122d 0x347a150cb810542 0x140c3394b81892e)) (q (w 0x2e5e06e86728a07 0x131c26484fd1532 0x39b227ec579096e 0x347e6028a998c0a) (w 0x13f2736cea30ac9 0x37dc20044fd8016 0x11dc7164df7998e 0x3a8e36b8d8c9c5b))))) (q (q (q (q (w 0x291a766c9f313b5 0x2345fc49c7938e 0xf4c33682c097f3 0x151c2f642c19b3a) (w 0x246448b4ecf885a 0x3bde46286149233 0x3bda771c6cd1dc5 0x32fc2734ef78d9a)) (q (w 0x34d60438d349e17 0x31e26a0c2b91a81 0x189a63cc62b0aa6 0x1b2467745b58b6a) (w 0x33be1fe84e48c4f 0x3c5e16b811f0619 0x1052345c6e30d15 0x1e8a7a3c07d07e6))) (q (q (w 0xfdc27249139226 0x12b43fb4f4b896e 0x3d463418a46895b 0x39127a9c68d10bd) (w 0x32741cd839d06ee 0x386c13e8a969c8b 0x1b2413ec6870d82 0x3440c080b49c37)) (q (w 0x279464c4f55819a 0x12b431f4f578fb2 0xf544de8ca6895b 0x1af43478e889eb3) (w 0x9341374e898caa 0x941e5426f863e 0x3dc07e8ada863f 0xddc1b886fa81ef)))) (q (q (q (w 0xdc62608a8681fb 0x13062ca8b230781 0x74437dc2210f8d 0x6c46b44c18982) (w 0x7441ee85968f8f 0x2a1e05a8f0287bb 0x3c0e144828f0459 0x2bbe1c08af715dd)) (q (w 0x2ce25d5c1191755 0x39627adc2cf1612 0x2ef45eb4e59839a 0x3d76602859097af) (w 0x13227afc0cd0335 0xb5452f4f618972 0x3d8e1488b5094bf 0xf0437d85bf082d))) (q (q (w 0x125c20d4f658786 0x10f45234f67879a 0xe741cb869f04c6 0x2b6a641cc83190a) (w 0x8827b4cc21185a 0x7441788f6b85a6 0x172c2c94f6d85ee 0x235c0d681a70c06)) (q (w 0x1004272401b8036 0x146c29088b6835b 0x235e63f87c68b27 0x35725cecb9d0f8d) (w 0x1b6431a4c7f8d9a 0x28612480a08c6b 0x32d2124c5211d01 0x1a347a14cb58d92)))))) (q (q (q (q (q (w 0x2e062e58b809abb 0x39fa11bc6d3046d 0xe145774e7f8a9e 0x296e3668a5a95df) (w 0x36921f3c6e307cd 0x154c7664da58d92 0x90616282409d03 0x22fa1a6c6e30699)) (q (w 0x39478c41a98352 0x395e0838e56917f 0x3472743c53f1d0d 0x29843ab4d1d9b4e) (w 0x31ae6358c828eaf 0x261a641c4a119c9 0xf3c54c49878bc6 0x1b543468daa9533))) (q (q (w 0x2f6e5348bda9b57 0x339253bca771595 0x9b42d64ecd8f86 0x1bea136c667159a) (w 0x8bc5d84acd801e 0x1a04276869a9763 0x3c661c0830889db 0x2812640cc81041d)) (q (w 0x46c4024a05868a 0x8e415e4f43822e 0xe3c1b442bd8466 0x9027b8c2f51edf) (w 0x1db45308d7901da 0x9063b787e90e96 0x40444f476f8602 0x3dce2928d869af3)))) (q (q (q (w 0x3dd625c851b1ad5 0x5fa7bbccb91975 0x303c6184f798152 0x32be0438cae9863) (w 0x2fac735c1151cd5 0x3dee521897e97d7 0x270a5f5cbeb1265 0x2ec411d4f7b9ef6)) (q (w 0x1c045248b090642 0x1c22380c4bb05a6 0x19c433d84c9081e 0x5041d482f105ee) (w 0x3df64e18679027e 0x270c7bfca1d0cf1 0x16fc2014f818722 0x39ae73589329f07))) (q (q (w 0xbec5c28d490f89 0x1fc03987c49f0b 0x2ee636b8bb89f0f 0x3a4e1e78e930b21) (w 0x1bfc7c4cde91e3d 0x1f127c5c0f315b6 0x270a3e2c11b022e 0x1dfc4e283271116)) (q (w 0xc0c14989df1382 0x3dec47e8375168e 0xc543388d509117 0x3e3e50c8b8d1f1b) (w 0x222c0f189b11386 0x3dec47e889f01ea 0x146c263488b9cd6 0x2fbc4e14f7b8972))))) (q (q (q (q (w 0x3ddc0a24f91933a 0x3e144bf4f779422 0xbec6574f779eee 0x3e1a657c1411b2e) (w 0xe5c41c83271492 0x5ac3804d979b6e 0x1efa380cde51492 0x293433d84b702d6)) (q (w 0x3e1c0cd8e13131e 0x270c6cb877f0e02 0x155c46f839106ea 0x227c6578f771f22) (w 0x3df44a5814111fa 0x32e465d81408e03 0x1c047ad89329977 0x1c0646f8caf1976))) (q (q (w 0x33415e87eb1385 0x13ec71880bf0892 0x66c5a28bb106d2 0x22d40b58df51f02) (w 0xbcc5848c9b1736 0x45408c8f0905e2 0x24cc5f58e6b059e 0x1c0409c8f910aae)) (q (w 0x1fac3ca42bd9eee 0x9342f68bf7019a 0x32c41b480bf09f2 0xb440cd8bb11bea) (w 0xe46be82f302d6 0x1f141ea844d0076 0x29345a784b70236 0x1c0409c8f910aae)))) (q (q (q (w 0x2eec445424d9eee 0x1c044a589c3049a 0x9367c082bd05f2 0xaf65c58033024d) (w 0x141a2f6c2cf0619 0xbc41798327035e 0xd741db45078be6 0x4c44a9813686bb)) (q (w 0x241c3108916876f 0xcf42ff8afa8e03 0x307c436428b8516 0x251429e85390842) (w 0x13ac6d78cbe8f2b 0x159429b8c1f1b7a 0x12dc3c387d10abe 0x24244838c65114e))) (q (q (w 0x240c3c387d10f2a 0x114c30c47c59222 0x1b546c2445384ba 0x222e14b8b5090db) (w 0x245c4878a19120d 0x237e6858916914f 0x31441db8793063d 0x1d6a484cc2d18ee)) (q (w 0x1a042208e350c3e 0xa4c567490f8d06 0x23fe5fc88fe928b 0x6cc48789450dee) (w 0x24443ee87e91ae2 0x11f414988a70aee 0xf2420983e3104e 0x241c23d8ed31426)))))))) (q (q (q (q (q (q (q (w 0x240448c85f31cea 0x245c685890b1d36 0x219c28a8dac928b 0x1a7c19e890e90cf) (w 0x251440d8e531676 0xa4c45389110792 0x24642f98e7508fa 0x342c4858e9b1202)) (q (w 0x114037490f922e 0x22bc37b82150372 0x1c4447f857703c6 0x1f8c40d8ceb0842) (w 0x1f843eb87dd0e9e 0x209c483890f1916 0x39d4769847d0902 0x4ac45389031222))) (q (q (w 0x342c48588670526 0x17cc74d8901122e 0x6046cc406f9232 0x242c2f98867104e) (w 0x3a6c48089171a16 0x242c7298d391232 0x3a6c48089171a16 0x1fdc3ec8c8b0792)) (q (w 0x24642f988a700de 0x1d643c8804880df 0x77c2d0421594a2 0x187c10a45a18c3e) (w 0x35c473a8e350366 0x1f8c3ec89e50fea 0x85614985f30fca 0x307a388c45f0ac1)))) (q (q (q (w 0x3932413c5f319d6 0x33ac2408c09067a 0xfaa433c5f314a2 0x209c3ca8e530e22) (w 0x7943ac875b0f32 0xcb450487e70b42 0x27941e48c09067a 0x8543ff87d10fee)) (q (w 0x17cc2bb81a5095a 0x38d445389111206 0x246403788450526 0x237c4858e9b1202) (w 0x2cec2888e4c83cb 0x322a10ac5f319d6 0x206c3ed87fb1d22 0x1d643c885f31032))) (q (q (w 0x1a4c21986c487d7 0xfac43382150cfe 0x1d6c3e2839b06da 0xcf40f2861b0c3e) (w 0x237c4858c09065a 0xa4c0d289031222 0x229c2bb806f108a 0x246474d89010be6)) (q (w 0x19ec48a85cf121a 0xb2c6da406f8e02 0x41c72541e5865a 0x277459282fe842b) (w 0xf6c26643eb93be 0x1274368857487b7 0x12b65da8e308867 0x2b2a152c2b10549))))) (q (q (q (q (w 0x51c070461f88de 0x1fac2008cc68d27 0x290c4834401885a 0x1c4625b83148e03) (w 0x2b8a3acc4b71b5d 0x1bc47047918e5a 0x2a42037c9070e02 0x1c063368d930066)) (q (w 0x1e6629f87b31c0d 0x285c3e5865b153d 0x285a3d9c53f1c0e 0x1b123e2c5390962) (w 0x1b646ae47ff8a0a 0x219e2288a9a908b 0x1cfa453c6870ddd 0x275c0808c530042))) (q (q (w 0x12ec6b548df8a7e 0x23fe08084d891c3 0x245a480c42d1ea5 0x39941d9406f80de) (w 0x32021d7c6e9075e 0x1ba60ee87730e9e 0x1ba406c54f1019 0x2bdc037477d8efa)) (q (w 0x12842df8ecc9207 0x242e2508d66920f 0x12d2486c35900dd 0xe4450e402d805a) (w 0x4240868352921f 0x26545618db50056 0x30d2488c375058a 0x3d6420b49158aa6)))) (q (q (q (w 0xf6e29083da922f 0x1ba48cc11b19dd 0x4e468a4945919a 0x28261668cde92a7) (w 0x19e416783a905e1 0x24062a889009427 0x38aa3b7c1e30edd 0x2cf2548c2c50482)) (q (w 0x3fc7774a9f836e 0x22345b880eb140a 0xb140c5819310de 0x3ac7628a049597) (w 0xb143b74acf858a 0x15440a88a4a8edf 0x62c6dc41518d1a 0x2bde66e89be8317))) (q (q (w 0x142434a8a1f0999 0x287e2a88e0e8d2b 0x104251ec5211479 0x38c7554afb87e6) (w 0x2ed66be8b4e964b 0xccc50a8c1305ed 0x33a46c3435986b2 0x2d9c6b78c430df6)) (q (w 0xb2471c4b67896e 0x2fe602e841297d7 0x304e090811f0df5 0x2b7261ac5251bc9) (w 0xfbc0ac4add9b8a 0x31462e58d6c82b3 0x14e0298051061d 0x5b22d7c5bf0b5d)))))) (q (q (q (q (q (w 0x2bc1adc35b1692 0x2f1403740af8466 0x2f16126885c9693 0xff61fe8b0d19dd) (w 0x2a941ef84511ab5 0x2a962db85791662 0x33f2463c8c70abd 0x2b2426c4b0d8cba)) (q (w 0x1f6434a8c0c9593 0x37941104695836e 0xfec7404c779b0e 0x14e44f543fb8c62) (w 0x28644904c818d02 0x32ee19e875a995f 0x21aa586cb0d05c9 0x1f4a66fc87311d2))) (q (q (w 0x2e4a674c6b70a12 0x28644bd4d15871a 0xe161c28b929ab7 0x25ca5c9c3c9169d) (w 0x1e526aec97f11d2 0xedc3ca4d678dfe 0xc9c2f88cd69b2f 0x366650c88ea99af)) (q (w 0x2c846944db99b46 0x12dc33c8a8909ca 0xe1c1ae4d29995e 0x371666e884886bb) (w 0x2aaa707c04d00dd 0x38646ae4e3994da 0x356c71c806f1272 0x28646578d291826)))) (q (q (q (w 0x7aa694cdb9171a 0x337469441eb8096 0x24e479f8d5c9a53 0x23a44c74d5d99ba) (w 0x1fc1104db99276 0x4fc0a28d49022a 0x2e346ae4e398302 0x368c6cc8a191ab6)) (q (w 0x366628a87a89abb 0x1b12725c5f310de 0xc246fa873d0b4e 0x19ec75088cd116a) (w 0x345467b8aab1c86 0x1f1c5db8cdd059e 0x2e346948d5d00de 0x169e6858caf1b46))) (q (q (w 0x17cc3ec89e5196d 0x278668589e0919b 0x23a4657ccdd1279 0xcdc0758a6a996f) (w 0x28be3368a2e94d7 0x131a2d3c7eb0b4d 0x362458e4d29963a 0x35765008d870cda)) (q (w 0x1862721c2931c69 0xb4c17a425b84b6 0x394e18b8a4685eb 0xc42732c127098d) (w 0x2ca461e43118a72 0x1f644f28af49cd7 0x352c0374af58be6 0x3386670806e9a97))))) (q (q (q (q (w 0x3742740cd290629 0xdbc0f24e918672 0x14ce14b853283cb 0x156e28586810ab5) (w 0x1bea74dc3391221 0x2c1c2c44ea18236 0xbfc5048302960f 0x363a504c2f9123a)) (q (w 0x15fc4664d8f8c62 0x3a84643457f9eae 0xbfc06b88f69d43 0xbe448e8683155e) (w 0x44c3784aaf858a 0x24743b98aed0dd2 0x44e0db82c505f2 0x2d4a374cbb500dd))) (q (q (w 0xb8c17c891d0686 0x12a47af81448de3 0x3a940048039017e 0x36c47408b8b1762) (w 0x12dc3df8f8f089a 0x27842ab8da3149a 0x321a01cc67b171a 0x2a94226cea1022e)) (q (w 0x33745fd44a98d6a 0x2e2625c8b8896a7 0x15fe4f285f30afd 0x25ca5dac2f100dd) (w 0x25ba5fdcb8d1432 0x2aa467e4c879432 0x33f61ba81fa9553 0x3a8617c889b175e)))) (q (q (q (w 0x3a844748ddf1105 0x1c22750c2c50672 0x33e417b867b0ce2 0x25dc4758c09064e) (w 0x2fec50c82f9123a 0x169c6d189e116a6 0x2d4c6438ea100de 0x18e45fd85a71b46)) (q (w 0x2232604c7eb1ab6 0xbe447488931bf6 0x368c4418c090b4e 0xe45a74c8796a6) (w 0x321c03780399432 0x1a445a983911136 0x1c3241ec83d1812 0x2dfc0a6869b155e))) (q (q (w 0x265401582f9123a 0x1dfc4ef82c51586 0x1e044f28c6314c2 0x1c363488339072e) (w 0x434386851506a5 0x2b0c4ca802b01ae 0x7ec162833906ea 0x20f42d3837500de)) (q (w 0x302206bc9e116a6 0xe460441fb98ca 0xe63488b530722 0x209c73a435381ae) (w 0x3dac358470d8be6 0x358c6b28aa507fa 0x1c3442885790b6e 0x1fec6428b7f0eb6))))))) (q (q (q (q (q (q (w 0x1e043c281dd13ca 0xa4c25b839b168e 0x24741a988551086 0x30243488da305f2) (w 0x27845a985a706ea 0x7ee41e80d703f6 0x169c17c8a2f1b91 0x35c01c884c86a7)) (q (w 0x30240fd80f506a6 0x12a46b240d79b46 0x1a441c888411ac6 0x302406b885916a6) (w 0x28b401c806e83f7 0x216447c81fb1346 0x368c41e837501ae 0x25fc3f58b530b4e))) (q (q (w 0x35e6d88e808073 0x369a01cce190071 0x286401c41238246 0x12246f98f2a8073) (w 0x3c21a41fb892a 0xff62f987a886a7 0x221c57a87cb1c0d 0x10d649f8a1d128e)) (q (w 0x133c3238f230099 0x16f45c783ff0b5a 0xf1c37d83c31642 0x368c01c88050f4e) (w 0x131c45a8126809b 0x1366f2804d07ff 0xf1c37d85bd19e1 0x169c17c804d07fe)))) (q (q (q (w 0x3542026cde51b46 0x2e3433880091b46 0x1bc68584c7009a 0x93c05a404d9432) (w 0x3dc2127c0d10196 0x1af438483230cd6 0x169c17c8e7f1b1e 0x14942a786310cea)) (q (w 0x2b32191c6d10a46 0xf4419184a9802a 0x146c5b186d11aca 0x2602191cb5f0a42) (w 0x3cfc4bf46479d62 0x23ac4bd8e4b0e1b 0x16f44b8893912e6 0xc8c6d18b8d0cf6))) (q (q (w 0x1bc50c804d19ba 0x2a6c6208c048b7b 0x22322dbc5790b6e 0x25c421a88279d1e) (w 0xf242618db10c8e 0xf4425480390b4e 0x33746d185b70a12 0x14c428f852f0fd6)) (q (w 0x34dc44644358646 0x132432384af12e2 0x368c01c8435169e 0x147c29787eb0b6e) (w 0x10d628483230a62 0x191c28488271271 0xf44254843507f6 0x147c29787eb0b6e))))) (q (q (q (q (w 0x368c1918cdd0a62 0xc8c4b880390b4e 0x2864037804d0b7a 0xc8e00c84a8809b) (w 0xd4a218c4311069 0x14346b94353802a 0x39c409844358a72 0xc8a254c77f0e46)) (q (w 0x1a842dbc51d0a5a 0x125419143fb87f6 0x3b40358b02892b 0x208c21c86448b7b) (w 0x2bb437883008873 0x24e2323c2c50ee6 0xc6c54046f199ba 0x40c00f80070e5e))) (q (q (w 0x29e40b280ff01f2 0x1cac38281370262 0x28141a285150ece 0x169c16282f9123a) (w 0x1e01c804d01d6 0x146c2908c051835 0x2ca450c8a4d0992 0x142464a431b896e)) (q (w 0x17cc34f8c990792 0x207c3b287dd068a 0xb146308a0515da 0x1cbe01c85a7009a) (w 0x1b4c44889c51279 0x266439789911aca 0x29843c083450fd6 0x1341628c61140a)))) (q (q (q (w 0x342c4c080390b4e 0x2a2406e82208e5f 0x359435886b51b86 0x38642bc8aa51ac6) (w 0x25fa110c639096e 0x1cbc70c80071432 0x240918d28800f 0x4ac2d382f90016)) (q (w 0xc52091c4b70072 0x48c358c4b71432 0x1fac11089c08e5f 0x386443e8e190e5e) (w 0x1c4609187108443 0x1cbe4358b8d0e5d 0x2bb43ee881f1551 0x209e19c82e30eca))) (q (q (w 0x28642d382f917e5 0x17cc2008878907b 0x48c34f88731962 0x293418a85090012) (w 0x20f44ac878113ca 0x1cbc19c8b8d096e 0x8842ab8a191c32 0x3592110c04d000e)) (q (w 0x21ba200c6b10da6 0x48e50c84010246 0x494200c7cd1d95 0x1c09182208d63) (w 0xc6c38888708247 0x1c0918b8d1432 0x2422003ca1912de 0x208c606872b0a22)))))) (q (q (q (q (q (w 0xc043f0876d0ee2 0x16f440388f70c8e 0x41c16282f9123a 0x31a47114123836e) (w 0x11ec3b687f70c8a 0x149437585750d2a 0x21bc09189711596 0xc9c1a283430662)) (q (w 0x23ac47489371272 0x4ac2f989771b46 0x286401c85a7009a 0x2882003cbfb000e) (w 0x25fa01cc0eb068a 0x1e50c8e19000e 0x286400387eb12f5 0x191421d8e4c800f))) (q (q (w 0x15dc692404d8c7e 0x8860f188ca8247 0x361a18dc3d51d81 0xd5c037443b8a62) (w 0xd36249834c86af 0x3c6a005c00b0dc9 0xd541774427884e 0x147421345a7839a)) (q (w 0x191e6028c948b7b 0x11bc54b46e58b6e 0x32c2375c55313b6 0x23ea388c6690d1a) (w 0x19a4264472f99ba 0x1fae2df8df08f9b 0x320a276c4ed18d5 0x1d6473d48078b7e)))) (q (q (q (w 0x20f666384b71886 0x39ea420cd0b11f5 0xbfc07a8a1f1b4e 0x253c47684b71b5e) (w 0x265c476485586ea 0x197434d8509149a 0x21564ee89df10aa 0x22d63168de70d7d)) (q (w 0x220a465c50700dd 0x2ec471888e3138a 0x3514266852f168a 0xbcc5848cf90cf6) (w 0x23940038a4105e2 0x220a47bc06f19ba 0x2ec471888e310aa 0x3514266852f168a))) (q (q (w 0xbcc5848cf90cf6 0x23940038a4105e2 0x1dfc47e806f19ba 0xbc647b878113ca) (w 0x23aa3e2c50b0f89 0x7c56d485594ca 0x29e408280fb1bd2 0x1c1409881371626)) (q (w 0x1c0c59787250f96 0x271a47bc51501d6 0xe7433182c704c6 0xb946e6850b12b2) (w 0x298438189dd0f0e 0xce439287230e56 0x215642a88649213 0x14e429e82431ca5))))) (q (q (q (q (w 0x2c4c53c816504c6 0x1f2c3828397073a 0x14543818b2f0f02 0x23d447388550672) (w 0x219666e88e5086e 0x239419c87b31105 0x14e471247b399ba 0x3bc3d9873f0d02)) (q (w 0x23cc47a851501ce 0x215466e88e5000e 0xbc44768865086e 0x1ba178c75911fa) (w 0x144438144379396 0x2af23d9c7251212 0x1e9a42ac4810bf2 0xfdc3468a1f172e))) (q (q (w 0xf5441e857b1cf6 0x20f625b819d1886 0x219621685511bed 0xbc4003883d11d5) (w 0x313c59d483d969e 0x15dc31088f90be6 0x242633f800711e6 0x37426483c90ce6)) (q (w 0x253c47149958976 0x1db403782c3059e 0x242457a8d250ce6 0x14420983c90986) (w 0x265444188f90f4e 0x23b466e88e50c42 0x23c42bb857b0a12 0x23cc233846d1c06)))) (q (q (q (w 0x12bc6934995800e 0x23b407a89951402 0x34e24cac5090a6e 0x20942ea88f90be6) (w 0x33744728a7319e6 0x20924cbce0311e2 0x23e403b85f31a72 0x104c25d85d50f4e)) (q (w 0x337447284c90822 0x220a412ce0311e2 0x157c3ea872d1912 0x14dc031807b1086) (w 0x18dc51c88e2938f 0x1db403789091106 0x76c47c8af51a4a 0x271c20c80610baa))) (q (q (w 0x15ec23a8cdd11ca 0x11b470188f10aee 0x18de00388f308ce 0x3494169c2d300dd) (w 0x188448488f90ce6 0x23cc2bb8cdd11ca 0x130c31b87a7000e 0x26544cb88250792)) (q (w 0x23f470188f10af6 0x142441e88ed000e 0x13e473d846708da 0x3542261c8eb05e2) (w 0x1334338867b0b1e 0x1bc73283ff098e 0xfc6c387a68b1f 0x144421086ff11d6))))))))) (q (q (q (q (q (q (q (q (w 0x315469380e501da 0x23d44738d951aea 0x337447283390a6e 0x15dc5f5463788ae) (w 0x8fc52381bf0d06 0x1d0407882c905c6 0x238a078c4210e42 0xac3d38aa71a46)) (q (w 0x23d447380f1003a 0x239419c800711e6 0xb92078c84319ba 0x98c0788dcd1e0e) (w 0x1e245768397073a 0x145428887bb0f6a 0x239c6ba8d2709aa 0x3374472833911ea))) (q (q (w 0x23ac69a814081e3 0x8fe26384bb1146 0xb26340850b1589 0x14dc07880f5047d) (w 0x18dc42184570ce2 0x23b426384af0976 0x163c26384b91cf6 0x20f417888fd0986)) (q (w 0x253c57a876c81e3 0xb3c26488e30792 0x23e428382c30ce2 0x2dcc478867b0baa) (w 0x23cc2c7850911d6 0x1bc66e88e5000e 0xf2468c88f0847f 0x1884266881711f2)))) (q (q (q (w 0x23ac3ec89e503ae 0x144439f84d90f6a 0x1c47988f50a12 0x3b407282c905b6) (w 0x3374472833918aa 0x75c6968d3683af 0x239429f83390202 0x12b436241d799ba)) (q (w 0xe5c334867106da 0x15fc1e487810992 0x3a842bb88e31a4a 0x2dcc31088f111f2) (w 0x23cc441823f0672 0x23ac66e88e5000e 0x361c59885de85c7 0x19e433d87a70d9e))) (q (q (w 0x19c425d88e31a46 0x142428a84c71222 0xce40eb884305c6 0x33744728883047e) (w 0x294452341d7800e 0xe7438d881b051e 0x322c3c087e50fba 0x2af211fc5f30afe)) (q (w 0x75a171c5fd0906 0x23f441e88ed01e2 0x75e52c806e81e3 0xcdc545865d1585) (w 0x12b637186ae85e3 0x1bf2261c11b194d 0x5a408180f9003e 0x1cd476e8131026e))))) (q (q (q (q (w 0x8b207cc7890e5a 0x4c4144831702ea 0x2dfc07c8b51072e 0x1cd40b2872d0f12) (w 0x70403740f9867e 0x70616d82d88207 0x1ba16cc9d900dd 0xbcc03742ef85de)) (q (w 0xc5e1a4806e85e7 0x1ba1a4c35500dd 0x71c03742f785ee 0xb3e167806e838f) (w 0x1ba176c2ed00dd 0xd3c03742d185a2 0x7260e4806e869f 0x1ba0e6c1cd00dd))) (q (q (w 0xb6c0e941d183a2 0x76616d81d883a7 0x1ba1aac36500dd 0x2bac037436386c6) (w 0x141e555806e86cb 0x1ba31bcbc300dd 0x2d1403746af9612 0xd461a8806e8d9f)) (q (w 0x1ba37ecb7d00dd 0x2d74037471b9766 0x1d065d1806e8e43 0x1ba1b5c2db06d5) (w 0x22cc03747a797c2 0x1c7e38f806e902f 0x1ba17dc2fb00dd 0x33dc0374825942a)))) (q (q (q (w 0x1926324806e907b 0x1ba421cbc900dd 0xd84037488394de 0x228e6ea806e86c3) (w 0x1ba459cd7d00dd 0x254403748e39bc6 0x239e16d8d9291cb 0x1ba3a1c74300dd)) (q (w 0x294c03743e187c2 0x23c665c806e91d7 0x1ba192c32500dd 0x3c2403748f39abe) (w 0x23e65b7806e91eb 0x1ba47ecc0b00dd 0x1d4c03749099cfa 0x24465d4806e8ea7))) (q (q (w 0x1ba4a8ce5100dd 0xb6c00249959dea 0x265e5d0806e800b 0x1ba4e3ce3b00dd) (w 0x2edc03749cb99f2 0x276e73b806e93b3 0x1ba0d8c2db0361 0x1efc03749b5936a)) (q (w 0x27865ff806e8f7f 0x1ba50aca4900dd 0xb6c6d646df8dbe 0x88e111806e9433) (w 0x261a516caef00dd 0x2f04037498785b6 0xf761ee806e945f 0x1ba260c4c100dd)))))) (q (q (q (q (q (w 0x39640374a499eda 0x17b62f6806e94a7 0x1ba126c24d00dd 0xb6c3804a5999b6) (w 0x49e093806e8e03 0x1ba15ec2bd00dd 0x2f140374a139426 0xebe1d7806e94df)) (q (w 0x1ba17ac2f500dd 0x3234037495392a6 0xb6e16d88ba9503 0x1ba1acc35900dd) (w 0xffc03748bb9f1a 0x2a9656b806e87ff 0xbba037c5a700dd 0x44467e45a7835e))) (q (q (w 0x147c29783229553 0x23c2e389a09557 0x1b1445386c2955f 0x2b0e685885a914f) (w 0x14ae5f7852b1385 0x2b2e03b8a7312d1 0x273449880390d5d 0x104c5658195070e)) (q (w 0x1af4360846f06da 0x26341918ac30ae6 0x7ec3388669033a 0x3aec7ba87c71bd6) (w 0x36746f0852510f6 0x14ac34882c107a6 0x2a1c41b4039947a 0x26240e689c700c6)))) (q (q (q (w 0x1d240d787f1042e 0x17c43c087830b2e 0x1ea419f8293184a 0xe42b486d91292) (w 0x21ec54d85d311f6 0x149433681fb137e 0x36746f582c10a12 0x1f1c7ba83d31bc2)) (q (w 0x28f429586911586 0x3ac0938a008073 0x93c04c803702d2 0x309447d40378196) (w 0x26bc5a584128197 0x269401b8aaf08e2 0x222c41b403790f6 0x1cd43ed80cb006e))) (q (q (w 0x1a7c40f88190f12 0x28f42b685090b26 0xcfc4df89a50be6 0x222a01bc94910f6) (w 0x21ec19f857f0f02 0x27d22b6c8371292 0x32c55787a98b26 0x269451e857f0f02)) (q (w 0x1ea2445c949067e 0x143c11f47a9947a 0x1f7440d869f0a2e 0x8fe19f85f31916) (w 0x15a423789f30991 0x8fc1e484cd0826 0x222c4d787a908ae 0x26dc56180370ada))))) (q (q (q (q (w 0x28f475d89bf12ce 0x252443d8039134a 0x15fc3c040378a56 0x269404780cb047f) (w 0x21ec19f89a50ada 0x128c2b640cb9292 0xe44d280cb006e 0x6aa01bc52b137e)) (q (w 0x149444c8837047e 0x32e4a48a3d1d76 0xce426386711769 0xdc29280cb064e) (w 0x26fc01c89a51292 0x1c1404e40378a56 0x28846e8837b0ece 0x22ba04ec34501d6))) (q (q (w 0x1b044d7866b0b4e 0x2c1c4c440cb9b1e 0x27341d0825f035e 0x240c47d82950196) (w 0x259c4db809d13b6 0x115c36c89a50be6 0x32e0c988370c6a 0x1a74193834503ad)) (q (w 0x26bc64587dd1036 0xe1c7348d8f0cfe 0xf5405880cb1262 0x142443d85f30792) (w 0x12242b981931cde 0x26943d48159131a 0x1b6451e8ebb0316 0x10444ed85dc8163)))) (q (q (q (w 0x24c42378631013a 0x2c43e68e690d7a 0x184c3e38159131a 0x26fc4b389b70d22) (w 0x18d422b818b10f6 0x64c41b8e6f0a12 0x22743d484890ae6 0xdc51e8ebb0db2)) (q (w 0xde01c852b1586 0xe634782d10ce5 0x27661287030f01 0x125201bcd0b006d) (w 0xd3c17740b18912 0x28dc58c40cb85a2 0x62e27f815282b3 0x16e420883f90981))) (q (q (w 0x36720c9cb4d0af2 0x154260823f8cda 0x97e5a684110836 0xf4264884b1e25) (w 0xd3e5a6896903a2 0xa02244c7410b29 0x8e41b48699074a 0xcb61968cba8473)) (q (w 0x171c29382770d89 0x19a42738d8b0c62 0x9de1fa84e10cda 0x22da1b4c51110a9) (w 0x310a24ac4f90892 0x38c4fb44a3896e 0x13fe32d8e248983 0x143e53089e51619))))))) (q (q (q (q (q (q (w 0x251a28bc03712f9 0x128c191452795ee 0x14ae52685210a36 0x14ac37384a30b25) (w 0x198437b452b949a 0x1af41d186c48adb 0x37fc1ee80b28b4f 0x1d040c1818d0692)) (q (w 0x21c1eb82f7007a 0x1df2059c1d1170a 0x154435e43d7831a 0x101c27043dd8d1a) (w 0x13860c78d30880f 0xd721adc23306b5 0x434180435d8d9a 0x172c2c8461383c2))) (q (q (w 0x36d21e7c3cf0c0a 0x1662302c2c5066e 0x2632347c5d30392 0xa8c1d6469999ba) (w 0x3ccc20d42a38dae 0x28dc59b46e78b96 0x38644c74741938a 0x2634521896e8f53)) (q (w 0x222e3d4898c9097 0x260c44ccb7312dd 0x222c34886991b72 0x26264c6884b11da) (w 0xbf244cc8991319 0x78c1ba8af50eda 0x132416189230792 0x260c4658671059e)))) (q (q (q (w 0x24ec2c785091132 0x212c4768007130a 0x222c34c8989131a 0x163c142898a8b1f) (w 0x11a2c7c88f131a 0x1a6449d484b86de 0x222e5b68adc8d33 0xf2447cbbb0281)) (q (w 0xf60e7859704ba 0xf601e8df9111d 0xfcc23683c30cda 0x34d41e9841308de) (w 0x2e7433484b71bd6 0x100c02e8140839f 0x106c2dc84b7039e 0x2e7469a83d30826))) (q (q (w 0xd14499405d9bd6 0x112429a41cf90d2 0x1740fd8de1111f 0x22665ce8deb0972) (w 0x7140bc844b0c2d 0xf4c7938a43144e 0x23b602e84b90cda 0x248e5a087f10f01)) (q (w 0x26164a481830289 0x2612491c8fb1246 0xd6a491c9230672 0x1af436286ef0746) (w 0x6bc2cb861704ba 0x123423388371246 0xd4c0bc89c308d2 0x13345328b730a12))))) (q (q (q (q (w 0x19b433483d31132 0x2e7402e81fb1a6a 0xd6e4768deb0972 0x190a1d1c465001d) (w 0x14543814617850e 0x11941a94643868a 0x174c51384170896 0x34d425c866d07a6)) (q (w 0x112e02e8deb173a 0x105c4738aad0745 0x16dc26643a38cda 0x76c08c80609133) (w 0x1d24715820f1262 0x1dfc3c1836d13be 0x25244e48b410d8a 0x26fc14a8691121e))) (q (q (w 0x20dc01e8669078a 0x6bc25b88fb135e 0x2a5c334866d0b2e 0x28741b68db6807b) (w 0x20043c48a970d8a 0x26fc41b82950c8a 0x119c01e85f111f6 0x2264234846b091a)) (q (w 0x173c2e585b90812 0xf4c1ad86910746 0x17423d8d350cd2 0x112c6f584b9173a) (w 0x78c0888b46807b 0xdb4498889d00c3 0x2a5c3628df9143a 0x26bc2c7869114a6)))) (q (q (q (w 0x23ec4df8837052a 0xb6437786bc841f 0x105c2dc820f111e 0x11a4246846508ce) (w 0x11245b983530916 0x7ec225803d1bc2 0x12e425b8d3500ba 0x2e7433486710cda)) (q (w 0xc8a01ecdeb07a6 0x3dd42908df3187e 0x1bec03d8d6b07a6 0x17601e8a011bd6) (w 0x3d7201ec03d1b39 0x7ee29a8f110c06 0x7ec107c4b91b39 0x1124250848b05b3))) (q (q (w 0xd6e2e583d30822 0x36721d1c6ed1215 0xf4c1d184098e02 0x19521d1c8110b96) (w 0x1022063c573018e 0x4b2204c3d30112 0x2a64201441782ea 0x17c40a6444b8846)) (q (w 0x86c5768651103e 0x92c4a481d3167a 0x10246fa846f0746 0xf4c76084030816) (w 0x6741ad85090b96 0x6bc43d803d10b6 0x164c16c421b9386 0x112c2e5821b07e2)))))) (q (q (q (q (q (w 0x86e440819d06b6 0x31c049864b1d11 0x37d423786d50caa 0x343c201840b0812) (w 0x256c72e85991d82 0xf41e98b9d0436 0x24e0ce835b0b96 0x37d430186db0c99)) (q (w 0x100c205846f1a16 0x67404980071d82 0x24e2e583d306b6 0x1f41e788110a69) (w 0x367444082db0cda 0xf4c04980091ec2 0x24e1e984cd0b96 0xf3c03e8ddb0029))) (q (q (w 0x19b425c88e7078a 0x2e742628b311bca 0x3d1a063c5cb07a6 0xd4c47383c50916) (w 0x172c1e98b9d0976 0x542458afa8437 0x147c10d8d9c8497 0x86e04980c70a5e)) (q (w 0x147c10d84090dcd 0x172c1e98093018e 0x92c4ca842a8127 0x36745c4866d06a6) (w 0x2d342e58b9d14ca 0x7ea063c3d30126 0xf1420884c50942 0x2e741e184250856)))) (q (q (q (w 0x31c1e98b4d0b96 0x92c24b8f2c818f 0x26543368a0083f7 0xf4c0fd80c68437) (w 0x83c2e580930436 0x12ec25c83528127 0x7ee36b8cd2818f 0x1f44107ce071139)) (q (w 0x92e34f881d0437 0xb3c47981f91e31 0xb6669b889c83f3 0xd4216dce9f1319) (w 0x381a1a9c6a31dfa 0x6744c681011982 0x266c284803d10b6 0xf4c26680630a4a))) (q (q (w 0x1424470435b913a 0x1f40448ecb0df6 0x24c4df872f0cca 0x14f430086448747) (w 0x3b2c56c82950a1a 0x30ac41b43cf890a 0xe8c7338deb079e 0x1fec53089670afa)) (q (w 0x1cb43ea8e730e52 0x18c09b87250c86 0x26fc1ad887b01d6 0xe8e01e885b0126) (w 0xcdc61281ab0cc9 0x1cac3c383a31292 0x21ec03180eb026e 0x26fc01e885b06b6))))) (q (q (q (q (w 0x41c59343a38126 0x2eb417a8931064e 0x2240e48743052e 0x24c4df88fb0cca) (w 0xf3e031803d10b6 0x57e062815f1d95 0x1c9c38c87d1024a 0xa4c3c187850f0e)) (q (w 0x305c7654125890a 0x576242816102ba 0x1ca40b187190189 0x6ac0ae81370d62) (w 0x3161498485024a 0x1f44092ce731f15 0x218c074874d020a 0xbd40d78769042e))) (q (q (w 0xa4c42d89b712ce 0x4920aec0d51292 0x1f446108137185a 0x30943c187870e4e) (w 0x25a406a815d064e 0x31441b808300ee 0x26dc4b38949079e 0x216c1ad887b00c6)) (q (w 0xe8c04989bf007a 0x35ac284820e818b 0xa540af40d58976 0x1bec0418837090a) (w 0x30b4394871901aa 0x259c7398f8b007e 0x24c4df8063136e 0x21ec07480e30746)))) (q (q (q (w 0x35601e885b06b6 0x3d408386371261 0x3543ea872d026a 0xe8c01e885b00c6) (w 0x18ec10b40d5818a 0x14540d785650d3e 0x49638f89c30a0e 0x98c165828d0eb5)) (q (w 0x27bc1808cd90842 0x57608381e31d66 0x26545cf8b4d12d1 0x5744d785790b72) (w 0xf4c4988107086a 0x277c1d189b712ce 0x1cb43ea8e730e46 0x216c03180d5026e))) (q (q (w 0x26fc1ad887b007a 0xc9c092415d8126 0x1c6c0298969142a 0x1f540ae8a2d059e) (w 0x1ca439689e50e96 0x2e7406a81370e4a 0x216c1ad887b00c6 0xe8c04989bf007a)) (q (w 0x72424440d5818a 0x31406a872f0ba6 0x2632062c3d30746 0x31606280d5833a) (w 0x41c0f18ca90259 0x24c01e8036824b 0x316062815d9336 0x270c0afc5151a01)))))))) (q (q (q (q (q (q (q (w 0xb3c5da871f064e 0x10da0b0c53f0202 0x1bc59c41639826 0xd3a037cb9d059e) (w 0x3dd4058809517f2 0x256062809307a6 0x227404a81611335 0x1c6c0b1898d00de)) (q (w 0x2d241678a2d10f6 0x2e7401e885b0126 0x39cc0718f8a80df 0x1c8c3e48d7b1842) (w 0xa340358124812b 0x1dec38586f5180e 0xb2c4d5837d0eee 0xc0c1808c750cc2))) (q (q (w 0x78c04a89df0fc6 0x11444f041258b46 0x24c25d8a151ad6 0x20946c588a482c3) (w 0x25a41fc8e931536 0x16e44ca859102c2 0x24c06283d30af2 0x1dc4284821a82c3)) (q (w 0xb0c33883011ad6 0x78c0838357176a 0x1d4c47d8161135e 0x1bc49880c5173a) (w 0x28d20b1c03d10b6 0x21ec09280950a7e 0x5844d785a302c6 0x259c04989bf020e)))) (q (q (q (w 0x24c41c889b710b6 0x1d4c47d803d00de 0x25606a80c5173a 0x148c2c983f3069d) (w 0x24c7ba80b10826 0x922092c0c507a6 0x15b418041618db2 0x1eec3db87730fd2)) (q (w 0x540b0853709b6 0xffc25783c507e6 0x26bc0f181251ad6 0x104c0c9810707c6) (w 0x14ac0588b4d131a 0x24c404a899b1eea 0x2e743a988fb00de 0xf442d809307a6))) (q (q (w 0x1fb45a3406f818a 0x24c4083809583c6 0x19c447d8ec70526 0x35ac1ff85d3135e) (w 0x263412f84130326 0x14ac0588125169a 0x26fc1e98b9d1eea 0x31401e885b0126)) (q (w 0x3352092c06f1292 0xb3c5da83271d3e 0x1594240873e82c3 0x14e44ef87d118ea) (w 0x309466a877f0f0e 0x8820b1c1e30526 0x2ed40d782c3115a 0x1ac0b1832705ee))))) (q (q (q (q (w 0xa4c69781e319b2 0x16dc4334163820e 0x15e42dc8d8b0b22 0x5844988163135e) (w 0x378428489b707a6 0x26fc03789490526 0x216c092899b0126 0x1832037c0d5007a)) (q (w 0x174c347899708a2 0xf4c6f0806f11f6 0x266a037c0c50126 0x215447b41259d3e) (w 0x259c04989bf01aa 0x1bc4db803d10b6 0x58628489c302ba 0x2dd40b1ce9f1a9d))) (q (q (w 0x64e1c8866f1386 0x64c498810702c5 0xa247a841639386 0x3a7c66a8ac50592) (w 0x2a6c0b1894916fe 0x26dc4b383d30ba6 0x270c01e885b10aa 0x58e0ae8093137e)) (q (w 0x6d421089611a9d 0x23ec74f88c70592 0x128c4c6885502c6 0x21ec555852f08ae) (w 0xf442d896702c2 0x57404989bf136e 0x586284806f1386 0x58e1db8c2d1e49)))) (q (q (q (w 0x58c21084b105b1 0x64e22b89b712ce 0x227410dc54311bd 0x174c54d8579135e) (w 0x26dc1e9819311f6 0x27743ea872d00de 0x128c4c6820f0f92 0x24c01e885b02ba)) (q (w 0x1a5c32d82d88327 0x1f2c4f281930bf2 0x14bc251898d041e 0x5841a2887b1556) (w 0x24c4df803d10b6 0x142403789c302ba 0x64e0b1879482c3 0x134a0b0c1611bc1))) (q (q (w 0xf944ee87e316b6 0x359a124c53d0c3a 0xa3639587d10042 0x14442fc8af31a6d) (w 0x1ee479a828c8597 0x325c4f382ca851b 0x3b44e842cb8a7e 0x105423d8efa85b3)) (q (w 0x3b406282d907c6 0xf442d806f02ba 0xb6601e885b013e 0xc0e01e809f10b5) (w 0x6d43b48ee51291 0x14c416c88fb00d6 0x1bc04989bf01da 0xb6601e885b02c2)))))) (q (q (q (q (q (w 0xa1c3ea875b1e3d 0x32ac3968341065e 0x1ac0da8c210532 0x3b44db896711f6) (w 0xc9c505432f90b6 0x198c50382e51292 0x11ec20a83e309a6 0x1f542af85630a12)) (q (w 0x1c8c3968a6113ba 0x1bc0ae80c50e4a 0x1e5c01e885b02c2 0xb6443d832f01da) (w 0x26fc037815d10b6 0x57474f803d0126 0x128c45240d581aa 0x83a16cc1611c1a))) (q (q (w 0x3ac098872d0faa 0x2634284853110f6 0x1bc0ae816105b2 0x3782172c03d10b6) (w 0x1612197c1610a62 0x4dc61281ab020a 0x21ec07583370262 0x1bc4b38949065e)) (q (w 0x263401e885b01aa 0x1dfc04989bf05b2 0x258409841ab8e46 0x398c498432f9e3e) (w 0x216c0b0806f1afe 0x1c8c16c898d007a 0x358443d434f8356 0x6ae0b081ab069e)))) (q (q (q (w 0xbac7398d69037d 0xa4c1478a610faa 0x4c458a87250e5a 0x35aa0dfc0eb066e) (w 0x227429f84d5095e 0xb644c6815d05ca 0x263404f81ab13ba 0x6ae01e885b05b2)) (q (w 0xb9616c83031319 0x12bc43d85311ad5 0xb9475984d5037e 0x24c4df89b70afa) (w 0x144d7896701aa 0x26340d5853702c2 0x1bc4a4815d05b2 0x22720dfc03d10b6))) (q (q (w 0x26344ee81bf0a86 0x6fe01e885b05b2 0x3c7c3ea872d0f2d 0x1bfc0df8d6110f6) (w 0x259c4ee8f3518a6 0x26fc0ae80d5136e 0x1bc00289af0126 0x263401e885b02c2)) (q (w 0x160d5853705b2 0x6fe43d80eb065d 0x1bc4db89671ac2 0x1f2439180d502c2) (w 0x263404989bf000a 0x14dc01e885b05b2 0x3a72172c15d0356 0x2b6a181c6870d72))))) (q (q (q (q (w 0x227476b8e5f01ca 0xa4c612839b066a 0x25244db8967185a 0x14642758322865f) (w 0x1a44049815708aa 0x23ec20a846d037e 0x26dc4b382e5065e 0x58403780d5018a)) (q (w 0x325c2af87230efe 0x11f423d8ad9106e 0x216c00287c90ac6 0x14dc16c898d007a) (w 0x57404989bf0356 0x1be36a8d90800b 0x1812062c6eb0dc9 0x3c206ac3750222))) (q (q (w 0x23ec42088ef1c32 0x5760038ece81e3 0x6ae22d833909d9 0x22da061c0c30739) (w 0x2f3c5e68635147a 0x25f468588db14ea 0x2ec11d41bf9a12 0xc8a018c4230062)) (q (w 0x37f44b242d98c1e 0xcbe3e0889c85cb 0x3d3a172cd0905c9 0x160c01285f50dfe) (w 0xde44ff40258b0e 0xd6e0c6840c869f 0xdf63548c330d55 0xa66076806b0531)))) (q (q (q (w 0x3d2a1d1c4270aa9 0x280429583c11e86 0x2d3c7a4832505f6 0x323c79c4325896e) (w 0x12dc18a8b8b1a96 0xc962c78325169e 0xd5c18b818b11c5 0x29347a488b30782)) (q (w 0x1545b443b7969e 0xc9202ac11b0282 0x2d3c02a83b707be 0x19241ac43258b1e) (w 0xf1679984128783 0x1afa114c22901e1 0x72407843cf94b2 0x102615e83b68393))) (q (q (w 0x102e7b285af0df5 0x10c2206c11d0c6d 0x15437444159616 0x15602a83b6884f) (w 0x25a21dbcc7b0609 0x1b12215c1170236 0x1c6c3358bf719fe 0x317a059c0090166)) (q (w 0x1a7c40c87db1726 0xc9c05989a50be6 0x26bc4e6890d049a 0xd2446d8545137e) (w 0xea40a140b399ba 0x12fc1e186c115d2 0x10ac27184e70cd2 0x236c1a489cd0166))))))) (q (q (q (w 0x33741ab887b0a2a 0xa02059c90d049a 0x1ad40a187f9009e 0x6b20a1c3a70752) (w 0x5040198087024e 0x1ad414041ad8012 0x2f43be82bf074e 0x1fc09c820314b2)) (q (w 0x273448180850066 0x345a09cc0090692 0x2fb407887cf052a 0x9e44df821f090a) (w 0x296435f861b0c5a 0x1aec11c42818a2a 0xbb4101857b0ce6 0x2f414081c703a2))) (q (q (w 0x6341d483a5106e 0x6b426e8139028a 0x14dc2a980550012 0x934481840d0166) (w 0x27341ab887b121a 0x15666e88db0692 0x5141d487110d7d 0xd5c1a489cd0aae)) (q (w 0x240c02a8633121a 0x242048cdd11b6 0x50c33486be8167 0x2cc215842519de) (w 0x154448a815311c6 0xd244e6831706ae 0x236c48180550c66 0xb399ba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,16644874441),(3,2040039),(5,100065759912069),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,139103590490275),(16,153933305790469),(18,7220817623877865971232550217129990),(19,15101100189),(22,32039854985043497856811029),(24,4219253760957356236317245979197585),(26,123705931047065),(27,131956496474264),(28,124258908332084),(30,15369576601),(32,232759023920552554471440326663),(35,886396201694690895436865437737),(36,178126320082948),(38,61146779985817524549330004855967055916),(41,104465886683271),(42,69521167597091514852581428),(44,13825794191),(46,1080989819751440537),(47,1035941177416278183),(48,255041944627720937812699455519),(55,132506252337342),(56,19948751844240868136501252),(73,16175112393),(74,74957201138150408569823254),(78,309519165370242858526209024020),(79,136345280520215),(80,1207024624592855044),(87,7121222423158889529477),(88,1080987620258488521),(89,67405547412765913796845620),(97,11806281034482084618249),(98,77380587588827383496106194),(99,14161658060),(100,7637744768020833730696),(101,102815344336948),(106,3210026233041367851037),(107,8523422700980447805597),(108,28412155085388391460806675),(109,8560302670631463428232),(120,1376296),(121,19949194611137382822494212),(123,14647012049144898576388),(124,71947000852865516886935463218454405140),(126,14352044306644888551455),(129,95119098552372),(133,14647106643980540108804),(137,1072088114281993252032808820765),(145,309519165776233375327597371445),(146,136354475008087),(147,14161313844),(164,2150128559605231334346751075393563),(166,14020088505352482988085),(168,544759813907196506535418372228),(170,121508518387858),(172,11843102459536431374361),(174,1121520016971981000),(175,309514329740850455494674063382),(176,138555109974217),(177,123622995624126565484666905),(188,1117025213370474697),(191,72845197002109745213046920),(197,121508518396059),(201,479164098140114835557433659434000871399449),(206,15369691337),(207,140754468700333),(208,131957302001805),(209,139104396042430),(210,32644723813277031559536645),(212,574474001627545014367587459225),(213,7708107968795214563182757821292597),(216,1139537709519003701),(223,16980385985),(224,837769598262722613),(227,92919806599220),(228,125905154768936),(230,125905692565556),(231,9297978754047796494389),(233,774711505958502453),(234,1026915284316102788),(235,12617965620),(236,1026915284114505781),(242,562985691509088278),(245,262474118556631218402674139167),(252,4665432111125777069031348109369396),(253,1126032410947338415),(254,548888),(255,819750800968704134),(256,1035923583082487942),(258,1035927981531652230),(263,1585403414786572375),(264,16712007873),(266,1445703312832929799),(269,6937277362911205783907758458003481),(272,89464680079549716725309476),(273,1139534964633034804),(276,1044931881580167208),(277,6247229765882245932743214602797062),(278,32038858770779428822024222),(280,9445602263833949544608),(282,8892375605648100352162),(283,1121518365959446678),(285,102266259734690),(287,15369789641),(288,770029838001851637697752670233),(290,15385071001762416197637),(291,15385147558008279416877),(292,15237519568273341603919),(293,74958012988567528464375868),(294,138548733771828),(295,515044717463179285298995593348),(301,1135037413527748797),(303,594281345004065825439253545012),(304,277330607695589446404731625488),(306,77380587593332631719485585),(310,75868876875959185482023074),(311,105016045478050),(314,1585335794821365789),(315,1040453574143369417),(318,1153060607727730850),(322,2040049),(325,4612140932571649646633),(326,4783680005045774764016035050911729259479482386),(332,2213848002167801323525),(336,77378373722796522057474193),(337,1085473625820594351),(338,1085469776657268881),(342,869296994543485073),(343,1085473625552068770),(350,9195003956),(352,9298280541413594202313),(356,563003286044237884),(357,37783101264014817846616089),(359,12282388532),(360,12550823988),(361,12013690932),(364,9335133495515099644110),(365,136353803935839),(369,37782658542159797596684305),(370,16980410593),(375,103366039732276),(376,37782510824075525559132180),(377,11946721332),(378,103365100068916),(379,12617809972),(381,110512194084916),(385,9335056924973035085986),(392,1540284404982276118),(394,125358420066436),(395,106115557187636),(396,15237452002731508555814),(397,70126184003803228830482565),(398,136353871896604),(399,178125984538633),(401,131956026753228),(402,869278847165186100),(405,255944016192933683448195731963161951190520345867264022),(406,15089999660526313381934),(407,74956610842342799113101337),(409,139104060186812),(419,14020088508101261893661),(420,106115557072948),(421,869298643609600157),(422,626470506366829754536063942801),(423,11437373171306787676191),(424,1139514621251829812),(425,42041724011790268927789950927698673716),(426,139100905775156),(427,106115556941876),(428,1139542662422470708),(429,62871559080369843699064974),(430,139101174423725),(432,1031424931592904756),(433,139100905906228),(434,103366375276596),(435,9335137972723360481437),(436,563012082338471996),(437,1135011021691519029),(440,1017935026518900883),(446,77380587633869427754631340),(447,13577312604388260651025),(448,869299743725289634),(450,1040437629077045423),(455,105565935550637),(458,11806479192865823432752),(465,5192923328738667932053884167176398),(469,7121298999746992775313),(471,75264524470953386689429556),(475,13245041498340280549398),(478,1540282755446136851),(480,1139536063003639860),(481,896305396087570564),(482,72845824317529935047622789),(483,124804368744580),(485,178125984538628),(487,1153052359242580020),(488,15302459539),(491,8892199927326797078580),(493,15101173893),(494,140753462059223),(496,1008912430745722932),(499,76473450452703651844030626),(501,15237402456538739040278),(502,98530332310453589293457414),(509,77380587588828482806227106),(510,37783101282031964329943069),(511,14765039668),(512,1265573624208392209),(513,1035945575865442438),(515,584376917737195185381775278217),(517,69822882331462787459481686),(522,1080973871396167761),(523,84627131802403763166281736),(526,968389382095954055),(527,1513271053555212304),(528,15053020595190753755202),(531,118210117705780),(532,8892371087755358773410),(533,1117010915356762244),(535,86321931624584),(537,9187491979583552749713),(538,436899197472710678),(539,104465886789684),(540,7464808181607925262507409217552425),(541,139101711081605),(544,1010270297401675909507230244912),(550,72544072572557129944342660),(553,138554371768461),(561,13209454080476500992079),(569,77380144848951916751347888),(586,1117015317967151310),(593,14430101705),(596,124522790807472577557241878),(598,1139543211641413805),(602,32039854985043497856811012),(608,423386195674996755),(609,1040449724912705671),(613,77380144848943670346965168),(623,15237433991081509568534),(624,123705326968965),(633,1117025213169082503),(634,1873550777609060432),(635,13577366650332836921392),(637,1135030265091489948),(638,8523427206779433664659),(639,4612122919273859915805),(641,1017936126030790834),(643,12282265652),(647,126035128867268016761905172),(651,136355549814936),(652,307041169708493860410606764060),(659,16107044928),(660,1117016417613095069),(661,15101255881),(665,34155733495845923638968337),(672,12986944727638283509791),(673,1540281106178498585),(674,1085489568940392610),(685,4612122919274396909628),(701,15436906723),(703,1878069771674361916),(704,279807395833728110513388732462),(708,13134644792563807584292),(709,1153060609539834076),(711,1753174),(713,136354543149262),(719,1612345298024800335),(720,13208377720165357707305),(721,463918594066161671),(723,1126030763626078369),(730,1085494519158989007),(731,139104328851662),(734,1153060608935755995),(737,114859316620751259287593005),(738,507587455961990950708201242668),(752,11363649245956354228265),(756,107599010140683813456879657),(757,28317776302989068642130713966038496449290116964356),(758,100616455241780),(759,10920927390935567114248),(765,6287809439765410196378456122703894),(776,139104931799103),(777,11437229051169969790983),(778,140754468593854),(779,13577312601638340780073),(780,1135037413527748780),(783,5192920853160968408155732638793927),(784,16712081609),(785,33551602663459632861003820),(787,16980517069),(788,7181353014),(800,1585388571379556383),(801,15385147560757058314260),(803,1031445275578392782),(818,1117003217700716560),(834,1540278906014343187),(837,9335137989766461898914),(841,945853788350210075),(842,126035128867287808038314025),(844,14362001472),(848,1139537714083274914),(854,139104060407996),(855,11946795060),(857,76171182117838041390915780),(859,15385575404921151725609),(871,9298023809293376258100),(878,123160269340877),(879,106115154108468),(885,1153060607257886927),(888,16711745600),(889,30527885995230375845429289),(891,13208332681418425950249),(892,279807093676109723846278717476),(893,131951194325124),(894,801728704870916148),(895,1842008532686258180),(897,15385147558008749203476),(898,3514653),(899,1445717610041311280),(900,128107199135909),(901,1769972931565568044),(902,1638524),(903,623994626140793147029368209580),(904,138555311259804),(906,3318029),(907,33852911673054519103692804),(909,125906027847732),(910,13209409044479287418887),(912,77378373754321719448969268),(915,3449113),(917,3514649),(918,3547417),(920,3318043),(921,226505905651792),(922,3547421),(923,3383583),(925,3514655),(926,1008928926910300366),(927,262474421489161483201370275844),(928,2398346975800010784799),(932,3449129),(933,3481897),(935,3547433),(936,14352044320389790793794),(938,1783483730447679532),(939,126034243279434541378641926),(940,1761485),(941,1842030525603495980),(942,277330608654923736974124138512),(944,4611978786491718869030),(945,37783433282875301464260644),(949,2029367048981818032136),(951,31133566345106709893292054),(953,3547447),(954,14942340130748496445506),(956,37783101313557161721692201),(958,1085473623941316660),(964,3547457),(965,3252549),(967,3252551),(968,1950081180317696017),(970,1010265462141191375150966825026),(972,3579082729298824781846),(973,16175145191),(975,124826092304153396034289690),(976,1878068121400131634),(977,14610298737421724516418),(978,626472923701491724782770921494),(979,963868736682508340),(980,136903559970902),(982,2398355985746165415956),(984,11437229051169768464409),(985,382498151756759435198178190410558715895828),(988,3514711),(990,11363649245956488470569),(991,1049454175321554996),(992,26296534923593984560586777),(993,1085494516742758562),(994,563003285842878534),(995,1966243),(998,2056388),(1000,3514721),(1001,126035128835757662777286697),(1004,3416421),(1005,3449189),(1006,3481957),(1009,3383655),(1011,34156213174254881468710950),(1012,3481959),(1013,8892402627247341117606),(1015,13134644785966536564804),(1016,15385147558008749203492),(1021,3481969),(1022,1711436584522055740),(1023,1126030763424727195),(1025,15237573608719084118071),(1026,1008886589873487968),(1027,1085494518890438832),(1028,8523265057398753345686),(1029,140754200338633),(1030,1153054010859184288),(1031,139104395993250),(1034,2213848007114865426452),(1035,1026918582850756660),(1040,26296534901074886576562205),(1041,13134568224770857803817),(1042,139102986444852),(1043,37782916814576383022219300),(1046,15385039458423552778281),(1054,801736402056486964),(1055,1139543209829441698),(1057,104465886666804),(1058,123709756547255),(1061,7261357684283166105865730734260265),(1067,122406174390860263425384454),(1071,9445858997602965242062),(1072,8560293666731079549064),(1073,1771072098453726347272),(1074,126458535796936),(1078,1085491220154384585),(1083,8194355942810861777645007886712854),(1087,1022569606016082725675769102377),(1089,9335137974922920607796),(1093,633898146381118055256826503330),(1104,309517654545153863596854468637),(1105,141304224317492),(1106,139104865722574),(1107,74962256325242260932788414),(1108,9445818460806728720560),(1109,309514328670817699280801996825),(1111,32644797613767974040444964),(1112,11437445226701668032534),(1113,108314512900148),(1114,9445858998153123594415),(1115,136354073264332),(1116,1040449724912705683),(1117,1026930677478621236),(1118,9445818456959444263057),(1119,391842307055493139),(1120,4612077861835095908377),(1122,1139536612759691426),(1123,37782510954696407897251876),(1124,14430101654),(1125,53801811167832815182774324),(1126,15385147569556372815908),(1127,1035946125218201747),(1128,96718677764131257546350633),(1129,633901773527669425298942206135),(1130,9298244508218461790415),(1131,15571148963),(1132,1139542662422733010),(1134,4612235513113841639501),(1137,968358592548855860),(1138,8412620619003460763700),(1140,4612194980714980483113),(1141,140754468184116),(1144,109962505379892),(1146,125906363392052),(1148,8301904131262346633268),(1150,68916889154713392757547060),(1151,12617996332615759814681),(1152,1153053461439013079),(1153,869298643609600052),(1154,8117391640234722132100),(1155,8892371098750475051170),(1156,9445872498503692214324),(1158,139101174472756),(1160,72846082535909921343668276),(1161,2150158273491347520844867620093956),(1162,136354408882380),(1163,574474001627504476472174985352),(1164,1040449725516685447),(1166,1491011),(1167,1116993323170717828),(1174,1932097572630618143),(1179,4612194980714644938793),(1186,138001595465780),(1191,11437373174605322534943),(1192,16979828788),(1193,689133765310586932),(1194,139104395993295),(1195,123710025072775),(1196,1441220604597878837),(1199,77380587633869427754893516),(1200,15089828501747556081668),(1202,139104328909025),(1204,136349240836228),(1206,1044962122311327951),(1212,1711436585125765173),(1219,14020390255875379257397),(1232,8560329695528098078856),(1242,1139542662422175796),(1244,14462535618802949144606),(1246,7932987261437885997188),(1250,1441187618913443871),(1252,76473782579684604398510133),(1253,11945877556),(1254,106115691282594),(1255,28412966787176825497002004),(1256,3468379737509561810964),(1257,3468379737509561810952),(1258,3579060201952221798408),(1259,12618009843414641926169),(1260,1139547607204642868),(1262,3383639),(1263,3383607),(1265,2287643992258225815572),(1266,3416445),(1268,37783433377471237355864141),(1269,4612235516962065334364),(1270,4612235513113774637133),(1271,2287643984011888607240),(1272,1071984270166614182),(1273,140753462083795),(1275,423386195406520339),(1276,1540282755446104086),(1277,2056412),(1278,140754468831452),(1279,11437373172956055117855),(1280,14094508165),(1281,16845971589),(1282,11363757328498918924313),(1284,767554863178799545422083964932),(1285,139102986444988),(1286,3121473),(1287,141303955292224),(1288,110512261300377),(1289,1121502422369574964),(1290,12617670708),(1291,3579091739247999860806),(1292,386275075358352202930248392745),(1293,16980582632),(1294,17247993920),(1295,14698602646),(1297,309519165776233357734404456468),(1298,128103306002456),(1300,2892097),(1301,11363757328498919055401),(1302,8449478085502699847732),(1303,12282150964),(1304,120960373596361),(1305,1153060609606656188),(1306,124825391327875843876003871),(1307,2629943),(1308,11437373174605322436639),(1309,93997782959210404992327709),(1310,15101173961),(1311,37783101291044111051563044),(1312,1679539),(1314,1400655221931507743),(1315,262470492037476332793191841836),(1316,1031427677754368052),(1317,7933005284632488460420),(1318,1802455),(1319,104465886789779),(1320,1711436585125814331),(1322,175934678769712),(1323,16980263069),(1325,1139543212379611298),(1326,1044947826982305928),(1327,860288146155643045),(1328,3416373),(1329,3579091736498750930966),(1330,13758963869),(1331,130568600713360667660787765),(1332,105015642783906),(1333,34155880939179279103795225),(1334,14429757573),(1335,138546787024920),(1336,37783101291044110716018729),(1337,936859236700397701),(1339,633901471333153050184327495877),(1340,85838345315539249942134796),(1341,10939973686),(1342,122060220457095),(1343,2213857015963387609108),(1344,1153060608667033652),(1345,3121509),(1346,37783433282875301464145940),(1348,14899929238),(1349,4612235510912603635741),(1350,279804976653788186214161260582),(1351,2629929),(1352,31133566376633007601950745),(1353,684600476050317336),(1354,684582881716527128),(1355,140754468847838),(1358,4612235510914549719069),(1359,93091900251237576014536729),(1360,1661854653530554376),(1361,34155733495824480477560849),(1362,11007057972),(1363,1387141674270367780),(1364,4612077867332788461599),(1365,131956228079773),(1368,77380587593326032367927453),(1369,13134545706772720951337),(1370,1126024165750956215),(1371,2810167),(1372,10920927384338698674214),(1373,911234489795985226393818087465),(1374,4612172460519632535612),(1375,77380144655275139454468253),(1376,8855464076159572877366),(1377,15100739608),(1378,4612235510914550038588),(1379,9445818464106941382829),(1380,3579091739247999762454),(1383,4611933745545897779222),(1384,8458527445913093390243843558252564),(1385,28412966863738020437475350),(1386,28412966809694825110355993),(1388,1585329197751713809),(1389,1787965337157812228),(1391,633901471333153050184327233708),(1392,1080989268317282413),(1393,1261030437330010129),(1394,37782916652445147639242774),(1395,37782510824075525693349910),(1398,3547445),(1400,137454927200319),(1402,15385147569556373078084),(1404,28412966764657727848521748),(1406,3023201),(1407,4169450602750603034641),(1408,141303955292272),(1410,89464680070542517336350758),(1415,1607818055877165076),(1416,1067478469435760772),(1417,1585335794821480477),(1418,2398346971949840908308),(1419,2398355979149095649300),(1421,140754468847806),(1422,121509860581509),(1423,1720413),(1425,1044961022799282309),(1426,144295842390971137499199812168315419279364),(1428,1040455223410835663),(1429,109957001453591),(1430,1153054010859167904),(1431,15790975927630359339028),(1433,137454121574547),(1434,3579082725450198794288),(1435,11437274089915827929119),(1436,824256599887724694),(1438,11363757328497979400217),(1439,11806425149670295044113),(1440,1441187618913329169),(1441,7084252354570109820981),(1443,2398355982998929981462),(1444,106115154288692),(1446,1605779),(1447,1761476),(1448,1441220604597764125),(1450,1720389),(1451,9445818464106941358256),(1452,123709756727446),(1455,16711950529),(1456,136905372795105),(1458,117657945956485),(1459,72543482182161834624393328),(1460,14430027926),(1461,1117010917370028164),(1464,900803498021822473),(1465,16711983305),(1467,109413689344135),(1468,27039040427022260400586103174857123343236390338564),(1469,14021128846212858257453),(1471,563012082002829357),(1472,9445818459157327061168),(1473,1153045213423935648),(1474,110511657263237),(1475,14020088513050473963580),(1476,1794205),(1480,9335137974922383736992),(1482,886427939687426152521410601058),(1484,106115154460838),(1485,125355601207437),(1490,1153058956312453295),(1491,77380144857962415681773744),(1493,1040432131183157383),(1494,9150490364358582894632),(1495,1080963973643952151),(1496,1135012671898640540),(1498,12617924660),(1500,8892375605649107067056),(1501,117659959222405),(1502,1080943079768596521),(1503,1157548814124654728),(1507,1153060609472569534),(1509,136904567234724),(1511,1139516821281816738),(1512,32702359271679509147837577537404581389164253167620),(1513,309519165702405851792303161392),(1514,9445872508401847353550),(1515,1080969473349263401),(1516,9297978754048064987190),(1517,9445818455307559731362),(1518,1135017067729657917),(1519,140754267390015),(1521,1010196854899879905402200621122),(1522,11437373174605322559519),(1523,574464933503090080909326614660),(1524,3763487110841554223108),(1526,12987016787982040137745),(1527,16711950460),(1528,120957151789188),(1529,109963377123391),(1530,633901773896658357116427010258),(1534,1013431975908999325),(1536,136343133036567),(1537,9445602257235269099673),(1538,125908712800453),(1539,14942159953224739758086),(1542,15385147566807594008612),(1543,11437445232199360462895),(1544,1033125767164584837124),(1545,1080982120351064196),(1546,2150190453584585897409895756611588),(1548,93091014645392451370721300),(1550,3456759802610970293228846808983953707041439748),(1551,123314603042287727034376258),(1552,1261030437598470149),(1553,13208364209366676987945),(1554,1441214007528095785),(1555,202317723689008),(1556,72544293960510362747142301),(1558,1261055727171215367),(1559,1396163717401862163),(1560,3456759802611396243640586916833859183545827332),(1562,15100780691),(1563,589329584920166268654061821960),(1564,16980582641),(1565,1261038134314082312),(1566,1026940575902449864),(1569,118211594543305),(1570,1153060609472446652),(1571,1139548711078707401),(1572,16980336850),(1573,139104865673417),(1574,16980574423),(1576,77380144848955216427032752),(1577,1540282755445891091),(1578,28412966764657727445843988),(1579,62871559003799854209179781),(1580,139103120662718),(1581,1585329197751697485),(1582,1085491218744877213),(1583,13134644792563942072388),(1584,16711123040),(1586,1761373),(1587,2398355985748178935828),(1589,63144820480369490933441471402446692412),(1590,1585320400517718047),(1591,1711436584052031547),(1592,1711436584052023325),(1593,9445804950009457393862),(1594,1396163716931960851),(1595,120959769034865),(1596,139104395911375),(1597,2941239),(1598,136353871896733),(1599,139102114029751),(1600,4612172460519632625751),(1605,1603340847884836932),(1607,123708011389064),(1608,168797668150216573936684183444274720972806),(1609,1085494518957662409),(1610,14765711556),(1611,193520556818509),(1613,108312969494662),(1614,1441220604597854239),(1615,3984960646211910934569),(1616,31132238211059700178690070),(1617,623997346814183088106639982782),(1618,10920927381589449711621),(1622,1085495069048881318),(1623,136904230830144),(1624,1135030266031128732),(1625,14905446628855839596585),(1626,139104395690157),(1627,616561844022212776850608267305),(1630,139104395952316),(1631,8043748802220925706402),(1633,13134536697924198670341),(1634,16711983273),(1635,14698602694),(1636,9445602263833748308143),(1637,4665501443022380666878840074731654),(1638,16644759709),(1639,1265545583842869270),(1640,16644284502),(1642,3579091739246523285552),(1643,139104931913789),(1644,1771072099553237975048),(1646,2040001),(1647,564558692109422070631152033820),(1648,106113879220276),(1649,9445818439364976550033),(1650,8892375605650248040624),(1651,14430052485),(1652,15385147562956551528489),(1653,1711436585126076507),(1654,262463237744553761983627837444),(1657,1044949476249747589),(1658,1085494518957547718),(1661,28412966764657727714304022),(1665,905331838540906661),(1666,4612235516962065334301),(1667,12986944728738600427537),(1669,2040033),(1670,122607224676495),(1672,16980385988),(1673,9445872513900143747292),(1674,127005875388591),(1677,118209782218905),(1678,69521167673658756302053526),(1679,8892371100950639263949),(1680,1715924790651093072),(1681,100617260572807),(1683,3579091739247999860758),(1685,999917328870596761),(1687,3800421130838347161625),(1688,87971199066245),(1689,13577312604388260708369),(1690,7785431311701242953865),(1693,8486470657789723353222),(1694,8781695141205171814550),(1695,4169459609949858037808),(1696,77380144655278989489971345),(1697,62569327548887949571621000),(1699,106113073643544),(1700,10738671751),(1702,4538335942979625869334),(1703,37782510954696409709248534),(1705,10330568524684251570193),(1706,17614360255194815450199064448174727207),(1707,139104932995301),(1708,16712081637),(1710,1085494517279465605),(1712,16980123805),(1715,58488567395543243858346433611403673604),(1718,77380144848956865694474416),(1719,118210789040263),(1720,1603340847884836900),(1722,563003285842878486),(1723,9445818456959444656288),(1724,1134975281656963095),(1725,1261055728110739476),(1728,1153054010657718447),(1729,3579082729299630284831),(1730,9445818456959444811977),(1731,14765596805),(1732,1085494518957596873),(1734,1153058959735447774),(1739,479164098140114835557433659434000065962004),(1740,37783101313559910500605981),(1741,30527775260712291088408584),(1743,1139548160517439645),(1744,1067474069577007261),(1746,9335137982619367956642),(1747,118211594543254),(1748,16980304029),(1749,132506655138011),(1751,1720525),(1752,127008023134415),(1753,16710656064),(1754,2398355985748178911254),(1755,1441187619047546897),(1756,623986464415239727803475075113),(1757,15369773261),(1758,14899929286),(1759,122060220809351),(1760,1441187618577842207),(1761,14899929223),(1762,136899398729752),(1763,250092300902379941463010287641),(1765,118211594215559),(1767,9335137998564367016093),(1768,1387141674270367764),(1769,968389931113570457),(1771,139102650998985),(1772,13208904638571102101542),(1774,28412044404934394966654998),(1775,3210026235790281293855),(1778,1802387),(1782,140751515803838),(1783,63140865380791356107833936900438474781),(1786,1135030266232430748),(1788,9224444015624163000482),(1792,9445818463007429746864),(1794,8560329696078257004680),(1795,1585320401323089951),(1796,309519165997544756919495245870),(1797,2398346975799809400854),(1799,8412152194057900466201),(1800,122060220588185),(1801,15237447501881062907935),(1802,15237433991081979469849),(1803,139104396026076),(1804,2072825),(1805,1139543211775852706),(1806,1468229559052197894),(1807,106115154460822),(1808,11474383756343523115049),(1809,11437373172956055117849),(1811,32040297760945562395926534),(1812,968374537145335961),(1813,11437445230550093045801),(1814,16040190086),(1815,1126036812013772990),(1817,15237433991081509568537),(1818,13577366650333441073200),(1819,1085494517279801510),(1820,824245053740425329),(1822,1859804),(1823,118207768846472),(1824,968374535937269896),(1825,111225787599531549271793705),(1826,53171655395067583412431608611286155295),(1827,309519165960682802766500200477),(1828,968378385771577497),(1831,3210003715043230949396),(1834,1657386792527716423),(1835,3468379729264097042452),(1837,77380144799410671112659097),(1839,14610298723676822274079),(1840,1711436585126035507),(1841,139103120662711),(1844,1153058958460068023),(1845,69823878811472223750734024),(1846,3579082725447514112020),(1848,11806335077677747380245),(1849,1585329197751574557),(1852,141300197097568),(1857,940928126220081600452744232982),(1858,1603338098971279396),(1859,29319845718411576177057817),(1861,10330568523584068886553),(1862,9445858992104333172870),(1864,11363757335096324431892),(1866,515044718533180521813973803150),(1867,77380587377136757714043042),(1868,11363649248705133297709),(1869,37781330187413862595395608),(1871,136345952182359),(1873,1126032413497737409),(1875,1117016417277452433),(1876,77380144848943670346776751),(1878,309519165702405851792303161361),(1879,3023169),(1881,4169428084752130891798),(1882,13208377720165357772847),(1883,1657386792527716400),(1884,122113314206249757130022941),(1885,136354543165644),(1886,596757225045675537248810188957),(1887,981896882443313287),(1889,2150158273491163044391430960373764),(1891,7342628397935618048132),(1892,3456759799952473744267448106246252182475317270),(1896,136351656370199),(1897,13577312604388260847633),(1898,1153060608331727055),(1899,1261055726500126740),(1900,8560226109437798195345),(1901,4169459615997507649616),(1903,13208377720165559361615),(1904,1121524412534521910),(1905,9335178527112856871074),(1907,6247232244784786599469680049668102),(1908,1080995317645164711),(1909,1085494517682479270),(1910,1012738318503066872746860396548),(1912,28412966863738020437499911),(1913,136345280765975),(1915,1139536613699231906),(1916,1441187617906696221),(1919,10920688686960707051525),(1920,15237402452140222750751),(1921,279806487811076218048559325214),(1922,1080925489730412631),(1925,67103426737414140121596054),(1926,8560226109437932413063),(1927,15089945617330784911409),(1930,1261144240944259092),(1931,118209782268051),(1932,7121267469051774681250),(1934,109957673115735),(1935,1010265461698437987236542169117),(1936,53171412006152339592386521244270780445),(1938,15089733919008555704326),(1940,1044961022799651021),(1942,1044949476249731207),(1943,1441187619047645213),(1944,423386197285609491),(1945,1085487370991116421),(1946,12618036868861837647879),(1947,141304224686144),(1949,3800452665380647936007),(1950,71115989949248703876587916558055432221),(1952,1335320),(1954,5192893615155189132416786092966022),(1956,1335348),(1958,4612194980714175078429),(1962,4219246330294658315468693994274948),(1963,15385147566807593812028),(1964,8523364146487838040226),(1969,11806479192864413949969),(1971,1085495067304075400),(1972,983009019209995691254937231378),(1975,76169411045737387634639004),(1977,123708548292741),(1980,72845197002109746018394248),(1981,1843419),(1983,16711123008),(1985,72846377778403339872559238),(1988,67798660490777699302040510613112242205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c33583a90df9 0x2cc2a2844d0d8a 0x273448180550c66 0xc9466e88db0692) (w 0x1562c784270b1e 0x2ed2059c7d91d09 0x2e941d640bd8cd6 0x391a09cc9cd0476)) (q (w 0x121414a824d0be6 0x21ec41b83c1134a 0x4e40c1818d039a 0x227429f82d10462) (w 0xf84078899b00aa 0x69c47c80bd19ba 0x228402a414385ee 0x54e4d285f31336))) (q (q (w 0x60c0b6815511f9 0x6bc5cd815310f6 0x54e1f0889d05ee 0x54c0aac00512f9) (w 0xb4c66e8143143a 0x69c47c839105a2 0x308a0a1cbb505ee 0x18944d781e3076e)) (q (w 0x1cf426341538c36 0x54c2d3865308ce 0x40c1b689a501e2 0x4e41d681cd04ae) (w 0x1df436b82af0222 0x133c44e89bf1262 0x69c47c80bd00aa 0x19c4161814305ee)))) (q (q (q (w 0x33745da82cf05a2 0x4e666280f0817b 0x35240a280330df5 0x133c17d81288067) (w 0x28446a4813f00aa 0x124474a41438322 0x7542648daf180a 0x9ec2708f7b05e6)) (q (w 0x37c48182ad0e42 0x133c09487a7002e 0xc5c1a4835700aa 0x64409f8d49017a) (w 0xaf46a4809681bf 0x37c04bc191191e 0x50c04b40df8286 0x159c0188322812f))) (q (q (w 0x1cc45d8bf11b76 0x25c6478f7b00fe 0x37c1d386ed0f8e 0x2f418b834906ae) (w 0x4a2018c1430322 0x4fc02a84cf11e2 0x50c01881911a92 0x37b404984aa8063)) (q (w 0x18b456f8b570caa 0xd2448189cd07ae 0xabc01880bd121a 0x2f418b812b1e82) (w 0x155428084c680e7 0xf3a03fcded0e7a 0x1fc32986190b1a 0x27343168d810dba))))) (q (q (q (q (w 0xd2402a84cf1206 0x1cc01880bd121a 0x3d2405e8317055e 0x131c681812680e7) (w 0xf44be407f899a 0x1a7c2f989a5012f 0x37e5f687cb13ca 0x20dc4df85150a7e)) (q (w 0x19e44cd887b113a 0xc9c02a83b3031a 0xc4486824d06ae 0x3d240398349139a) (w 0x145406f4129817a 0x266c43d8837137e 0x9341ab83270cf2 0xab40398031121a))) (q (q (w 0x9cc3618537062e 0x3d244e689030252 0x2692039c0bd0692 0x1b4c4cd40df800a) (w 0x57a018c03100e6 0x24c443d853f0222 0xc9c02a86d3113a 0x1cc486824d06ae)) (q (w 0xeba018c031017a 0x45401940739426 0x19e421b80730752 0xd247a483810a0e) (w 0x332a019c031017a 0x13ec40b81f91bea 0x25f401e807f1a06 0xd5c4868055099e)))) (q (q (q (w 0xd241c0850707c2 0x2f47a48903070a 0xce0198031059e 0x46437d8953191d) (w 0x6447a48911022a 0x64409f80330062 0x1e407840318066 0x1561678baa8067)) (q (w 0x1ce0038117119d 0x2d3a03ccbf50d4d 0xf4490407f87be 0x145434f40bd924e) (w 0x46c0a04129868a 0x54e0a587a28287 0x102a0afc22501e1 0x3a8a0b6c4cf1172))) (q (q (w 0x69e2a9896d0cce 0x32fa0d6c11109bd 0x73625b8dd71892 0x74636b89cd0761) (w 0x7e64528c470d55 0x28ca101c02b1821 0x154c19142258d0e 0x176407842318aa2)) (q (w 0x2c625080b08473 0x2a02139c0311a8d 0x119c24a427b8d9a 0x6e00d83e68503) (w 0x347a156c5e7130d 0x154c13b42bf8846 0xa8e1c482a284ef 0xa820fdc38903f5)))))) (q (q (q (q (q (w 0x24c16042a1830e 0xbb63438ee28583 0x188a17dc2cf1e31 0x1c65143178bca) (w 0xe9e19c89ca864b 0xb21d4c3b90969 0x1c453402d8772 0xec619c850e875f)) (q (w 0x32021dbc4330db9 0x121429943b98a16 0xd4e35283528783 0x10e2001c1b50005) (w 0xb1443b43cf8bea 0xf7e34a8ce887af 0xf8617c8a7b1671 0x3c21f3c5d701e1))) (q (q (w 0xaa407842a7854e 0xaae15580f08553 0x3c20e1c1c301e1 0xa6c07841038206) (w 0xace15980f08537 0x3c215ac2b501e1 0x176c07844098ba2 0x10362e680f08817)) (q (w 0x3c2212c5bb01e1 0x171c07844318b82 0xade15b80f08867 0x3c214fc29f01e1) (w 0x22c078429d853a 0x23e04780f08117 0x3c2048c09101e1 0x2040784085810a)))) (q (q (q (w 0x1d603a80f08103 0x3c203ec07d01e1 0x7b407841c7838e 0x7be0f780f083db) (w 0x3c20f8c1f101e1 0x7d407841f783ee 0x7160e280f083eb 0x3c20e5c1cb01e1)) (q (w 0x87407840898112 0x86610c80f0843b 0x3c20f9c1f301e1 0x89c078421f843e) (w 0x7fe10381fe81e3 0x752100c2070401 0x81c0e941d5840e 0x89e10382ba83a7))) (q (q (w 0x177215dc2070bbd 0xce43d94207840e 0x165412b81d2886f 0xad407841d38b22) (w 0x112e01e89388873 0xe1c445444d927e 0xd1428a8abc88a3 0x25a414286fa88ab)) (q (w 0x235c1e185aa88b7 0xf0e1e386fb0c4a 0x9821e3c3e70cf5 0x84e10b821316f6) (w 0x98637d84310785 0xb9a1e1cc970e7d 0x8e07681330046 0x57c18481c30701))))) (q (q (q (q (w 0xb9e0f9845a8267 0xf9e4db80071351 0x11a60038cdd1281 0x11ae155829f0475) (w 0x108c46d8f0b12f9 0x2914715442d885a 0x1502244c3750526 0x2418d449588fa)) (q (w 0x24411c84188013 0x125e0fa8b988637 0x6400a800f08b5 0x1d9c3958f14801f) (w 0x34c02780ce802b 0x13e0428c8e8033 0x116a067c115027d 0x2132029c14500a6))) (q (q (w 0xcc22d44ab9656 0x60c68d44b5828a 0x134e0e1821e897f 0xf7a26ec51b0645) (w 0xcc0a143df8be6 0x7cc090830e8287 0x13861c383b289bf 0x139e6738b4d1009)) (q (w 0x15ec16b8503197d 0x3d64271880516d2 0x230c1ea83cd137a 0x361a271c4b7083a) (w 0x147c0a844eb963a 0x54625184eb198e 0x13ae08c811508b5 0x13b6185838d0401)))) (q (q (q (w 0x22e416b85019e2e 0x21c048807b08b6 0x319a281c11d0282 0x1ae433c450d86ea) (w 0x34ac272805f061e 0x17e6d38007023a 0xe3435c8a7d0401 0x19ec186830b0812)) (q (w 0x143e003811d0cf2 0xdd459b8a3711a1 0x22403e845a8a67 0x1556205867a8a83) (w 0x159e3f2847b1729 0xf5a2b6c6211331 0x42e3d187750216 0x3092001c36f0005))) (q (q (w 0x388451c43d78f02 0x1efa2c2c1e306ea 0xe9e19383a70ce2 0xf6629783d90999) (w 0x19c425d8d2308b5 0x303c00182208b0f 0x277c3a582fd18ea 0x78c162875f0eca)) (q (w 0x31625b80c48007 0x1b3c5d882010611 0xc416781d71a46 0x207c3fe86f68b1b) (w 0x16463af8aed0fc6 0x7de1fc81f70b61 0x50409f808b0335 0xfe624f80cc8117))))))) (q (q (q (q (q (q (w 0x2c8a2cac2b70451 0x72e21285790396 0x109621983f5122d 0x30943c08a6115a1) (w 0xf4c2e78211127a 0x18844cc8cb71322 0x25c42aa834501d6 0x26445358cae8af3)) (q (w 0x1b1c50d880b0816 0x18844cc8579133a 0x138c273457992e2 0x8ec16a813289c7) (w 0x57c153829b03b2 0x4ce21981f501e2 0x38a407882d508d5 0x139e0e382f682bf))) (q (q (w 0x19ec28385870e11 0x35bc22d459791ea 0x29b428345999d8e 0x16be1498ca08b57) (w 0x12dc20e819d09c5 0x16c6405899089c7 0xbca0e9c66d03a5 0x7261e882d30392)) (q (w 0xf4616b811f0a01 0x45416b84ed0619 0x1c03d8087100a 0x1406042814489db) (w 0xc3c1868a5f01e1 0xc3c0f6823a8b73 0x16ee59c8a6905aa 0x25c22e0c2ab0451)))) (q (q (q (w 0xc9c17b45c78aaa 0x22bc0d788910b0a 0x38644ce88e90be6 0x24f42ea89990526) (w 0x173c4c885c719ba 0x1be22e5c0071326 0xec46683090ace 0xbcc1938a69035e)) (q (w 0x17cc16781d70d5e 0x230c70c899d11d2 0x264c2bb8cdd127a 0x46408a8805000e) (w 0x173c4c885cb124a 0x171c33d85d51332 0x6bc55245678282 0x264447485f3115e))) (q (q (w 0x18845b9899d1332 0x24f400389931c32 0x20c422d829119ba 0x13b40468087124a) (w 0x337449e856700f6 0x266c043c9710b8e 0x7d421880f089db 0x38d41348ab88acf)) (q (w 0xb5c70f4269850e 0x25e438589b88b97 0x13522e1c5f30b86 0x172a22fc4d708be) (w 0x2a9422d44d7822a 0x8760198085043a 0x13122cac0810b29 0x74e2e783d303a6))))) (q (q (q (q (w 0x172e2ff81bb0b05 0x27942c182e10d39 0xb8632f865b0fb2 0x13a2232c4650995) (w 0x1196232849308e6 0xd2448181ed05f5 0xd4422488b485f7 0x1a1c30482250d4e)) (q (w 0x11ce0d7821e844b 0x10e2249c38709bd 0x132e03e823903e6 0x7de11c862503ed) (w 0x80226fc53f0359 0x19ac0fd86bf0c4a 0xe1c724811d1c3e 0xa8e1b582a28b9b))) (q (q (w 0x16dc2a882d913f9 0x1e216ccef705da 0x12dc3438c7f0b6e 0x2d5441642d985b2) (w 0x9c411342ed8fca 0x3394563826c844f 0x36bc26e426d8c4a 0x15242b84271898e)) (q (w 0x123c007436b8a36 0xad45dc8b57091f 0x13763128dab0862 0x36006801308b5) (w 0x644067804f0969 0x15bc28d80b08027 0x33e2a7800e809f 0x3a027c04f0ae5)))) (q (q (q (w 0x2e0c027854f0a92 0xcc042845a809f 0x94412b82288067 0x16e40e182e6896b) (w 0x152608a8a2e85cf 0x4860f981210bd9 0x1082276c4ed1301 0x15ce72285719e1e)) (q (w 0xc8a2dcc225001d 0x6406880ab0172 0x127424883228033 0x11f463640198032) (w 0x124604881448173 0x40c2e0449d830a 0xc1c137821e8b83 0xeae15983aa84df))) (q (q (w 0x71430384070451 0x3c2a884bd0a8a 0x8e415a88a91702 0x114c32b41c58dae) (w 0x65c252808f019a 0xad445481c5017e 0x65a0e2c6d70472 0x2b7c32a8ba7094a)) (q (w 0x1b5c3be89030c5a 0xd241ab890d0062 0x101e276884e8693 0x331c13b8a5d0645) (w 0x9de1fa84330122 0x6a40b68cc71e65 0x1fac0fb84310122 0x324c33683f50c4a)))))) (q (q (q (q (q (w 0xcc235856682db 0x34f418481150716 0x189421881f513e2 0x25b424d800e8717) (w 0x15346c6866704da 0x3a136cdab0daa 0x189436b83dd034e 0x8941ee800e834f)) (q (w 0x982112cc790d92 0x3c2130c07d0112 0x7c6218829f03e2 0x18942188b57034d) (w 0x16e20d3c2b50dae 0x2b6214fc6d512aa 0xdec3aa43dd8a7e 0x316a235ca0906f2))) (q (q (w 0xa4c6e044bd8a22 0x307c7138eec89db 0x28aa2a6c47d0902 0xcc46374551858a) (w 0x16e619c87628acf 0x10722e8c60718a1 0x1b5c1c385cd1ba6 0x293435184268b9b)) (q (w 0x8c40e68dbc884f 0x1bea0e6c7c71bae 0x15c203ac0750102 0x1f3442f45d3993a) (w 0x128c4808323079a 0x15ce64e85728647 0x386c28ec51d001d 0x322ebc62718f2)))) (q (q (q (w 0x1b345ea400d802e 0x13a406e81c0802f 0x15ec1c1846f0ce6 0x3bdc3668c59152e) (w 0x37600684b70d0e 0xfea0e0cb870455 0x9c2115c00d0d9a 0x32fa138c4b71652)) (q (w 0xe0e006815114ca 0x9b21fdc6d709c1 0x332136c00d0862 0x37400b44e18102) (w 0x376500845a802f 0xb6600686cd05b1 0x13a66098a4f08b5 0x176611c80911ecd))) (q (q (w 0x32b22edc3391685 0x112426345dd83ea 0xf3425b83f50822 0xd7c6a044498866) (w 0x7b45e745df8dc6 0x179e66781308bcb 0x199c3178f29001d 0x24522f6c6570c9e)) (q (w 0x18060068e1b0c4e 0x24c469d8b771add 0x22da302c85b1d36 0x181e621815114ca) (w 0xdbc147802b0bd5 0xe746078aa71d22 0x1e243b98aed12b2 0x19da015c2c50672))))) (q (q (q (q (w 0xafc45b45eb8812 0x2c3c55942bf8b6a 0x1fdc76945b5836e 0x208c0c087d9106e) (w 0x26fc2be85f11852 0xca43a78b788c13 0x2acc37987e1066a 0x19c402f43358526)) (q (w 0x17e5b9811d0a1e 0xf42287cb010cf1 0x14ca008c0070022 0x28c22d43d183c6) (w 0x1d40c480c90032 0x34c055800e8033 0x1d40c48ea70032 0x344c30185ec8033))) (q (q (w 0x19ac77486be80eb 0x19f2051c30b061e 0xa6c66440ab8816 0x103434480748313) (w 0x3cdc34582b51a26 0x2245d64075801a 0x340fa81331e2e 0x124c1c384e88113)) (q (w 0xcc41bd8a468817 0x10847928a7f13c6 0xd0c53f44e981fe 0x3fc21084e91e4a) (w 0x151c2a5864689d3 0x151e49b89a48a67 0x25f22f6c1170065 0x24c2044c1cb0112)))) (q (q (q (w 0x154c00b41cb85b2 0x29342db81cb05f2 0x52c3a840178456 0xf2c3c6889d092a) (w 0x29e40b28c5f0886 0x207439a87db0fa2 0x4a40de881f1032 0x144d285f31446)) (q (w 0x26dc63289af12fa 0x52e1a280eb12ce 0x4a44be85f301bd 0x3ac6e88aed103e) (w 0x22420540df868a 0x270c0a580df1262 0x266c42d887b002e 0x181c4be4017937e))) (q (q (w 0x333400b4089896e 0x180c70088a4802f 0x3cdc15a8075081a 0x31e462240758722) (w 0x341c88f37107e 0xd1460088148297 0x21ec075814b1386 0x17941d6414b858a)) (q (w 0x22920e5c00d061e 0xe04256860b08ca 0xe4479b82b50396 0xd320e5c00d096e) (w 0xec64a88a50d4a 0xad45e781ed043e 0x340e58b6b0102 0xe0418384d28457)))))))) (q (q (q (q (q (q (q (w 0x2dac040822b075a 0xe4479b82b50396 0x345c88197001a 0x7b41c08e968397) (w 0x1294047843904ca 0x8ae00682b50472 0x116c24f80bf09c1 0xb5c12c89150aa6)) (q (w 0x3418585bb1e8a 0x127c05380cc84cb 0x22da053c9151a1a 0x9643158e2d07f2) (w 0x39a42a286c30d1a 0x9945b58081014e 0xe1c15181c5032e 0x1b5c1fd84510926))) (q (q (w 0x52c49881cb056a 0x69c006801710b6 0x147c0074017802e 0x333400b40818a5e) (w 0x29e0e689c2802f 0x26fc42d897d01be 0xac22489ae81bf 0x128c0a8881f001e)) (q (w 0x7344e185f3029a 0x26dc6328005134a 0x25244df885b12ce 0x21ec4be800d002e) (w 0x299a06fc99b01be 0x26940e689c301f2 0x259c4db8c65000a 0x3e642d80eb137e)))) (q (q (q (w 0x157c21285370645 0x207424287d10cca 0xce42f9814d157a 0x144e186ef134a) (w 0x25244df8c651b52 0x3e443d800d1336 0x252406f893112fa 0x22943004017802e)) (q (w 0x14dc2eb40df98f2 0x190c3ea89c30abe 0x3463287250e5a 0x157c0d5856481f3) (w 0x1cb44f287870faa 0x24520a5c7250e56 0x3d40318a891ece 0x3ac07c8131026e))) (q (q (w 0x5c4be831d0472 0x29a00bc99b10b6 0x25f400289a51e9a 0x2244df801710f6) (w 0x29e06f8089801a 0x5dc3d1847f0ac1 0x1b404d812d01ee 0x33403182128137)) (q (w 0x26c41b84a50572 0x25240fd889d017e 0x26431c8967136e 0x1ac20b814e8133) (w 0x1c5439880a10002 0xbc47b18b511966 0x111433f86810132 0x5a463881290d36))))) (q (q (q (q (w 0x13cc3ee881f02ca 0x1d9457687050946 0x1e0439287470f96 0xd143218b3d165e) (w 0x26940db80a71386 0x21ec075897d000a 0x266c42d89b718ca 0x66668089002e)) (q (w 0x8ea00bc00d1399 0x344814089801a 0x26e006834a8133 0xd42053c00d14d1) (w 0x345f340bf801a 0x3e6006880e81ef 0x1512096c00d0851 0x3441e414f801a))) (q (q (w 0x5de00682ae82d3 0x1f0a0d3c00d1105 0x345c841ab801a 0x72e0068abe838b) (w 0xe020fdc00d1bf1 0x3475e4213801a 0x9660068a5a8477 0xd9a132c00d1561)) (q (w 0x3446242af801a 0xbc600686a085b3 0x3692185c00d107d 0x34404430f801a) (w 0xc8e0068904863b 0x8d21a5c00d13b1 0x346014235801a 0xa8600682a0869b)))) (q (q (q (w 0x28b21a8c00d09f9 0x3469a4367801a 0xf2e0068e1a8703 0x2f6a13ec00d04f9) (w 0x3415243fb801a 0x102e0068906854b 0xd212fc00d04bd 0x341814035801a)) (q (w 0xd4e00683528607 0x742206c00d1495 0x3422841d1801a 0xe2e006838a882f) (w 0x16620a8c00d02a1 0x341a44425801a 0x57e006815e8693 0x4ca137c00d04dd))) (q (q (w 0x3417d4133801a 0x10a600685ba85f7 0xa7a112c00d0449 0x14ac4be400d801a) (w 0xd4422d40018002 0x1e437585b6853f 0x50c71f80dc80f3 0x25f206ec091096e)) (q (w 0x3740004143839a 0x3d3401e89a486a3 0x26fc000887b06a2 0x50e4be81431386) (w 0x10b20a6ca0d0299 0x37c0a143518aa6 0xafc03f829e885b 0x12b214fc4b71232)))))) (q (q (q (q (q (w 0x91c67642bf914a 0x79c3c080ef0d06 0x1434545810d0212 0xdd47058741138a) (w 0x259c4db8c65113a 0x270a084c2c5066e 0x42643d8109085a 0x66c15580ad07f1)) (q (w 0x2b608e8e410852 0x37600080dd12f9 0x11a086c0931349 0x184c3ab83790fca) (w 0xd142fe85ff1c56 0x22744e18c9f1476 0x21ec04980df134a 0x24c4162897d0286))) (q (q (w 0x50c4a480dd0b9a 0x3764d7800112fa 0x287c02c80ad116d 0x24c408e815f06a2) (w 0x50c11c80910212 0xe444d7800112fa 0x231a02cc99b01ba 0x269429b89c3036e)) (q (w 0x31940498e1101be 0xcdc4be81430002 0x164084893110f6 0x1664cd89af01ba) (w 0x130c25b8a0112d1 0x44be80591172 0x19b40bc81a880b3 0x2b667a8e37198e)))) (q (q (q (w 0x1664be852b00b1 0x60c09f85ed0289 0x3764a4800100b2 0x29c4215807f1349) (w 0x358425b89c31a3a 0x12fc4988183135e 0x252406e800100b2 0x245470840dd937e)) (q (w 0x3a6c30289311482 0x40958da91386 0x42644e805902ae 0x1b5c1a640dd81ba) (w 0x10ac057814e8287 0x36bc68e8915022e 0x44a48183096e 0x2be06e810900b2))) (q (q (w 0x185c2b0853b1c11 0xa542428d33092a 0x2bc63e805881bb 0x122c1f7831a815f) (w 0x36c45558a4c8213 0x53e0578059096e 0x425b829f01ad 0x1660a780af00b2)) (q (w 0x2b62df83f50159 0x40578059029e 0xa1c0ef8aa08003 0x1b4c2f540598c2e) (w 0x1e2452a8b1a815f 0x159469f87d50c36 0x1a1c25b807881af 0x53e36385eb00f3))))) (q (q (q (q (w 0x312091cb550245 0x31600388650d8e 0x19ea0afccdd128d 0x1c06281a98576) (w 0x23246d7800e83bf 0x91e0038865096e 0x24e409c812312e5 0x1c4ba84b719ba)) (q (w 0x31940a7897f12f6 0x77c00041238002 0xc04490414f8246 0x159c16f8c13182a) (w 0x277c4f287f100fe 0x1dfc3c080e501da 0xce45bf8c25013a 0x91c07a8cdd1272))) (q (q (w 0x1c4ba8977129a 0x77e4bf897b109a 0x19d447486d31271 0x1c0ef82bb12e6) (w 0x48c0a7897f12f6 0x25c20a7c00118ca 0x148400741df9a16 0xa562a58533048f)) (q (w 0x17e003805f0351 0x1c4ba84891119 0x248466e893912f6 0x40a7812300be) (w 0x48e000855500bf 0x2aa06dc08f01b5 0x2aac63b40ab8da6 0x9043d8889e829f)))) (q (q (q (w 0x26c44d382c503c6 0x22120d4c0071266 0x1c44a889314e2 0x21ca120c5270352) (w 0x29842628a050a5e 0x1ec4007876d079a 0x1b4c16281e31202 0x1c4cf893f124e)) (q (w 0x131a14fc4b70946 0x3a180c8751556 0x73c0a88aab1462 0x24dc7a6830114e2) (w 0x12dc0d48241053e 0x73429380070946 0x10740a74151833a 0x24dc25184b70bb6))) (q (q (w 0x54466e893f1296 0x54629381cd033a 0x32ba0e7c1cd10b9 0x5446e242418a56) (w 0x2934555887282a3 0xce4474809d01d6 0xa2c176884a853f 0x26b449789a31522)) (q (w 0x12dc0d48339053e 0x54470c80070946 0x53c43e41a9833a 0x53e4e089a714d6) (w 0x29e441380290141 0x16d454287050cba 0x2d040db80eb165e 0xa619c87d30f02))))))) (q (q (q (q (q (q (w 0xa443c838316cd 0x1e044ac80fd0e26 0x268c44d828b0fa6 0x53c19c829f135a) (w 0x128c25b81cd083a 0x133c17c8629000e 0xa60a8819d0352 0x14ac4cc8cb71321)) (q (w 0xa60ce802918c2 0x2dcc42888e9039d 0x48c0a8802910b2 0xa6000805f18ca) (w 0x252a050ccdd0895 0x1e666e8a0f00f2 0x176c06e81811055 0x1f2c3fb85670d3e))) (q (q (w 0x6dc09581fd181a 0x17a43ee881b0be6 0x346c6858887127a 0x24fc03c8a711236) (w 0x337429384690142 0xf401440798aaa 0xca443f40a180be 0x7344d840dd8e8a)) (q (w 0x1c4d6899f11d2 0x2a3466b889e8247 0x122444988e9193e 0x53e09182c503c6) (w 0x249c47481cd1265 0x155403c8503029e 0x1f943418046829f 0xce43e985b90bfe)))) (q (q (q (w 0xb1464f81cd1382 0x5462aa81b700f2 0x268c0a88503125d 0x1e40508123029e) (w 0x319402f80290aaa 0x2c46440298002 0x219425b8315187a 0xa14014400b800e)) (q (w 0xbc1d440018002 0x41c1628ec88053 0x17e00082da805f 0x22740008af91319) (w 0x114025876a80f3 0x142c16280459c4e 0x99c2e1404b8a22 0x27947198e150143))) (q (q (w 0x20043fb87f515da 0x17cc72a804a8247 0x26344988123020e 0x388a025c9b70002) (w 0x1dcc57689e50142 0x2b5426c87bb0f6a 0x24c408389b70096 0x3b6a025c001131a)) (q (w 0x114050c46108fa 0x13a2022c107058a 0x2754531804308fa 0x1444025804515aa) (w 0x41c4db89670a16 0x17cc000898d1262 0x35d40228ac88097 0x17c025889d0596))))) (q (q (q (q (w 0x26dc0b089a50be6 0x24c408389c3137e 0x266a022c001131a 0x216c022804b8a2e) (w 0x26344d781b112fa 0x98409940458002 0x218a091c49705ae 0x389c5238067050e)) (q (w 0x3c9460f40a18142 0x275453189d100ce 0x144444e81010142 0x216c4db89670a16) (w 0xcc40db805f0be6 0x48c4d289370686 0x25244be804502c2 0x26bc0d889c3137e))) (q (q (w 0x83a050c001131a 0x6dc0508c0d0f96 0x5844d285f30246 0x6c44e1897d1292) (w 0x44c68045135e 0xba022c04b137e 0x277c3ea8a0b0c82 0x1c8c39683270682)) (q (w 0x266c0758d7b102a 0x270c6b081bf10f6 0x41c1628949136e 0x13a2017c001131a) (w 0x27aa050c1071d66 0x35d405041239a9a 0x26dc4b3889d0596 0x26342d1802f020e)))) (q (q (q (w 0xdc4cd40a18002 0x1144df80a10267 0xe8a050c85b12fa 0x6fc7318c7f000a) (w 0x53e4a489c3143a 0x1f6412283a918bd 0x3acc2f981310e4a 0x1d1c3fb826882a3)) (q (w 0xa343ef8c8a833b 0x17cc0a880e5005a 0xc7c62f41519d66 0x1f2c39687d9025e) (w 0x14fc0a841a98faa 0x142c288889d0202 0x26944c689b712ce 0x53c4df869102c2))) (q (q (w 0x11405089310a12 0x4cc000885b12fa 0x31fc452404592fa 0x53e4a489c3029e) (w 0x144d285f30245 0x27c4df8001131a 0x17c000898d029e 0x216c0508931008a)) (q (w 0x1164be813312fa 0xb47ab87810ae5 0x118476d40a18be6 0x17cc050847d14c6) (w 0x26dc4b38c55113a 0x144d285f30772 0x44c689c30672 0x144416d809f137e)))))) (q (q (q (q (q (w 0x26340d889c310b6 0x26bc4be80450002 0x144d285f30496 0x6c44e1833912fa) (w 0x44c689bf135e 0x10dc09840a1808a 0x53e19b8cfa8247 0x158c6b8863b0739)) (q (w 0x1f2409882df05ba 0x1e2439687d90f42 0xc443dd87b513ba 0x15dc28c84f109de) (w 0x8a0b0c14f1d66 0x1f5439f872d15da 0x157c33184b10966 0x8e0b08ac91a4e))) (q (q (w 0x846298ed300e1 0x27743fd8b05026a 0x16741f4872d0e9e 0x298c3ea87c90f9e) (w 0x17d42408c971db6 0x26dc4b3805f0046 0x26944df8001131a 0x1cca011c97d000a)) (q (w 0x8a0b0c24908fa 0x8e000898d013e 0x17c6a7851102a1 0xee419c89b712ce) (w 0x546000898d0be6 0xec412485110059 0x1f2c3e48abd1eae 0x5444b08795183e)))) (q (q (q (w 0x17cc51f83b9037a 0x144d280230672 0x26fc4db896712fa 0x216c0508001131a) (w 0xb1c7814023808a 0xb640a87ad162a 0xa0c14b8019106d 0x8c0254019937e)) (q (w 0x116383839c8047 0xd7c298818904c9 0x3b4122404b9e6e 0xf942748c1d0bfa) (w 0x150c62981e70b96 0x6b41a789d70e3a 0x1f644ef89dd0fc6 0xb1429f87250e46))) (q (q (w 0x120c27a40a18aee 0x14442fe807105c2 0x1f8c10d871d09aa 0x8409a853f13ba) (w 0x404050813101ca 0x1444683807082a3 0x4d429f821b1e6a 0x2a9a0c4c1010042)) (q (w 0xdec60e83430376 0x1eec3b9834f1c46 0x5443af87c90312 0x284098802101ca) (w 0xb1404989a5005e 0x40401189b712ce 0x26bc4be889d10b6 0x65a017c001131a))))) (q (q (q (q (w 0x3cdc02581c50456 0xeb2025c9491386 0x6f41748327070e 0x26344db8c970e7e) (w 0x263429f86d70002 0x325c39f80ed0002 0x275c4fc854318a6 0x1cb453089dd0faa)) (q (w 0x4044db87250e46 0xad444e853f10b6 0x24c44a4898d135e 0x26940008023005e) (w 0x14fc54e887a8143 0x155c025898d113a 0x546011897d0002 0x7640c3825502fd))) (q (q (w 0x18c0348229106e 0x1cfc00e80ed025e 0x135432d815113da 0x26dc4eb854318a6) (w 0x227429f885b0202 0x26344d782b50472 0xbc498804b1292 0x2844d280010aae)) (q (w 0x76011897d0126 0x227429f8b1310f5 0x155c4be804b131a 0x105a025c0010046) (w 0x1f2402586d70476 0x8e4049801d13ba 0xbc4988949056a 0x5c200ec02312fa)))) (q (q (q (w 0x9743468ea30a0a 0x8ec45b864f0102 0x4b431288a90e1e 0x230443d80930dae) (w 0x25f411c885b1262 0x270c0118949056a 0x44c6801d0362 0x8c11c801d046a)) (q (w 0x371a00ec97d1292 0x1e4441b402f8a7e 0x84c6b885df0fc2 0x14c46e784ad0be2) (w 0x27e42fe8ee68097 0x27745598d711e6a 0x1c943918a610fb2 0x9fc04d4069836e))) (q (q (w 0x1b5c15c8d410ca6 0x34405484530426 0x129415c818701a6 0x4d45718063106e) (w 0x21ec02589c300d2 0x6dc49888bf005e 0x26bc04989a50ede 0x216c08089490046)) (q (w 0x44c6889d0a7e 0x30da025c01d12fa 0xeb441b836d00da 0x6ac312823b19c6) (w 0x230443d80930dae 0x7442d89491262 0x270c011897d0f36 0x44c6804b0362))))))))) (q (q (q (q (q (q (q (q (w 0x8c025879b046a 0x317443d401d9292 0x4040118acf0097 0x216c000898d113a) (w 0x744cd81bf1386 0x1042034c97d1292 0x22a420188b7089e 0xad42658d6d108a)) (q (w 0x252437680010472 0x744cd897d0942 0x1a603489310046 0x24c5308a9f1349) (w 0x44c68e8b0e4a 0x270c44e802310b6 0x252400e899b037e 0x8c025806912fa))) (q (q (w 0x25f44a4801d1336 0x744cd897d0816 0x4da00ec0231292 0x12e07585150296) (w 0x3612034c68d116d 0x263409285230dc2 0x14dc4be80230002 0x30c21f875c8143)) (q (w 0x1f443c08a7904ea 0x12c59787030e0a 0xcdc29c853d0a2a 0x8e446a40c381d6) (w 0x21b44d285931b36 0x25f400e80230126 0x12d46b640d190b6 0x1b541fd82390556)))) (q (q (q (w 0x269400a8c18824b 0x1b441b82b10ba2 0xfec0688063024a 0x44c68e4f1262) (w 0x3ac00e833712fa 0x266c01186d510b6 0x21ec05089c30186 0x44c689b712ce)) (q (w 0x216c00e80230c72 0x144417140158a6e 0x1960328f250842 0x266c036c52510d9) (w 0x8c29b801500be 0x27c0a7401592fa 0x263400e887b002a 0x36a04fc85b0002))) (q (q (w 0x41c49840a18472 0x32f419382af18aa 0x263400a885b0046 0x27c00089c30a62) (w 0x5403c885a8187 0x1e600e80c30672 0x196531847f00c9 0xc9c157832f1261)) (q (w 0x44c68531197a 0x216c04f801d0046 0x7d471e85ac8187 0x274a068c2390c4a) (w 0x353a032c2c900ca 0x17744d7873f0a22 0x36e16489b707c6 0x3444d785770b49))))) (q (q (q (q (w 0x1d7422e80430fd2 0x1c43db85090a22 0x13643cc8a6300ca 0x259c11c80db13a6) (w 0x3940768639136e 0x24c4d280150592 0x404011897d00f2 0x216c44e87c11262)) (q (w 0x7406189c30672 0x1782032c001131a 0x1c8c53089dd13f2 0x1d5c3e540718e4a) (w 0x3463ab87b480f3 0x158c068845913ad 0x30b40b1842100f2 0x6dc463851100e2))) (q (q (w 0xb2444e810100ca 0x44c689b712ce 0x216c04989a5002a 0x270c19c802312fa) (w 0x1b200ac01d0186 0x544cd8a3d1d76 0x56011897d013e 0x316200ec91f0275)) (q (w 0x282c4af839f0dba 0xdb430a40238d0e 0x155c01188a51e02 0x44c689c3113a) (w 0x14243e48bec80cb 0x6340118065106e 0x26fc2ab8a1d028a 0x2444c68e9f000a)))) (q (q (q (w 0x252400089c312fa 0x1cf40114065802a 0x51450e8e6318fe 0x155c04880651262) (w 0x25f400280151292 0xbc2011c0011386 0x26bc1b68a1d178e 0x1d7c4ef88b105fe)) (q (w 0x26944a482c50f7a 0x8c4e1897d000a 0x8cc0c584c68047 0x24c450e88d280cb) (w 0x155c4be80050046 0x8e00089c31292 0x8a400482bf03b1 0x25f404882391152))) (q (q (w 0x5415a807504b2 0x1b679b80011292 0x25f2038c30b082d 0x22c451d89a50126) (w 0x21ec4d780711262 0x3cdc0368d6104b2 0x8e4a489c30046 0x348203ac2a70111)) (q (w 0x20dc28a8129090a 0x540c1818d10f6 0x22742f9853f028a 0x263400a8005134a) (w 0x25f403cc0910002 0x540118949137e 0x30e15a8142813f 0x189438784b50c9d)))))) (q (q (q (q (q (w 0x502068c6d7056a 0xeb41c3820500b6 0x34400481d904a6 0x8a40788001000a) (w 0x1b5c11c82b50122 0x25f400a80c30546 0x8c3488949013e 0x27e002854680b7)) (q (w 0x16c01189bf12fa 0x1d7c3de810c81a3 0x36e000898d146a 0x11ec2f8845510f5) (w 0x6ac5dc864f069a 0x1b5c00a879b0c4a 0x21ec0c181ca821b 0x36c4988d4f0a2a))) (q (q (w 0x227436b810d135e 0x25f400a8001131a 0x1ec19140db80be 0x18ac39e8d8712d2) (w 0x438886bf0d82 0x1ee00a84d7070e 0x8c02d80db01a1 0xd7421440239292)) (q (w 0x3d444e81111262 0x16e000898d1386 0x16e02d80790029 0x24c426b82e70851) (w 0x8e4114889d0222 0x24402d89bf056a 0x54000898d12fa 0x16e01180f51292)))) (q (q (q (w 0x11a03cc5910f79 0x1f942ff84d10632 0x327c2bb80790ebe 0x1e60f187bd0fa6) (w 0xd7463f831d0145 0x22740888931070e 0x25244c689c3143a 0x44df809f01ea)) (q (w 0x16e4be805b0046 0x270c12c80711da1 0x1ea038c6d7131a 0x387c16a8177069a) (w 0x1a4444e81111262 0x25f402d86d700e2 0x44c6802301ea 0x8e4a48557002a))) (q (q (w 0x20dc3b887d117d9 0x76c0c6836d060a 0x24410f8145075a 0x95c5058509137e) (w 0x14343837d04a2 0x7e463f89310666 0x16e4a489c30d9a 0x119c23a835b106d)) (q (w 0x26bc3ea8ed517da 0x44402d8c9f0226 0x31fc1288931058a 0x7e41be85090be2) (w 0x1b34505833310f6 0x144d28d610d0e 0x252400a89b71386 0x26fc4be8023064e))))) (q (q (q (q (w 0x227402f8001131a 0x60c248897c80b7 0x8c02d834510f6 0x1ffa038c0151292) (w 0x20445b816f13f6 0x18f455d861b08ae 0x387425884da80f7 0x1e743f9807b183e)) (q (w 0x184c4ff875b06da 0x1db43da87f7033a 0x26942f98a7107be 0x26dc4b3800514ca) (w 0x17c4df897d064e 0x21ec0c183430662 0x2524011805b068a 0x227408882c5002a))) (q (q (w 0x1c60388001131a 0x135c1c38b8500a5 0x21ec0c180711262 0x252400a805b068a) (w 0x1b4029c97d0046 0x327c498405b9386 0x96463f85f1135e 0x7e44d2805b0666)) (q (w 0x25244e18f370036 0x14c4be8023064e 0x11c63d88b08037 0x22a40408da0808f) (w 0x18940d5870f0c9e 0x44402389af0f36 0x263400289a5113a 0x1b5c0e589310186)))) (q (q (q (w 0x21ec00080150306 0x1a441a283310686 0x8c4be80530036 0x10ec191401b9292) (w 0x13fc50b40238a62 0x18ac45240538a2a 0x1b2434383cb0d7a 0x15ec55a808880b7)) (q (w 0x31c3168e17033e 0x68c30a8b1b114a 0x1b631386c90d0e 0x32f41938ddf1139) (w 0x5c2038c98d0a62 0x51c29886ad0342 0x36d46ee89c3064e 0xdd40888aa910f6))) (q (q (w 0x263444e853f01aa 0x6c49882c50002 0x270a03dc97d000a 0x354554887b00e2) (w 0x44c6807b113a 0x1c600d8931058a 0x1ee0488d870645 0x7ec15480a50199)) (q (w 0x29cc237847108da 0x22942468141123e 0x1ee343809100f6 0x51403d80230335) (w 0x12c43cf40238122 0x120460f81490d02 0x12542b083770eb6 0x1e243e88f2f193a))))))) (q (q (q (q (q (q (w 0x2dfc40f8813103a 0x53203dc5150252 0xa5c6c3839d0a12 0x6040a08837123e) (w 0x26dc4b3807b10f6 0x227402f8001131a 0x17cc19c8091028a 0xe4403880231386)) (q (w 0x26fc00a85570036 0x8e4be8005134a 0x2c1410b80430ead 0x1f643a487fb079e) (w 0x30943c087830f0a 0x10e0db8293066e 0x1bcc19386091391 0x21ec29884cd0792))) (q (q (w 0x23a44e186870086 0x144d280230526 0x26fc4be801b002a 0x2448f81408047) (w 0x4048838b0472 0x544be802300e2 0x32d418788a480bf 0x16c03680a70606)) (q (w 0x5d422c84da80b7 0x196c40f816518d6 0x2cbc5428aed0e0a 0x1fc43da87811832) (w 0x3b6203dc337036e 0xf545398df51f06 0x59a04fc4a51b0e 0x31ac38b881f0e6a)))) (q (q (q (w 0x1a4a051c17b016e 0x12ec16b80a3123e 0xfc087809f08b6 0x1ec07380ef15b6) (w 0x3f42b087ab083e 0x20dc44e853f1cbe 0x1ce43e58f63072e 0x145414587f10f02)) (q (w 0x26dc4b3887b066e 0x18e4000898d0aae 0x17c0db801b002a 0x270c4be8005134a) (w 0x1ee038802300b6 0x17c0028ce91349 0x8c02d89c30672 0x164be801b00e2))) (q (q (w 0x2342528c570039 0xe7441b82830302 0xce400287811682 0x17c02d89c300f6) (w 0x1c44be801b002a 0x1b6402740058046 0x540c8897d0037 0x76002899b1292)) (q (w 0x21ec011c0d51139 0x24c400e8001131a 0x4011898c80bf 0x15d42238eba8047) (w 0x2e2400c40718ade 0x1b2c4e18395186a 0xdd44ef877f00e2 0x1494013889d17ca))))) (q (q (q (q (w 0x400e8931131a 0x144cd805f030a 0x8c00e4019802a 0x1b54038401d9262) (w 0x21ec0c28525004e 0x144cd8015003a 0x19421440198032 0x67c48f83e0803b)) (q (w 0x23643658d870ce2 0x502011c05d0a46 0x2f7c75640278122 0x3aec28485690f9a) (w 0x247c1ed8d8707aa 0x20dc01189c3004e 0x26944a4818f066e 0x26fc02e8013028a))) (q (q (w 0x25f424e887b0122 0x5400c80051336 0x8e0a080148027 0xc1c03780690d81) (w 0xfec15581c3043e 0x247c1ed86d51d76 0x266c00c80130046 0x72009c015000a)) (q (w 0xb5c070813f030a 0x4c01984bb022a 0x5400c80051336 0x2cb475d88bc8027) (w 0x6641b818f0daa 0x767a6805d1349 0x8e4e181bf1291 0x144cd80350029)))) (q (q (q (w 0xcdc35b83d6804f 0x148c02e8949134a 0x266c4be8013037e 0x21ec4df8015000a) (w 0xcc00e89c28067 0x144cd801310f6 0x9c4df897d002a 0x25240c8801a803b)) (q (w 0x44c689311042 0x25f4002899b002a 0x25f4049801c8037 0x1e041e480b2804f) (w 0x16fc1c987cd135e 0x18ac46a836d0d7a 0x1b542b5859300de 0x26940db89a50942))) (q (q (w 0x6c02d8337004e 0x4c0c889490522 0x25f400e887b113a 0x4e002899b002a) (w 0x25f40098a3d1d75 0x1b5402780051336 0x144cd897d003a 0x266c00e80150032)) (q (w 0x14a46bb4013800a 0x1b5400981851cb6 0x144cd897d003a 0x4e70c8005802a) (w 0x37bc57085a10271 0xf944f287e30252 0x14c3e587c90cb2 0x25d44a6855f158a)))))) (q (q (q (q (q (w 0xd14000896f000e 0x337449c897b0a2a 0x44b78f1d000a 0x25c4009897f10de) (w 0x66000858e802b 0x250a00dc1b50531 0x337449f401d99ba 0x217401e89a6804f)) (q (w 0x258456d8f888067 0xd6739810501f6 0x14e429803d133d 0x376202dcf7f0009) (w 0x309c01a83bb077e 0x1f4417581370412 0x1f8c53087270ff6 0x1e043c187850f0e))) (q (q (w 0xa4c6128b150efe 0x17619b801b01d6 0x202c4d1802f1135 0x16c02e85551602) (w 0xbe0028555000e 0x143a02fce190065 0xbc7bf805f0086 0x6400a80050aaa)) (q (w 0x3d347708210805f 0x149c460891b0156 0xf410888488087 0x24dc013405f8b9e) (w 0x149c021855500be 0xd2021c345000a 0x24bc0168a79003e 0x3b5c3e587051256)))) (q (q (q (w 0x2cbc460814b0096 0x14541a280eb0c86 0x1554002402d923a 0x1cfc37b8ac0806b) (w 0x178c00380531796 0x6bc32c86810bf2 0x1f8c4f287f10d36 0x39c077877f0f02)) (q (w 0x27450c88e9184a 0xa2c023404b868a 0x78c3b0836f00f2 0x11c01e89a2808f) (w 0x12c4d6892f10b2 0x54021802d006a 0x640178515068a 0x64a016c005000e))) (q (q (w 0x14dc11b89351286 0x1f2c098855f01ea 0x149c2aa86430e4a 0x155201ac51501d6) (w 0x7c29e871700ba 0x9d453c80c10486 0x1c145a881370abe 0x2cbc3c087250f96)) (q (w 0x1c07580350c86 0x4a200fc515068a 0x9c2f985e91506 0x149c234855516e6) (w 0x1a045e84035800a 0x279434d8c710cb2 0x14c3bf87810fc6 0x39c07785e30bf2))))) (q (q (q (q (w 0x28644748c2516fe 0xd140038555013a 0x209a021c1fd0a2a 0x121c46e843d0cba) (w 0x3f42b087ab0b3e 0xe5c5a0889b0a7e 0x1f4c3c087cb0fca 0x15dc2aa81b70516)) (q (w 0x26b44d98b731346 0x1c00f80350086 0xd1400c8015000a 0x66016802f0a2a) (w 0x155200fce1910f9 0x33745b9801f19be 0x6443c8015000a 0x42bc8406802b))) (q (q (w 0x5600a8871000a 0x5400ccd0b0009 0x7e5f78004802b 0x19da016c78b063d) (w 0x1234007402f8576 0x4c2aa897e806b 0x1b1c2c54013800a 0x10e00280150a62)) (q (w 0x27743fb83110881 0x1bfc19a87d70fb2 0x22fc431806b004a 0x74c4d38577036e) (w 0xa4c63b8d87007e 0x3acc4bf89bb12d6 0x227a01fc0071362 0x19c01287df125a)))) (q (q (q (w 0x15dc0db88bf10c6 0x142429782c1134e 0x25ac1498015007e 0x1ea400389b112fe) (w 0x74a012c0050002 0x35e4012403f9b0e 0x400287a90086 0x12012c05b0026)) (q (w 0x161a012c02518c2 0x397a023c4c71b0e 0x36dc10b8ab3005a 0x1f2c3c4874f0fb2) (w 0x227c29f85610faa 0x17d42fb80470a12 0x38e441c84850df2 0x26ec14980010f52))) (q (q (w 0x25fc00280071362 0x3a6406e402d836e 0xb1400182210bc2 0xcc0db802d1266) (w 0x26c44dd885d12fe 0x4c01284070086 0x143d48015000e 0x162a009c05b0002)) (q (w 0x544e085311602 0x4e00f8013000a 0x155400fc00112dd 0x15544ba4025800a) (w 0xe2404d402d800e 0x10e78e80248067 0xfa4792878b0351 0x3acc6ba84210f46)))))))) (q (q (q (q (q (q (w 0xb2c4b9856314c6 0x25dc44680af0202 0x940168043129a 0x9649c80050026) (w 0x1b4c1da80330765 0x105449c81870566 0x155400a8005004a 0x9600285c7000a)) (q (w 0x25d2016cf1d003d 0x10e0028033800e 0x3b40728f351acd 0xac72787bb0faa) (w 0x1a0c0e0402b8672 0x314c131828f045a 0x25641ce8f350436 0x1cb457689e513ba))) (q (q (w 0x1f543e587c90f12 0xae015833906d2 0xa343c385d30739 0x2234255812301ca) (w 0x25dc015856308fa 0xb41648043129a 0xce4095801f06d2 0x142aa80250026)) (q (w 0x96002855512e2 0xae0008f051315 0x142aa802512f5 0xb666e8004804b) (w 0x12e01f852f0581 0x7c0168db91306 0x1a4400a80050002 0x1c9c0b1401f8026)))) (q (q (q (w 0xda4016c7830842 0x1cfa02dc339184a 0x6c1b482c91e62 0xda4761405d92ee) (w 0x2a8c2ad81610036 0x2484150882f082a 0x25dc369805d1a5e 0x1cfa00dcf1d129a)) (q (w 0x1ca44fb874b1dfe 0x35540b18f25050e 0xf941f48421148e 0x196165888c80bb) (w 0x19402e84ab1ae9 0xcc44a689770256 0x17600d8f1d0686 0x291c5b8841500b1))) (q (q (w 0x58436980650542 0x25344bb812b0f8a 0xd0c02e8d2f1242 0x6e78e801b0662) (w 0x5841b482c90059 0x6c49c8339184a 0x10c4bb894d1e3a 0x7c0098015000a)) (q (w 0x16c234401b804a 0x26a44ae85390a7a 0x1f2c0c9402d800e 0x173c10840438e4a) (w 0x257402183df133e 0x16600389411352 0x33544cf8509007d 0x16419c829311d2))))) (q (q (q (q (w 0x24fa016c007005a 0x10c1ef8cdd0096 0x7c00d8db30d22 0x1400a8013004a) (w 0x222200ec005003a 0x1f4415681930436 0x1e1c4ee89e50e4e 0xda43bf87810f06)) (q (w 0x741c88339184a 0x1400f801b005a 0x16c200dc0250026 0x264200ec6d3196e) (w 0x1a4449e88e90096 0x4c012801b12e2 0x25c400e8005002a 0x9400280130036))) (q (q (w 0x76348804a8037 0x1f940b184630841 0x144467487250f96 0x744d181b7118e) (w 0x149c19c802b0592 0x26cc4c5899912f6 0x9400d89ad12c6 0x5400280070002)) (q (w 0x2a4c203401b8026 0x4e44b9401d8b1e 0x20bc3e583dc803f 0x7c4908e390afe) (w 0xce4426888d1d36 0x540ab80050de2 0x6c20380130b1e 0x7e00285550002)))) (q (q (q (w 0x2b4a012c6f10009 0x27a2015cef10406 0x196c258810b0902 0x3a4455381b50056) (w 0xb140f180030aa2 0xf044178e391242 0xf6400784571e3a 0xce40fe815712e6)) (q (w 0x21345c488e90526 0x4c2c789770066 0x6c0008407004a 0xe00a8005003e) (w 0x11a4538805f004d 0x2f5c2848afe804b 0x38e402385f31056 0x371466e891b089a))) (q (q (w 0x101c00f8003004a 0x54009801b0002 0x289433d4025800a 0xf44494027800a) (w 0x72013c0270057 0xc01580010036 0x7c009802511d2 0x6c2c784070a7e)) (q (w 0xf44013401d8002 0x4c01288e900a6 0x140038003003e 0x2f442340278036) (w 0x1a440258850805b 0x28a42b0403391d2 0x20cc28484851682 0xcc01e8e39008e)))))) (q (q (q (w 0x23a400e8027005a 0x7c00180250672 0x101c0098015000a 0x25ec000c0010036) (w 0x76046842e8007 0x33a43c08b41106a 0xc01e89a30aaa 0x40af88590672)) (q (w 0x4c00a80050036 0xa1400240018032 0x2d844b840018002 0x25d2001c0930b92) (w 0x100a002c0070c42 0xc22009c4111e5a 0xa6c03a401583da 0x6e24d848e8033))) (q (q (w 0x191200fc52d0a39 0xd2012c581183e 0x14445f140278932 0x235428d8246805b) (w 0xce11c809310da 0x13c15b8a650329 0x102c40388d5001e 0x24c11c8dab0daa)) (w 0x6b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,136905372770400),(2,16712081510),(3,2040039),(4,8560325195776761331845),(5,9187505487633320427672),(6,1139543211977162804),(7,14631420108),(8,1121514516997365801),(9,70126184003807081819349188),(10,855784546461147176),(11,12953575596),(12,106115355779112),(13,132506252427473),(14,110511455936657),(15,16980353230),(16,153933305790469),(17,136354542354496),(18,4549852934921850368264636104411339058663784494),(19,119860794826897),(20,3911115110478942609445),(21,110511187066910),(22,123315045764145496264917058),(23,77380440014875344246472745),(24,12953264180),(25,9298244504369768243240),(26,76171219006820388481204264),(27,131956496474264),(28,124258908332084),(30,15369576601),(32,232759023920552554471440326663),(34,4169450593402942357552),(36,178126320082948),(38,61146779985817524549330004855967055916),(39,140752589496480),(41,1035938422059728920),(42,1040432129505288244),(48,255041944627720937812699455519),(54,1139547061341372599),(55,132506252337342),(57,1121514518138265747),(62,110510113611816),(63,15369691269),(64,14832746653),(66,84121834528808),(67,1121519462786007127),(68,12483674284),(69,8265006121922510110760),(71,110510650499112),(72,110511187370024),(73,16175112393),(74,74957201138150408569823254),(75,16644874393),(76,106115557081140),(79,41875570482601152596535602797526171781),(80,8892344063958235357224),(83,12819292332),(86,9150670555078156951705),(88,123709689569481),(92,1585329197751590943),(95,139100905914420),(98,9335174029561013395656),(99,14161658060),(100,7637744768020833730696),(101,102815344336948),(103,123710025187532),(107,633901768841606386448769490992),(108,28412155085388391460806675),(111,139104865886423),(120,1044931881714384936),(121,19949194611137382822494212),(123,70125113953008977955586180),(124,16980517089),(129,95118829191208),(132,8892299031260832145448),(144,968374534258720808),(147,14161313844),(153,1117024662473343072),(156,16711983144),(164,2150128559605231334346751075393563),(169,980480550526275350749570637851),(170,2031845),(172,11843102459536431374361),(174,1121520016971981000),(180,97868213100596),(182,8892371093252916584488),(188,1117025213370474697),(197,121508518396059),(208,131957302001805),(210,32644723813277031559536645),(211,1139543209829457972),(227,90718635196456),(228,109961028206632),(230,139104328802505),(232,8892199941621991964832),(234,1026915284114505769),(235,12617965620),(239,16711745632),(242,562985691509088278),(245,262474118556631218402674139167),(247,96218475716648),(248,1085494515534463016),(249,100616522227752),(250,127005875298344),(251,1085494517279285288),(255,819750800901324841),(256,1035923583015108649),(259,9150666052579048063017),(263,1585403414786572375),(266,1445703312832929799),(268,91820295004200),(269,6937277362911205783907758458003481),(270,1049422835011190824),(273,1139534964633034804),(274,1139543212849553460),(275,7084346956006177234985),(278,32038858770779428822024222),(280,131956362371276),(284,132506789158952),(287,15369789641),(288,1121514518204907584),(294,138548733771828),(295,515044717463179285298995593348),(300,139104396042433),(301,1135037413527748797),(303,72544109497566629081940020),(304,1040442024640192552),(310,1085494518890553384),(311,57733181580107307199561768),(312,131956899324119),(313,106111194005528),(315,8855477605105497481256),(317,139104060186676),(318,140754468716764),(320,136354408931537),(322,2040049),(330,1031448024693031127),(334,97318524297256),(338,132503634845841),(346,132504104607784),(347,132503030603816),(349,8855486620552901754921),(350,9195003956),(357,37783101264014817846616089),(359,12282388532),(360,12550823988),(361,12013690932),(364,139103590424767),(370,16980410593),(375,103366039732276),(377,11946721332),(378,103365100068916),(379,12617809972),(381,869298644212678696),(394,125358420066436),(395,4095636594410358423596),(397,8892267502764704342056),(402,76171551048213166906933438),(405,255944016192933683448195731963161951190520345867264022),(406,15089999660526313381934),(419,14020088508101261893661),(420,72846340826361249666564148),(421,139104932519988),(425,626470506219318860588716105780),(426,139100905775156),(427,106115556941876),(428,1139542662422470708),(432,1031424931592904756),(433,139100905906228),(434,103366375276596),(435,1031430430359216180),(437,1153045214363517088),(440,1017935026518900883),(446,77380587633869427754631340),(447,13577312604388260651025),(448,950370032562618505),(450,1040437629077045423),(455,105565935550637),(467,8597083526997964464180),(468,3911115110478942609412),(469,7121298999745717608488),(471,72544330867511510353576126),(475,75263860509777120109789329),(476,563009333559517271),(478,1540282755446136851),(481,58488182004999253497139698105057427460),(482,72845824317529935047622789),(483,16712081448),(491,1873559571755663401),(494,12987016787981569875985),(499,876646),(501,15237402456538739040278),(502,98530332310453589293457414),(510,37783101282031964329943069),(511,14765039668),(512,1265573624208392209),(515,123159664394264),(516,136904835899432),(518,968384434159108228),(530,968374537145172100),(531,1157564206884790324),(533,1117010915356762244),(536,132506789404712),(537,128108608430120),(538,436899197472710678),(541,139101711081605),(553,138554371768461),(557,9798992004),(559,1540278906820091926),(565,8032601757908981983470255819898884),(569,792724803009445925),(584,110511657263144),(586,12987016787981905813535),(590,1013420427614298152),(593,14430101705),(596,124522790807472577557241878),(606,1585335795895246925),(608,423386195674996755),(622,9445818460258180800552),(623,15237447501880391680031),(625,1008924527521357920),(627,103363018915880),(629,100615582834820),(630,11806425149669825126431),(633,1117025213169082503),(635,13577366650332836921392),(637,1135030265091489948),(639,4612122919273859915805),(640,87971198967848),(643,12282265652),(647,16711123056),(651,136355549814936),(659,16107044928),(661,15101255881),(672,110510717607976),(676,100615582801972),(678,3813581254192924811505372718707514312801435652),(682,16711753768),(694,1121519466007363680),(696,2292174755704676234238833057022001),(701,15436906723),(703,1878069771674361916),(704,279807395833728110513388732462),(706,279805581928377254618731978783),(708,13134644792563807584292),(709,1153060609539834076),(710,76170812962240048384081961),(711,1753174),(713,136354543149262),(714,8892375568811239186472),(715,9187509982985469501492),(720,13208377720165357707305),(721,463918594066161671),(723,1126030763626078369),(725,118209781997620),(727,34155954726160522683949078),(731,139104328851662),(734,1153060608935755995),(736,8892375573758436868136),(738,507587455961990950708201242668),(748,1085480223628271656),(755,2287643984011888607252),(759,10920927390935567114248),(765,6287809439765410196378456122703894),(776,139104931799103),(778,140754468593854),(780,1135037413527748780),(783,5192920853160968408155732638793927),(784,16712081609),(834,1540278906014343187),(844,14362001472),(855,11946795060),(857,76171182117838041390915780),(871,9298023809293376258100),(878,123160269340877),(879,106115154108468),(888,16711745600),(894,801728704870916148),(895,1842008532686258180),(900,128107199135909),(902,1638524),(903,623994626140793147029368209580),(909,125906027847732),(915,3449113),(917,3514649),(918,3547417),(923,3383583),(925,3514655),(926,1008928926910300366),(932,3449129),(940,1761485),(941,1842030525603495980),(953,3547447),(956,37783101313557161721692201),(964,3547457),(967,3252551),(977,14610298737421724516418),(978,626472923701491724782770921494),(979,963868736682508340),(980,136903559970902),(988,3514711),(1000,3514721),(1004,3416421),(1006,3481957),(1009,3383655),(1011,34156213174254881468710950),(1015,13134644785966536564804),(1021,3481969),(1025,15237573608719084118071),(1030,1153054010859184288),(1042,139102986444852),(1057,104465886666804),(1067,122406174390860263425384454),(1072,8560293666731079549064),(1074,126458535796936),(1078,1085491220154384585),(1105,141304224317492),(1106,139104865722574),(1108,9445818460806728720560),(1109,309514328670817699280801996825),(1111,32644797613767974040444964),(1113,108314512900148),(1124,14430101654),(1125,53801811167832815182774324),(1130,9298244508218461790415),(1137,968358592548855860),(1138,8412620619003460763700),(1141,140754468184116),(1151,12617996332615759814681),(1156,9445872498503692214324),(1158,139101174472756),(1161,2150158273491347520844867620093956),(1162,136354408882380),(1164,1040449725516685447),(1166,1491011),(1186,138001595465780),(1191,11437373174605322534943),(1192,16979828788),(1193,689133765310586932),(1195,123710025072775),(1199,77380587633869427754893516),(1202,139104328909025),(1232,8560329695528098078856),(1242,1139542662422175796),(1250,1441187618913443871),(1255,28412966787176825497002004),(1258,3579060201952221798408),(1259,12618009843414641926169),(1262,3383639),(1263,3383607),(1266,3416445),(1271,2287643984011888607240),(1273,140753462083795),(1278,140754468831452),(1280,14094508165),(1281,16845971589),(1290,12617670708),(1293,16980582632),(1294,17247993920),(1298,128103306002456),(1303,12282150964),(1306,124825391327875843876003871),(1308,11437373174605322436639),(1310,15101173961),(1312,1679539),(1316,1031427677754368052),(1318,1802455),(1320,1711436585125814331),(1323,16980263069),(1330,13758963869),(1335,138546787024920),(1337,936859236700397701),(1339,633901471333153050184327495877),(1348,14899929238),(1351,2629929),(1354,684582881716527128),(1361,34155733495824480477560849),(1362,11007057972),(1371,2810167),(1376,8855464076159572877366),(1377,15100739608),(1378,4612235510914550038588),(1385,28412966863738020437475350),(1389,1787965337157812228),(1392,1080989268317282413),(1394,37782916652445147639242774),(1395,37782510824075525693349910),(1400,137454927200319),(1402,15385147569556373078084),(1406,3023201),(1416,1067478469435760772),(1417,1585335794821480477),(1418,2398346971949840908308),(1419,2398355979149095649300),(1423,1720413),(1426,144295842390971137499199812168315419279364),(1430,1153054010859167904),(1433,137454121574547),(1434,3579082725450198794288),(1439,11806425149670295044113),(1443,2398355982998929981462),(1444,106115154288692),(1446,1605779),(1447,1761476),(1452,123709756727446),(1455,16711950529),(1458,117657945956485),(1460,14430027926),(1465,16711983305),(1474,110511657263237),(1476,1794205),(1495,1080963973643952151),(1498,12617924660),(1501,117659959222405),(1502,1080943079768596521),(1503,1157548814124654728),(1513,309519165702405851792303161392),(1516,9297978754048064987190),(1518,1135017067729657917),(1524,3763487110841554223108),(1529,109963377123391),(1534,1013431975908999325),(1539,14942159953224739758086),(1542,15385147566807594008612),(1551,123314603042287727034376258),(1552,1261030437598470149),(1553,13208364209366676987945),(1554,1441214007528095785),(1558,1261055727171215367),(1559,1396163717401862163),(1560,3456759802611396243640586916833859183545827332),(1562,15100780691),(1564,16980582641),(1565,1261038134314082312),(1570,1153060609472446652),(1573,139104865673417),(1574,16980574423),(1583,13134644792563942072388),(1584,16711123040),(1592,1711436584052023325),(1593,9445804950009457393862),(1594,1396163716931960851),(1608,168797668150216573936684183444274720972806),(1611,193520556818509),(1613,108312969494662),(1616,31132238211059700178690070),(1618,10920927381589449711621),(1623,136904230830144),(1624,1135030266031128732),(1625,14905446628855839596585),(1633,13134536697924198670341),(1635,14698602694),(1638,16644759709),(1640,16644284502),(1644,1771072099553237975048),(1646,2040001),(1648,106113879220276),(1651,14430052485),(1653,1711436585126076507),(1657,1044949476249747589),(1666,4612235516962065334301),(1669,2040033),(1672,16980385988),(1674,127005875388591),(1683,3579091739247999860758),(1687,3800421130838347161625),(1688,87971199066245),(1697,62569327548887949571621000),(1700,10738671751),(1705,10330568524684251570193),(1707,139104932995301),(1708,16712081637),(1710,1085494517279465605),(1720,1603340847884836900),(1722,563003285842878486),(1725,1261055728110739476),(1729,3579082729299630284831),(1731,14765596805),(1732,1085494518957596873),(1739,479164098140114835557433659434000065962004),(1740,37783101313559910500605981),(1743,1139548160517439645),(1747,118211594543254),(1749,132506655138011),(1752,127008023134415),(1759,122060220809351),(1760,1441187618577842207),(1761,14899929223),(1765,118211594215559),(1778,1802387),(1786,1135030266232430748),(1794,8560329696078257004680),(1795,1585320401323089951),(1796,309519165997544756919495245870),(1799,8412152194057900466201),(1801,15237447501881062907935),(1802,15237433991081979469849),(1804,2072825),(1811,32040297760945562395926534),(1814,16040190086),(1815,1126036812013772990),(1817,15237433991081509568537),(1819,1085494517279801510),(1825,111225787599531549271793705),(1826,53171655395067583412431608611286155295),(1835,3468379729264097042452),(1840,1711436585126035507),(1845,69823878811472223750734024),(1846,3579082725447514112020),(1848,11806335077677747380245),(1849,1585329197751574557),(1852,141300197097568),(1857,940928126220081600452744232982),(1859,29319845718411576177057817),(1862,9445858992104333172870),(1871,136345952182359),(1876,77380144848943670346776751),(1879,3023169),(1881,4169428084752130891798),(1882,13208377720165357772847),(1883,1657386792527716400),(1884,122113314206249757130022941),(1885,136354543165644),(1887,981896882443313287),(1897,13577312604388260847633),(1903,13208377720165559361615),(1904,1121524412534521910),(1909,1085494517682479270),(1913,136345280765975),(1916,1441187617906696221),(1926,8560226109437932413063),(1935,1010265461698437987236542169117),(1936,53171412006152339592386521244270780445),(1942,1044949476249731207),(1945,1085487370991116421),(1946,12618036868861837647879),(1949,3800452665380647936007),(1950,71115989949248703876587916558055432221),(1962,4219246330294658315468693994274948),(1972,983009019209995691254937231378),(1975,76169411045737387634639004),(1977,123708548292741),(1980,72845197002109746018394248),(1981,1843419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3a015c02b1119 0x1b544068b2d06d6 0x5cc0648080807f 0xfa021c0a90562) (w 0x367a023c18f094e 0x25f2025c00106aa 0xf42cb40599872 0x386404b403d8002)) (q (w 0xbba02dc001049a 0x41aa8a570ce2 0x270c5b9897e80bb 0x196008842480bf) (w 0x1a66ab8b730189 0x552038c00112a1 0x3cf2034c05f00d2 0x35ec736872b0a26))) (q (q (w 0x4e40aa4075820e 0x15f45128a1a80f3 0x16e02f815500b6 0x286a03dc4091435) (w 0x2fcc2d740978b9e 0x185400f409b85f2 0x26c49c882505b2 0x41c04b897b0d8e)) (q (w 0x1ee000807b1aae 0x404b834b1241 0x1ec04b89748137 0x17c02d80070136) (w 0x16e03481550f52 0x2a9202fc00119c1 0x117c1f640698002 0x2b6c2598c750d0a)))) (q (q (q (w 0x41c17c891d0f1e 0x2a245ac829480f7 0x30b45928d96812f 0x26e5898e731842) (w 0x370a04ec52b09c5 0x1cc3ac845b0462 0x29654a85ae8147 0x131c04088c901ea)) (q (w 0x28c42c8139096e 0x2a60aa807f16e6 0x2ae25b86911961 0x356466e80a31091) (w 0x2be0aa8b7300fe 0x211c42980a90155 0x1c02d88650146 0x35640578b7300fe))) (q (q (w 0x29442c40a382aa 0x116c039884710a6 0x25c14a80f51b86 0x2bc6ac80a302ba) (w 0x163c03f8b730272 0x552039c155000e 0x3fc2d7407f9ab2 0x25e4bd8bf3111a)) (q (w 0x1fc00389751242 0x28e0aa8b730272 0x1ca052cb7302a9 0x2dcc37840738146) (w 0x1ce03980a382aa 0xaa054c525098d 0x25ec33d83a70b0a 0x15f40528001109a))))) (q (q (q (q (w 0x1e40aa807300b6 0x14c4ba402b80fe 0x554003857d0056 0x36403388568057) (w 0x179c4f7853f1966 0x24745f9888d1942 0x7944bb81e3020e 0x24c083805b0006)) (q (w 0x55403980790056 0x1aca001c155000a 0x173c029c25f047e 0x55402d869107a6) (w 0xcf402640678002 0x1f243fa8c250abe 0xa4c0f18e330efe 0x3acc2d783731c12))) (q (q (w 0xcb4022404d820e 0x25a016c559005a 0x1e4015800300ce 0xac03389748057) (w 0xe0018155000e 0xae00180931241 0x248477083d300a5 0x55402d86910afa)) (q (w 0x28c00080030056 0x381c26f87c88007 0xb3c032896e8057 0x210c22d40458002) (w 0xd8438480a70976 0x19ec167871b0a0e 0x112029c00102aa 0xb3c38d8079014a)))) (q (q (q (w 0x116000800302aa 0x1e1c39387d10135 0x2f744378c250f06 0x21344a6897b12ee) (w 0x11403c80530d22 0x55401e807f014a 0x2b1201ec05b0006 0x2234717853f0cfe)) (q (w 0x29241008279064e 0x21bc42183090a2a 0x149c49c8b4906ce 0x1e4167800700b6) (w 0xf40008155014a 0x77c001807f008a 0x1392001c155014a 0xf622d840d0236))) (q (q (w 0x116a022c4011aa5 0x14e0c08d491a62 0x16e03b808308b5 0xbca032c00105dd) (w 0x45da40678002 0x1de00082f680e7 0xb3a03cc00105a5 0x4168407f8002)) (q (w 0x24e000890c8107 0xd9204bc00106c5 0x404c40a38002 0x29600086ae8133) (w 0x2fa055c0010d9d 0x40eb40af8002 0x2de00086fc8167 0x251205ec0010f4d)))))) (q (q (q (q (q (w 0x441240bf8002 0x30e00080f28183 0x5a2062c0011c1d 0x40d340c98002) (w 0x35600088a281a3 0x238a06dc0011165 0x447240dd8002 0x39600088ea81c3)) (q (w 0x2422073c00104e5 0x44da40eb8002 0x3be0008a1481db 0x88a079c0010dbd) (w 0x451740fb8002 0x3fe00088ca81fb 0xaf2082c001024d 0x4283410b8002))) (q (q (w 0x43e0008a6e821b 0x254a089c00105e9 0x413d41158002 0x49600083588247) (w 0xffa093c0011691 0x41ab41298002 0x32e00080ca825b 0xd4a01cc0010071)) (q (w 0x4018412f8002 0x15600080548063 0x40a09bc001038d 0x410e41038002) (w 0x4ee00084e68273 0x15220a1c0010691 0x42e041478002 0x536000858c8297)))) (q (q (q (w 0x4820a7c0010391 0x417d41218002 0x55600085aa82a3 0x892006c0010019) (w 0x421341578002 0x57609680728003 0x25f20afc0830111 0x56427641619a16)) (q (w 0x1eec3c48e4482b3 0x35d469384d50a22 0x75408941638202 0x3740c582330642) (w 0x51206ec003149a 0xc54085813b02d6 0x293404084b70212 0x362400741098006))) (q (q (w 0x4de09b80668217 0x4dc22d811f01f9 0x140208fc07f0242 0x45c06d845b02d6) (w 0x12dc0408da70236 0xeb208bcb4f149a 0x46e04982b50dc6 0x3be077813b08b5)) (q (w 0x4403f81550849 0x48600189a48023 0x379406383f308b5 0x17646c3831b098e) (w 0x59630f800e82ab 0x2bc044808300e5 0x59e21881f10296 0x7c40a5815f0191))))) (q (q (q (q (w 0x8bc0ea415f8862 0x3c3409781ff00ca 0x12e41e6810a825f 0x42e26384cd0cda) (w 0x122c3378cf3025d 0x7c77583f11b12 0x4a2097c0030216 0x7520b4cb8502d6)) (q (w 0x19c4082816f814a 0x5c60018d87098e 0x10d472b80e90785 0x3a63e481070982) (w 0x216a0b9c6710629 0x3dec73541758062 0x5de00184b70a56 0x4a458884a102a9))) (q (q (w 0x1b842918d1113fa 0x5bc03341298006 0x96c75440678006 0x5be0018099074a) (w 0x5ee2f78a8f1df1 0x5520b2c1650635 0x5942508091177e 0x8e42508f7b147a)) (q (w 0x5d44a441658006 0x4fc280842a82eb 0x5fe71383ea827f 0x3ba009c3cd0025) (w 0x37c4df415182a2 0x22a4452815481bf 0x5140cd82b7094a 0x1b244be82390122)))) (q (q (q (w 0x216c4df812900e2 0x3aa094c10f0722 0x1a1c48a86730002 0x163c42d84b70eb2) (w 0xc2cd857b0722 0x7c14e8d428003 0x40c2638089016a 0x15c33880831482)) (q (w 0x1c4077807300ee 0xf34063401f8122 0x229402bc4c7099a 0x2ee05d8f54816b) (w 0xa7405a8423091a 0x2eec00f80af012e 0x2440a2808b0336 0x4267839112fa))) (q (q (w 0x18e442d896500e2 0x6001810f0252 0xc039813b02e5 0x263462689c2803f) (w 0x273c3bf8e70812f 0xdd429f8e871c26 0x36401080c2818f 0x31c70989cf0e46)) (q (w 0x2274063c1070a7e 0x301c240807481b3 0x266a075ceb91e42 0xb9406cc5a301b2) (w 0x449889c3012e 0x14d2000c003123a 0x1d6408b8a4d10ca 0x4a60408a4c812f))))))) (q (q (q (q (q (q (w 0x131c658807906e1 0xdd4572417388b6 0x2da444e85f301ea 0x5cc27983f7137e) (w 0x128c094887b067e 0x1a442958ce7096e 0xcf45724183931a 0x114c06641898bfe)) (q (w 0xadc53b86571c5a 0x8e40ca808f0142 0x60a047c0030942 0x484000859b0af6) (w 0x22aa050c0031262 0x2844be4183867e 0x5ac1f980da8143 0x122c0aa831b0836))) (q (q (w 0x12440488b89001e 0x2b9206dc23914ca 0x5220aac9bf0be6 0x5f424a85610902) (w 0x2cfa0a4c7390f96 0x3b4a0c5c57f0f02 0x20dc2f983dd15fa 0x48406d8181137e)) (q (w 0x227404881450142 0x360a06dc00110b6 0x36c43d851509fe 0x24c405080010a7e) (w 0xcfc0c540db913a 0x63c43d89bf106e 0x36c4cd849d02ca 0x4840a2889d06ea)))) (q (q (q (w 0x24449880010d22 0xca06dc97d10b6 0x116c51e803712ae 0x3cb20b2cf73186a) (w 0x13c0478ebb079a 0x1b5425080330472 0xe4444e837502aa 0x1a440b2887b067e)) (q (w 0x3cd455b8a38811f 0x556063853f03d2 0x1a4448e816501b1 0x24c406d812b0002) (w 0x23c4cd40d98142 0x21ec095889d0306 0x41c000812101b2 0x25f4050893101b6))) (q (q (w 0x116c05f8b328003 0x1fc1c68014811f 0x40c13780a2802b 0xc341848051014e) (w 0x4dc064808f03e6 0x400ac01500fe 0xc1c8859b0af6 0x3bac04084c68003)) (q (w 0x98425d80690432 0x2c4702408182be 0xf8c71b408f801e 0x2634084885a8143) (w 0x326c2ca819a8147 0x53c18a8919027e 0x9b421884b7169e 0xc42d898d02da))))) (q (q (q (q (w 0x44d783910146 0xc940418f6e8147 0x245405f8137114a 0x293400f83151b62) (w 0x263408b84b70eb2 0xe442ab800310b6 0x263400089af04ee 0x266a051c0a310b6)) (q (w 0x44d780a302ee 0x128c09440a3931a 0x21ec0c1889c8193 0x28c4988cd101b3) (w 0x266c31281571386 0x44d7898d04da 0x36c0e6898c81b7 0x266a084c9c312fa))) (q (q (w 0x334408480d904e2 0x24c44c680a301b6 0xc92051c001135e 0x37d439e80bd0156) (w 0x42c04580bf02ce 0x216c040809103ee 0x44d784cf12fa 0x20605185570722)) (q (w 0x18c41f8886118e5 0x29945c486ef001e 0xa240a4408b80e2 0x1a7c5e989e5051e) (w 0x270c2f9833f0a2a 0x21ec0cd89a1016a 0x4441ba853f0116 0x10cc048889d028a)))) (q (q (q (w 0x26944db891d0722 0x155c00089af1262 0x2044df885b0146 0x30ea040c97d0006) (w 0x31c70987230082 0x385425440418a7e 0x2774195408b820e 0x1f243c487730e5a)) (q (w 0x3242055c1070faa 0xcec58a80bd842a 0x11f43ad85711e42 0xdbc05585631e3e) (w 0x41c21a808b06e6 0x2f403a408b8a26 0x22c2ac853d1e42 0x1d608384350a26))) (q (q (w 0x1f2405583731c29 0xa24055408b8abe 0x5fa05ec565166a 0x1204790877f042a) (w 0x14f40838435017a 0x10444e40bd8116 0x24c40518081018f 0x31c4984081923a)) (q (w 0x28f404740a3923a 0x25f47bd84330122 0x266c00089af10b6 0xd44be408f8102) (w 0x44d78dab001a 0x23c09580811336 0x4ac0408132801b 0x364be800d011e)))))) (q (q (q (q (q (w 0x13ac042826f0275 0x116c028826e806b 0x2d9403f806900ca 0x29c0818035023e) (w 0xd60fa830d0612 0x4006807f135e 0x1c04b858e8003 0x3670c85551a16)) (q (w 0x15c2028c00312e5 0x1f5c1cc8edf1006 0x1e043f285110a16 0x2fcc2bf80ff0b06) (w 0x24844bb897b15c2 0x6bc0018577123a 0xc5433884af020a 0x14400184cf1776))) (q (q (w 0x25d46858087064e 0x7c70c810f001a 0x41e380070aaa 0x4e433d400d8282) (w 0x2132006c001001a 0x36000800d0aaa 0x2a00fc0411119 0x25ba005c12b0006)) (q (w 0x248448e800b003e 0x77c0008555001a 0x52005c0010aaa 0x4003857b0722) (w 0x35c2000c0030016 0x17cc62f8edf0052 0x1a7c73085fa8017 0x52c00b400d868e)))) (q (q (q (w 0x50c07783ad00fa 0x25f436b82b50472 0x7e00085271292 0x10346df82810825) (w 0x2d3426280ef0a82 0x2bd434f83c9064e 0x17cc67384b713ca 0xc4d28c4b1386)) (q (w 0x1f46e584728053 0xe40b98d710032 0x44a4857b135e 0x17cc67380c9096e) (w 0xc4d28c4b1386 0xfd46638cb08073 0x1712028c0c9096e 0x33ac6388347092a))) (q (q (w 0x206c44e89151d6a 0x1f746df87cb0fca 0xe40b985770052 0x1454028857b135e) (w 0x339c4e1887b0be6 0x155c25b8c4b0192 0xa600189a5136e 0x44a481251385)) (q (w 0x1f8c00540398006 0x1f2c3e489af0fb2 0x20dc07883dd0866 0x2241dc83ab03de) (w 0xb2c2a08019002e 0x1e404180ef0206 0x574096805f113a 0x40ba8949136e))))) (q (q (q (q (w 0x18e44be80390be6 0x1da00cc003134a 0x1a7c028c1af064e 0x17cc28a89e5181a) (w 0x19628a820e80bf 0x21ec032805f0f95 0xa44c680390032 0x18e44d2893112fa)) (q (w 0x66001891d003e 0x4a00fc0d10235 0x8e42508ebb0a9e 0x252400f852b0066) (w 0x39e426e897d0002 0x44a489bf1336 0x1446b840138032 0x7e2f987d90afe))) (q (q (w 0x4ac00986390a2d 0x400c899b02ea 0x6603f80348027 0x15ec00a80f302a1) (w 0x4e00180130032 0x600089390aaa 0x60008cdd0025 0x4e07286c9137d)) (q (w 0x5f44e2815b1c0d 0x277c39d87d10efe 0x28e4088853f0ee2 0x252443d889d06ea) (w 0x266c07381e3131a 0x56000810f01be 0x1644d785bf025d 0x4c00a89bf10b6)))) (q (q (q (w 0x143c4988001021e 0x414880948027 0x22415280ba802b 0x4f45dd81d50196) (w 0x20dc0c0808d1ef2 0x5e40078ef3002a 0x5d44be8b8914ca 0xc0008cd1199a)) (q (w 0x36243378066802b 0x2e24532800f1aba 0x400a897d135e 0x5ca00ac9bf10b6) (w 0x12dc2798ce70af6 0x26fc4be898d015a 0x6642d80030d22 0xa61ba811115cd))) (q (q (w 0x266c0ba887b113a 0x24c400980150032 0x66142897a802b 0x32467380dd0079) (w 0x182019c001096e 0x2ef201ac00106ea 0x2ebc1ba8ca1003a 0x226a00ec0011136)) (q (w 0x24bc00e88790052 0x21644d680331316 0x6431089471332 0x4c00a800719ba) (w 0x27c06a8e8c8027 0xf140cd841b0b52 0x280c25c816b1e66 0xc245008b851b0e)))))))) (q (q (q (q (q (q (q (w 0x454053898b12de 0x29401d8119023a 0x2cc08680fd00ce 0x216c000807f0062) (w 0x5a404f819a802b 0x26fc4be806d016e 0x19c0528119014e 0x1fc01880b301fa)) (q (w 0x40098015099e 0x5a4033401590b6 0x216400ec0b3029a 0x386433d80190baa) (w 0x4c03f8015000e 0x33c5fe40138002 0x6147bd8a3d0162 0x25ec00d803e802b))) (q (q (w 0x667bd8185002a 0x1014329822708f1 0x27cc1c784c90c32 0x11c037862b11aa) (w 0x153c05880310daa 0x47bd8a3d001e 0x53200dc0f90006 0x3e446a801b0b7e)) (q (w 0x28f40078d0b137e 0x4c7bd801902c2 0x19a009c0030002 0x40548f730ce2) (w 0x2164310885a8033 0x312009c013109a 0x31a00dc0010006 0x4c00d8621123a)))) (q (q (q (w 0xae402181d08053 0x4d441b8063030e 0x409681071aa6 0x76c05089ae8063) (w 0x38cc51a88ff0073 0x2274018872313ba 0xc600086211d3e 0x26bc44e81e30055)) (q (w 0x270c06082590a12 0x1c3a015c0011292 0x1f5a01dc0030b7e 0xec4d78d71146a) (w 0x1a4411e85ff0366 0xee0018001134a 0x12422c87ef090d 0x23fc26a855d0cbe))) (q (q (w 0x1dc43ec87b90fa2 0x14fc01d846b0eda 0xae40098107136e 0x44d287af106e) (w 0xac28a889d0006 0x38c7b486ff0f26 0x354c61680210262 0x2524018887b020e)) (q (w 0xae00080130c42 0x137c51a803913ad 0x227400089dd0a7e 0x2474014802b0e46) (w 0x24c431080130036 0x10444d40298c42 0x6c0148527125e 0x266a014c91d0026))))) (q (q (q (q (w 0xa6014802b8ada 0x1fc0338b6501f9 0xe626780318002 0x4c01dc12b018a) (w 0xac00180010052 0x25340aa888c8053 0x24840018001018a 0x144b880130de2)) (q (w 0xc4014897b12fa 0xa44b880c5099e 0xc00080130256 0x164c31586bc800b) (w 0x28f405f8ebb10da 0x1400c86210daa 0x4c09580370722 0x95c03b4013800a))) (q (q (w 0x5bc00b83a10ca6 0x21b42c9806f0c56 0x12843108a3d1d76 0x252434886d5009e) (w 0x4c29386210046 0x160028161000a 0xc00080a30189 0x4600880008027)) (q (w 0xaea00bcc3105f9 0xba00cc67b000e 0x400180070da2 0x20ec58f83fc8047) (w 0x734019810f10a2 0x425b86390192 0x644be40298006 0xa400cc0010006)))) (q (q (q (w 0xd444e40298c72 0xae0008293135e 0x13245f483c91985 0x1984331866d09b6) (w 0x7844a78c2f0b66 0x277c4ee87d903b6 0xdd43bf8781168e 0x166c088853f1b82)) (q (w 0xfc4318889d0002 0xa4c05a84570056 0xbe0018001134a 0x7747218eb7062d) (w 0x1e140c48b470ff6 0x4446e0837503ca 0xf600085f30526 0x43c015859b113a))) (q (q (w 0x163c20389a5005e 0x31d400b402b8006 0xb0c3b681b30372 0x17cc07f801f115e) (w 0x78c01a88971126 0x5e00180010526 0x5c44a803d133d 0x43c28480178006)) (q (w 0x1c33c86c702e2 0xae000858f0056 0x20a40298bd90ef1 0x7c03c87f706fe) (w 0x43c28485f301fe 0x1c70c81711252 0xac49388471262 0x40148407123a)))))) (q (q (q (q (q (w 0x1431c80190006 0x18fc7578f208053 0x2ac2c0861b1ce6 0xdb41b9836f0d8a) (w 0x10d44d28293017a 0x22c29e8537020e 0x400180c5136e 0x39cc03d87a28057)) (q (w 0x1dfc05589df13ba 0x3364075837300d6 0xac0f185a31942 0x1d421a808b0a7a) (w 0x270c343807110f6 0x41c48e8293136e 0xae0018001018a 0x1b1c30a85b70b15))) (q (q (w 0x18e4650836d113e 0xc06281070526 0x184405e402f8002 0x3b443a80750116) (w 0x1c01783e71362 0x31448e86390056 0x5a015c0010006 0x1340038897005a)) (q (w 0xa4c65083731c12 0xc062810703ca 0x35d4759891d0002 0xc00080c5020e) (w 0xac0098007112a 0xa400280c50082 0x4e0018001123a 0xe04070800901ed)))) (q (q (q (w 0x3ec42d82071666 0x1fc70c8687039a 0x2600080030af6 0x5e000807f0039) (w 0x5c42d80110061 0xc92004c6390012 0x29c05784fb0dba 0x345464d81691406)) (q (w 0x1540198067014a 0x216c08681470166 0x1fc00c8009000e 0xe4400286390052) (w 0x259408740098002 0x161444e40118006 0x5c43d8931067e 0x166c3488d0b002a))) (q (q (w 0x163c0088ac30002 0x18e400481610a56 0x15fc1eb4019800a 0x544d2887b067e) (w 0x5600180011a16 0x5442d800710a5 0x18e40b080110032 0x2672004c009000a)) (q (w 0x3144b88981039a 0x24ca008c0010006 0x4ac018899d0026 0x1431c8011099e) (w 0x277410d40158012 0x1f543e484810e5a 0x41498e0701ae 0x257c1db827c8033))))) (q (q (q (q (w 0x2a8c41480190a12 0x18e429f81010332 0x1a1c267812b0722 0x1c49486c71256) (w 0x3b444280010006 0x4400a80131262 0xc00286390012 0x64630899a8033)) (q (w 0xf3475f845a8033 0x9c20c841b07aa 0x3ec59984b900b6 0x3864343857b040e) (w 0x75200ec0030002 0x17421d804b04ae 0x54a014c0030002 0x3da40be80b9192e))) (q (q (w 0x38c39b87270fa2 0x2c5c3bf87830f0e 0x40429f82930736 0x16dc02b402b8002) (w 0x33640f589d4805b 0xbe000810102f6 0x29cc1d78475049d 0x108c1f88631091a)) (q (w 0xdb40178063005a 0x742cd81990056 0x14fc0808aa3106e 0x4ac14983910c72) (w 0x259c4d289b71336 0x3864343802910f6 0x386444e80030002 0x18e400880150032)))) (q (q (q (w 0x4638680050012 0xb2c0b18f3b1225 0x406282930a7e 0xcb401240158006) (w 0x15fc3fd85a114a2 0x1e043c287e313ca 0x42bb82930efe 0x9ac13387e68033)) (q (w 0xe6c189833d045a 0x115c00a8019184a 0x29942bb800f034a 0x1c43489291712) (w 0x2b044988d990772 0x314009892b124e 0x4400482930c72 0xc000891d000a))) (q (q (w 0x78c0ac8890801f 0x266c49280071326 0x40028009001e 0x12f4005854c801f) (w 0x1f446528c2d09ee 0x1f643a487270ff6 0x1e143c389dd0fc6 0xee43bf87810f06)) (q (w 0x400285f3018a 0xec004400b8006 0x560018001001e 0x3c00a809d0061) (w 0x2482007c0090256 0x2cc00789710026 0x25c40058c25064e 0x3c4b98977129a))))))) (q (q (q (q (q (w 0x2400282930022 0xda005c0030002 0x25f2007c12b0c72 0x2c31c800f0046) (w 0x266a004c0050012 0x2e0008003018a 0x169a007c00902e9 0x334069847508ee)) (q (w 0x11441b802700b6 0x95c12885090226 0x1a1c622837d0342 0x16f404981230182) (w 0x266c4be8a1d1386 0x18e400589491262 0xc0078009000a 0x24c03940118002))) (q (q (w 0x4403f89491386 0xea42c440118012 0x8243ec87fb1d6e 0x2b4c3da87b70416) (w 0x30c16684b3077a 0x4d461680210262 0x408380050be6 0x78405c8e268027)) (q (w 0x137c51a87d513ae 0x4c391872d13ba 0x17cc29f82cb0772 0x2274009c001000a) (w 0x24c44d289b7123a 0x341200ac003001e 0x145429f8d830cb6 0x307c10684f68033)))) (q (q (q (w 0x1f3c37f8c0d0ff6 0x4c404d80e30f96 0x145409a8c2d0042 0x7600085f30772) (w 0x1c8c4f289df0019 0x145400c801d0e4a 0x24c42f98107002a 0x2c4cd89b7134a)) (q (w 0x3c0048005123a 0x26ba005c0030022 0x145404c80ff070a 0x2694093887b0166) (w 0x2c03f89491336 0xc00480050022 0x18e4007812b006e 0xaea005c97d000a))) (q (q (w 0x3374424867b0066 0x2400286390d32 0x4001800b000e 0x24f41208022801b) (w 0x1431c893b0036 0x3e006800b0012 0x2c00480c5195d 0x2d7c0018001001a)) (q (w 0xc12006c00b001e 0x32c407a84f915e2 0x20ac20780530282 0x308c1bf84c90c36) (w 0xb0c335867100f2 0x3fc3b687e50fee 0x5c42f98509003e 0x19e470c82bb143a))))) (q (q (q (w 0x18e449e893f0cf6 0x1c4a081e3000a 0xc00080090016 0x252c0098886801f) (w 0x250c49a886b01da 0x340028639127e 0x3a2008c0030012 0x4e00081e31c66)) (q (w 0x1c8c4f289df1d05 0x17cc28a801d0e4a 0x4c29b87a51296 0x21240838d2f0022) (w 0x24d448d81e3001e 0x1c4a08943127e 0x2c0028009127a 0x260018001001a))) (q (q (w 0x18e433d80170575 0x2c70c8007000a 0x32000c0010006 0x600480010072) (w 0x33740008d0b0015 0x16 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h52 h58 h59 h63 h64 h74 h79 h92 h106 h108 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R u1 Z5 1),(R u1 Z5 1)⟩,Z985,Z1814,Z2778⟩,⟨⟨Z179,(R Z3962 u79 79),Z179,Z179⟩,Z1180,Z2025,(R u57 Z3111 57)⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2313 101),Z3328⟩,⟨⟨Z814,Z4124,Z814,Z814⟩,Z1580,(R (R Z2562 u52 52) u58 58),Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R Z2830 u63 63)⟩,⟨⟨(R Z270 u5 5),Z3981,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1216,Z2054,Z3198⟩,⟨⟨Z558,(R Z4053 u36 36),Z558,Z558⟩,(R u85 Z1481 85),(R u106 Z2366 106),Z3420⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4143,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1640,(R (R Z2616 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3921,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R Z2883 u64 64)⟩,⟨⟨Z365,Z3999,Z365,Z365⟩,Z1232,(R u121 Z2109 121),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4072,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,Z1517,Z2391,Z3496⟩,⟨⟨Z920,Z4163,Z920,Z920⟩,(R u101 (R u65 Z1692 65) 101),Z2680,Z3746⟩⟩,⟨⟨⟨Z139,Z3941,Z139,Z139⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨(R Z455 u74 74),Z4017,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1305,(R (R Z2217 u108 108) u123 123),Z3304⟩,⟨⟨Z690,Z4092,Z690,Z690⟩,Z1543,(R (R Z2459 u16 16) u64 64),Z3564⟩,⟨Z944,Z1761,Z2700,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,Z1850,Z2793⟩,⟨⟨Z183,(R Z3967 u79 79),Z183,Z183⟩,Z1191,Z2042,(R u121 Z3137 121)⟩,⟨⟨Z524,Z4040,Z524,Z524⟩,(R (R Z1389 u92 92) u123 123),Z2329,Z3341⟩,⟨⟨Z818,Z4128,Z818,Z818⟩,(R u127 Z1588 127),(R (R Z2567 u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3902,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1041 u92 92),(R u101 Z1892 101),Z2839⟩,⟨⟨Z287,Z3985,Z287,Z287⟩,Z1220,Z2058,(R Z3206 u122 122)⟩,⟨⟨(R Z564 u79 79),Z4058,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1501,Z2370,Z3436⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4148,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1648,Z2630,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3925,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1086 21),(R u101 Z1933 101),Z2889⟩,⟨⟨Z400,Z4003,Z400,Z400⟩,(R u57 Z1245 57),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u127 Z3292 127)⟩,⟨⟨Z621,(R Z4076 u60 60),Z621,Z621⟩,Z1527,(R u127 Z2411 127),Z3510⟩,⟨Z924,Z1712,Z2684,Z3758⟩⟩,⟨⟨⟨Z152,Z3945,Z152,Z152⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨Z470,Z4021,Z470,Z470⟩,(R Z1313 u58 58),(R Z2222 u123 123),Z3308⟩,⟨⟨(R Z697 u16 16),(R Z4098 u60 60),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1550,Z2477,Z3570⟩,⟨Z956,Z1785,(R u101 (R u85 Z2736 85) 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1012 u52 52),(R Z1865 u108 108),Z2797⟩,⟨⟨Z187,(R Z3972 u79 79),Z187,Z187⟩,Z1199,Z2046,Z3158⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R Z1393 u123 123),Z2343,Z3359⟩,⟨⟨Z822,Z4133,Z822,Z822⟩,Z1606,(R Z2588 u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u101 Z1898 101),(R u127 Z2849 127)⟩,⟨⟨(R Z295 u69 69),Z3989,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1224,(R u57 Z2076 57),(R u127 Z3239 127)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4062 u60 60),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1507,(R u106 Z2374 106),Z3447⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,Z1656,(R Z2645 u123 123),Z3696⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u101 Z1939 101),Z2908⟩,⟨⟨Z404,Z4007,Z404,Z404⟩,(R u121 Z1268 121),Z2185,(R u127 Z3296 127)⟩,⟨⟨Z651,Z4083,Z651,Z651⟩,Z1533,(R u127 Z2420 127),Z3517⟩,⟨Z929,Z1751,Z2688,Z3762⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3952,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1158 85),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨(R Z481 u42 42),Z4026,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u37 Z2284 37),Z3317⟩,⟨⟨(R Z722 u74 74),(R Z4105 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,Z1556,Z2485,Z3578⟩,⟨Z969,Z1797,Z2753,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R Z1869 u108 108),Z2804⟩,⟨⟨Z247,(R Z3976 u79 79),Z247,Z247⟩,Z1206,Z2050,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,(R u21 Z1462 21),(R Z2354 u42 42),Z3395⟩,⟨⟨(R Z826 u79 79),Z4137,(R Z826 u79 79),(R Z826 u79 79)⟩,(R (R Z1630 u16 16) u64 64),(R Z2593 u122 122),Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3916,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),(R u37 Z1906 37),Z2859⟩,⟨⟨Z333,(R Z3993 u36 36),Z333,Z333⟩,Z1228,(R u121 (R u106 Z2096 106) 121),(R u127 Z3247 127)⟩,⟨⟨Z596,(R Z4067 u36 36),Z596,Z596⟩,Z1513,Z2383,Z3462⟩,⟨⟨Z899,(R Z4157 u60 60),Z899,Z899⟩,(R u37 (R u1 Z1666 1) 37),Z2676,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3936,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z411 1),(R Z4011 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1282,(R (R Z2195 u44 44) u59 59),(R u127 Z3300 127)⟩,⟨⟨Z678,Z4087,Z678,Z678⟩,Z1539,Z2437,Z3524⟩,⟨Z934,(R u106 Z1755 106),Z2692,Z3776⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,(R u85 Z1168 85),Z2009,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z515,Z4030,Z515,Z515⟩,Z1341,(R u101 Z2304 101),Z3322⟩,⟨⟨Z740,(R Z4109 u36 36),Z740,Z740⟩,Z1565,(R u121 Z2516 121),Z3610⟩,⟨Z979,Z1801,Z2767,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,Z986,Z1817,Z2790⟩,⟨⟨Z180,(R Z3963 u79 79),Z180,Z180⟩,Z1182,Z2026,(R u57 Z3112 57)⟩,⟨⟨Z520,Z4036,Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3331⟩,⟨⟨Z815,Z4125,Z815,Z815⟩,(R u127 Z1583 127),(R (R Z2563 u52 52) u58 58),Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u101 Z1889 101),(R Z2832 u63 63)⟩,⟨⟨Z284,Z3982,Z284,Z284⟩,Z1217,Z2055,Z3200⟩,⟨⟨(R Z559 u79 79),Z4055,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u85 Z1488 85),(R u106 Z2367 106),Z3432⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4144,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1642,(R (R Z2618 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),(R u37 Z1912 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z372,Z4000,Z372,Z372⟩,Z1235,(R u106 Z2148 106),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4073,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1518,Z2395,Z3501⟩,⟨⟨Z921,(R Z4165 u60 60),Z921,Z921⟩,(R u101 (R u65 Z1698 65) 101),Z2681,Z3752⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2219 u108 108) u123 123),Z3305⟩,⟨⟨Z691,Z4095,Z691,Z691⟩,Z1544,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3566⟩,⟨Z945,Z1765,(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,Z1851,Z2794⟩,⟨⟨Z184,(R Z3968 u79 79),Z184,Z184⟩,Z1193,Z2043,(R u121 Z3138 121)⟩,⟨⟨Z528,Z4041,Z528,Z528⟩,(R (R Z1390 u92 92) u123 123),Z2332,Z3347⟩,⟨⟨Z819,Z4129,Z819,Z819⟩,(R u127 Z1592 127),Z2579,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),(R u101 Z1894 101),(R u127 Z2840 127)⟩,⟨⟨Z288,Z3986,Z288,Z288⟩,Z1221,Z2059,(R Z3207 u122 122)⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,Z1503,Z2371,Z3437⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4149,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1653 u92 92),(R Z2641 u123 123),Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u101 Z1934 101),Z2900⟩,⟨⟨Z401,Z4004,Z401,Z401⟩,(R u57 Z1248 57),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u127 Z3293 127)⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,Z1529,Z2413,Z3512⟩,⟨Z925,(R (R Z1734 u36 36) u42 42),Z2685,Z3759⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨⟨Z471,(R Z4022 u36 36),Z471,Z471⟩,(R (R Z1314 u28 28) u58 58),Z2276,Z3309⟩,⟨⟨Z713,Z4099,Z713,Z713⟩,Z1551,(R Z2482 u108 108),Z3572⟩,⟨Z962,(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1013 u28 28) u52 52),(R Z1866 u108 108),Z2800⟩,⟨⟨Z188,(R Z3973 u79 79),Z188,Z188⟩,Z1200,Z2047,Z3168⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,(R u21 Z1449 21),Z2344,Z3372⟩,⟨⟨Z823,Z4134,Z823,Z823⟩,(R (R Z1627 u16 16) u28 28),(R Z2589 u122 122),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1901 101),(R u127 Z2850 127)⟩,⟨⟨(R Z297 u69 69),Z3990,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1225,(R u57 Z2080 57),(R u127 Z3240 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4063,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1510,Z2375,Z3456⟩,⟨⟨Z896,Z4154,Z896,Z896⟩,(R Z1657 u92 92),(R Z2646 u123 123),Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z2909⟩,⟨⟨Z405,Z4008,Z405,Z405⟩,(R u121 Z1271 121),(R (R Z2191 u44 44) u59 59),(R u127 Z3297 127)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4084,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1536,(R u127 Z2425 127),Z3519⟩,⟨Z930,(R u106 Z1752 106),Z2689,Z3763⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z484 u42 42),Z4027,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u37 Z2291 37),Z3318⟩,⟨⟨(R Z723 u74 74),(R Z4106 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1558,(R Z2486 u108 108),Z3579⟩,⟨Z970,Z1798,Z2764,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R Z1870 u108 108),Z2806⟩,⟨⟨Z258,(R Z3977 u79 79),Z258,Z258⟩,Z1213,Z2051,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,(R u21 Z1467 21),(R u106 Z2356 106),Z3399⟩,⟨⟨(R Z827 u79 79),(R Z4138 u60 60),(R Z827 u79 79),(R Z827 u79 79)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2594,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3918,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),Z2875⟩,⟨⟨Z336,(R Z3994 u36 36),Z336,Z336⟩,Z1229,(R u121 (R u106 Z2100 106) 121),(R u127 Z3251 127)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4069,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1514,Z2386,Z3465⟩,⟨⟨Z901,Z4158,Z901,Z901⟩,(R u37 (R u1 Z1672 1) 37),Z2677,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3937 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),(R Z4012 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R Z2196 u59 59),Z3301⟩,⟨⟨Z681,Z4088,Z681,Z681⟩,Z1540,(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z936,(R u106 Z1756 106),Z2693,Z3778⟩⟩,⟨⟨⟨Z176,(R Z3958 u60 60),Z176,Z176⟩,(R u85 Z1169 85),Z2011,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z516,(R Z4031 u60 60),Z516,Z516⟩,Z1358,(R u101 Z2307 101),Z3323⟩,⟨⟨(R Z746 u16 16),(R Z4110 u36 36),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1570,Z2537,Z3611⟩,⟨Z980,Z1808,Z2768,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,Z988,Z1847,Z2791⟩,⟨⟨Z181,(R Z3965 u79 79),Z181,Z181⟩,Z1187,Z2031,(R u57 Z3124 57)⟩,⟨⟨Z521,Z4037,Z521,Z521⟩,(R Z1367 u59 59),(R u101 Z2317 101),Z3337⟩,⟨⟨Z816,Z4126,Z816,Z816⟩,Z1584,(R Z2564 u52 52),Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u92 92),(R u101 Z1890 101),(R u127 Z2837 127)⟩,⟨⟨Z285,Z3983,Z285,Z285⟩,Z1218,Z2056,Z3204⟩,⟨⟨(R Z560 u79 79),Z4056,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1496,(R u106 Z2368 106),Z3433⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4145 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1646,(R Z2620 u59 59),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3923,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u37 Z1915 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4001,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1239 57),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z4074,(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,Z1519,(R Z2408 u63 63),Z3508⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),Z2682,Z3755⟩⟩,⟨⟨⟨Z146,Z3943,Z146,Z146⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z462,Z4019,Z462,Z462⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2220 u108 108) u123 123),Z3306⟩,⟨⟨(R Z694 u16 16),Z4096,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1545,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3568⟩,⟨Z946,Z1782,(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,Z1854,Z2795⟩,⟨⟨Z185,(R (R Z3969 u36 36) u79 79),Z185,Z185⟩,Z1195,Z2044,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,(R (R Z1391 u92 92) u123 123),Z2333,Z3351⟩,⟨⟨Z820,(R Z4130 u60 60),Z820,Z820⟩,(R u127 Z1597 127),Z2580,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3905,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R u127 Z2841 127)⟩,⟨⟨Z289,Z3987,Z289,Z289⟩,Z1222,Z2061,(R Z3209 u122 122)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4060,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1504,(R u106 Z2372 106),Z3439⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4150,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1654 u92 92),(R Z2642 u123 123),Z3690⟩⟩,⟨⟨⟨Z113,(R Z3928 u36 36),Z113,Z113⟩,(R u85 Z1104 85),(R u101 Z1936 101),Z2906⟩,⟨⟨Z402,Z4005,Z402,Z402⟩,(R u57 Z1251 57),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u127 Z3294 127)⟩,⟨⟨Z631,(R Z4079 u36 36),Z631,Z631⟩,Z1530,(R u127 Z2414 127),Z3514⟩,⟨Z927,(R u106 Z1749 106),Z2686,Z3760⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨Z473,Z4024,Z473,Z473⟩,Z1319,(R u37 Z2278 37),Z3310⟩,⟨⟨(R Z718 u74 74),Z4100,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1553,(R Z2483 u108 108),Z3574⟩,⟨Z967,(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1014 u28 28) u52 52),Z1867,Z2802⟩,⟨⟨Z189,(R Z3974 u79 79),Z189,Z189⟩,Z1201,Z2048,Z3178⟩,⟨⟨Z541,Z4046,Z541,Z541⟩,(R u21 Z1456 21),Z2345,Z3378⟩,⟨⟨(R Z824 u79 79),Z4135,(R Z824 u79 79),(R Z824 u79 79)⟩,(R (R Z1628 u28 28) u64 64),(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2852 127)⟩,⟨⟨(R Z298 u69 69),Z3991,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1226,(R u57 Z2083 57),(R u127 Z3245 127)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4065,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1511,Z2379,Z3458⟩,⟨⟨Z897,Z4155,Z897,Z897⟩,(R Z1658 u92 92),Z2674,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),Z1957,Z2910⟩,⟨⟨Z406,Z4009,Z406,Z406⟩,(R u121 Z1274 121),(R (R Z2193 u44 44) u59 59),(R u127 Z3298 127)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4085,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1537,(R Z2430 u79 79),Z3521⟩,⟨Z932,(R u106 Z1753 106),Z2690,Z3764⟩⟩,⟨⟨⟨Z173,Z3954,Z173,Z173⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,(R (R Z1339 u74 74) u122 122),(R u37 Z2296 37),Z3319⟩,⟨⟨Z736,(R Z4107 u36 36),Z736,Z736⟩,Z1559,(R Z2487 u108 108),Z3596⟩,⟨Z971,Z1799,Z2765,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,Z1031,(R u37 Z1875 37),Z2812⟩,⟨⟨Z261,(R (R Z3978 u60 60) u79 79),Z261,Z261⟩,Z1214,Z2052,(R Z3183 u58 58)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1470,(R u106 Z2361 106),Z3412⟩,⟨⟨Z830,Z4139,Z830,Z830⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2613,Z3651⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3919 u79 79),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1076,(R u37 Z1908 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3997,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1230,(R u121 Z2102 121),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4070,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1515,Z2387,Z3491⟩,⟨⟨Z903,Z4159,Z903,Z903⟩,(R u37 (R u1 Z1677 1) 37),Z2678,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z446 65),Z4013,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1294,Z2209,Z3302⟩,⟨⟨Z688,Z4089,Z688,Z688⟩,Z1541,(R (R Z2457 u16 16) u44 44),Z3545⟩,⟨Z941,Z1757,Z2695,Z3780⟩⟩,⟨⟨⟨Z177,Z3959,Z177,Z177⟩,(R u85 Z1170 85),Z2019,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z517,Z4032,Z517,Z517⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2310 101),Z3325⟩,⟨⟨(R Z747 u16 16),(R (R Z4111 u36 36) u60 60),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1577 u63 63),Z2541,Z3613⟩,⟨Z982,Z1811,Z2770,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1848,Z2792⟩,⟨⟨Z182,(R Z3966 u79 79),Z182,Z182⟩,Z1189,(R Z2034 u36 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z522,(R Z4038 u36 36),Z522,Z522⟩,Z1384,Z2325,Z3339⟩,⟨⟨Z817,Z4127,Z817,Z817⟩,(R u127 Z1586 127),(R (R Z2565 u52 52) u58 58),Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3901,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1040 u92 92),(R u101 Z1891 101),Z2838⟩,⟨⟨Z286,Z3984,Z286,Z286⟩,Z1219,Z2057,(R Z3205 u122 122)⟩,⟨⟨(R Z561 u79 79),Z4057,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1500,Z2369,Z3434⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4146,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1647,Z2627,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3924,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R u101 Z1932 101),Z2887⟩,⟨⟨Z396,Z4002,Z396,Z396⟩,(R u57 Z1242 57),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u127 Z3291 127)⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,Z1520,Z2409,Z3509⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),Z2683,Z3756⟩⟩,⟨⟨⟨Z149,Z3944,Z149,Z149⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z465,Z4020,Z465,Z465⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2221 u108 108) u123 123),Z3307⟩,⟨⟨(R Z695 u16 16),(R Z4097 u60 60),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1546,Z2475,Z3569⟩,⟨Z954,Z1784,(R u37 (R u21 Z2720 21) 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u52 52),Z1860,Z2796⟩,⟨⟨Z186,(R Z3971 u79 79),Z186,Z186⟩,Z1197,Z2045,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z530,Z4043,Z530,Z530⟩,(R (R Z1392 u92 92) u123 123),Z2339,Z3352⟩,⟨⟨Z821,Z4131,Z821,Z821⟩,(R Z1600 u79 79),Z2583,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3906 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z2842⟩,⟨⟨Z290,Z3988,Z290,Z290⟩,Z1223,Z2064,(R Z3210 u122 122)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4061,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1506,(R u106 Z2373 106),Z3446⟩,⟨⟨Z883,(R Z4151 u60 60),Z883,Z883⟩,(R Z1655 u92 92),(R Z2644 u123 123),Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),(R u101 Z1937 101),Z2907⟩,⟨⟨Z403,Z4006,Z403,Z403⟩,(R u121 Z1265 121),Z2170,(R u127 Z3295 127)⟩,⟨⟨(R Z644 u5 5),(R Z4080 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1532,(R u127 Z2416 127),Z3515⟩,⟨Z928,Z1750,Z2687,Z3761⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3949 u36 36),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨Z476,Z4025,Z476,Z476⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2281 37),Z3316⟩,⟨⟨(R Z720 u74 74),(R Z4104 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1554,(R Z2484 u108 108),Z3577⟩,⟨Z968,Z1796,(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1015 u28 28) u52 52),(R Z1868 u108 108),Z2803⟩,⟨⟨Z190,(R Z3975 u79 79),Z190,Z190⟩,Z1202,Z2049,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z542,(R Z4047 u60 60),Z542,Z542⟩,(R u21 Z1461 21),Z2349,Z3380⟩,⟨⟨(R Z825 u79 79),Z4136,(R Z825 u79 79),(R Z825 u79 79)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2592 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3915 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1065 85),Z1905,Z2855⟩,⟨⟨Z318,Z3992,Z318,Z318⟩,Z1227,(R u121 (R u106 Z2093 106) 121),(R u127 Z3246 127)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4066,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1512,Z2382,Z3460⟩,⟨⟨Z898,(R Z4156 u60 60),Z898,Z898⟩,Z1659,Z2675,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),Z1958,Z2911⟩,⟨⟨(R u1 Z408 1),Z4010,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1277 121),(R (R Z2194 u44 44) u59 59),(R u127 Z3299 127)⟩,⟨⟨Z671,Z4086,Z671,Z671⟩,Z1538,Z2435,Z3522⟩,⟨Z933,Z1754,Z2691,Z3775⟩⟩,⟨⟨⟨Z174,Z3955,Z174,Z174⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z513,Z4029,Z513,Z513⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2299,Z3321⟩,⟨⟨Z737,(R Z4108 u36 36),Z737,Z737⟩,Z1561,(R u57 Z2490 57),Z3608⟩,⟨Z972,Z1800,Z2766,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1036 u92 92),(R u37 Z1879 37),Z2813⟩,⟨⟨Z262,(R Z3979 u79 79),Z262,Z262⟩,Z1215,Z2053,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z554,Z4052,Z554,Z554⟩,(R u85 Z1475 85),(R u106 Z2362 106),Z3417⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4141,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1635,(R (R Z2615 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R u21 Z1077 21),(R u37 Z1909 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3998,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1231,(R u121 Z2106 121),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4071,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,Z1516,Z2389,Z3495⟩,⟨⟨Z906,(R Z4162 u60 60),Z906,Z906⟩,(R u37 (R u1 Z1678 1) 37),Z2679,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3940 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z447 65),Z4014,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1296,Z2214,Z3303⟩,⟨⟨Z689,Z4090,Z689,Z689⟩,Z1542,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3563⟩,⟨Z943,(R u106 Z1758 106),Z2696,Z3782⟩⟩,⟨⟨⟨Z178,(R Z3961 u79 79),Z178,Z178⟩,(R u85 Z1171 85),Z2020,Z3105⟩,⟨⟨Z518,Z4034,Z518,Z518⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),Z3327⟩,⟨⟨(R Z749 u16 16),(R Z4112 u36 36),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1579 u63 63),Z2560,Z3614⟩,⟨Z983,Z1813,Z2771,Z3831⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
