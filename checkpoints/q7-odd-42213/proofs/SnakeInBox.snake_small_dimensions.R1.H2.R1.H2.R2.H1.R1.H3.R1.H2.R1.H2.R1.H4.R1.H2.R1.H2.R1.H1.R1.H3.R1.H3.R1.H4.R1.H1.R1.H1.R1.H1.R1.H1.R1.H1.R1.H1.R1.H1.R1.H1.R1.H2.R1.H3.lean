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
private def s2742580 : Store4 := (node (node (node (node (node (lf 155653) (lf 792726454291169416) (lf 6241787981) (lf 1657386792527724592)) (node (lf 110512261111941) (lf 91880723694654925561987088) (lf 132505178546321) (lf 3482023)) (node (lf 30238247673875) (lf 33539064504349) (lf 16980353181) (lf 3440961)) (node (lf 123705863938193) (lf 1459208065542299652) (lf 1071984270166769830) (lf 3342703))) (node (node (lf 1155205) (lf 7315234829) (lf 14832738445) (lf 2056419)) (node (lf 95118293082253) (lf 132504104607889) (lf 1810629) (lf 3473689)) (node (lf 118207768879239) (lf 139100906021045) (lf 14967070935) (lf 3490121)) (node (lf 55528357404677) (lf 47833655336967) (lf 1080992018976014504) (lf 3391869))) (node (node (lf 11208302727) (lf 7449485359) (lf 16040845519) (lf 16846119099)) (node (lf 10035389090457605750792) (lf 169328347856932) (lf 6241869907) (lf 3326247)) (node (lf 10805780631) (lf 35738356211759) (lf 123709957996704) (lf 3539287)) (node (lf 1368103) (lf 127008023044231) (lf 139104396091565) (lf 1474612))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 62128917192721) (lf 16040845503)) (node (lf 12013723795) (lf 104465887019158) (lf 68725718491165) (lf 3391797)) (node (lf 10805813403) (lf 175926223028284) (lf 1062977070778040516) (lf 3162467)) (node (lf 127004935774343) (lf 1044949476249747652) (lf 132507192058031) (lf 127004935774343)))) (node (node (node (lf 1204357) (lf 1044931881915957384) (lf 7315497029) (lf 1085498367919587504)) (node (lf 110512261243017) (lf 132503030849705) (lf 1728595) (lf 3383707)) (node (lf 5838675991) (lf 35738221977629) (lf 53332690034775) (lf 3547567)) (node (lf 123708011454617) (lf 112713432342661) (lf 128108608659625) (lf 3457393))) (node (node (lf 1613957) (lf 11879686285) (lf 5436465223) (lf 1859763)) (node (lf 774704907479523460) (lf 3959857203) (lf 1540282755446358038) (lf 3490077)) (node (lf 819738705199775878) (lf 139101174472885) (lf 53332690051153) (lf 3244363)) (node (lf 99517413531813) (lf 56630687883271) (lf 62129722662957) (lf 3506557))) (node (node (lf 13355835527) (lf 7449600047) (lf 53331750412361) (lf 1711436586065690684)) (node (lf 6493974569610265067656) (lf 103366241173668) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 6107144219) (lf 4228309039) (lf 194620404039779) (lf 3178845)) (node (lf 56628540153895) (lf 1035945575865442438) (lf 130307497500845) (lf 123158724870216))) (node (node (lf 79791760605864921497911300) (lf 62126769446959) (lf 114912858284177) (lf 15973728446)) (node (lf 1482899) (lf 8254890043) (lf 139103322218715) (lf 3522869)) (node (lf 1812127759) (lf 106115691421857) (lf 1062977070777794724) (lf 3457381)) (node (lf 819750800968704134) (lf 1044949476249747592) (lf 16040911055) (lf 819750800968704134)))) (node (node (node (lf 872488965) (lf 1433773) (lf 100344827939109294114897932) (lf 1085497268139327664)) (node (lf 1155085) (lf 97318390276241) (lf 1761491) (lf 3326221)) (node (lf 5838659603) (lf 68723839311901) (lf 6510338127) (lf 3342661)) (node (lf 1008911880453062800) (lf 15369609413) (lf 132506789388489) (lf 3391859))) (node (node (lf 4764803079) (lf 15906218149) (lf 7449731143) (lf 8389615707)) (node (lf 5301723143) (lf 12282405043) (lf 122609976533143) (lf 3178789)) (node (lf 963870385950048390) (lf 139100905971885) (lf 1585320401457348688) (lf 3440973)) (node (lf 125905424130181) (lf 118211393167559) (lf 68726792429613) (lf 1179664))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 53331750395977) (lf 139105000063196)) (node (lf 7674638256168252850312) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3244331)) (node (lf 102265051635858) (lf 12953575607) (lf 59930162274341) (lf 3318163)) (node (lf 10846928735012546469894) (lf 12101424440460528091144) (lf 1135037413527748780) (lf 131955757547606))) (node (node (lf 92919001325703) (lf 62125695672361) (lf 123709085556937) (lf 3195139)) (node (lf 1253509) (lf 12685107355) (lf 15101305037) (lf 3506487)) (node (lf 6375858199) (lf 106115624304800) (lf 1612349146651181094) (lf 3424615)) (node (lf 26940786647049) (lf 745551) (lf 1974385) (lf 26940786647049)))) (node (node (node (lf 4630814725) (lf 1417261) (lf 14832738501) (lf 811091)) (node (lf 9887797121270329483268) (lf 132503030833297) (lf 14430134419) (lf 3490067)) (node (lf 47832446984199) (lf 68723570745373) (lf 15101321435) (lf 3375433)) (node (lf 29139809902597) (lf 1630279) (lf 1080992019110461640) (lf 3449251))) (node (node (lf 4765048839) (lf 8707709976289488437388) (lf 14027448463) (lf 16980599003)) (node (lf 113261375774854) (lf 837769598330101906) (lf 122060220711062) (lf 3326245)) (node (lf 18790686742) (lf 9298010295745849426076) (lf 123709958095056) (lf 3408215)) (node (lf 810742502202318980) (lf 118210990497927) (lf 139104396091621) (lf 138548935098396))) (node (node (lf 13745036271621) (lf 16040583343) (lf 62127843418129) (lf 139104060407996)) (node (lf 1237139) (lf 105015642841239) (lf 68725718605853) (lf 3178801)) (node (lf 1279055281468424204) (lf 864796144299327662) (lf 1603340847750348836) (lf 3473761)) (node (lf 96218610196615) (lf 110514274869385) (lf 1648379043718479918) (lf 1867876))) (node (node (lf 92918464454789) (lf 35737416572945) (lf 123709085556881) (lf 3326211)) (node (lf 1482885) (lf 1548349) (lf 123709890863261) (lf 3522875)) (node (lf 1288081174635397134) (lf 1613893) (lf 128108608413863) (lf 3309933)) (node (lf 1333091880732491784) (lf 1794255) (lf 1657386792662171696) (lf 1333091880732491784))))) (node (node (node (node (lf 155655) (lf 1044931881915957412) (lf 7315529805) (lf 132507192107217)) (node (lf 92919001391241) (lf 91882494649641645491191848) (lf 132506252353681) (lf 3514795)) (node (lf 47830433718291) (lf 68723570860085) (lf 139103053652125) (lf 3473729)) (node (lf 123708011454621) (lf 1459221259950268420) (lf 1071983720075411622) (lf 3375473))) (node (node (lf 11074117765) (lf 90673421238059478307602444) (lf 15906480269) (lf 2056403)) (node (lf 112710479126669) (lf 8855234388183685070992) (lf 14765670596) (lf 3490073)) (node (lf 118209782161559) (lf 139100906021021) (lf 14967038159) (lf 3539273)) (node (lf 55528894275589) (lf 56629748359175) (lf 1941613) (lf 3416479))) (node (node (lf 13355786375) (lf 4228243495) (lf 14966972559) (lf 2072701)) (node (lf 10035389090457605734408) (lf 1387141674136125476) (lf 6241869851) (lf 3375401)) (node (lf 87971199107208) (lf 4362592311) (lf 123709823778976) (lf 3359067)) (node (lf 30239724216359) (lf 963883583378350214) (lf 132507057627309) (lf 117659958689846))) (node (node (lf 40133852274697) (lf 26941189333009) (lf 101553901283135817486237712) (lf 16779165918)) (node (lf 10537345171) (lf 100617260679318) (lf 12839366271999406604316) (lf 3424565)) (node (lf 12684894365) (lf 1441187619047702576) (lf 1062977070778040484) (lf 3375461)) (node (lf 127005875364007) (lf 936859236700815496) (lf 16175194319) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 1044931881915941000) (lf 5167947789) (lf 8892402629997261095088)) (node (lf 6198790635083801870468) (lf 106114751783057) (lf 6107619411) (lf 3490055)) (node (lf 30238247673863) (lf 68723839311925) (lf 6510338139) (lf 3178821)) (node (lf 123708011454609) (lf 15369576645) (lf 132506789404873) (lf 3482023))) (node (node (lf 13221798021) (lf 15906250925) (lf 6376005711) (lf 1728691)) (node (lf 918828892453707908) (lf 3557187603) (lf 1540278906820018198) (lf 3522845)) (node (lf 963853893275631750) (lf 106115557073053) (lf 1585320401457348688) (lf 3260747)) (node (lf 95119098552453) (lf 12027664488512367419398) (lf 68727060930637) (lf 3539325))) (node (node (lf 11208417415) (lf 11879702695) (lf 62127843434569) (lf 1711436586065559612)) (node (lf 7674566190327676371080) (lf 1499191) (lf 14967087323) (lf 3522857)) (node (lf 6107127827) (lf 106115691405495) (lf 15504023779) (lf 3277149)) (node (lf 56627600613383) (lf 1646665) (lf 139104127393965) (lf 1638472))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 132506252353743) (lf 137454927200446)) (node (lf 10537345157) (lf 4228341787) (lf 16980353243) (lf 3359031)) (node (lf 4228079639) (lf 106115691323553) (lf 1892455) (lf 3539301)) (node (lf 1035923583082487942) (lf 1044949476249731208) (lf 16040911023) (lf 1035923583082487942)))) (node (node (node (lf 2483101701) (lf 1532077) (lf 14027432133) (lf 1007715)) (node (lf 15944059559941) (lf 132503030833321) (lf 1794259) (lf 3293455)) (node (lf 47832446984211) (lf 33538661785629) (lf 6376087639) (lf 3211591)) (node (lf 1351717) (lf 125907840311429) (lf 132506789388457) (lf 3506547))) (node (node (lf 1543626759) (lf 12684992653) (lf 14027448519) (lf 8389615675)) (node (lf 9961593105863934074886) (lf 12550840499) (lf 122060220809414) (lf 3195173)) (node (lf 1253401) (lf 139100905971869) (lf 193520556818512) (lf 3178833)) (node (lf 125906229502117) (lf 127007486189767) (lf 13429734148748914294828) (lf 117657945423896))) (node (node (lf 1122313) (lf 11745419407) (lf 62127843418185) (lf 139105000063164)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 1810525) (lf 3309867)) (node (lf 1286173) (lf 12953575599) (lf 1603340847750594628) (lf 3375457)) (node (lf 10847144907794660253702) (lf 1477220814650114056) (lf 1957999) (lf 1753174))) (node (node (lf 110511187370119) (lf 35737416605713) (lf 132505178579145) (lf 3227907)) (node (lf 1482905) (lf 12550824091) (lf 16980386013) (lf 3522871)) (node (lf 6375858191) (lf 869299194305052832) (lf 1612345298024710182) (lf 3457383)) (node (lf 1333091880732508196) (lf 181425459019852) (lf 62129856946257) (lf 1333091880732508196)))) (node (node (node (lf 9592613182895642705925) (lf 3288703013) (lf 15906480325) (lf 811059)) (node (lf 86321394720901) (lf 106114751733905) (lf 14698569875) (lf 3375385)) (node (lf 100615582834835) (lf 106115557187765) (lf 123710025162959) (lf 3408201)) (node (lf 55528894308389) (lf 47834058006599) (lf 1080992019110461608) (lf 3187075))) (node (node (lf 79187223900077411688054791) (lf 3288719399) (lf 14966972615) (lf 16980598971)) (node (lf 1187857) (lf 1482805) (lf 999917328870719638) (lf 3211559)) (node (lf 153933305790472) (lf 1564735) (lf 1013431976714698912) (lf 3424599)) (node (lf 1026915284316102788) (lf 127007083520135) (lf 132507057823949) (lf 117659019165736))) (node (node (lf 40133315338245) (lf 16040452239) (lf 62128917192777) (lf 16846282975)) (node (lf 1269907) (lf 100617327796375) (lf 68725987057741) (lf 3211569)) (node (lf 1279072875734867994) (lf 1581121) (lf 130307766132933) (lf 3490145)) (node (lf 127005338443943) (lf 114912455614601) (lf 1648378493358686254) (lf 1884262))) (node (node (lf 110510650499205) (lf 62126769446953) (lf 132505178579089) (lf 3350935)) (node (lf 810733705035399300) (lf 35738222026805) (lf 139103322218653) (lf 3350935)) (node (lf 106113677893785) (lf 55530505183301) (lf 1071984270166999238) (lf 3342701)) (node (lf 92919941079177) (lf 14631420108) (lf 13577312605488510795824) (lf 92919941079177))))) (node (node (node (node (lf 141838207991812) (lf 8560081976655523119240) (lf 5436448781) (lf 132507192107185)) (node (lf 110511187435657) (lf 91882494649641645491191824) (lf 8855378520966094717072) (lf 3522821)) (node (lf 1677910023) (lf 68723570860061) (lf 9298167940976811278492) (lf 3506497)) (node (lf 106113677861009) (lf 13758963909) (lf 132506789404901) (lf 3408241))) (node (node (lf 13221601413) (lf 11879686309) (lf 8707854109071898083468) (lf 2056371)) (node (lf 112711552868493) (lf 1466419) (lf 1761367) (lf 3522841)) (node (lf 118209782145171) (lf 106115557138605) (lf 1008928926708973774) (lf 3162443)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 68727060930661) (lf 3441021))) (node (node (lf 10134610055) (lf 3154436111) (lf 16040714383) (lf 68726792364093)) (node (lf 97317584773257) (lf 169328817643556) (lf 6376087635) (lf 3408169)) (node (lf 1946378259) (lf 4362592303) (lf 1859683) (lf 3391835)) (node (lf 56628003282983) (lf 1035941177416278150) (lf 139104127590605) (lf 1490998))) (node (node (lf 40134926016521) (lf 62125695688745) (lf 123709085573321) (lf 16779165886)) (node (lf 1253523) (lf 104465886920854) (lf 12839492372788972978204) (lf 3473717)) (node (lf 14832378013) (lf 175926223028272) (lf 1044961022799544484) (lf 3391845)) (node (lf 127005338427527) (lf 8560226109437932765320) (lf 16175194287) (lf 127005338427527)))) (node (node (node (lf 9798992004) (lf 385069) (lf 7315628109) (lf 1085498367919390896)) (node (lf 7379382255801213173892) (lf 132504104607919) (lf 5839151123) (lf 3211529)) (node (lf 47830433718279) (lf 35738221912093) (lf 53332690001999) (lf 3227973)) (node (lf 864779649611399312) (lf 13490495621) (lf 132506789404841) (lf 3506545))) (node (node (lf 1105927) (lf 12684992677) (lf 7449747535) (lf 137454121795762)) (node (lf 1140973575) (lf 3959873587) (lf 1540282755446259734) (lf 3359007)) (node (lf 963870386017198226) (lf 139101174472877) (lf 1585320401457348688) (lf 3293515)) (node (lf 125905692598437) (lf 12027736546106405347334) (lf 68727060930605) (lf 3383707))) (node (node (lf 13355901063) (lf 12819243183) (lf 62128917192783) (lf 14020088513050138345532)) (node (lf 7674638247921714299016) (lf 34638307581975) (lf 16846135515) (lf 3162411)) (node (lf 6107389979) (lf 12953575611) (lf 15436906723) (lf 3293533)) (node (lf 56628540203047) (lf 40136939708425) (lf 1080994217999302828) (lf 123159664394326))) (node (node (lf 92918464454791) (lf 35737416605737) (lf 123709085573265) (lf 3162371)) (node (lf 1286297) (lf 94905178124558541550665754) (lf 14832853149) (lf 3408183)) (node (lf 6375563287) (lf 106115557105825) (lf 61029808136231) (lf 3359079)) (node (lf 1035927981531652230) (lf 647245) (lf 16040714415) (lf 1035927981531652230)))) (node (node (node (lf 4630585349) (lf 1532079) (lf 14832771277) (lf 1007699)) (node (lf 24740957921293) (lf 106114751766673) (lf 1728659) (lf 3457297)) (node (lf 5838659591) (lf 68723570810925) (lf 6376054863) (lf 3227975)) (node (lf 29140078370853) (lf 15369543813) (lf 128108474212521) (lf 3539315))) (node (node (lf 2617434119) (lf 15906349229) (lf 14966989007) (lf 8255135803)) (node (lf 96216999387271) (lf 12550856883) (lf 122060220809366) (lf 3227941)) (node (lf 153933305790472) (lf 139100905906333) (lf 193520556802128) (lf 3211601)) (node (lf 125905692565637) (lf 113812943986823) (lf 13429788193594314162220) (lf 1245208))) (node (node (lf 22541666164743) (lf 16040452263) (lf 44535388905489) (lf 139104999932092)) (node (lf 1204243) (lf 1396149973036613654) (lf 68725987057755) (lf 3326251)) (node (lf 51131384569883) (lf 12819325111) (lf 1603340847750594596) (lf 3408225)) (node (lf 10847144912193109417990) (lf 1477224663142154248) (lf 62129856897103) (lf 1835104))) (node (node (lf 110512261111943) (lf 62126769446957) (lf 114912724066449) (lf 3252619)) (node (lf 1286277) (lf 16845856923) (lf 15101304989) (lf 3359035)) (node (lf 1288081174635429910) (lf 106115624206496) (lf 13208364209366475784230) (lf 3506535)) (node (lf 1333088032240467976) (lf 1695949) (lf 62129722499121) (lf 1333088032240467976)))) (node (node (node (lf 1122437) (lf 4094042157) (lf 13758931085) (lf 679987)) (node (lf 95117487743109) (lf 132504104607913) (lf 1810643) (lf 3408153)) (node (lf 118207768879251) (lf 106115557187741) (lf 15101321431) (lf 3424585)) (node (lf 55528088969221) (lf 56630151028807) (lf 1049465172316979368) (lf 3219847))) (node (node (lf 9597689991) (lf 4228259887) (lf 16040714439) (lf 2056411)) (node (lf 44533509398541) (lf 1387141674136125476) (lf 1794139) (lf 3227943)) (node (lf 153933305790472) (lf 35738356244535) (lf 123709958095008) (lf 3473751)) (node (lf 1026919682362613892) (lf 127008023109831) (lf 132507057823917) (lf 1376296))) (node (node (lf 22541666164741) (lf 8781505959783715618958) (lf 53331750363153) (lf 16846282943)) (node (lf 1466515) (lf 105015642742935) (lf 53332555702301) (lf 3326257)) (node (lf 10478164998020038606860) (lf 1441187619047702576) (lf 130307766132901) (lf 3514795)) (node (lf 100616656707719) (lf 128106595147913) (lf 16175194343) (lf 1966192))) (node (node (lf 92919001325701) (lf 62125695639569) (lf 132506252353737) (lf 3391749)) (node (lf 1237015) (lf 35738222026781) (lf 16980353229) (lf 3375425)) (node (lf 123705863938201) (lf 55530236715013) (lf 1071984270166999206) (lf 3211631)) (node (lf 97318121808009) (lf 1679437) (lf 13577312605488510795824) (lf 97318121808009))))) (node (node (node (node (lf 1106053) (lf 1044928033423917192) (lf 6241755205) (lf 1085498367919587536)) (node (lf 110512261177481) (lf 106114751783081) (lf 8855446076609906966672) (lf 3547567)) (node (lf 3691192343) (lf 35738221977645) (lf 1826911) (lf 3522881)) (node (lf 123705863905425) (lf 125907840344261) (lf 128108608659657) (lf 3441009))) (node (node (lf 1351813) (lf 12685025453) (lf 1695823) (lf 1859795)) (node (lf 112711552966797) (lf 3691421747) (lf 1540282755446358086) (lf 3440925)) (node (lf 118209782145159) (lf 106115557138589) (lf 1843297) (lf 3195211)) (node (lf 10773348923201055662084) (lf 56630151012359) (lf 62129722662989) (lf 3473789))) (node (node (lf 11208351879) (lf 7449468967) (lf 1712209) (lf 1711436586065690716)) (node (lf 114910844690577) (lf 12685058213) (lf 6376087579) (lf 3424553)) (node (lf 3959660571) (lf 4228341815) (lf 6913040483) (lf 3490139)) (node (lf 30239321546759) (lf 1035945575462789254) (lf 139104127590573) (lf 1572928))) (node (node (lf 40134926082057) (lf 35737416622097) (lf 132505178595529) (lf 16779034814)) (node (lf 1286291) (lf 855784546461073558) (lf 15101305051) (lf 3506485)) (node (lf 14832345229) (lf 175926223011888) (lf 1062975421309026468) (lf 3424613)) (node (lf 127005875298439) (lf 1044945627757707400) (lf 132507191861423) (lf 127005875298439)))) (node (node (node (lf 1089541) (lf 163831125229612) (lf 7315496973) (lf 1085498367650955440)) (node (lf 7379454317793297612932) (lf 106114751766697) (lf 6107586579) (lf 3293453)) (node (lf 47832447000599) (lf 68723839311917) (lf 6510338135) (lf 3293509)) (node (lf 1008894837687255184) (lf 125907571875973) (lf 128108608430249) (lf 3539313))) (node (node (lf 1543577607) (lf 11611185293) (lf 6375989319) (lf 2056315)) (node (lf 3154255887) (lf 3691405331) (lf 12617996332616565440534) (lf 3522847)) (node (lf 963870386017198214) (lf 139101174472861) (lf 193520556818524) (lf 3342667)) (node (lf 125906229469349) (lf 12027736550504854511622) (lf 68726792429645) (lf 117657408552976))) (node (node (lf 13356032135) (lf 16040468655) (lf 53331750412305) (lf 1711436585126035516)) (node (lf 7674638256168252850316) (lf 1396149973036711974) (lf 16846151899) (lf 3195179)) (node (lf 120407060603027) (lf 106115691372719) (lf 1876069) (lf 3342685)) (node (lf 56628540137479) (lf 1477224663142154308) (lf 1135039063399170220) (lf 125358687682646))) (node (node (lf 110510650499207) (lf 26941055115281) (lf 132505178595473) (lf 3187075)) (node (lf 12147957893) (lf 12819341499) (lf 139103053766813) (lf 3473719)) (node (lf 6375858203) (lf 106115624304816) (lf 1612349146651181126) (lf 3408231)) (node (lf 1384489) (lf 745549) (lf 1080995317645164718) (lf 1384489)))) (node (node (node (lf 2483134469) (lf 12483674284) (lf 15906513101) (lf 1007667)) (node (lf 42333143965709) (lf 132504104607917) (lf 14698602707) (lf 3358995)) (node (lf 5838921751) (lf 68723570810909) (lf 123710025195735) (lf 3293511)) (node (lf 55528357437477) (lf 1026932878649892996) (lf 132506789159081) (lf 3252619))) (node (node (lf 4764917767) (lf 15906218125) (lf 16040730831) (lf 2072827)) (node (lf 113261375783055) (lf 12282388627) (lf 118211594469526) (lf 3309861)) (node (lf 153933305790472) (lf 7084401006900703232156) (lf 123709890896033) (lf 3359063)) (node (lf 125906229436549) (lf 127008023060679) (lf 13429788191944442740780) (lf 1277980))) (node (node (lf 40133852209159) (lf 12819226767) (lf 62128917192781) (lf 1139548160517701820)) (node (lf 10109185075051814371347) (lf 11437260579116744491030) (lf 53332555816989) (lf 3522861)) (node (lf 51131384569869) (lf 12819292335) (lf 1603336999258325028) (lf 3440993)) (node (lf 100617059377319) (lf 1477224663142137864) (lf 62129856897071) (lf 138553498501216))) (node (node (lf 84122371432581) (lf 62125695672337) (lf 132506252353741) (lf 3293443)) (node (lf 1482909) (lf 9224227824150620029082) (lf 139103322218701) (lf 3391803)) (node (lf 1288081174635429902) (lf 106115489988768) (lf 128108608643239) (lf 3539303)) (node (lf 1333091880732508168) (lf 1794253) (lf 1657386792662171728) (lf 1333091880732508168)))) (node (node (node (lf 11074084997) (lf 7315267629) (lf 15906611405) (lf 1666398938913718322)) (node (lf 112709673787525) (lf 132503030800529) (lf 1728709) (lf 3424537)) (node (lf 100615582834823) (lf 139101174472891) (lf 15101321423) (lf 3457353)) (node (lf 55528894341157) (lf 56630687899719) (lf 1080992019110232232) (lf 3375485))) (node (node (lf 10134560903) (lf 3288719375) (lf 13893165199) (lf 2056379)) (node (lf 44533509398537) (lf 169328817643570) (lf 6376104027) (lf 3309863)) (node (lf 18790686728) (lf 4362592315) (lf 1013431976714698912) (lf 3490135)) (node (lf 1026919682631049348) (lf 127007486173319) (lf 139104396091597) (lf 117659824472116))) (node (node (lf 40133852209157) (lf 1450033) (lf 62127843385361) (lf 16846151871)) (node (lf 10403111059) (lf 104465887019174) (lf 68725987057693) (lf 3375413)) (node (lf 1279072875734867980) (lf 1441187619047702576) (lf 130307497435301) (lf 3539297)) (node (lf 127005875314855) (lf 128107132035209) (lf 132507192058063) (lf 2064508))) (node (node (lf 110511187370117) (lf 62126769446929) (lf 123709085524113) (lf 3416479)) (node (lf 1677910035) (lf 68723839311931) (lf 14832738461) (lf 3408193)) (node (lf 106113677893777) (lf 55530505150469) (lf 1044962122311188646) (lf 3285391)) (node (lf 128104984289445) (lf 5436448837) (lf 1657386792661942320) (lf 128104984289445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x129a3f0c34306c1 0x14043db47e3873e 0xbe418486570fcb 0x1a7c3cc87568fcf) (w 0xb823f5c52f0fd3 0xd4c10b47ed8562 0x1e8c3b247ef869a 0x12b23f8c7850ecb)) (q (w 0x1fce34d86890e6e 0x1fde28787f5827a 0x12ca3fcc50f0959 0x1eb439b47fb8a46) (w 0x15cc30d82d28ffb 0x1a0434187730de2 0x724256873d0e7e 0x1eb43754681873e))) (q (q (w 0xb44400c69b0fff 0x1e82401c2a70272 0x201e3aa88058f46 0x136c404c52f0c8e) (w 0x174002480b8b5e 0x18a42be480d80aa 0x20463118662901f 0x128c2dc8029072d)) (q (w 0x204e24986390ca2 0x5860b080db02a1 0x12a440ac7fd0d35 0x2066031813d102f) (w 0xb4240dc61d0951 0x194240ec117054e 0xec425c481f8c6e 0xc2415f48218a36)))) (q (q (q (w 0x4243fc48238c3a 0x20962a3856e8ff3 0x1bfa413c6370ca9 0xca441348298f46) (w 0x20b63d687529057 0x20be31b83310ca9 0x1cf2371c7990dc5 0x1b7a418c7730f16)) (q (w 0x177433248338ffe 0x20de3a9852c906b 0x1cda41cc5950ac1 0x20b62538737905a) (w 0x1c143adc75d0eb5 0xd8c41ec5331077 0x210641486e0907f 0xb02421c75b0a61))) (q (q (w 0x12da422c67f0dc2 0xe142514847876e 0x212e31b86529093 0x1bf2426c3b90971) (w 0x1b8c162484f8ffe 0x85a428c35d0e02 0x1bac1674853851e 0x215e23e854290ab)) (q (w 0x216626985a30cad 0x196242dc0f30f81 0x213c1b2485d8b72 0x1a0e34186a890bf) (w 0xfcc36987510e59 0x3a400646a9841e 0x218e1dc800c90c3 0x1b52432c3290ca9))))) (q (q (q (q (w 0xb8236ac20f0cf6 0xccc32a4867856e 0x21a631d82168667 0x1b82435c225042d) (w 0x16fc32c486d8f46 0x1d7437345038a06 0x21c60eb82e490df 0xd9a439c355042d)) (q (w 0x168c32c48759082 0x21e63d6876c90ef 0x16e4303487b8ec6 0x21fe31582e290fb) (w 0x83a43dc87b0ae5 0x13cc41346d38da6 0xcce27d83329103 0x134227dc41b0c0d))) (q (q (w 0x57a0a7c49b029e 0x8c4304449b89be 0x5ec19783769107 0x1a2437582d2910b) (w 0x221e37187a48dd7 0x2182444c2c50c96 0x21d4162488b81f2 0x12d2446c19b04f6)) (q (w 0x1bf41b0488f8922 0x20a641487a09123 0x1e8c362489386c2 0x1e6438048958dc2) (w 0xe2c2b248978d8e 0x1906320862c9133 0x1c7239dc7990e75 0x22763ab889b8f32)))) (q (q (q (w 0x198a44fc53307aa 0x1e5c33948a18c6e 0x173a451c0050da2 0x22962b085650462) (w 0x173c11582310415 0x22a61988216914f 0x1e1c363c7990d8d 0x22a619088a89157)) (q (w 0x22b633f87a10c95 0x14d4457c8070c95 0x22ce15382bc9163 0x158245ac6130aa9) (w 0xa9c16748b78b8a 0xc8c19a8216859f 0x22e60cd85568647 0x18b233cc67b0cf1))) (q (q (w 0x1d7439f467b856a 0x7ca45dc6f10e7f 0xad410b48bd8336 0x23064038534917f) (w 0xd82461c34b06e1 0x14ba462c52f1076 0xbe41b9482d905a 0x224e449864a918f)) (q (w 0x210615f884106c1 0xfea464c45b0a69 0x183c30484330b86 0x2336457852e9197) (w 0x233e307822b0c0d 0x1742468c7370a5d 0x85a469c607119e 0x20a432448d58c7e)))))) (q (q (q (q (q (w 0x2366185836711af 0x1fda45dc8bb05a5 0x1d7439047f78212 0x1a9634386a48e43) (w 0x168c30448db827e 0x9ec2d288d891bb 0x238607e813c91bf 0x238e33a86730009)) (q (w 0xdba344c68910a9 0x4fa42ac2510496 0x105c2e847eb8fd6 0x4f2472c6090c1e) (w 0x125c32048e780c2 0x23a603383d28c83 0x4e23c0c6d50f01 0x102432348eb81fa))) (q (q (w 0x78c45f82e091db 0x23c615882c891df 0x1bca365c6870d95 0x116c1ea46f38d0e) (w 0x1ba247ac06711e7 0x228c10746878d0e 0x228e0d988f08dd3 0x191a368c6d1041d)) (q (w 0x184c2a948f78c2a 0x1ca639483f291f3 0x193a47dc31b042d 0x1e2c3c448fd9052) (w 0x180447fc7590f13 0x1e8c34e49018a6a 0x1d9438d49038dc2 0x1c7e3c5871e920b)))) (q (q (q (w 0x23cc09f89078d42 0x1fa429a48f380ce 0x2032485c13f1213 0x158a339c6750ce6) (w 0x41c16a46758b8e 0x2436400813c901b 0x19b6337866d0009 0x1a84337c78b0d91)) (q (w 0x243e45d84aa8d93 0x1a7a488c0fd0959 0x244e380869f8f32 0x245e1b289158272) (w 0x199248cc34305a9 0x240c160491b8c6e 0x247e15382d2923b 0x248633f86e1057d))) (q (q (w 0x12aa1cac3950ac9 0x244c09e49238c3a 0x249e0338367124b 0x7d2494c0670279) (w 0x14c068492b8336 0x24be05080ce925b 0x24c615f86170c95 0x19fe33f86e10f42)) (q (w 0xafa129c2530171 0x14ca370c6a310de 0x4f23d0c4ad0e6e 0x19c495486f920e) (w 0x125415b862c920f 0x24d646d875e9267 0x24c63d486e71261 0x233249bc7ad0d85))))) (q (q (q (q (w 0x16943234939862e 0xbd4179862c9277 0x16b418a864885e7 0x24f639b852a85eb) (w 0xd9a49fc27f06c5 0xc9447d494184f2 0x20ce41982be91f7 0x250e1b2884f05a9)) (q (w 0xd9a4a2c91506cd 0x186c2aa49478622 0x18224a5c2c11293 0x20324a6c60f082e) (w 0x1b2409f490d921a 0x7da4a7c06703ee 0x18642b7495180ce 0xa2c47d49538956))) (q (q (w 0x1fba4aac37506e2 0x255e1b88377052a 0x194c31282250591 0x117c1ea49598456) (w 0x257623f83e292b7 0x257e0a381490d51 0x4aa4b0c54b0afd 0x85a4b1c009000e)) (q (w 0x89c15149658bd6 0x259e1ba8371049e 0x25a624b85170965 0x25ae0928499096d) (w 0x324b6c491096d 0x25c6025896f824a 0x25ce1a8851d0ccd 0x25d618e832b042d)))) (q (q (q (w 0x84c15981bb0591 0x25e60c1837692ef 0xb8a437c86f07a9 0x324bdc04d009e) (w 0x25f647880d9004e 0x15f24bfc6190ae5 0x1e643c349818a96 0x15c43b885f91307)) (q (w 0x261602081428ee3 0x25d24c3c28d06e9 0x26261ba8377069e 0xa3410b89751185) (w 0x15ba461c989052e 0x11c42a1498b8c26 0x1d9a4c7c4f7131b 0x168c32947678f32))) (q (q (w 0x1dce3c587728f33 0x15024c8c46b0a81 0x1db24c9c46b0a36 0x1694324476d926e) (w 0x26561cc8582926f 0x50a3b4c78b0ed1 0x260c38e4997803a 0x260e12583748e3b)) (q (w 0xd2c1a78297042d 0x85a4ccc37106ee 0x13cc32c499b8696 0x267e1a882de933b) (w 0x7a24c2c04b1309 0x268612882dd0096 0x21aa4d1c5b90ca5 0x10c2bf486b849a))))))) (q (q (q (q (q (q (w 0x160c3108664934b 0x26a631482c8934f 0x183a4d5c4170a85 0x124d6c59108fa) (w 0x2544af46798cf2 0x12e24d7c15b02be 0x8ac2b349b18a2e 0x26d614688fa9367)) (q (w 0x260e1a7898305bd 0xddc1ba834f11f5 0x17942ee81ea936f 0x21ca4dcc66505be) (w 0x95416f487386ae 0x26ee31b83570cca 0xac43f6825105c5 0x26fe2a38570937b))) (q (q (w 0x4c24e0c51d0969 0x1c1a4e1c009000e 0x117c30047078e12 0xe7c2a38572938b) (w 0x27261a887ec938f 0x26ee15889bb1151 0xfa24e5c8d50cc9 0x4b24e6c47d0b16)) (q (w 0x85a096c12f0016 0xce2097c32d063e 0x199219cc211042a 0x152c2bd49cf8c4a) (w 0x169447e836293a3 0x1abe38486ae93a7 0x23524e6c3bb1399 0x275633486670bca)))) (q (q (q (w 0x18bc168833b0ccd 0x26d44cc49d78c2e 0xa5c1bb49b5936e 0x18842b349b7864a) (w 0x94a4edc65113b3 0xcc44ac4253808e 0x24e626f893892b3 0x1233bc6770009)) (q (w 0x19f400d40058ce2 0x6e342801a8ce3 0x35a01dc68b0075 0x1a6406b467d8d2e) (w 0x1a16366820e81af 0x88a107c6cf041d 0x1bd417642238dae 0x1a5e37b82ec8d17))) (q (q (w 0xfca176c6f905d9 0x1c9c1f946998e4a 0x1b3e39583f28d9b 0xfca36bc72d07e5) (w 0x1cc420843f38e5e 0x1bd63a184c88823 0x132237bc7450991 0x1d842a444c98e8e)) (q (w 0x1be63c8861e8a93 0x187a392c7950c3d 0x1eb4356461f8f26 0x19f63d6867c8d5b) (w 0x1bd2345c7ad0d15 0x1e8c33846f58f5a 0x1a5e3d186968ce3 0x1be237bc7a30ded))))) (q (q (q (q (w 0x1e2c34a46f98f46 0x1a8e3ae86a28d2b 0x35a01dc75d0075 0x1d7426440d78eba) (w 0x1aae38486aa8993 0x88a00dc7090035 0x1c2417642238e12 0x1a163cd868485db)) (q (w 0x152234cc79b0d31 0x1e7435945498f36 0x163ce80048d67 0x1b32107c79d041d) (w 0x1e5c35a46cd8f3a 0x1af63cb86bc8d6b 0x1c52384c7970e19 0x1dfc367470d8f2e))) (q (q (w 0x1a3e3a8868e8d9f 0x1c3a349c7510d25 0x1d4438b470f8ea2 0x1c5e3a8874c8e2b) (w 0x1b5a33bc7510ced 0x1bec35c46d78ea2 0x1b0637d86c08d73 0x1b72348c6fb0d21)) (q (w 0x23bc17246dd8df6 0x1c9e1fb88128df7 0xd72395c19b1295 0x1cb61a1881d109e) (w 0x1cbe184830b0f71 0x1cc615582a90dd1 0x1d0e16282bf0332 0x11f42c8838b07d5)))) (q (q (q (w 0x1bfc3b285548e8b 0x169446f83670c26 0x46c00647478336 0x252415e474d823e) (w 0x1eac3d286870ece 0x1d460cd85a50c92 0x1d761a1811705a1 0x181a3b0c1df0afd)) (q (w 0xfea3bfc5bb08ee 0x19523c5c5190a3e 0x1e4e2e68791846a 0x27123cac87305c1) (w 0x238a3cbc27f0b4a 0x12a4256848d0742 0x145428986d68f37 0x1e8e153875c8f3b))) (q (q (w 0x14e23c9c7930ca1 0x1e4a3d6c51f08d6 0x18dc3dcc4a30836 0x19f2409c4f3103e) (w 0xc2439648df828a 0xa9c419881c8e5b 0x18024a5c34311df 0x18423081f91156)) (q (w 0x1da42aa48ab84fa 0x1d4415e86130dca 0xdd24e2c5a50336 0x21d415e49dd86a6) (w 0xa2c14a899a90eb 0xdd24cdc37706e2 0x4bc14589df869e 0xc2c3a349e19336)))))) (q (q (q (q (q (w 0x185c4e2474784f6 0x9c16447518ea2 0x85c4bb82b3138b 0xdc44ac824d12ef) (w 0x184c323495986ee 0x278e3b288050aaa 0x21a24f2c45b07ad 0x21a632c86550456)) (q (w 0x279e0e281cb0dd1 0x25624f4c6370ccd 0x8c40dd49598652 0x195431282c9004e) (w 0xa2c10b41bb8cb2 0x40447149eb852a 0x113422b83f293db 0x27c6312865693df))) (q (q (w 0x26fa4f9c5a70bed 0x216430049f58392 0x142c29748598a6a 0x4f416681f693ef) (w 0x174c2838662859b 0x27ee13d836693f3 0x324fec6a50f1d 0x27ac3d849ff80de)) (q (w 0x1b2c35282cc9403 0x1b5c3bc85b6859b 0x280e20f85cc8ef3 0x1104502c52107f5) (w 0x1952503c91b13d2 0x1a7c09f4a098c76 0x283620e80aa9417 0x4e2507c1070279)))) (q (q (q (w 0x19cc36841018202 0xd9419e8341059a 0x4043838367061a 0x7242b941018d4a) (w 0x28461da83e28ce7 0x281c509c41f0ca9 0x1fea50ac6371096 0x13ac1fd4a178762)) (q (w 0x212c32a841f1433 0x13f44244a1b8c6e 0x36c07c8862943b 0x13ac29084d10966) (w 0x124450b8a1d07f6 0x1a945074a1f8c6e 0x1d5c3c388589443 0x1f2c033845b1416))) (q (q (w 0x1e1e3e98637143e 0xf5c0fc85510c01 0x1f2a42cc06708b6 0x1e243ec8859143e) (w 0x1c0438186c71136 0xca43e987c706ce 0xb4a3c3c78705f2 0x2840644859838e)) (q (w 0x42e08589ec9447 0x5d24f6c067027d 0x740474a258d5e 0x111425d80cd007e) (w 0x8dc4508437087a 0x286c27e85cd0a46 0x124450f88271096 0x1f4c3e387b10652))))) (q (q (q (q (w 0x1e1c12f827d04f6 0x1e1e2f881ef0266 0x27ba50fc5a50aa5 0x14d431882e90daa) (w 0x14d2513c64f0c8e 0x289e5138a298bea 0xc14515c6330c95 0x28be07b87b6945b)) (q (w 0x27bc36a830502b5 0x115c355850b12be 0x14bc29a87ab089a 0x289e1388265144e) (w 0x1a944f181f1027d 0x28bc513875f0eaa 0x1e1c3ef87d90b4a 0x28c626f8a2e944f))) (q (q (w 0x218607c83b910c1 0x1f4c24885070965 0xf8c02981349467 0x148407e83fb070a) (w 0x28d650b84b3096e 0x1e1c3ef8a31144d 0x28de22d8900944f 0x184c2eb81c50ee1)) (q (w 0x218451985308ee3 0x1f4c300878d0eb6 0xf8c07489fe9467 0x12cc29083fb070a) (w 0x1b543b887db076e 0x111c23089ef0f62 0x28cc2488a1701f2 0xba407b87b70632)))) (q (q (q (w 0x1f4c32786470c62 0x49c4b742e98b4a 0x18042238a348ee3 0x1e9c352878910c2) (w 0x28dc3e582e90f56 0x1f642d287d30922 0x28c451387870fbe 0x1832174c7870fbe)) (q (w 0x1a1436c47878ba6 0x1a643994861850a 0x87c2da496f88c6 0x1c4633c87108b6b) (w 0xc944ea49ff8702 0xfca513c35106de 0xb5236ec2850dba 0x193a519c23d0476))) (q (q (w 0xbfc5154a35843a 0x28e62ee860c946f 0x16bc1ff88f90c8d 0xde01b85729477) (w 0x28f6120823b137d 0xda51fc05d027d 0x17743074035806a 0x29062a38552806f)) (q (w 0x23c2521c3291095 0xfbc2314a458652 0x1b543bd43ef87e2 0x5e22dac5b5148f) (w 0x154a11fc23d047e 0x8743244a49881a 0x23e43244a4b8b62 0x293e22483d4949b)))))))) (q (q (q (q (q (q (q (w 0xbfe17f833f06c1 0x292e2d888b51495 0x7e251ac21f1469 0x211a528c19d00ba) (w 0x1b240fc4a538922 0x17742c04a55827e 0x296608382d294af 0xcc452dc5c11095)) (q (w 0xebc386872894bb 0x98413686d294bf 0x17840f1857c94c3 0x289c14b89d494c7) (w 0xd3c1b74a2786a2 0x14cc44e83d694cb 0x282e5058700913b 0x1aa451b882905fd))) (q (q (w 0x29a6228850b14cf 0x1aac1b0816f02b9 0x101432787ab0e0e 0x28ba0aec3110b5e) (w 0x1c1c1b38a6b8622 0x189c2bd4a6d8ebe 0x162c1db85dd0976 0x223c07c877094df)) (q (w 0x29c63e285070fa6 0x29ce1b380671415 0x1f2c173806711c1 0x11ec305858b0aee) (w 0x1774335852107f6 0x109c248862d0a9a 0xcec2d185af0d52 0xd84327862f0c62)))) (q (q (q (w 0x1c1c3e282b1119a 0x1ec412f875f0d4a 0x201451b826104f2 0x9b43ec852f0eaa) (w 0xba43ee87d314d6 0x29b4297457794e2 0x1f1c5188a710aee 0x1d7c38387e08aef)) (q (w 0xbb2536c31111c3 0x83c3d5833d055a 0x18c426387350c96 0x10ac0ae8a6708c6) (w 0x1edc1888a6d0a6a 0x9b4130827901ee 0x3dc53687b682bb 0x29a2231c53505db))) (q (q (w 0x9b40ae84630856 0x15dc51882e904c2 0x28ba0aec7d90f8e 0x2962080c75f0202) (w 0x18c42d88a670386 0x28ec325864f0c2e 0x1bfc3ff8765100a 0x29ac21583670dfa)) (q (w 0x57451881010a6a 0x4062bb87c70fb2 0x40451882ed0a5d 0x19aa080c5770f8e) (w 0x15ec4d0815d8c42 0xedc2ee8a5714de 0x118e18887b685db 0x12da263c7710969))))) (q (q (q (q (w 0xf8a2bbc3b9024e 0xfc1fd8473070a 0x285c25984b70a42 0x14ca39ac3b90922) (w 0x22a44bb49a1926a 0x183420a865092ef 0x148c12683fb0b7e 0x179445086650a42)) (q (w 0x1f7c31b8a5d12ee 0x1a7c380836092ef 0x1f740808976945f 0x4060f787d305d2) (w 0xdb40f1859d1299 0xfec32d897d11f6 0x49c29085231372 0x272451389b5133e))) (q (q (w 0x1b7232dc2b106a2 0x28cc29a845d08a2 0x20143ff8757146a 0x4f434e869b0d3e) (w 0xd6c083850b0a22 0x1f1451887cb00ce 0x1b760f787dd0cb6 0x1f6a4bbc7ef13a9)) (q (w 0x72422385a31472 0x275c0fb85350c8e 0x20143ff866f0eae 0x1a7434d86a10d3e) (w 0xdec52f497d827a 0xf5c1ea81c9038e 0x1a84337871f03ee 0x41c2858511027a)))) (q (q (q (w 0x1db40fb49b580ce 0x17743ed81c913ea 0x14a44be476d8ba6 0x1f6436e8107136a) (w 0x196c3e287cb00ce 0x141c4bb829703de 0xba43ee81010fa6 0x14a452e87de8a53)) (q (w 0x1f74080850712ee 0x1c7c1eb452985d2 0x184c32646dd8d42 0x87c10d821d0aaa) (w 0x1b3210ec8050eca 0xd1c36d8175029a 0x114410e8861050a 0x8fc296845d0892))) (q (q (w 0x1a6c34f86ad0eae 0x28c4083813d0d3a 0x1f2c03387d906b6 0x7bc3ee865b0f8a) (w 0xa343f789ca829b 0xef42c1423f852e 0x170c310863d07f6 0x128a142c9770cc6)) (q (w 0x1fbc33286ad8c46 0xfec2e1841b083e 0x183414285210a46 0x7040e484470fb6) (w 0x19bc3ab81f70a5a 0x1db411f86a10d3e 0x1f640a68a31141e 0x196c3e287cb00ce)))))) (q (q (q (q (q (w 0x28520a6c1ef0fba 0x1f7c1948a5d0fde 0x1f743e98529029a 0xfea0a6c10105d2) (w 0x7240fa428589fa 0x196e510875e8a53 0x1b6e2838a270f89 0x2182176c58b05d9)) (q (w 0x1e1a3b6c3470692 0x1dcc2aa89f50b46 0xb5437686ef0eca 0x7242a381f10eda) (w 0x18f41fe83fa83e3 0x19a433386a90bc6 0x1db619d83470692 0x174c33186250591))) (q (q (w 0x1dcc0f989f50326 0xb543c3c6ef0cde 0x142c28881f10eda 0x1843d88481020e) (w 0xa5c192821906b6 0x7243ee850712ee 0x14443b6890c92fb 0x8644be81070a16)) (q (w 0xbb43ed81c912ee 0x1f7436d81ef0a0e 0x40417487d90fa6 0x741f146db829a) (w 0xfec1c484730edb 0x148429184b112e2 0xac451389c9133e 0x27d421885728713)))) (q (q (q (w 0x1ba24b8c1c90a8e 0xb5415682af0692 0x1e1c374c10714b2 0x1843d8848103e2) (w 0x8641ad805d00aa 0x25dc0e48297064a 0x24320f8c1070fba 0x27d42e986690676)) (q (w 0x41c0f88a210eee 0x1f7417687db0392 0x17744a641f183de 0x87c2aa42ed8b16) (w 0x1d94374819703e6 0x1ddc3b786f30d96 0x52c264861e8dd3 0xabc247863109aa))) (q (q (w 0x16fc00286cd0fbe 0x174c1d5860d0e26 0x1ba44fa857312e2 0x52e0e4854707fa) (w 0x1ec415082ed0fb6 0xf2c02e805500c2 0x8fc17643ab88e6 0xe9c01d42ed8bba)) (q (w 0x97c0ce814b0162 0x1dd436581f703ea 0x72408389710eee 0x17640cb87808077) (w 0x27d40fa82ad0692 0x21e43378a5905aa 0x41c34d86a10ffe 0x1f6c09e803b0392))))) (q (q (q (q (w 0x41c23983ab05da 0x7c4290852307f6 0x1f4c3ec83890f8a 0xf2c08082e90fba) (w 0xfea01dc6db029a 0x11cc1fd40b18bbe 0x18ec329410188ce 0x22a42e086528297)) (q (w 0x134094414d842e 0x18b20cec4b50966 0x18842be41f18cbe 0xe26379877685d3) (w 0xe9e26f83111125 0x1b0a1d5c8d706c1 0x225c1ae461f8d12 0x1a2641d852e8cbf))) (q (q (w 0x7dc361c6c90279 0x1b6e1bc889c8d93 0x2492374c5db0bf1 0x16943004713820e) (w 0x1c1c16683648f0f 0xb3613d85330ebe 0x14ba449c43d0cd5 0xa3410b489d89be)) (q (w 0x29743f748d7852e 0x25f61cc84ba924b 0xfea4dac7e90a65 0x1ffc16849b98762) (w 0x275e30b89cb8dfa 0x23fc2984a1586c2 0x18c43234a218c02 0x23f647e8366944f)))) (q (q (q (w 0x17ba518c30f0b5a 0x27a44508a3384b2 0x1e6617c87989473 0x234a51dc4990019) (w 0x17943324a5f8bc6 0x16fc27e881e94cf 0xdec2d7855294d3 0x41c1a182d094d7)) (q (w 0x29be20d839694db 0xd0c3f089d7074d 0x73c16949d7820e 0x1b4c36886770216) (w 0x73e3be85d88217 0xb7a2ecc5110a65 0x14842594a7183ae 0x2466083891894eb))) (q (q (w 0xf0a53bc30b0c91 0x12c6026843b0962 0x150253cc45d0a65 0x11405c4a7b88ca) (w 0x59c0554a7d8886 0x34411480210842 0x10ec1e440218196 0x8a625083e282cf)) (q (w 0x277a210c5b90ca1 0x266418f812f11ae 0x29fe2ee823e9333 0x2692540c0430789) (w 0x16ec30849a58082 0x2a1634382c29507 0x12a2543c8070a61 0x1cdc2544a898c2a))))))) (q (q (q (q (q (q (w 0x48c25a47378a5e 0xdbc302884a9517 0x181648d85e5025e 0x2a36091887f096d) (w 0x1cda547c0730019 0x10ec1e24a918a1e 0x2a5625b84b51527 0x2a5e2ea839d0add)) (q (w 0x2a664db87ef06e1 0x233454dc6150e6d 0x2306460864e953b 0x158a4bfc97f0fc5) (w 0x14ca54fc5bd0366 0x152c2b14aa18a1e 0x181649286049547 0x7aa552c39f0959))) (q (q (w 0x7041724aa78096 0x2aae28088269553 0x97c2fc4aad865e 0x40c0868678955f) (w 0x1ca41f9879b1563 0x2ad6115836e9567 0x2ade25688310add 0x15ca50fc547143d)) (q (w 0xde42514ab99062 0x2af624884a29577 0x254a55fc38b0945 0xf524a9c7fd10f2) (w 0x11f43084ac18e32 0x27860c589e09587 0x1cda562c5470aa9 0x13542848ac78916)))) (q (q (q (w 0x2324403864e9593 0xd9a565c4db0b56 0x2b361878a35946a 0x12aa567c47d0a81) (w 0x152c3164ad1821e 0x2b5601484a295a7 0x14e256bc5e50cd1 0x120c29f4ad988fa)) (q (w 0x17a41d9857a95b7 0x2b7e2ee866295bb 0x178c570c51f0cd1 0x2b9611881b895c7) (w 0x1952573c5e90b05 0x140432b4ae9865e 0x2bb6196865295d7 0x1502577c5c70c6e))) (q (q (w 0x205409c4af188da 0x2bce0878ad1102b 0x2bd625a843b096d 0x155a57bc6c503f1) (w 0x1fea57cc6e50ed2 0x272c1b04afb877a 0x2bf613c83649397 0x14f257fc5d30add)) (q (w 0x12442594b0189ea 0x12cc02684b49607 0x2c1e20d85cc960b 0x12da584c34306c9) (w 0x1fc42fb4b0b8096 0x18c09e47f18aa6 0x198c5198666961b 0x2c3e15382be9467))))) (q (q (q (q (w 0xfaa588c4911439 0xeec1f34b1388ce 0x26ae4d58658962b 0x14fa58bc1890a79) (w 0x147429c4b1989ea 0x52e2dc814a9637 0x134258ec24d0c19 0x19a258fc5190c7a)) (q (w 0x1942590c435086e 0x105c2518b238c46 0x6242a04b258826 0x9fc22f85fe964f) (w 0x2cae24b8b049653 0x1c02592c4151649 0x9ec2ff4b2d9136 0x2cc63c485fc965f))) (q (q (w 0x34a599c499108d 0x2cde23d8b358146 0x182259cc4670c1d 0xf8259dc611086e) (w 0xec423385910716 0x16760f7859c967b 0x1cc59fc43507c5 0x14ba5a0c1210972)) (q (w 0xf142594b438a1e 0x2d1e1c58abc968b 0x223a5a4c4970969 0xadc1714b4b8246) (w 0x15945728560969b 0x11f41f54ae58c4e 0x2d4627a8826969f 0xb925a9c6370841)))) (q (q (q (w 0x13cc2514b5586a2 0x2d66279881e96af 0x2a3602080431519 0x2d6e3b586870589) (w 0x75255acab51095 0x8bc0dc4b5d8d7a 0x15d60e0857496bf 0xf8a5b0c30b06c1)) (q (w 0x11ac52f4b6380f6 0x206c1694a5f87ea 0x12d41e08a3a96cb 0xacc1644a3b8972) (w 0xa1c4294b67835e 0x10f402183c890a7 0x6e25b4c3e107d6 0x1584116802b8056))) (q (q (w 0x15cc12381d096d7 0x152c3b04b6d8ade 0x119423883fa96df 0x2dce439891a96e3) (w 0x1ffc087881b05a1 0xbbc10b4b758ffa 0x2dde32a8651046a 0x29d2398c731057d)) (q (w 0x17242b34a75892e 0x2dbe2c48b6e96f3 0x69a424c4f11091 0x19dc35a811910b2) (w 0x17ba42cc6d30da2 0x260a5bdc25b088a 0xd0c42f49838c4a 0x137c18888cc90bf)))))) (q (q (q (q (q (w 0x28be5178138919b 0xbdc0ee80df0255 0x78c4c040df85be 0x2606030813e85ef) (w 0xdd25bec5dd1235 0x137c29a4b7f8312 0x2e0e2ee88e49703 0x261a18dc31b16cd)) (q (w 0x2a644db88fb0fde 0x15f421e83c2930f 0x2ce23b0c761136f 0xad416f4a998bc6) (w 0x21de17c88769673 0x2e1621182370b99 0x4ba5c3c18506e9 0x10d42a14b898bca))) (q (q (w 0x2e361a8891a9717 0x192a5c7c22b0b99 0xd3c1724b918f56 0x2cce08e8b329727) (w 0x26aa5cac5c10cb1 0x120c2a049ab89ee 0xcbc2814b97830e 0x2e6e31786669733)) (q (w 0x292a393c4eb0e4d 0x9d45184a4b8436 0x1ef404387b09463 0x1ef403a800c973b) (w 0x2e860d48a44973f 0xb0245cc5471171 0x7ca5d1c2a70d0e 0x72451e82490c3e)))) (q (q (q (w 0x2114362424993ea 0xe0230fc19b054e 0x155400a83cd0812 0x7d45d1876b0aae) (w 0x15cc369870f0c3e 0xa9c12485470392 0x123c39242498336 0x1c241c0448f8c6a)) (q (w 0x18d6204861f8e52 0x92431a848f13fd 0x15541e68409043e 0x25c45d1876b0aae) (w 0x15cc0fa803103e6 0xb020f9c5470392 0xa6430844098346 0x106c32c448f8b82))) (q (q (w 0x1ffc3fe8b648aaf 0x123408184aa8c6b 0x2be41604725873e 0x116c2d288c092e3) (w 0x27fe1cf856e93eb 0x43c09d4a3d8a8e 0x2d9631b862c95f3 0x2e8e2e083310cb1)) (q (w 0x12a25d2c51d172d 0x60c2a14ba78206 0x2eae23e84f51753 0x154a5d6c39f0955) (w 0x2ebe30c837b0b4e 0x16025d8c4970975 0x137c3db4bb38bd6 0x22d645a8936976b))))) (q (q (q (q (w 0x14f24b2c9650b05 0x147425d4b8b9716 0x11dc27c853e976f 0x8ec12385fe9773) (w 0x2ef63b2872a9777 0x2efe01f80430971 0x2d8a4b4c3b712d1 0x144c2544b63871a)) (q (w 0x171c3284bc18212 0x42409e4bc38f26 0x14cc200852e978b 0x2f262658524978f) (w 0x74a5e5c4490d51 0x1d2a5e6c6770d7e 0xcc0bb46cf8d9e 0xe8c2b9403382ea))) (q (q (w 0x25bc13986a882eb 0xe8e40782e284e7 0x1d2e3e7819b0f75 0x2f3e11882250c15) (w 0x2f460d386770d6d 0x74636886bd03a1 0xfca35ec45b0bfd 0x25d44bc4bd38cf2)) (q (w 0x2f560bf837292f3 0x21e4169861b0ae1 0x126409284b497af 0x106620c855697b3) (w 0x246a2abc19b0581 0x7c1014b899712 0x48c1704bdb8412 0x1d242714bdd8c56)))) (q (q (q (w 0x2740644bdf8d32 0xcda5f0c07713d6 0x1ca25f1c211042a 0x22fa5f2c50d0a12) (w 0x22fe172879503ae 0x1f825f3c8730cd5 0xd0c4e5484f909e 0x1db61c6876c97d3)) (q (w 0xb425f5c1c11329 0x15f25f6c2a7021e 0x66c0fc4bef8b0a 0x15f4027857a97e3) (w 0x1ca438683ac97e7 0x2fd609182e28e1b 0xb3a5fbc0d90285 0x7244064bf98392))) (q (q (w 0x2fee2d686a8901b 0x2a9e16f8aa705c1 0xaf25fec39f079d 0x66c15381f9112a) (w 0x3006087863497ff 0x2442601c06103ed 0x24462c182e70732 0x30162b1802b0ac1)) (q (w 0x12a237cc48d0df1 0x48c0a141138226 0xa406d800c980f 0x30262488b5681b7) (w 0x13cc605c49115a9 0xbec18386d4981b 0xaa415589e6981f 0x304e18786a89823))))))))) (q (q (q (q (q (q (q (q (w 0x1b424bfc39f12fd 0x1a0260ac1a50d6a 0x48c1724c17822e 0x2c2e0278b0a9833) (w 0x25fe3fe887912fd 0x2eb260dc5d70d51 0x19dc35f4c1d8ffa 0x1f8c30c89fe8d7f)) (q (w 0x154c48283ce983f 0x1a2634483668aa7 0x16a62d485a70d51 0xd94482c9131789) (w 0x308622986009227 0xaf2611c06b0285 0x24d44644c258336 0x309e02483c4926b))) (q (q (w 0xaf2614c1930acd 0x9b40fc4c2b8552 0x101c29a4c2d832e 0x14d2617c45107ae) (w 0x2926228837b1492 0x238a618c06707ad 0xb02619c6d1038e 0x13544f74c359036)) (q (w 0x192261bc52f0a66 0xd7a61cc6330606 0x83c35d435f84ea 0xf642b441d383a6) (w 0x120c30643d987ba 0x30f630985709877 0x1d72042c08501a1 0x34628781171036)))) (q (q (q (w 0x14aa61fc44707c5 0x43409d4c4188b6 0x1840fc4c4380aa 0x6ee19481ba988b) (w 0x1802623c6330c91 0xc241624c4984fe 0xe6c1f94c4b8336 0xc1c0cf82c4989b)) (q (w 0x314615686d2989f 0xb82629cb5d0da1 0xd3c10b4c5586a2 0x31661708c578696) (w 0x17da62dc58b14ad 0x1b4262ec4290862 0x91c2fd426384c6 0x27422fdc26503ee))) (q (q (w 0x215a62fc5850bba 0x9bc1314c6182fa 0x16e42c8856884c7 0x30ae1818c2a84df) (w 0x318e19f83450da1 0xe7c1f986c103a9 0x185c32341d58736 0x159c0118b5e8d83)) (q (w 0x31961a889e896bf 0x319e0ca83130589 0x2fbe2a585dd17dd 0x35a634c3510ccd) (w 0x228206bc1450222 0x16142b04c6b8bd6 0x31be2e381b898db 0x1802636c54b18d9))))) (q (q (q (q (w 0xd1c3544c7184f6 0x31d619287ee98e7 0xdc41bb828f0fdd 0x1fbc429837498ef) (w 0xdc41a5885298f3 0x214c4ef434b86ee 0x277e1a5831f025e 0x22fc10b82b501bd)) (q (w 0xd601a8b6c81bf 0xaf245fc30b0c9d 0xc1c3694b6d8c2e 0x2db43254c7b85f6) (w 0x31fe2f288a898fb 0x19a2640c3a10955 0xcac63c4c838ba6 0x85a18ecc77063a))) (q (q (w 0x4e263bc2890526 0x4546404c798212 0x32160d788f09903 0xdbc143828f01bd) (w 0x10f433140df86a2 0x1492643c3c90876 0x32264f4891b0882 0xf92645c8a90ca9)) (q (w 0x18c437b4c8d882e 0x11f42cb860e8def 0x3246097836e991f 0x16342ee82930c11) (w 0x32562eb85fe9927 0xa742cb8b69191d 0x1654429820a96d3 0x6fa18dc1af0636)))) (q (q (q (w 0x323e10082090b26 0x80a64bc46b0a7d 0xf3a5edcbdb037e 0x5435f4c998802) (w 0x262414389748d7f 0x26dc2bf434b8696 0x326e1ab8b76936f 0x15f264ec8ff0bfd)) (q (w 0x11e41fd45e18bc2 0x13e41fd446d88da 0x2b4227cc51f0a32 0x43c09c4ab99572) (w 0x327e241854295a3 0x85a650c0410019 0x9fc4e94ca38cea 0x2d9c4d48ca293a7))) (q (q (w 0x81c105824b1152 0x23e647c893a96cf 0x2d9a651c7070f1d 0x20c451e4b67835e) (w 0x11341d287a09063 0x7342b84ca58a1a 0x16ac5fd4ca78bae 0x180421685f897f7)) (q (w 0x17e62c087da885b 0xd2a36ec6dd0279 0xe1c2b4434b8306 0x17944724ca98b76) (w 0xfea655c9750656 0x10cc1e44cad876a 0xfca657c3e707d6 0xe845e94cb19562)))))) (q (q (q (q (q (w 0x14d441d83669967 0x32d648181389077 0x32418c8310fc5 0x291c2d94cb792f6) (w 0x116c49e87e28b67 0x291e2308534927b 0x318a65cca990791 0x11dc2a14cbb91c6)) (q (w 0x32fe2398610997b 0xd82660c51907f5 0x46c1714a0b9416 0xc760c1831c9987) (w 0x33160bd897506ed 0x2f4e1d483a517a5 0xd9a346c6b30d19 0x13dc1fd46b384ea))) (q (q (w 0x10dc1fd44f789d2 0x1f544c787ca998f 0x332e08b87c49993 0x3192666c5e91141) (w 0xcec4634ccf8a0e 0x37e31b80de918f 0x14ca668c69b0271 0x12a247fc5f711fe)) (q (w 0x93443448bb9176 0x2bbe57787ee90d3 0xcbc4134cd38cce 0x335e4c785cc99ab) (w 0x18dc332844113d1 0x1af63c486bc99b3 0x2a9e16f8855154d 0x1d0a66dc25505c9)))) (q (q (q (w 0x21dc395474398ce 0x9542f74877858a 0x33762e087ee84ab 0x6e266fc9030275) (w 0x33744254ce1845a 0x177c3074cdd96fa 0x18ec1fd810111ae 0xe1c0158aed0c72)) (q (w 0x152c2dc85610ac6 0x132c1fd402b8b0e 0x212c413841f15db 0x246c66c85eb025e) (w 0x31bc2b24ce393d2 0x6dc2b24c6f8ac2 0x119c308438f871e 0x18e446b838707f6))) (q (q (w 0x214c1044ce58ac2 0x52c3108ce499cf 0x246a672c5b91346 0x25c4d74ce98bd6) (w 0xecc2c049af82be 0xcb43f78ce899d7 0x66c3ec4ce9825e 0x33962c88ce499db)) (q (w 0x2325d0cba118ad 0x75c5ed4cef807e 0x33c648182c497b7 0x324a0a5c14b11ad) (w 0xe1c45b4c938b82 0x33ce2e08216916f 0x188431d8a630cb2 0x162c3e54cf58caa))))) (q (q (q (q (w 0x1704113860899ef 0x33ee2f28b7299f3 0x2b1267ec323066a 0x2bb43334cff8ed2) (w 0x16fc5b988730bc6 0x18dc42586550b82 0x301411285629a03 0x2a8e2c28aa2980b)) (q (w 0x246a681c7ff1039 0x19c4d04d058bde 0x342620b87929a0f 0xcda682ccd91a09) (w 0x34243284d0b85de 0x343622d8d069a13 0xbda63dc26918f5 0x2d7463142f78bd6))) (q (q (w 0x306a5aec343068a 0x330429e4c1b8baa 0x20f641e83669a1f 0x2832688c1950579) (w 0x14845d84025804a 0x2ec62c88ca8941b 0x2f0210fc21f0b69 0x123406b45b58916)) (q (w 0x2f060c188c281af 0x7520f9c19b03e5 0x6145f041d58742 0x2a460848a9097c3) (w 0x2be2654c32f1955 0x18ec6794af980ce 0xc8c655c6550cb2 0x33fe67f86e499e7)))) (q (q (q (w 0x7ce43c866f03e5 0x344e3298b8f06ed 0x15ca68ac9ed0f79 0x31fc5b943898712) (w 0x212a52eca5d1a02 0x1bac34d4a139426 0x176e3c085da98ff 0x343a3c0c1990581)) (q (w 0x147c53d4d0f9716 0x1f2c6648d0f09ee 0x186c48744f78faa 0x2fba53dc10f1572) (w 0x1b5255ccb7d04a2 0x194a664c27504d2 0x177443985c119f2 0x2a8a67cc63716fa))) (q (q (w 0x21ca5b5c54b16d6 0x85a649cb7d1926 0xeb2504c8a91412 0x42440b43ad8e2a) (w 0xbec10f4d0f98f2 0x1d7c162872b185e 0x98443687650e3e 0x295434e86a10d4a)) (q (w 0x1cae033819b027e 0x66c436876510ed 0x345e34e8c7890ef 0x1f542798d1990ee) (w 0x1f043de87d90e56 0x17c43218cf919ee 0x1eda395c7c50f6a 0x223417c83091556))))))) (q (q (q (q (q (q (w 0x1ef43ec87dd0f82 0x40c40b81389557 0x1fcc09c4817891a 0xb140d187308fe7) (w 0x21b45de4c4f989e 0x1cae3958aaa977b 0x116c555c50f1a0d 0xc245a887b69a37)) (q (w 0x18e43c94b5185f2 0x22640138c6e9a3b 0x124c1fd4d1f8716 0x2b7410b867b1a43) (w 0x1584118863705ee 0x161c45b838b1132 0x161467c42f78a96 0x2eec25f81d499f3))) (q (q (w 0x253c4648c2f1a0e 0x1f7413d88f308b6 0x1c7c3c4875f19f2 0x19c09f86a10d4a) (w 0xbde3e282f70f96 0x33e62a585871a3d 0x16142dc8b6b10b9 0x1c145a8836696d7)) (q (w 0x1f7413d8d150d46 0x13cc67c87cb16d6 0x1ef439582f70faa 0x14ca17bc7b50f82) (w 0x8ec10f472b993a 0xb044958c2f0552 0x2ef4337871f0ebe 0x1a7435086a510da)))) (q (q (q (w 0x66c033813f14aa 0x2d461a88cd8843f 0x14cc5b5c7e90271 0x32762878109185f) (w 0x33d267ccce9104d 0xb1429782f909a6 0x1a74352886d0ebe 0x66c2878cf718f2)) (q (w 0x87e3ee8643043e 0x182439383910161 0x16142dc8561180a 0x1f62015c54b0056) (w 0x1f043ee802b043e 0x30d2015c7bd0f6a 0x1a7434d886d0ffa 0x1f640cd81090272))) (q (q (w 0x315c37d40b18a1e 0x15841188963043f 0x161c1c5889918de 0x2c42a58d0d0f96) (w 0x1ed43de87c1094a 0x1f1c3e2802b0a1e 0x9c1ca402b85ee 0x13cc67c87c68df7)) (q (w 0xae17b802b0faa 0xbde31b8791103d 0x1e461b08c7b06c9 0x30162a585871131) (w 0x21a61b8886906ed 0x4e4352875f1685 0x31be2698c358212 0xf941028385171d))))) (q (q (q (q (w 0x2dbc0c980870b1e 0xe6416087b10f96 0x206c223846108b6 0x1f742878aa10ff2) (w 0x1d7c31b8c930cae 0x4e434d86a50ffa 0xac0ef8c6f0212 0xa16275828496df)) (q (w 0x2e3e15f861d1a1d 0x2e3a126c24d042d 0x2dbe5b782f90a1e 0x31be37386a318f1) (w 0x1f143e087d516de 0x18e450e83fa96df 0x21b45c74c7b8c46 0x1d825c7c1390d3a))) (q (q (w 0x141c5c7476183be 0x28bc19d86370cce 0x1f1c084888105f2 0x37a5b7cb6f0f82) (w 0x152c3b040df894a 0x339c5ed808700da 0xc7c097836d031e 0x277c06f832f065a)) (q (w 0x2aca06fc4a503be 0x64c2ac85a70b6a 0xf343d8829b0402 0x4dc029806300be) (w 0xe6c35287650ffa 0x1e843af87550ea6 0x1f2c3ec845b0a66 0x16342c785890fba)))) (q (q (q (w 0x1f54287810901be 0x13cc67c40df83be 0xac5b787c501be 0xbf418686d28057) (w 0x122c5d7872881bf 0x1ed21e6c4a90f36 0x11fc1f5402b8056 0x125457480fa88ff)) (q (w 0x15662798abf0c46 0x1d722d3c0e70019 0x1f1c63c869b0ffe 0xd9a3aec02b054e) (w 0x1d8618382c50436 0xcec09c880117d9 0x1d7467c828519b2 0xae3e0802b021e))) (q (q (w 0x23223aec33b19c5 0x1aa2400c1390fd2 0xac3da4b6f87fa 0x2ebe1c883fa8057) (w 0xf5c1ea837b1965 0x15c1d087f486f7 0x21a60c188689927 0x2162649c10d1925)) (q (w 0x21a242cc19b032a 0xde44744869865e 0x216615388589967 0x29b2671c33b1039) (w 0x33f42814ce7854e 0x33d62698b428a07 0x149268ac9b50279 0x23fa68fc3f507ee)))))) (q (q (q (q (q (w 0x12a2691c5070ba6 0x12340894d258916 0x349e26e86a88227 0x20f622d827b1079) (w 0xefc2c1844500a1 0x34ae58787c49a53 0x331a696c0b50191 0x11dc1fd4d2f8826)) (q (w 0x150c5c587271a63 0x2d5a699c4f310ae 0x22541624397872e 0x34d61538c24912b) (w 0x34de376886d0aad 0xbe418487e50ca9 0x66c67f8c248fcb 0x2d4c40f87d90b46))) (q (q (w 0x3224275879299ff 0x18dc63283511a3e 0x13ac24984a29a73 0x34f60e486349a77) (w 0x34da69fcc7f0271 0x5c0d34d37854e 0x2dd434d8c78802f 0x208a6a0c50f0686)) (q (w 0x31e4687869d10da 0x33766748cdc9a1f 0x178c45084350c19 0x2ddc2e08227050a) (w 0x33a6680863710e6 0x350e09c8903161d 0x4e26a2c29d06dd 0xa9c08786e18dc2)))) (q (q (q (w 0x35260848b8e9a8f 0x20de22e897f106d 0x34f26a5c62b05bd 0x305c3e24d3d822e) (w 0x1f6430e8830982f 0x13ac2e98b5319fe 0x2f8c6748c891236 0x12943de8c1719fa)) (q (w 0x1f1c3f282bb0a4e 0x20c63ed850f0c6e 0xb2260bc10f11cd 0x1ff40684c898352) (w 0x2b443da40d18ffe 0x1f14068869b10b6 0x29763e387c114ba 0x33a63d880630f95))) (q (q (w 0x2e2619687ef1711 0x183267fc4930c59 0x1fd26a6c5c1044e 0x10d46a64d4f873e) (w 0x84410983589a9b 0x35462e283fa86b3 0x354e31680dd0571 0x1dac6aac6870aad)) (q (w 0x355e153819b158a 0x356609e89030aad 0x356e34d87fd1035 0x3092430c23b10c1) (w 0x1e661538d570f32 0xc24678ccf1027d 0x2ba62808ae89abb 0xe226afc63519a1))))) (q (q (q (q (w 0xe2648782d30c32 0x34ca487ca7b0c3a 0x13cc43b4a7b8312 0x358e220860c9ac3) (w 0x178c5b98d4d1141 0x359628c8ade9a9b 0x1f2c6b3c0671789 0x35ae0e489c69ad3)) (q (w 0x35b63ff880d0fb5 0x13cc5d18cfb1411 0x32ae0978caa99f7 0x323a6b7c35315c1) (w 0x21c42cb896319de 0x278462b8bdb03ae 0xe5a438c211053a 0x2ada1cbc4f315aa))) (q (q (w 0x43c4874ab7873e 0x2f6e0c48542921f 0x17142798cc1162d 0xe7c4874cc196b2) (w 0x1ac6964cef8392 0x6245c5406b801a 0x35be2f68d6e9a5b 0x13cc5ed8cc11a11)) (q (w 0xcec6414cc18c6e 0x14e26b9c9531ae3 0x36407d4d7588ca 0x2ade55b87ca9aef) (w 0x34826bcccef0f95 0x35ee55f8d759aea 0xca464485cd1339 0x173627987930c4a)))) (q (q (q (w 0x2fb2238c4710a71 0xa2c03548339066 0x2b54097802501ca 0x34ec32a8bc315d2) (w 0x12141fd86390926 0x6246968543164a 0x1a6c5e2402589e6 0x247457c4ae996ea)) (q (w 0x2f0e0cd8d5c923b 0x1cb2644c62316ad 0x156c6444d7d84f2 0x156e279899d0caa) (w 0x2ebc6a88b2316ad 0x18457b4b2389e6 0x2f8c6824c8984fa 0x209c17b81631a16))) (q (q (w 0x2e8c504416389e6 0x2e8e26e85349413 0xb1c4ed4d0b88a2 0x3460688752858f) (w 0x3362356c6ad0ca9 0x115c5d149db99c6 0x1b3e36784e49747 0x2ac2671c19b0589)) (q (w 0xe944124d7f80ba 0x9b41b348258baa 0x135c4f74d81861a 0xf326c1c5330a5e) (w 0x16541f543cd8736 0x73a6c2c38b0112 0x28f44e386cd048e 0xf3c00a8382938f)))))))) (q (q (q (q (q (q (q (w 0x189c45b4a3d87aa 0x16541c583e49b0f 0x2d9e2ca8b669b13 0x362e1948ba11a89) (w 0x363620b84130ac1 0x10cc1fd8d871439 0x2246c28d3b07ce 0xe7c4744a1d8716)) (q (w 0x32ce1cf8cb291d3 0x3cc68481630a85 0xf820b1c4f30c6e 0x29c26c3c3eb0086) (w 0x29c6315812f06d2 0x33062798d2d1981 0x1ab26c7c4590bed 0x277c0148ad514e2))) (q (q (w 0x29c618483608053 0x31125d3c48d174d 0xf342564c4584fa 0xa9c6aa8776879b) (w 0x1ef43ed87c11ad6 0x155a6c8c7cb0fb2 0x1a1c3fe87e30c3a 0x2b14287876b0ec6)) (q (w 0x1ef43ed87c10336 0x155e2d187d50fb2 0x207c3b1cb510509 0x36443e387c50aae) (w 0x18dc3cc45578f96 0x1f046b587770d0e 0x1f2c3ec87bd0fb6 0x20c64188d008f33)))) (q (q (q (w 0x1f94418883d0fb9 0x143c3de835b0c6e 0x1f543e587c10f8a 0x2bda2abc5570f32) (w 0x66c6b0827900ca 0x1ef43e387d90f62 0x1ed453d8d33030e 0x1ed466081628f33)) (q (w 0x35a20b1c5570f32 0x1ef43ec8d610d3a 0x1f043e581630aae 0x181415d8a5c82c7) (w 0x227a2abc1630faa 0x3cc3da80670a1e 0x1f543de87dd08b6 0x1f6c0b18557073e))) (q (q (w 0x141c55b45578f96 0x2dcc4f485d30212 0x35e43e2882f10e6 0x1f6c2a380f30f6a) (w 0x155c27987d90f7a 0x34455040f382c6 0x31c42a881f881a3 0x19bc22d827b13ca)) (q (w 0x19c20b1c7890e3e 0x68c1be809300b6 0x155e21e85ee8aa3 0x298c2bd88cb042d) (w 0x1994310863d0c7e 0x18161a885dd14fe 0x223a338c4d3168d 0x14745a547998a3a))))) (q (q (q (q (w 0x177e2ef89d08fcb 0x30ca417c5110a61 0x168c53b48318386 0x274620780989197) (w 0x244a4f2c4df13e9 0x237432649138686 0x17f665185fc91bb 0x124c26882f102c1)) (q (w 0x18e432a84e90c72 0xb9a178c4e90a7a 0xcb432c44e9809e 0x145c1784a5d8b82) (w 0x2ade28c8c6894c7 0x29ec0124af78c72 0x25664ef8958804b 0x194442b832d19ad))) (q (q (w 0xac27980f30caa 0x3542079c9df12b2 0x3cc27986511716 0x32aa079c63715ee) (w 0x215e2798d8b10e2 0xca44ce855f0d59 0x1db22afc4f3148a 0x35ec2ac84650876)) (q (w 0x353a232c3f509e6 0x1f6c23287cb00c6 0x2bdc2af802b1646 0x125440944658f6a) (w 0x13cc42b802901f6 0xa468c87bc8053 0x60c27984a50f82 0x42466784650fb2)))) (q (q (q (w 0x3cc0c587b10f6a 0x18ec429836e8053 0x21940dd83291742 0x42466784650052) (w 0x62c27987b50f62 0x215416f402981e6 0x315c1b7814b0546 0x291415883290366)) (q (w 0x13cc0dd40f393c2 0x294c53740f381e6 0xcb40f58c09133a 0x49462c82e30422) (w 0x52e15b800b0012 0x1f440e08b931955 0x4d462281f501fa 0x18443b869d0d8a))) (q (q (w 0x1f3c3a584f30377 0x1efc3d987bb0f5e 0x278407980290296 0x119660680fa8297) (w 0x1ebc3e7874b0375 0x11943df87b30f76 0x27840a584f310d2 0x7e2079c0f30052)) (q (w 0x66c033892b0476 0x131c28d8b228297 0x2bdc3e98491181a 0x3ce01480f30377) (w 0x1f4a0ddc0290375 0x10642e640298052 0xfea11dc3291b16 0xb8428d83690832)))))) (q (q (q (q (q (w 0x119415b812517b2 0x302411d834b13be 0x3cc57b81bb0052 0x3ce21e860c8053) (w 0x13cc0ddcb8b07f5 0xa40c48af7131e 0x8ec01280288477 0xa628d8af0804b)) (q (w 0x15a211dc0070251 0x15ea1a5c38b0b2a 0x34a20cc5e9077a 0x195a232c4810532) (w 0x13c5f745598c6e 0x13c4251455f98be 0xc5468845cd975e 0x99c134896e8d5b))) (q (q (w 0x1b543bd85b684cf 0x1d2e22b89f28b6f 0x1dee28784df1189 0x9e4032865f03f1) (w 0x1ebe15a88d68cbf 0x1ece319863117f5 0x12b23ddcc1b0bed 0x1efe3fe895313f2)) (q (w 0x29ac5d684c5138d 0x10ac3b287fd10f2 0x4f4437869d0d36 0x13161cf85470fea) (w 0x1f3e0c1897506e1 0x15a23e8c0d90255 0xafc0c986171196 0x20ca429c30b058a)))) (q (q (q (w 0x208c5d64833854e 0x1a7434d886d0ffa 0x1a1c15f48238272 0xe7c22d87a090ab) (w 0x21962038c9890af 0x17d62d285f51479 0x48c5a58a93096d 0x18dc4d148698922)) (q (w 0x21de22d8b8090e3 0x178c465c3c50975 0x256633386690c46 0x26324c7c4330789) (w 0x14742a0498d89e2 0x277e1cd84ac9347 0x17da4f0c3170ea1 0x135451349f38482))) (q (q (w 0x236e46d878e93f3 0x1022513c27b14a9 0x68c43687651292 0x1b7c0f986e49293) (w 0x4a425a41f3854e 0x145c273853c947b 0x29ee13f8366948b 0x28f421e83510cd1)) (q (w 0x2d9251ec51d078a 0x18941704a938562 0x2db2578c35118d2 0x2bde17a8315033e) (w 0x2db622685091961 0x1682112c2251365 0x15ee2c1857b03be 0x2c122d0c51b1609))))) (q (q (q (q (w 0x185425549b38a2e 0x2e4e31e8cfe8957 0x105c0dc801f07c9 0xf9645285610462) (w 0xac44e4804b133d 0x69434680689393 0x27ea000c0030002 0xc44001c64f1052)) (q (w 0x21b44028c7c80d3 0x2e8636181f88d1b 0x11445ecc4db0a69 0x31c60338d149867) (w 0x247a2efc3bd0bbd 0xa9c48e491f8392 0x31f63468754923b 0x22ce0878cdf1165))) (q (q (w 0x215a145c28b12e9 0x12ac3234c998a1e 0x25c62a389708c8f 0x328e28684490f41) (w 0x24da63fcc7f0279 0x1a1c3d382bd0c2e 0x1694562876b0ed2 0x16943d588be857b)) (q (w 0x32c61a48bcc926f 0x14a259fcb3f0971 0x1b0c495452980ce 0x13c465e46c380ce) (w 0x333e18b82c49983 0x335e18c85ad0c9d 0x25c21ffc3ff0705 0x145c5a449718336)))) (q (q (q (w 0x22e40e4887a99ff 0xdf40f9487b8a8e 0x7ce1538c2510f6 0x21ee01380dd0019) (w 0x32fa680c2a71081 0x164c3084cbf8b86 0xfe42824d118b76 0x96c05c4d1587ea)) (q (w 0x285650a83aa84b7 0x327a4b3c9670cc9 0x1c07d4c9f830e 0x353e22f86dc9a33) (w 0x14c26b0c28f037d 0x22bc2954d6988c2 0x239c23089b4915f 0x35ae4ba8372936b))) (q (q (w 0xdba6bdc2ad1061 0x277466247af8f5e 0x9f460149dd82f6 0x331613886009807) (w 0xa2e4c4828b1335 0x18b24c4c4731505 0x36406e84b5099e 0x31b2267c54b0922)) (q (w 0x31b65d78a838b76 0xf126c5cb6b0a69 0x96a1e2ca751656 0x15c471425b888a) (w 0x157c1e14b2b80be 0x20443fd4d9198be 0x365621b84331b27 0x33626cbcc1b0add))))))) (q (q (q (q (q (q (w 0xb6c25d4d9995de 0x26e425c42db8c56 0x1fe03f8a8e9b37 0x22826cec2a117a9) (w 0x177a6cfc5e30a46 0xc41d745df8b0a 0x2aa1d7c3cf07ae 0x358410340ab8466)) (q (w 0xf0425b43d78412 0xadc09282e29ac3 0x30ee1508c3a9b43 0x34a6d1c50b0d51) (w 0x4fa6d2c1850542 0x2c68c4da78d46 0x128c06d84d09a33 0x28ce31e8a3281b7))) (q (q (w 0xd941b383451825 0x9644504c1385fe 0x96631b866716ee 0x2e25bbc4490bb1) (w 0x2014526425784ae 0x17dc3c28a4d8eca 0x18fc63b4da98b4a 0x93263bc60f0cc6)) (q (w 0x2a02126c2ef044e 0xbbe57a84b707ba 0xe02540cb5f0849 0x186401a4b5f802a) (w 0x21e43fe84ad094e 0xf0c21d8892806b 0x3fc0828cba8787 0x3fc08288e29127)))) (q (q (q (w 0xd1419f8684820b 0x79c0db800c9b57 0x36be1ca800c9b5b 0x36ba6d6c1e71b5a) (w 0x15f20dbc00d036e 0x36b6074854b1b5a 0x18b40d9849f0ac9 0x134173865d10e6)) (q (w 0x152c0db81e70afe 0x19766d680e90562 0xac44bd812b05c5 0x3bc6618cb69b5b) (w 0x3a46d640ef8562 0x3be32e857901de 0x3be07783c11115 0x2de22bcc4fd0cad))) (q (q (w 0x21cc16f46578366 0x3e400681e70562 0x152c1c8865701d2 0x315c47d88a28caf) (w 0x17a45c983fa8cbb 0x79c2c186570562 0x32077c0ef0a96 0x3be07480ef01f2)) (q (w 0x346232bcbaf0ac1 0x228e31584a309fe 0xefe0f383bf15cd 0x124c25184ed1a31) (w 0x2e4e078800c96f3 0xad44354cc381ca 0x36be13c89469b5b 0x36c61c2847307d5))))) (q (q (q (q (w 0x193c11e84030d51 0x2b3451b836706c2 0xa60c580288807 0x28de51f8c4311c5) (w 0x2f2a566c18115b5 0x2f1c297853309aa 0x184c57f866a95b7 0x15144ca4aff8c5e)) (q (w 0x265627883fa8a8b 0x8844e84bcb89ce 0xbc628c82f08443 0x11c24e8c21317c1) (w 0x6244d1447189e2 0x2ade31e8ab69347 0x26224d9c4971365 0x148c6ca49898b22))) (q (q (w 0xd3e1a7865c97c3 0x328a32ec5231b25 0xb1c32c4c438736 0x19660878d5e858f) (w 0x353a3bdc3110ef5 0x21b46714ca380c6 0x99e133827299c7 0xda139ca3d078d)) (q (w 0xe1c54143c788fa 0x2a0e31e8d64947b 0x2ce24eac87313a9 0x13ec4694b3990e6) (w 0x234e53f803689f7 0x188446a824b0af9 0x18c425f864a8497 0x2c09288ca9a9f)))) (q (q (q (w 0x357e18b82be9197 0x17da6b2c51d1609 0xc8c57545b78b6e 0xf541ff83d28647) (w 0xffe5f0854087a7 0x2ba61a1806715d1 0x2afa1e9c71107a5 0xa8a388c49309ce)) (q (w 0xdc411389671306 0x1582113c35106ea 0x2b9a151c387191a 0xac417143718732) (w 0xcb61968ab492cf 0x4fa3f5c0670fd5 0x23f24c1c1391afe 0x23f6136830f0b62))) (q (q (w 0x14241f989ef17b1 0x174255acc370a1a 0x251a11bc2370846 0x7142b8442384fe) (w 0x10bc29845d78bae 0x16944fc89ee95cf 0x293e1cd8a4e95d7 0xb425ecc10f1229)) (q (w 0x248e3ff87fd1246 0x226251bca3717c9 0x7e3138ae5003e 0x20ea4f2c31113c9) (w 0x22b241dc31109be 0x227a456c7550c2a 0x326261bc4490736 0x16143024c8d8212)))))) (q (q (q (q (q (w 0x85c46a867a9aff 0x364e08484ac91ab 0x89e18e828b044d 0x7b2145c5ad1989) (w 0xfe4519431d8082 0x10fe21f8c269467 0x1f024c8c51f1321 0x147c64b4987930e)) (q (w 0x325e28c8b16984f 0x234a47dc8fb0f81 0x2da2469c47d0b16 0xca43e04b6988fa) (w 0x23b620388ec8653 0x16864d985a107f5 0x26ce2a58585153d 0xf3254fc63d0ccd))) (q (q (w 0x34021e6c7650ffa 0x26c0664cc58686 0x28162918a048137 0x3582680cd610019) (w 0xabc6bd4d618242 0x36562908a329af7 0x333a6d9c0f50b4d 0x9440f64db58336)) (q (w 0xa9c65a8d5e9b6f 0x14840a788629b73 0x60c580414f8c7a 0x2d262908b489603) (w 0x1f026ddc3b507c1 0xaac37c40f981f2 0x13c02083e28df3 0x36fe28e89d49b7b)))) (q (q (q (w 0x17423d7c7af154d 0x124442445d1883e 0x32fe14b8cbe954f 0xb926e0c5911585) (w 0x26e26e1c041007e 0x25ae092896b19fe 0x1f02139c2730965 0x5343e040f781ee)) (q (w 0x371628583f2829b 0x14ba2fec5fd06cd 0x185c4904c7d98fa 0x9ec4fd88d90dfe) (w 0x29de30b8a769243 0x12b26e3c519153d 0x1a844f648d191a2 0xef432e416382c6))) (q (q (w 0x142440443bd8bd2 0x29dc15f465d8c62 0x89e0c1822693db 0x1b0a539c27b14e5) (w 0x1dc468046c38382 0x260e4c18ab494ef 0x1f02196c3510659 0xe45ae403b8076)) (q (w 0x340626f806896bb 0x16943b288051169 0x2236184888c916b 0x24c2441c88311c9) (w 0x34926e4c1350d46 0x201447c4d258a12 0x1e0a47cc5a50eca 0x2aca1e6c785079a))))) (q (q (q (q (w 0x1c1451a49df93be 0xc3c34e86a3100a 0x4641d084ac861f 0x135431888ae8233) (w 0x160469783e8915f 0x4840064a3587ce 0xb446bd82d49567 0x2b862f48ae09a5f)) (q (w 0x21526e5cab31475 0x355242ac30b054e 0x47451d4d55854e 0x31d44aa4a3b9b96) (w 0x116c068495592ae 0xfc0258a3481a3 0x31d613d8946946b 0x2b1a6e5c9230d35))) (q (q (w 0x1022563c50909ae 0x102602f813f1206 0x240e1de828519f1 0xa9c08380671ab1) (w 0x291e3f48a469ab3 0x2ef46444dcd9302 0x19244438b0e9913 0x221e35181388c93)) (q (w 0x70469f4dcf8de2 0x12340b7867c9a7f 0x24740cc88590f36 0x70c5f687fd0da2) (w 0xa9c08787ff05a6 0x19f666f8d5e82df 0x5be15386ad02dd 0x32ba3cdc33b1065)))) (q (q (q (w 0x13ac06d491d871a 0xc9c3e040db8c72 0x25564aa87c0864f 0x1db211dc0090475) (w 0xfdc68e476d990e 0x6cc19282c887ef 0x347627583f6990f 0x228255ecbaf1579)) (q (w 0x1fee29187fb087a 0x2cd60bf82a11669 0x4ea4e2c9c50f81 0xec45a04dd180be) (w 0x324021898e9683 0x28621f80a1125e 0xd2064cd4f0805 0x18cc37c4035873e))) (q (q (w 0xf1e2c583c68df3 0x19922c5c1470d15 0x4fa345c5e5163a 0x44471492f9656) (w 0x126c086810317ca 0x1a0c09c813f113a 0x19fc498869d0eaa 0x1fb43e0401189be)) (q (w 0x115c2d588c0821b 0xfe429083c48fdb 0x1d7c514864e878b 0x4e434e86a5100a) (w 0x185c4204a29928a 0x268a1d3c309074e 0x484529484197c2 0xd840b58138963b)))))))))) (q (q (q (q (q (q (q (w 0x1aac0ad86a50e0e 0x6a43e04b2b8622 0xae615d82b88353 0x1f02164c2c90f81) (w 0xaec07d4325864a 0x3a607487c081f7 0xcda158c2b10f81 0xacc3e043378576)) (q (w 0xc8619087c08567 0x1f020d7c1af0f81 0xaec0dc41b38366 0x6f615d81bc8373) (w 0x1f020dfc2bb037d 0x23c43e043318662 0x22a645487c091e3 0x1f024ddc9bb0f81))) (q (q (w 0x26a43e049bd937a 0xce615d83389353 0x1f02415c82b0f81 0x24943e043338666) (w 0x2b9615d8ae4924b 0x2f8a445c88b0f81 0xc6c3e04be38576 0x2f9615d8c8e8637)) (q (w 0x1f02642cc850f81 0x33ec3e0438f871e 0xae15d802a991f 0x1f0267dc2bb1aa5) (w 0xb1c3e04b6796ce 0x282650487c0858f 0x35da645cc8b0f81 0xaec1f24d4f8576)))) (q (q (q (w 0x338615d8ce087cb 0x1f024e4c9c90f81 0x3bc3e04a939526 0xd3e1a787c081df) (w 0x1f02451c2bb1145 0xaec1eb41b7836e 0x2a0615d8a8087af 0x34625bcc2bb16f1)) (q (w 0x259c3e04d198576 0x7e15d801e92cf 0x1f0215dca430f81 0x321c3e049b39366) (w 0x7dc5f583d48f83 0x13b427f83fa9487 0x354e0338934990f 0x320ddc9ab0375))) (q (q (w 0x2f9a4d5c06f16c6 0xacc3164b638ba6 0x19fc37f4d778c7e 0x66c6444dd393f6) (w 0x2dc44b48a329913 0x25a628e8541159e 0x161c1f083bb036d 0x222a6eac0e90a96)) (q (w 0x375e1f083eb0086 0x303406c8b050019 0x37663cc851d0922 0x1da460d87a713f1) (w 0x1c3c5af8a410fe2 0x1c3e2a385a50da6 0x2d7e18a819f0579 0x18cc18185a50c91))))) (q (q (q (q (w 0x376e6a387d28c93 0x1eac32584d3168e 0x19243ec8b0f0d0e 0x19263e583030c66) (w 0x1b542038aeb0e1d 0x16945af8a410c9e 0x1754573856e8e1f 0x193c30987b3089a)) (q (w 0x1c3c3ec86710c96 0x73409d87cb0c92 0x1a8c3ad87ab05a6 0x1a1c3ff88790ed2) (w 0x2c3c36f86e50dce 0x19263e9856f854e 0x7242cbc5970f79 0x1f6c3248a590fba))) (q (q (w 0x14c1f583e3076e 0x1ffc3518107026a 0xc5c6af86df0dce 0x19263e987cb054e) (w 0x19c61f1803f12d9 0x3a407c800d0772 0x2c4420a87df0c92 0x281425087d30f96)) (q (w 0x1c3e3db86498fa6 0x1ece265841507f5 0xf9c1d884910946 0x29662488a169483) (w 0x189c0788ce10acd 0x18544664ae78946 0x21b440289ec95d7 0x338663c87d293db)))) (q (q (q (w 0x1a7431786670a3a 0x27b437f83610676 0x1eac32784df0faa 0x185c1848d5f0d0e) (w 0x25ae553896a8c2f 0x12442bb8c0b0019 0x26e425b496b92d6 0x16862d0812919fe)) (q (w 0xee441089b107f5 0x25ac24885a09363 0x33fc1fd45a1954e 0x168455380d91042) (w 0x3409089b08b43 0x168455380f101ca 0x139c52c83fa8b43 0x19ca2d0c5a109e2))) (q (q (w 0x6460a48218c36 0x20144f188f9145a 0x1484331496b8b4a 0xf6425949b18c7a) (w 0x2bd467f8bae87b3 0xffa553c4911812 0x280451143ff8a3a 0xb3a500c2130f62)) (q (w 0xb3e15382d302d6 0x14744d18415162d 0x16ec2c885609447 0xc244e54387870e) (w 0x6bc2b449cb854e 0xa341b74c098b2a 0x164408083ea851b 0x265e4e189969817)))))) (q (q (q (q (q (w 0x330a3d7cd450f5d 0x1fc1c583e3076a 0x24843ef49c381ca 0x1cbc490c7bd0fba) (w 0x30560c481428e5f 0x1eac34382e31a55 0x30543ea84df0c9e 0x1f1c3db87df062e)) (q (w 0x3b42d185c50e5e 0x13442d849d1502 0x270c1fd83c91b7a 0xfac1f185910b0e) (w 0x189c315838b1b0a 0x39403f84910926 0x1cbe20a8504893b 0x143c421c8431261))) (q (q (w 0x305626f89c3862e 0x34ae26f83171ba5 0x1f7c3ea8c150f6d 0x2dc424887d3088e) (w 0x1bfa60ac493093a 0x30524a0c9410d1a 0x10cc1fd4c1581da 0x186c2eb87309b7b)) (q (w 0xb1415f81950332 0x1cc61328c948baf 0x325618b84df0cfd 0x36f2693c4d71a4d) (w 0x165441c83e7082e 0x1fc24986270716 0x15e203fc49d01ca 0xfec142841715ce)))) (q (q (q (w 0x22822bcc4930c46 0x30542bc8437086a 0x216c03f849d0716 0x2dc450883fa80ff) (w 0x2afc1c5871109e2 0x3c4072800d00e6 0x11a4508449d80fe 0xf8c02480208af3)) (q (w 0x20e62c38b148043 0xf8c14284cb0e5d 0x4841dc8b410972 0x31c1044ae780e6) (w 0x13402784870286 0x36141f38d15082a 0x12740398595143a 0x2afc07880e5001a))) (q (q (w 0x31e1c5807f01da 0x1f543db89c30fbd 0x111c2698285090f 0x26bc17c884a9387) (w 0x168c35587890e62 0x14c4510875f0eb2 0x34543d8827d0a1e 0x1ef44e1842708d2)) (q (w 0x1f543ee87db0f6e 0x20e4269885b088e 0x127457387d300e6 0x2afc07880e5001a) (w 0x31c1c5807f01da 0x1ec40c280208e63 0x34ac3e3848708c2 0x1edc3de82850fbe))))) (q (q (q (q (w 0xf8c1da87d50fba 0x2b9c3e980c70e62 0x3940068073093a 0x3c4076838b10b6) (w 0x8603f8abf09a6 0x32063ca8f07d5 0x121c3e9473181ca 0xfec1f384eb0772)) (q (w 0x3b442d8cc300e6 0x2afc20a844709a6 0x1644063846708fa 0xe2c072807f01e2) (w 0x180c33140218042 0x1f1418b88b280e7 0xb8c3da87df0f6e 0x1cc1a5819303f6))) (q (q (w 0x12e43e980530042 0x3ec0458d4f01ba 0x132c27584cd003a 0x1054240846707f6) (w 0x841c583e707c2 0x34ec1fd40738b22 0x1fe59e838b1622 0x32fc013829d0371)) (q (w 0x31e2c88bb11312 0x15040c5801d0115 0x841c5816716d2 0x183a243c74508fa) (w 0x6e2062c541018a 0x180c4d844eb83fa 0x9c60583eb0ad2 0x180e2c8838b003a)))) (q (q (q (w 0x843018d4f0969 0x5ac09a46038922 0x1a8c0ad83a70e8b 0x31c37386a70f8e) (w 0x64c2698ccf0dc6 0xfac02985051762 0x168403f84cb0e5e 0x1f5418b838b0b22)) (q (w 0x180c3da87df0f6e 0x1fe01085a100fe 0x31e1fa8a3d0791 0x182c3d585a3117d) (w 0x6e466781fd0d0e 0x10f42438bcf0f8e 0xf241ed801d1a2a 0x134c2c8838b195e))) (q (q (w 0x64c3db807f00e6 0x21ec56941fd8fbe 0xecc1fd8493099a 0x1fc03980c703fa) (w 0x2f3c275860a818f 0x404013843d195e 0x34ec2dc82850056 0x1cc2c8838b018e)) (q (w 0x31e03f87d30042 0x10f40628c770115 0xf241ed801d1a2a 0x30141378caf02ce) (w 0x1644010838b018e 0x8468c807f00e6 0x125437d80fa80e7 0xe2c03984a30c4e))))))) (q (w 0xfea039c5910042 0x341c380751626 0x39c313849315ca 0x16441c584a301ea) (w 0x119c6dd407f80e6 0x13b42d3808b87f6 0x1644039807f09fe 0xc58716))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,178279083316243392578520743945),(1,37783101313557161721692201),(2,216055242866692),(8,309514329482546498868315660313),(11,10773348923201055662093),(13,15975186632399147565061),(15,574473397017020715467392753717),(16,15369576601),(18,139103321989303),(20,1013428127551463569),(21,1139537709519003701),(25,1288081174635429895),(26,1022627332297918447693813170216),(27,1085495069048963248),(29,8412152194057900466201),(52,37783101313557161721536541),(53,435807790236709231395010084996),(57,1085493417767829557),(63,1085493419043266613),(66,62871559003799853940744334),(69,72846340902928491451285639),(77,62870636581019528467644549),(80,569512871704852527901645709457),(85,918838238302544004),(88,8412152194607723388953),(98,1085493417767632949),(100,7708107968795214563182758626598972),(104,4169401057655868891191),(107,1932092072253431827),(109,1139532766213980294),(111,1819489987679600669),(116,1204276),(119,127008962437172),(121,8892393607403165769904),(123,1286196),(124,1089588),(125,702645114552483893),(130,218254736023556),(133,51509674068472335329081600336944316420),(134,104465886789684),(137,1540282755446136851),(140,12617996332615961337863),(150,117659959230615),(151,139101174472878),(165,89464237222577361268318233),(166,9335178533707510562868),(167,66499000721093323551645828),(174,130857119236286),(176,12483567771),(177,279804977834438360323194036232),(183,68627642574065513304557175929808691225),(186,13208332681418627137543),(206,8191322758107861549202),(212,95119098552372),(215,125905424130100),(217,125905692565556),(219,8560320698770512724020),(220,774711505958502453),(221,9335065932174101807264),(222,1026913085091250229),(223,1026915284114505781),(231,1765472634030112814),(232,17531416839961858464342022),(233,30829748429675369062522886),(234,222855504012178968679329153063),(248,1017936125426655410),(249,255046176163273525740431646761),(263,216057927548972),(270,15385147562958698979373),(271,1040437629076996246),(272,1207024624592855044),(273,130870204740245898366582796),(274,1031448572636569773),(275,1080987618580553885),(276,995409880348672136),(283,138554371768461),(285,100065759912069),(287,132507124637873),(292,886396201694690895436865437737),(293,9261337509272361509036),(294,12819341489),(297,13825794191),(298,1080995317645164711),(299,113262516625542),(300,16980361436),(301,16040190086),(305,1783457341564592145),(307,2271852729299684337516471925555249),(313,38219868970687517925876306484510474374),(322,16980353230),(325,13577366650331427348521),(326,1085473625820594351),(337,70126147164360480325681288),(344,12282388532),(345,12550823988),(348,837769598262722613),(349,139104060186676),(350,37783101291044111051563044),(355,9335115476717939490868),(356,103366039732276),(358,2292152473992968654439164059787272),(359,1396146124611698715),(365,8191322751510859112615),(372,1130534363924848806),(374,1085494517548261569),(375,8597218684474540343433),(376,16980386011),(377,124258908332187),(378,14020088513050473570349),(379,16980345005),(383,175930249584699),(391,1265580220942393389),(397,8449514115398290702388),(398,1035927981531652233),(400,139100906020916),(401,1139548160517324957),(402,106115557072948),(403,106115556941876),(404,139101174472756),(406,139101174423725),(408,139100905906228),(409,1139548159778988084),(411,7084401006900166230069),(412,1135011021691519029),(421,1062975419631083684),(423,1031430430359216180),(428,105565935550637),(431,11806425149670295044141),(440,1040455772629418055),(445,54500396573407023767544348508111831044),(452,31133049903827740552118294),(455,8560320698774203703348),(458,1044961022799282309),(459,9335079445721226248392),(465,8781695141205171814550),(467,4612122903329531928605),(469,4612235516959917588540),(470,14942322109752514502662),(471,812187196989031197201966637124),(478,15503909071),(479,1040455772629557383),(481,9224335917139552092294),(482,126458535796936),(483,1085494518890438832),(486,913633904873680445237696315396),(489,812118891610239722694845186052),(491,574473094121338893473657421877),(492,584376917737195185381775278217),(498,343044507402265591544174252189366109904949),(503,12396716470724299653136),(505,224306412503116),(507,1139542662422692059),(511,123709488226464),(513,7708107968795103873711117114548284),(516,3726571094802541256709),(520,126941195970631135958433804),(524,1044962122311327951),(528,1139548160853319900),(529,11806479219254303629329),(534,1657386792527716400),(543,126457260597391),(561,85770296107069),(562,72845197002109745213046920),(566,123709689569425),(568,123709957972169),(575,8560302670631463428232),(583,9335137996364538290321),(589,10478313637150787346444),(590,125909182521497),(597,1540298698364862486),(600,122608969900183),(610,2535578530158825217407875826237448),(611,999917328870596740),(612,129661795582611912733114394),(615,1040457422702567571),(628,7342659925882862485639),(635,139098959118408),(636,123710025212061),(637,76171219038349435975893189),(641,1139543210634698909),(660,89464311009554755215458329),(674,1071983716048068679),(676,213861857525859),(680,126034243265919892595023877),(681,32644723813294625893433412),(683,1080995317645107374),(684,139104060407996),(685,1139538814199144636),(687,132506655170695),(695,292663607031608548068855557666895588171798),(698,13208620918393862373446),(699,968389382095954055),(700,7637857377802727260295),(701,594283158466672309414565298359),(709,124826092160020613624643613),(715,132506789158952),(718,1049465172316979241),(720,15101255881),(723,10537189508),(724,34156176249234388490338350),(729,33853944789819433645621292),(730,188022595969049),(731,61147003104704680988952183158996320300),(742,8449622215535994978509),(744,1135037413527888044),(747,886458159585870667683109085190),(748,193520556703823),(749,4095636594410358423596),(751,1085494519158989007),(752,8892375605650314879142),(762,6653432572926306143524798847303729),(764,1071984267951915110),(765,911213333594141958286417928200),(766,34156213174242234870497328),(770,1085495069048840375),(779,37783470248423791700189209),(783,3320765255824928448516),(794,15237433991081509568534),(800,1017933926738911410),(803,940937797626638517488289628182),(804,552188054251869010320628621337),(811,8707908163813708087502),(812,423386197419933721),(813,194067493494792),(814,4612172460519632625751),(815,22065294563952729677660177),(822,213856219611140),(823,3481897),(824,7933036810931808010375),(825,13208332681418425950249),(826,9335097462319832473764),(827,222652312633348),(828,224851335888900),(829,1126024165750956215),(830,37780887443024900887068680),(831,1878069770264739893),(832,31133308234815862091358230),(833,3514653),(834,213858904293420),(835,3547445),(836,3579091739246523285552),(837,1126032413833167023),(838,15385147558008749203492),(839,3318029),(840,3350797),(841,3318031),(842,3481873),(843,126035017979635242799349786),(844,213861052039244),(847,3449113),(849,3514649),(850,3547417),(852,3320765255823988736044),(853,3547421),(854,11363757328498919055401),(855,3547423),(857,1441214007528095789),(858,3252517),(860,3350821),(862,15680241429890661425200),(863,1328599824433487878),(864,1711436585126035507),(865,50476379540005569981259798),(867,3449129),(868,1771072099553237975048),(869,3547433),(870,216060075294796),(871,4575211414528572620828),(872,217707194990636),(873,222105241501740),(874,224854020571180),(875,222657145061452),(877,7268454065887834087432),(878,2951807851951399550984),(880,270245118056013846),(884,911234489795985226393683623982),(885,1860016886029533206),(889,3547447),(890,124826092304153396034289690),(891,126035128804232467466305562),(892,126035128822244115048996883),(899,3547457),(900,3252549),(902,30830929165428868883472390),(903,552188056428634358311979245593),(904,125909182669001),(905,176475307450376),(906,3318087),(907,3318109),(910,3023177),(911,3481929),(912,3514697),(914,12618036865012607426579),(915,139104395944136),(916,217709342736460),(917,4169459609949992255536),(918,3210026233041367990301),(919,9298167940976811319452),(920,10268754052),(922,132505581199495),(923,3579091739247999860758),(925,3449175),(927,3514711),(929,93089501958331363368345606),(930,1261042532092157960),(931,4612194980714980483113),(933,13577312605488041173069),(934,100615582834820),(936,4612194980714644938793),(941,3514721),(942,139103724642367),(944,1441321209911746605),(945,139103053553847),(946,3416421),(947,3449189),(948,3481957),(950,75566350192072912769433733),(952,118209782145156),(953,3481959),(956,37480722248671019093557292),(957,4612122915424361234461),(959,8892402627798036652237),(960,1387137825644027909),(963,13577366650332836921392),(964,3481969),(965,15101321420),(968,14906410425564845817909),(969,9335178533160573698252),(970,100617260728470),(971,111225787599526599590420497),(972,15101255830),(973,7047048082313670205465),(974,222657480679500),(976,3579091736498750930966),(977,1396163717603188789),(982,132506252443855),(983,8892366577557923397815),(985,122610379268302),(988,76473782543656368075407570),(989,7464206541237490776196839589232684),(991,15238136561421620133910),(992,1031430429486719028),(999,1013416031782551709),(1000,117657945956486),(1008,175926223011895),(1009,12618036868861838114889),(1010,123709488029849),(1011,9335178530950610395189),(1012,2892057),(1013,3579091739247060000793),(1014,4612194978517769363516),(1015,12953575596),(1016,34156213174253781957345348),(1017,423386198426460182),(1018,3468379737509561810952),(1019,436896997308571656),(1020,1540284404713701401),(1021,139102651039951),(1022,3383639),(1023,3383607),(1024,4169401060404647632918),(1025,279253417023709206),(1026,3416445),(1027,3121505),(1028,4612235516962065334364),(1029,4612235513113774637133),(1030,11437445230550092947481),(1031,1071984270166614182),(1032,15973728467),(1033,1139542662422733010),(1034,23018545174),(1035,51682885181459),(1036,28412966863747914364272657),(1037,1540282755446104086),(1038,1396163717401862197),(1039,16980476124),(1040,13208332666024256495657),(1041,255041944922882352690147565590),(1042,13208377720165559361615),(1043,16980345020),(1044,3121473),(1045,139102986444852),(1046,3579091739247999860806),(1047,1585320401323032655),(1048,17531453724441157293981700),(1049,3210012724991399206937),(1050,137455128600766),(1051,255044968012316256243475070993),(1052,8523427196882553733255),(1053,4612122911576070422557),(1054,34155733495842075348271145),(1055,29319919473864323361112112),(1056,1013428127551463577),(1057,37782510954696409239486517),(1058,229251731570724),(1059,1040449725517078678),(1060,123709152665801),(1061,16980476092),(1062,999917328266346631),(1063,170978420686903),(1064,2398355985748044677156),(1065,940927525705320017646215241781),(1066,1950127362490687541),(1067,34155954870293305093595158),(1068,51509349549918677013035279974718914564),(1069,1253428),(1070,1139543212245614780),(1071,170978420645936),(1072,33852284393686771089858576),(1073,968384434159108228),(1074,1477231810236194886),(1075,104465886789779),(1076,8486470657789723353222),(1077,105015844151461),(1078,3416373),(1079,2951807853050911178760),(1080,139104396026044),(1081,12819292332),(1082,2398346974700297912356),(1083,12987070839973862776861),(1084,3383655),(1086,9335137999664684245200),(1087,116010759012502),(1088,16980385980),(1089,76171219038349435975631013),(1090,1139516820409262233),(1091,28789907478),(1092,4612235508163488948260),(1093,1097780),(1094,4169419059958408093725),(1095,14899929238),(1096,226503757905980),(1097,2398360480549699772420),(1098,163281503690788),(1099,2629929),(1100,1044961022799585444),(1101,3449161),(1102,1585335794821480477),(1103,3579091732649990471688),(1104,16980492510),(1105,7564047874164373119029),(1106,76171182117838041390874820),(1107,76171182140357687318487176),(1108,139100905914420),(1109,34156139337704901708029969),(1110,1589839394113216572),(1111,4612122919274396909628),(1112,4612235510914415722556),(1114,15385147569556372815908),(1115,9335097462319832735945),(1116,13134545706772720951337),(1117,28412966863738020437475350),(1118,10920927384338698674214),(1119,14020088505352482988085),(1120,4612172460519632535612),(1121,1085473625350602909),(1122,3579091739246523301948),(1123,869291495843684413),(1124,1585329197751697481),(1125,569519521387309359252769267859),(1126,4612235510914549817373),(1127,1085498367650955437),(1128,3579091739247999762454),(1129,1085494518890438849),(1130,1017928976788996268),(1131,132504104681649),(1132,4612235516959917514800),(1133,24763375624),(1134,7707912408426216663415356075507772),(1135,15237379927543271047187),(1136,194068164870199),(1137,218254266122244),(1138,76171219038349435975631020),(1139,1261030437330010129),(1140,99135717629532080812924953),(1141,18791718937),(1142,1711436586065436741),(1143,391847256468676661),(1144,103366375276596),(1145,4169401049959085973529),(1146,99136086609449551411879961),(1147,1711436585126035539),(1148,15385147569556373078084),(1149,106115557081140),(1150,4612140932571649646633),(1151,4169459615997507649616),(1152,4169450602750603296816),(1153,139103724822721),(1154,176477454934024),(1155,89464237222577360865640473),(1156,154487894016080),(1157,436899746758729736),(1158,2287643984011888607240),(1159,3800421130838347137049),(1160,56829324605287432133439569433671221335),(1161,3210026233041032257544),(1162,21542150166),(1163,292768063860973590),(1164,1396151622304055321),(1165,16980492478),(1166,70126184003803228830482565),(1167,11437445226701668032534),(1168,76171181829541133979975733),(1169,15237402456538739040278),(1170,1139543209829457972),(1171,22065294554938933353062422),(1172,1261048030589820950),(1173,10920927384338228887560),(1174,7674638256168252850185),(1175,1788082988593127442),(1176,1927609366165815349),(1177,137454121574547),(1178,4169401060404647632904),(1179,130568600713360667660787765),(1180,4612235510914549719069),(1181,14020088513050473963612),(1182,279805582297442758076450619465),(1183,11806425149670295044113),(1184,309512817513543179895493132305),(1185,2398355982998929981462),(1186,292766964349345814),(1187,1441220604597764125),(1188,1878060425019826181),(1189,391848905736118325),(1190,1085498367650930864),(1191,328789163828887577),(1192,10920801280799883444249),(1193,15237506057473788264470),(1194,106113610686516),(1195,106115489857681),(1196,596756620361503886289763745926),(1197,12101573059248230899720),(1198,8301940165559205372040),(1199,2878034374362090676251),(1200,1044962122512515238),(1201,117657945956485),(1202,8523413684433733386406),(1203,100616455241780),(1204,123709488177312),(1205,69288544861294173983790269972288438301),(1206,14430027926),(1207,33853243727977340482420752),(1208,3800484180133484576809),(1209,1126023616330735799),(1210,106115557081245),(1211,132506050896044),(1212,1013416030843027613),(1213,109413689344135),(1214,999917328870326343),(1215,15237474527328594370598),(1216,153934379556881),(1217,871594417076475716088646410265),(1218,91819959591047),(1219,132504104468532),(1220,1085493418036633776),(1221,1612356293946564678),(1222,123708817088672),(1223,1035942826683719814),(1224,132506252337312),(1225,1085491219684516000),(1226,123709890969806),(1227,963870386554085509),(1228,1139543209829392544),(1229,869298094457749649),(1230,139104060448956),(1231,106115154460838),(1232,436900846270357512),(1233,1013428127618572441),(1234,1044962122310688903),(1235,1071983718196297894),(1236,124807187562548),(1237,7674750867049725173897),(1238,8892402626148500578480),(1240,15973703895),(1241,1085494519158644788),(1242,34155733495824480477560849),(1243,70126220951341722898841734),(1244,981902929958609095),(1245,139100905988148),(1246,100617059221556),(1247,1612349146651205670),(1248,123709488251030),(1250,103366039478324),(1251,7261379967809664439706084396597321),(1252,106115154108468),(1253,2398355982999265452054),(1254,8892371098750474584199),(1255,15973466291),(1256,7121222419309793493125),(1257,309519165702405851792303161361),(1258,132506050814124),(1259,37782510824074426181722137),(1260,1130533264211607716),(1261,11438120850210939134005),(1262,106114684526745),(1263,6936816844380297953593328400515076),(1264,4612194980714175078429),(1265,15385147566807594008612),(1266,37783101282034713646080029),(1267,31131979875570177766735876),(1268,16980361406),(1269,106115355779217),(1270,15385147566805177827381),(1271,1837530776884428881),(1272,1139540462862303411),(1273,13577312604387119865903),(1274,37783101282034714921214012),(1275,193520556802139),(1276,1711436585126076507),(1277,1441214007528095785),(1278,3023129),(1279,13208364209366475923529),(1280,58337054090517622757064720),(1281,1080994217999442092),(1282,14967038156),(1283,139102650990782),(1284,1139543211641258036),(1285,292768064666279944),(1286,120410953269398),(1287,153935319080968),(1288,7674777890300112208007),(1289,139104999809212),(1290,37782916652445147639242774),(1291,118211594543305),(1292,139103053660364),(1293,16980230332),(1295,13134644792563942072388),(1297,1013428127417245849),(1298,1950110319858892822),(1299,4169256917176542240776),(1300,309519165554831899202492243990),(1301,1711436584052031547),(1302,1711436584052023325),(1303,292768064666279958),(1304,563012082002829357),(1305,131956832190683),(1306,70126220915305778919956615),(1307,693275741956211837657585754130),(1308,1139542662556926158),(1309,1040453574142926980),(1311,153934379556869),(1312,70125925753894198933225608),(1313,54504352009753514187713982967000145928),(1314,123709756727456),(1315,1265573624208392209),(1316,107607384908447333017559113),(1317,14021128846212858257453),(1318,15385147566807593812028),(1319,12101501009351378804744),(1320,10920927381589449711621),(1321,127008023060630),(1322,216195324518277128),(1323,1085495069048881318),(1324,14430101705),(1325,139104395690157),(1326,1139543211641413805),(1327,9298244508218461790415),(1328,1819489987478298665),(1329,139103322202327),(1330,869298094457880751),(1331,137455128264879),(1332,16980517069),(1333,13134644785966536564809),(1334,1396151622304153625),(1335,1067478469435760772),(1336,1441187619047645213),(1337,4169292959169311481881),(1338,14698602694),(1339,8523364151434700537988),(1340,1585320401457192977),(1341,1441214007528095761),(1342,122607224676495),(1343,132506654875825),(1344,4787215711312213236697871265628213),(1345,132506655138011),(1346,1950091627557437476),(1347,1715924790651093072),(1348,1540298698834763798),(1349,999917328870596761),(1350,968374535467376775),(1352,436899747228958745),(1353,1139534964633034804),(1354,8486470663288422318214),(1355,13208377720165357969481),(1356,1085495067438293168),(1357,4538335942979625869334),(1358,37782510954696409709248534),(1359,14899962046),(1360,193520556761168),(1361,1085497268072390820),(1362,12618036868861838041110),(1363,1139536614907371670),(1364,104465886789671),(1365,3579060207452598640665),(1366,16980123805),(1367,1657421977235603564),(1368,1842020078028251140),(1369,968358042658816132),(1370,15054128499942889365591),(1371,123709756547255),(1372,1139543212379906223),(1373,14765670469),(1374,1031445275578392782),(1375,125908847050953),(1376,1855527031841275912),(1377,8892393620598513279152),(1378,1603340847884836900),(1379,436899197472710678),(1380,563003285842878486),(1381,4612194978516762697788),(1382,8892344075504718160017),(1383,1085491220154228896),(1384,153937466810393),(1386,14765670533),(1387,132506050871471),(1388,1085491220154384585),(1389,871547570167862399491385966636),(1390,1044962122311262409),(1391,137455128600798),(1392,127008694198462),(1393,132506252337342),(1396,28412966823211121684848665),(1397,4612122919273859915805),(1398,122610379243724),(1399,139103590424767),(1400,122058744193174),(1401,391858252256043033),(1402,118211594543254),(1403,114859316620751259287593005),(1404,10330568534580795875353),(1405,127008023134415),(1406,1441187619047546897),(1407,13208868660355175080006),(1408,123709957873821),(1409,14899929286),(1410,122060220809351),(1411,1080994217999245484),(1412,175926222970928),(1413,118211594215559),(1414,1261048029516054545),(1415,169328817659957),(1416,139102650998985),(1419,1013431976714576025),(1420,1013431975908999325),(1421,123709823836368),(1422,1040449724912705671),(1423,1013430877135978650),(1424,14027448510),(1425,1139536614907396302),(1426,16980254925),(1427,1013431975909269657),(1428,13577312605486161862673),(1429,15975443368367790202905),(1430,2695489),(1431,13577312605486631624745),(1432,15680241429891399680048),(1433,1040449724912705683),(1434,72845455400660107969831048),(1435,72845344589573134576918664),(1436,102816619528358),(1437,1085497268139319472),(1439,64987400661665223802011784),(1441,193520556802135),(1442,69521425950599287018160262),(1443,125908847091913),(1444,14698602646),(1445,122060220588185),(1446,100616455241875),(1447,8892375602350102446216),(1448,139102114029751),(1449,139104396026076),(1450,106115154362518),(1451,139103322128580),(1452,16980476129),(1453,196266852524068),(1454,3763455582348647956519),(1455,4612194981816908029997),(1456,1441220604597878837),(1457,1126021964915638383),(1458,139103389237426),(1459,9335083936123962064948),(1461,23689633814),(1462,2292152474295458435828991123447812),(1463,7563570437072225681452),(1464,123709689569481),(1465,139104194322604),(1466,15237433991081979469849),(1467,193520556695625),(1468,986396080735313973),(1469,131957436235919),(1470,139104396042430),(1471,1013416031782568089),(1472,1585335794821365789),(1473,76171219011327288455594156),(1474,131957302001805),(1475,869299193499558033),(1476,139104395731133),(1477,123709823770784),(1478,139104194404535),(1479,3468379732013882744854),(1480,1945623766688825404),(1481,10268852358),(1482,1139543211641372845),(1483,1085491220153835665),(1484,1139543210634780829),(1485,14899724411),(1486,110510112833552),(1487,905303798645293096),(1488,1771072098453726347272),(1489,1585329197751574557),(1490,1085491219684073617),(1491,1540282755445891091),(1492,1013430876397641885),(1493,1085491218744877213),(1494,12618036865013211799574),(1495,125908712800453),(1497,1044962120431952038),(1498,85770296369245),(1499,1013428127752831126),(1500,8892344075503711551645),(1501,1657386790648406055),(1502,1878060425019826217),(1503,122060220211335),(1504,1085491218207924381),(1505,30527775260712291088408584),(1506,153937466564616),(1507,193520556818509),(1508,1008928926910300366),(1509,15101305038),(1510,30829305680793252013326340),(1512,30224768984008543076139012),(1513,31133160660864922755940356),(1514,7121298999746992775313),(1515,124833028351988749761298454),(1516,176477455179801),(1517,1013430876397641881),(1518,968389931113570457),(1519,3542193746400837730332),(1520,14430118095),(1521,864795044049289269),(1522,596740298018057497146769309749),(1523,1126030763625996460),(1524,292766964819312662),(1525,1071983720074371111),(1526,11437373172956055117849),(1527,132506655170726),(1528,10920927384338698674184),(1529,1071984270166999175),(1530,968374537145335961),(1531,87971199082632),(1532,11437445230550093045801),(1533,37783101318059662709833774),(1534,12101528030949210136644),(1535,30527590802285351592599560),(1536,15237433991081509568537),(1537,10920981420936486133777),(1539,968374535937269896),(1540,8707894637619649519668),(1541,8892362087702929637512),(1542,139103322169477),(1543,1842007985816510510),(1544,31131795439656287464644612),(1545,96718677660555613882032176),(1547,10330568524684251570193),(1548,968378385771577497),(1549,34156250045217882449068076),(1550,15237474523479968129046),(1551,108211478923908318638039113),(1552,13577312604386918735920),(1553,720660063086321799),(1554,11363649245956354228265),(1555,1085491220020060320),(1556,1062975421309026341),(1557,1387177408666705956),(1558,10920927390935567114248),(1559,436900846270357526),(1560,12101424440460393652249),(1561,1585335794821341257),(1562,53332488675353),(1563,3579091736498683846664),(1564,1711436585125765173),(1565,8892402629996791210129),(1566,1612356293946564646),(1567,905332389907071057),(1568,12987016787982040137801),(1569,436896997912944662),(1570,10920981420936351916049),(1571,1711436585125773371),(1572,13577312604387119996945),(1573,11363649248705133223965),(1574,15052948535947314143303),(1575,93091014645396300466864134),(1576,1819484489450373164),(1577,30829748465705265861550086),(1578,106115154460822),(1579,106115691372716),(1580,869295345343234198),(1581,1085494517279801510),(1582,1657386792527716423),(1583,132506655170758),(1584,8892344074403931463833),(1585,217707664891948),(1586,139103120662711),(1587,1387137825308483613),(1588,137453853221047),(1589,139103724880047),(1590,8892371100950639263949),(1591,20737351705),(1592,29319919473868719998050326),(1593,27203708975712865108738092),(1594,11806479219254303727645),(1596,18791194649),(1597,139105066926281),(1598,37782510954696407897251876),(1599,2029367048981818032136),(1600,1540278906820042759),(1601,14899724399),(1602,1031427681043161140),(1603,14832746653),(1604,34156139355725897622822929),(1605,1139548159443583028),(1606,4169428084752130842649),(1607,1139543211976876084),(1608,1139516821348941998),(1609,423386198627786759),(1610,1878069770600226845),(1611,1013430877135839385),(1612,4169428084752130842646),(1613,1139548159443722423),(1614,53332153073689),(1615,1085491220019617937),(1616,91819019935876),(1617,4169292960816229957649),(1618,4169428084752130891798),(1619,13208377720165357772847),(1620,72846340947958439605567645),(1621,1139543211641413806),(1622,981896882443313287),(1624,252558810625198520023753211908),(1625,99139185689483229163495449),(1626,20736843798),(1627,896316943107244164),(1628,596757225119557095734436561030),(1629,2398360480549229871108),(1630,1085491220020043936),(1632,132506252320928),(1633,1253510),(1634,35738154885173),(1635,131406270963916),(1636,1842034374364053553),(1637,12214525975),(1638,139103724880079),(1639,1387177408263913501),(1640,27649056790),(1641,1139548160047956161),(1642,139102986444957),(1643,14020088508101261893661),(1644,16980238526),(1645,1076464776828543126),(1646,139104396042433),(1647,169876224393224),(1648,18792235033),(1649,1878056573977665577),(1650,9335137994714801250492),(1651,1396151622304178201),(1652,109960826658825),(1653,8781695141206782714022),(1654,125347882672165),(1655,3800421132487614603289),(1656,270245117116489736),(1657,1139543211641258141),(1658,193528878342231),(1659,132506789404744),(1660,139103724863681),(1661,9224389965831766196277),(1662,1139543209560957085),(1663,123709756727446),(1664,37783101313559910500605981),(1665,1860034479021023285),(1666,1139542662556663982),(1667,3579091732649990234137),(1668,9335178533160573698257),(1669,1585320400316342301),(1670,4169401061504159391769),(1671,3468379734762661847065),(1672,8892362082205639770281),(1673,626473226597592421681140826272),(1675,27918000153),(1676,85772108619829),(1677,4169401057655868694553),(1678,139104328909019),(1679,123160269340877),(1680,14161658060),(1681,8818548032079724814416),(1682,1540284404982276118),(1683,29319882571365127322697757),(1684,69823804943402543954854023),(1685,37783101264002721608179741),(1686,1013430876330533017),(1687,93694038664121072536961028),(1688,1085491219885859022),(1689,139104395993248),(1690,11363649245956488470569),(1691,1400675013140848681),(1692,76473413554724550590603447),(1693,16980336836),(1694,15237474527328594223145),(1695,752131377696284694),(1696,436896996973273113),(1697,270246217768968214),(1698,1085473625820594345),(1699,391846156621488153),(1700,423386197755600921),(1701,116011228913830),(1702,1139543210768965815),(1703,702645114888028213),(1704,1139541013222342862),(1705,4169401060404647763993),(1706,1950114167680049193),(1707,3984960646211910934569),(1708,3726571095902254342169),(1709,1265563178176503830),(1710,2398315440155648008200),(1711,1387177408264028189),(1712,1040449725516685447),(1713,8892393615649570152624),(1714,123709488251015),(1715,1261055729318830105),(1716,12987016787982040137745),(1717,7121298993149788815517),(1718,15238046466886936633369),(1719,123708951240879),(1720,14899077183),(1721,124829781693497784402436118),(1722,8302034753247015174345),(1723,124258908332084),(1724,7379161548077886939161),(1725,2029371555881054167044),(1726,26296534901074886106783761),(1727,1085494519158808759),(1728,1441187617906696221),(1729,15054128493344745832477),(1731,1044949476249731207),(1732,8449545644995675234440),(1733,436899746758729750),(1734,1044961022799651021),(1735,13577312605488510771217),(1736,8892371100950370828488),(1737,1540282755446259737),(1738,131956832166103),(1739,7261382443689632329996144086564908),(1740,139103590539457),(1741,8191336271656999526550),(1742,8892199942722308776081),(1743,139104395911375),(1744,118209782268051),(1745,29319956358351318570876972),(1746,72845455346594921403482248),(1747,28789907464),(1748,37783101322569309785456700),(1749,213859374194732),(1750,860288146155643045),(1751,11806479192864413949969),(1752,1085495067304075400),(1753,1286278),(1754,11363757354887399415837),(1755,1035932929870848134),(1756,4611933745545897779222),(1759,1085491219684319404),(1760,8892393618949245837488),(1761,104465886683271),(1762,1837521980657090636),(1763,15101288638),(1764,37782326334111840645333000),(1765,10367462021079417413654),(1766,4169401060402500149265),(1767,20871061526),(1768,1261048029516054533),(1769,37783101241484723941187625),(1770,8523427200731180466228),(1771,1044949476249731124),(1772,16980386007),(1773,963803309297541145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742580,get4 s2742580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b4062801d1815 0x1ce1c5807300fe 0x1cc03fc0e90019 0x22c2398d86818b) (w 0x1cc07c838b018a 0x1fa4568408b8b22 0x1ed43ea87c50a6a 0x1f0a062c0210fa6)) (q (w 0x312063c109020e 0x111c2698711196e 0x3458286291b0e 0x132c074859101f2) (w 0x124c1c580730946 0x24244c040c58116 0x1ed43ea87b10203 0x8406283e7173e))) (q (q (w 0x124c25184d30e22 0x346c38481088e 0x1cc07480f90116 0x1ed2062c38b0b22) (w 0x2efc1f341018202 0x4043de41678772 0x22640d787d50f62 0x361c2238481018a)) (q (w 0x124c00684a309a6 0x3a407c808b0e22 0x1644010838b00e6 0x22e02684e880e7) (w 0x1f4a062c0750635 0x7242fc41018a1e 0x1bc2bc41fd8382 0x1ec03785a684df)))) (q (q (q (w 0x3d46e68b9e870f 0x134c27a87d501ce 0x843da80730fba 0x118464e43b38f62) (w 0x119e2a187d487b7 0x1ec403987dd07b6 0xe1c1d98b470fa6 0x1f4a1d9c0210f6a)) (q (w 0x340b3847387b6 0xf7c3ea80e701ea 0xe2c1d98b71086a 0x843da80730fba) (w 0x59e1fc83870f62 0xe2c45b83e51131 0x27f44c043b380e6 0x119c13e84610c02))) (q (q (w 0xecc1ef8a810b46 0x1d402187b50716 0xe1c3d887dd001a 0x321c07380f5173e) (w 0x8407b807302ce 0xe1c5bc83fa870f 0x3407b80210716 0xe1e0b380e701ea)) (q (w 0x321c1c38627157d 0xc2c6e9416782ce 0x134c28087df070f 0x39c07a84a3173e) (w 0x1cc3ee838b0c4e 0x30a44a043b38f8e 0x26ac00187b10b46 0xf7c2ca83dd0f7a))))) (q (q (q (q (w 0x14043ef88a50616 0x1f741c584d309fe 0x39c1d987c700e6 0xa9c0e48c7e8007) (w 0x161c3e287db021e 0x1045cf801f05c6 0x1f4c315803f00ea 0x2d1c2518db301ea)) (q (w 0x14c1c580e70006 0xe07b80210f6a 0x1ec40b28b4708e5 0x59c0c1817f0faa) (w 0x1ed403987dd0006 0x1e045e940038042 0xf6c2da881b173a 0x14c084850f0fee))) (q (q (w 0x21b400e80fb01aa 0x1d7c5d1869b0ffa 0x1f7c01587db0d4a 0x14c09f869d192a) (w 0x1cc3ee80030f6e 0x2e7a00fc0210f6a 0x3563de808101d2 0x59e380869f1301)) (q (w 0x1a840ab86950185 0x59c53d813f1b9a 0x1fa061c27b08c2 0x30c3d8807b00de) (w 0x1edc02987c701aa 0x1f7401087b50006 0x1b52061c01f00e6 0xfcc11e82ad04e2)))) (q (q (q (w 0x329448682d30d92 0x1fa06ac10f0392 0x152c2c3838f134a 0x43c56380d50fb6) (w 0x1a6c3ff801f0f8a 0x4fc352875f1746 0x1edc01087b500a6 0x35603987dd0006)) (q (w 0xd3c07c8dc300fd 0x356061801f01aa 0x1ef4062808100fd 0x7e00f80c301aa) (w 0x107c4478af515d9 0x1fe2488b470696 0x12441e586490969 0x36843e240c38fa6))) (q (q (w 0x36403f81fb0186 0x843da87bd173e 0x745a380030f6e 0xb9a03fc01f0fa6) (w 0x64c0fa81c106a2 0x32542b487c70d8a 0xfec3ef841f1a56 0xbbc57a84cb050a)) (q (w 0x211c06187c5098e 0xe2c07480d901ba 0x843da80730fba 0x2d1c00187b700a6) (w 0x7c3e9801d0922 0x1c3c3e2407f80fe 0x1fc0068577177e 0x1f4c5a38491003a)))))) (q (q (q (q (q (w 0x843da83cb003e 0x724364401f8006 0xd3c172407f821e 0xcec4828afc8187) (w 0xac406187c705ce 0x1ec413e807f0f8a 0x1bc01f80410fb6 0x3ec5cf800d1baa)) (q (w 0x1ed43ee838b003a 0x2dc400180530042 0x16843e980730e22 0x150200ec01f0faa) (w 0x369c498407f8f16 0x134c01087b500a6 0x2d5c3ef83170946 0x3a400187b7092a))) (q (q (w 0x7c3ea838b003a 0x7626f8a9c8007 0x1e5200fc7710219 0x1f42061c2b10f82) (w 0x3e400f80c31392 0x2b4200fc021069e 0x129409640c38d36 0x12ca062c021003e)) (q (w 0x2d1c24880f70e1e 0xf2c02680c50fa6 0x8400f87c50f6a 0x2b7414240c59116) (w 0xeec15188a51056 0x161c1c780e9001a 0x1cc001838b0a96 0x30c2878d3c81ab)))) (q (q (q (w 0x1f143da80d50fb6 0xc6c3de8021003e 0x1c3c42640d58006 0x1f4c5a3888b01ee) (w 0x1ed41e580c501aa 0x31600f87c50042 0xf8c5e583b51115 0xc1c5871116e2)) (q (w 0x1dcc41082d281ab 0x12bc3a0873d0de6 0xed41fd84710a0e 0x2afc07c8489001a) (w 0xe643ed81c901aa 0x1f4c1f18dd5021e 0x1c442d08b7101d2 0x7c3e280c50faa))) (q (q (w 0x1ed41c5831b0f7a 0x250a00fc0030042 0x43c0e480c58686 0x1ef465b827b0f8a) (w 0x3e42ca87db0c56 0x375c1f18dd5157e 0x2dc406a80e90fa6 0x1f741c587110b42)) (q (w 0xc01087b500e6 0x1f1206ac01f0f8e 0x128c244887f15e6 0x1f4c1c5804d009e) (w 0xe6401087b5168e 0x16ac5b640d99116 0x340441d8a290d12 0x1743ef84df0622))))) (q (q (q (q (w 0x64c2ae8a270ab2 0x1f743e3827b0faa 0x72437580c281bb 0xb243e282a5021e) (w 0x1f12061c0dd11e2 0x22a407e810f137a 0x20ec17c87df128a 0x1f6c3de827b0186)) (q (w 0x161c2ca84470f6e 0x3641f383e301ee 0x1ed41c58b470fa6 0x3543ea80030042) (w 0x7c3e380730fba 0x124454887d28187 0x1f5401087b50912 0x36606184d301aa))) (q (q (w 0x16ac081869f146d 0x340434489450e02 0xa143ef8311128e 0x1edc00687b10af2) (w 0x3dc07c80e91b9a 0x3543ea80030716 0x843da80c309a6 0x1f7400f87c704f6)) (q (w 0x3f406240dd80e6 0x1f1432481c90972 0x20e42bb87b70fb6 0x1f4c44580f70772) (w 0xe2c1e5827b01ba 0x1f5400180210f6a 0x1f1c03987dd01aa 0x7e06c80c3003e)))) (q (q (q (w 0x30245b3841f114d 0x30c00f87bd0b2a 0x7e00180730716 0x2482061c50f0fa9) (w 0x1f1a062c7df0616 0x168c68c80c51752 0xfd454085c50792 0x10ec21e8810818b)) (q (w 0x2afc31380c51a42 0xf8c2d0801f0042 0x2dc41f585950b0e 0xc03987d50e22) (w 0x20cc3e240c58716 0x1f1c334833b06a2 0x10ec21e83171ba6 0x13cc5e587b70fbe))) (q (q (w 0x1ef406284d309ea 0xfac1f187d30b2a 0x1f5438885a116e2 0x1ed403987dd0716) (w 0x31600f80030042 0xd443438aff1721 0x15bc02a87c50bae 0xf2c44780fd026a)) (q (w 0x192c2f9898a81ab 0x66404c40d98c9e 0x1eac3438ccf18ce 0x5244f7869101b2) (w 0x28146b4853107fa 0x56c3b780d50a0e 0x1f1c498868302be 0x1a744c187d31a56))))))) (q (q (q (q (q (q (w 0x2663de8c950eaa 0x3561f18a750e5d 0xe641db80990fb5 0x1ef44c187d301aa) (w 0x1a740a984d30a4e 0x2663ef8c950eaa 0xfac5208a330e5d 0xc039838b076e)) (q (w 0x3662ca80c50a4e 0x352008c7ed0021 0x26400887d301b2 0x1ed403987dd0716) (w 0x149c00f80030042 0x54c26987df018a 0x4242878a9c8023 0x31401087b50fbe))) (q (q (w 0x1edc6438a590fa6 0x1f4a008c4d30022 0x1ed40628a59186a 0xc5c3db8c870042) (w 0x134c00f87df0022 0x202430a882c8023 0x2661cc87df0a1e 0x26426f8db30f6d)) (q (w 0x158415185a30776 0xe2c2a58587114a 0x1f4c3ef80730006 0x2660628011168e) (w 0x39c01680f50019 0x143c08487f281ab 0x16ac47b8a9081b3 0x356c16040dd89b6)))) (q (q (q (w 0x314084850f0272 0x2d1c3e980210f6a 0x42465a801f0022 0x2d1c3e980210f6a) (w 0x2ed446840fb8022 0x1f6c3ef83a901aa 0x843da81090132 0x2d1c3e980c50a1e)) (q (w 0x111c6c440d58022 0xe640cc8c9d0f7a 0x1ca406a80d911c6 0xc44387a901ba) (w 0x4246528ac9003e 0x1f4c03987dd0fbe 0x1ed40628011168e 0x3ec04c87db0042))) (q (q (w 0x143c01087b5102e 0x445a387d3018a 0x2f1c40380dc8023 0x111c61740998a1e) (w 0xc3f983991b12 0x42401087b5018a 0x37601087b501ab 0x6645138cd50f8d)) (q (w 0x140406e87bd00ba 0x4400f80730fba 0x360a06ec0210f6a 0xc04132875f0daa) (w 0x33c452a86a50626 0x1ef402e8199147e 0xbe441340fb8f6a 0x1edc06a80fa8207))))) (q (q (q (q (w 0x7c06287b501ba 0x143c01080730fba 0x353c59f40d5818a 0x2d1c14285010762) (w 0xe2c00780d50fa6 0x4400f80030042 0x2d1c52c82848007 0x1a6c67080d58022)) (q (w 0x327206ec0210f6a 0x1fe45d38bd308ae 0x3140018d250a1e 0xac3ed80730fba) (w 0x1ff406a87d30022 0x843da801f01ba 0x1ed406a87d30212 0x18dc64d40038042))) (q (q (w 0xd0c08b89ca818b 0x37622585f681ab 0x304a07dcbbb1879 0x49425d410d84ce) (w 0xc2c06441258932 0x2fc1b340c98856 0x12543b6800c817f 0xfec59288491a32)) (q (w 0x33e409782f11ade 0x13cc4408aad1056 0x55e2d081330c6e 0x149c3da818909ed) (w 0x350a0abc1570796 0x59e16580c705f2 0x97414381fd0f79 0xcec3ff82d30382)))) (q (q (q (w 0x85c09c88030d36 0x19542ad85c70c76 0x31c0b381fb933a 0x146c22184410876) (w 0x7f627982a70596 0x7ee27982a703f5 0xdb40978d3f04b9 0xb2c06381fb06d2)) (q (w 0x353c25c41fb854e 0x10dc21981fb181a 0x34b40fe85390872 0x7ee2798b8b0306) (w 0x188c24881670ca9 0xfd40ab81fb072e 0x2a943e9416789e6 0x59c3da41fb8f96))) (q (q (w 0x1b820b3c4f31a5a 0x1e2c56b41038206 0x297465587ef14d2 0x43c08141fd89e6) (w 0x13cc3e982a70f6a 0x298c59188128207 0x7f40b381030922 0x195431c81ba8207)) (q (w 0x6ee08184f30312 0x2ac4f580e500d5 0x150c0788b25090a 0x6ec18f832f025e) (w 0x7f4081818909e6 0x2202035c15702ce 0x1f82035c06b0652 0x220417c87b517b2)))))) (q (q (q (q (q (w 0x216c3e9806b0f8e 0x220417c894a8157 0x1ac3e380ab0fa6 0x34145f186548157) (w 0xd1c40e41038c6e 0x2160c2808482af 0x59e3298a030ca9 0x1ef403c806d0019)) (q (w 0x7f664287bc8377 0x8f656d8b771b45 0x6642eb89e702e9 0xb1430d82a90556) (w 0xfdc2924175857e 0x15b435e86a084bb 0x19c479894f027e 0x168c47f426784f6))) (q (q (w 0xaa622f8c488547 0x1ef2155c04312d9 0x107c425420b8416 0x1ef2177c3291056) (w 0x47455941af835e 0xc6e3118664823b 0x1f621a5c1851845 0x1c43de436d8006)) (q (w 0x1a0c167815a80e3 0x34c21c80b8859f 0x614108829513a2 0x1ee4328407780ee) (w 0xe3e2e683fa852b 0xe5e0cd889517e1 0xea618b84df0c9d 0x4845858b550f89)))) (q (q (q (w 0x16f430643b1801a 0xec607283b08767 0x8b415c81f11a89 0xa745f282010426) (w 0x7cc3de83d70b32 0xb2c42d854d0fb2 0x34420f8c7cb0fb6 0x184c6cb41f3853a)) (q (w 0x335c516864b0292 0x1aac402887902b6 0x35a43af87550ea6 0x1ffc16743b589be) (w 0x72458786df0dce 0xed43ee81f30f7a 0x7c45d784a30f66 0x137c5a48a0507fa))) (q (q (w 0x1edc072885b062e 0xec46b087db01da 0x1ec40a181890faa 0xe6428381210696) (w 0x207a0f8c04f0876 0x128c29083fb0836 0x10ec0f887df050a 0x1ef20f8c12112da)) (q (w 0x7c425a41f3840e 0x218c4b641f18242 0x486072812103e2 0x364453f84330c1d) (w 0x7c62c28c5f0bba 0x148c20c862115bd 0xb3e08b8634840f 0x124458880db1371))))) (q (q (q (q (w 0xa5c11c40db8772 0xa1463d86548473 0xec631b8a128697 0x95a1dac4e7192d) (w 0x10d43d94257808a 0xf6e1fa8c6c87af 0xa321eec47b1669 0xd4c533428d86a6)) (q (w 0xf9631b8cd287bf 0x1da1fbc4991195 0x143461b4077800e 0x10ae18589ec883f) (w 0x197221cc7ef153d 0x66442c443b89aa 0x119e2d585f48883 0x1ef2147c28f0f79))) (q (q (w 0xa4c3de42918522 0x6ae0d587bc8527 0x1ef20d4c1a90f79 0xa6c3de4287850e) (w 0xa7614e87bc8537 0x1ef2239c5930f79 0x16543de44878b12 0x12662c687bc892b)) (q (w 0x1ef2259c58f0f79 0xa243de429f853e 0x7fe0ff87bc8513 0x1ef2041c0830f79) (w 0x2243de4087810e 0x1f603e87bc8113 0x1ef203cc0790f79 0x1d43de406d80da)))) (q (q (q (w 0x75e0eb87bc80eb 0x1ef20ecc1d90f79 0x7843de41db83b6 0x77e0ef87bc83c3) (w 0x1ef20d6c1ad0f79 0x2043de41b18362 0x7760ee87bc8103 0x1ef2101c2030f79)) (q (w 0x8243de42018402 0x81610287bc8413 0x7aa0f4c1ef03d1 0x7bc0dc41eb83de) (w 0x6f60f781bc8373 0x166a265c1ef0b3d 0x7bc04744cd83de 0x7be26a89f6811f))) (q (q (w 0x822274c1af0ac9 0x77c2bf44eb853a 0x2242cb83e689ef 0x14161a887ae89ff) (w 0x2302292c9cf05bd 0x7a22adc31709be 0x11cc27441e984a2 0x7d4525886084a3)) (q (w 0x1474139455d83f2 0xb02139c5a10922 0x2a8a009c13b0026 0x6ac62b45618b7a) (w 0x322b2c1f305be 0xa2410b456d83ba 0x366c3e542898526 0x2fe21fac3f907ea)))))))) (q (q (q (q (q (q (q (w 0xfe61a1827b10be 0x24722b7c44d105d 0x165c1f44579800e 0xe7c6c9457f8112) (w 0x36ca2c3c7cb0fa6 0x267a2c4c4910aee 0xe442b4458d83be 0x33a44ad45698b76)) (q (w 0x19a22c7c7cb0f62 0x254c28385d30fde 0x1ff41cf81091b26 0x72c00c83d28b23) (w 0x1b1c392895103f2 0x23a4033839f0e76 0x168c15441cb9136 0x141c08487f48553))) (q (q (w 0x163c5968a7a87a7 0x175406e45938f62 0x16561a18a1481bb 0x33a2cdc1dd05bd) (w 0x6e2069c0d3007a 0x159c212822f0046 0x6e623b85bb0047 0x138c14085ab1841)) (q (w 0x1b54342874f0db2 0x50c08f800c8503 0xadc006459f97ee 0x167c6e1800c8b4f) (w 0x167c038800c8b9b 0x17ce0d582008baf 0x4822fac5a51779 0x49c17245f980e2)))) (q (q (q (w 0xc1c1af460383ba 0xd7e1a88374860f 0x3d453a84ed029d 0x13b60408b9e829f) (w 0x182e312814118a9 0x33231ac1eb05bd 0x7745aa463b88f6 0x6c41ca411f823e)) (q (w 0x353a0d8c4870a96 0x2a34090439595aa 0x17e2324c491000e 0x15922fcc0070922) (w 0xa1c0df8217056a 0x77c10481f3051e 0xad414445658966 0x167a329cbf50412))) (q (q (w 0x124454a465d81e2 0xaae01f82aa8d23 0xb941718dad0411 0xb940eb82168d4f) (w 0x1af63ca8873056a 0x822371c2930415 0x1da375c1df0932 0xadc62a4077813a)) (q (w 0xa3c03e85f28df7 0x18ac15b88d5001a 0x163408f81df0c52 0xa2c2ed85f68e1f) (w 0x15f425983c28e23 0x17ac312862912ca 0x47c0ef8211042a 0x47e1a8870f0b1a))))) (q (q (q (q (w 0x7ca10ac11b0df5 0x77403a83c38d4e 0xb1666f82c48df7 0x67e2d8819f0aa9) (w 0x12ea079c43301e5 0x10ce079846f1ac6 0x1a2a2aac29d1109 0xec432888a9082a)) (q (w 0x80220ac6370b7e 0xd4430145bf8326 0x165c0ee84ea8c07 0x6a4105465180ea) (w 0x1060ec8041042e 0x7aa345c50f059d 0x18941ef86650bba 0xd4460c812318aa))) (q (q (w 0x178c5f0860e83d7 0x17940eb85248e1f 0xce619c828c8a4b 0x5340ec82ab0401) (w 0x3e431282b3001a 0xa7419480e90592 0x12640ed85e0829b 0x14846a8881e83b3)) (q (w 0x76e6cc83e5050a 0x18dc5a882850529 0x33ea1f2c1db0922 0x18dc4158655063e) (w 0x17865ca89d4863f 0x181c306859d0511 0x16f414986108c0f 0x35945a2465588e6)))) (q (q (q (w 0x6e432a47258a3a 0x109442d86270152 0x327c5d785bb0946 0x33040be847701e2) (w 0x10962c2877e8153 0x177401b88cf0495 0x16ee14782168497 0x19a41b9863f0bd6)) (q (w 0x62c4aa46558cce 0x121403b84388e5f 0x268c5118a3b07f6 0x276203bc51d1082) (w 0x6d62e481b50726 0x23604681ad0401 0xe4e2488d651115 0x2c0c334843d0e49))) (q (q (w 0x173221cc51d0922 0xd440c4821501e2 0x1cee0c483768b93 0x1db65708dc707f5) (w 0xadc4b98d190255 0x163411382e50c4a 0x4ae1a885c903be 0x288c42083c507f5)) (q (w 0x183c1d9859c8eff 0xfea1d9c46b0bc6 0x62466083b51322 0x1e060c18d6a876b) (w 0x5ba020c0410405 0x11ac1fd47af82ae 0xa7401b894d0f67 0x1ee62ee8a830932)))))) (q (q (q (q (q (w 0x1ef623b85c30c19 0x11dc306841b0945 0x18fc1fd88d709e2 0x2a0c41a8ae10c46) (w 0x22c5db47c38bba 0x16740da800d024e 0x18946df85c30c22 0x14744b983f70c46)) (q (w 0xd4457183fb08ee 0xe440dc41b5956e 0x16740dcc62109e2 0x33041fd47e9929a) (w 0x1c15a86348fdb 0xdd42e6829d11ae 0x3c42eb400781ca 0x1fb22e6c18901ca))) (q (q (w 0x2dc22ebc993148a 0x1e2c2a0853d09ce 0xc6c42444e7931a 0x2b8c334851907f6) (w 0x1c403e800c8637 0x8ac118820a80fb 0x1a9c0d5856c8c6b 0x1a9e15b807c8adb)) (q (w 0x8023f6c1a911e1 0x1e42403c1dd00da 0x259a33bc8930cee 0x1fb2093c1dd024e) (w 0x7f40b343318662 0xcc631b89bb0662 0x20ba3f6ccc907e5 0x17c449481d8892)))) (q (q (q (w 0x14944ba482184ea 0x19aa292c3510a0a 0x19143dd482f8ba6 0x17623ddc4d509b6) (w 0x13bc2f045d9889a 0x140c67e83fb0a42 0x3ac2cf44ef9b3e 0x1b8a075c17d0112)) (q (w 0x18dc19945038352 0xb7412682008667 0x36541d883fa8bc3 0xa6c5ea43b19b32) (w 0xdd414387ce8dc7 0xf6410547cf8306 0x125c4bb81ad0b7a 0x2a644c483fb0a42))) (q (q (w 0x18421ecc597053a 0x120404380cd046e 0x2a641ec80b9031e 0x63a1ecc597053a) (w 0x239430789ad0902 0x216c4c388fb0bca 0x125e19283270652 0xd5403e82890dd5)) (q (w 0x203c1d182df0236 0xe8e2ee849903be 0x188412584191a61 0x1066541851d15be) (w 0x13da417c82f0bed 0x26da27bc58d0c52 0xd4417284f7009a 0x13de2c6862903be))))) (q (q (q (q (w 0x17744d8820707f5 0x16343128972840f 0x20e62f58bf29067 0x367c20a89b107f5) (w 0x12644a68206882b 0x1512103c29d0bba 0x1d2c4328a490ba6 0x77c60c811e8a8b)) (q (w 0x44c5e6411f86a2 0xf0a089c3490232 0x25844db8043009a 0x4660ef854b090e) (w 0x2f9a41dcc811975 0xd5e108835719b6 0xb84335855705b5 0x2d5216dc35705ca))) (q (q (w 0x17da1abcb8d04aa 0x18dc2d185c716c6 0x16de60d85b68aaf 0x1de0c4896900ed) (w 0x1b422e2c5c5103d 0x171e69783470692 0x8f2159c2b30c81 0x9ec58446419866)) (q (w 0xc0c28488ae9083 0x116c5dd8c5303aa 0x19b20eac3a1073e 0x1c2c34285490df2) (w 0x7d413281990706 0x19c0ea890712a2 0xe841cf845b0516 0x30e42fd871083ab)))) (q (q (q (w 0x293c1cf81d50b56 0x116c03388f51862 0xd445c341d5900a 0x2fbc2af81e883eb) (w 0x152631e83fa83d3 0x17ee28e8ae30cce 0x22a237cc3031455 0x212643884150bca)) (q (w 0x8f2426c5bd1b81 0x10941fd4859867e 0x6d2212c5dd1506 0x15da0dacdbf052e) (w 0x15de1a881eb17ba 0x2c4450280db1605 0x1dc44be886481b7 0x12440a980f50d9e))) (q (q (w 0x1eee3c487ba90bf 0x1dc42d18aaf0135 0x49425d83230376 0x18dc248843d0bda) (w 0x93c066409b8ba6 0xfec2f781bb0146 0x26e5bd809b07ee 0x218a092c0ff0ced)) (q (w 0x48c07884b701ca 0x286412c424f8922 0x812191ca691b3e 0xae21fbc1af08e6) (w 0x10f431684bb01c2 0x27a4450854d069a 0x38624886371b32 0x12ec17383c10b4d))))))) (q (q (q (q (q (q (w 0x218a15cc1df0ee2 0x353a1a6c0f501ce 0x8d41ac873b0476 0x1c3c07984730ba2) (w 0x198c27a863f0512 0x1c9421c85e30f5a 0x1e642d083230922 0x126420c40f39606)) (q (w 0xd6603c80cc8477 0xa240c68d4f013a 0xd5443983511696 0x10e42eb879901e6) (w 0x2c0c6b2898f087e 0x8ec39287ad09ea 0x28e204ec5a10922 0x153418f40e181c2))) (q (q (w 0x124427e890303b6 0x1dc4433800c81e7 0x165c0448db0863f 0x12de0ef8a56887b) (w 0x28d40408db31a9d 0xe141db8a5307ce 0x3ce1f280f28103 0x1f2040c4b30101)) (q (w 0x12640ef86531b42 0x17b60eb812e8b4f 0x156416d85cb1409 0x1af431b82e503be) (w 0x1d8216dc6bd066a 0xfea19ac7070d0e 0x182431085e71b1a 0x29a450245598c22)))) (q (q (q (w 0x11744d045ef84b2 0x19de3e587b119d2 0x1aca387c4d30bdd 0x1e441a28dab181e) (w 0x1c5c2ec875f0e0e 0x13943ee87490e9e 0x1c3c0a986430d9e 0xd0c083880282a7)) (q (w 0x217a272c0ed0f6a 0x155c3f346b387da 0x1c84383878d06c2 0x1f7432186b30e46) (w 0x281406d87cb0c6e 0xb64335455787fa 0x2d941cc85d30972 0x15342a385530fe2))) (q (q (w 0x1f6c31b84910fb2 0xcec3c6882e85b3 0x190c35985570e42 0x36c3e586370fba) (w 0x154e1fe8a05081a 0x226c3c4875b0a89 0x1c0438187050eca 0x1e343a545458dfe)) (q (w 0x9a41d785db0e42 0xd94183871505f6 0xfb422d879106c2 0xcec07a82b8875f) (w 0x15ac0ef8545075e 0x12942a987d905b2 0x13943e28a050922 0x54c1fe8407081a))))) (q (q (q (q (w 0x36c3ee87cb08b6 0x339c3e241538e1e 0x1af215cc0ed0f6a 0x18dc1b087e70b96) (w 0xb6419d82da85b3 0x26a16cc0f50ee2 0x2ca04dc0db086e 0xcc0bb869304d2)) (q (w 0x19ac19d879106ca 0xb6450283fb0136 0x1bcc38386370572 0x1d643c4875f0d5e) (w 0x1f743e5845b0a66 0x1ed406d86770176 0x176c151403381da 0xc1c17d87e704d2))) (q (q (w 0x1c1c31b836106ca 0x29da04dc5330ebe 0x77c3b882e7056e 0xcec1a187c501ea) (w 0x1244019856b0136 0x1f7406d87cb08b6 0xfc425e84bf0986 0xce38784d302a6)) (q (w 0xcd453888930271 0x1d7c02f87070d4a 0x26e28385331342 0x28bc4a2833f0fd9) (w 0x2bd45d782948167 0x2b5431b811d1692 0x12d205dc4910946 0x2ec3da8d4f0136)))) (q (q (q (w 0x36c3e5845b15aa 0x17bc3ee84910f6e 0x3946b0800c8137 0x134c04d40bb8922) (w 0x3b43da40338066 0x2fa20a9c7b70137 0xc2c3e282a7020e 0xcc3ef84df02a6)) (q (w 0x28bc07f892e82ef 0x1a7c3ad8b770e52 0xc2c5b087010e0a 0x104c06686768547) (w 0xad44518289083a 0x1a4421f82ab0116 0x281407a877112da 0x131a15cc1330a0e))) (q (q (w 0xa8c19d82b915aa 0x135426d87cb02ee 0x137c0a984910f6e 0x5de26980330fbe) (w 0xb9a15cc7351b65 0x15f4407815d0962 0xd0c3e281df14ae 0x12643e582a30676)) (q (w 0x54c15c81770bba 0x137c3db84d509b6 0x119a0a9c0330fbe 0x318c1ce80dd0e12) (w 0x1e241b382750fda 0x1d5c3ac87071136 0x17f206ec33f0ebe 0x2fec3f685071906)))))) (q (q (q (q (q (w 0x1f6a0aec5d90a66 0xa9415f40dd81ba 0xafe07a877082ef 0x3740ef817705ce) (w 0x1f140ae875f0d0e 0xcec1a18345067e 0x1f7422d830b0546 0x158a06ec7cb0136)) (q (w 0x33143e2415d890e 0x3d41a6896d0ee2 0x1edc0a980dd02ef 0x137c18584db09aa) (w 0x224a019c0330fbe 0x14443528c71147e 0x2164354875f0892 0x376151833f068a))) (q (q (w 0x21d407e82a50f29 0x8641368195124e 0xa8c1a187c501ba 0xf6c1fd40dd8616) (w 0x3743e541538bbe 0xc2c3db81770136 0x66c5ad88b88137 0x136c26a809a81bb)) (q (w 0x1f2a04dc03309be 0x17bc06d87dd1a1a 0x1f7c01984d30a0e 0x134c12c41778136) (w 0x5de0bb809b0fbe 0x1de20cac5ef0fb9 0x319c3008b2f0baa 0x1bfc381886d0f12)))) (q (q (q (w 0xc2413d845b13f6 0x1f6400187cb032a 0x1edc184837901ba 0x135c3ed87df01da) (w 0x1edc25180bb09ba 0x134c24880ed15aa 0x5dc3da809b0066 0x12446b28db28067)) (q (w 0x37601987d50137 0xd9c09c8821027d 0x5de37f869d06c2 0x134c24883950f31) (w 0x37401987d5032b 0xfec54183c481bb 0x2c6c3d6847d08ee 0x476078811c85b3))) (q (q (w 0xcc3ea80dd0f32 0x10842dc85588067 0x189412a866481bb 0x1a8212ac2e105ca) (w 0x350c09c83030f76 0xb9e1438a6485b7 0x1084239863901b9 0xe0a06eccab053a)) (q (w 0x3cc3c942fb8032 0x18dc2f780f383b6 0xc1e01987c709a6 0x77c2b28da109d9) (w 0x91612281d286cb 0x1eda1c1c5d30af5 0xc1c3ef84df01ea 0xbec16043af8faa))))) (q (q (q (q (w 0x1a7436e886d0583 0x211217dcdd100be 0x4e418a869d034e 0x41c15382fb1a86) (w 0xc7a0d3c54f0fbe 0x69a17dc60306a2 0x1b5c34c86b70e16 0x1f543ee845b0a22)) (q (w 0x1f7422d8107185e 0x90411e41a78faa 0x2bdc61c87870bee 0x21b440287890ebe) (w 0x116c34e86a10d4a 0x69c3ec81390b4a 0x41c3ea87df0fba 0xf8c22382da834f))) (q (q (w 0xe143ed8b9f16be 0x1f641fd808101ce 0x441a68a59029e 0x135426d81a70f96) (w 0xbec3e281070fba 0x137c3db83af0f6a 0x1f1c3ea83070fbe 0xd2435440818066)) (q (w 0x41c6a188030606 0xfec12b8a0c834f 0xf740508d9d1402 0x14c0318ce902fe) (w 0x109c224839d10de 0x14143e28107034e 0x1f2c14e82190656 0x350a050c2070fb6)))) (q (q (q (w 0x69e08381a7062a 0x8f602983dd19d1 0x69c1ce844910dd 0x1dc435e4257820e) (w 0x281411e82570f8a 0x136c1d780a112ee 0xae43e587b509aa 0xc1c3ef84df0f6e)) (q (w 0x20410387db0faa 0xb02040c0330f8e 0x1a7434c886d0e16 0x31c449486dd0a22) (w 0x19c15381071ab2 0xafe15f84b88143 0xe6415f85071a19 0x116c05087c511e6))) (q (q (w 0x1a7447540a18fba 0xd343ec85f512da 0x1f7405087cb0022 0x1edc26a84db0fbe) (w 0x1f6a050c7df09be 0x1f1412b836f03d2 0x256212bc7b500ce 0x35fc25c86250116)) (q (w 0x95c1a8877118d2 0xcac15c87cb01ea 0x8e2045c977052e 0x29c2e180f5037a) (w 0x19a431e85e307f6 0x35643e2835118d2 0x25dc195808b0fb2 0x22e15c87cb0f6a))))))))) (q (q (q (q (q (q (q (q (w 0x1edc15c8d070f95 0xf404740a789be 0x3d41ee80a3019e 0x11743d8817f0542) (w 0x141c50280a7088e 0x1f1c26a84db0116 0x28415c87cb0066 0x137c3db87b50102)) (q (w 0xf63ea83070fbe 0x9603580250f89 0x1ae28b851b1579 0x14f2040c1950079) (w 0x134c28e80810306 0xf601e80330f8e 0x17fa040c7510fb1 0x19c13e845f11b6))) (q (q (w 0x19bc38f8a428117 0x22c2e9813f0d42 0x22e033827d08be 0x1cc2047c51d0139) (w 0x134c2488ad50bf2 0x27601987c7007a 0xa9c4b881db0fb1 0x343ed86490f8a)) (q (w 0x128c07280bb06f2 0xf4269849115aa 0x2743ef80330f8e 0x28607687b6813b) (w 0x1f5404e80a389be 0x2ec3bf409d807a 0x1f1c01e85a101e2 0x1f62019c09d0066)))) (q (q (q (w 0xea43e585a5168e 0x1a1c3aa87ab1192 0x27d43e5403d992a 0x2760d887d906ca) (w 0x1f12053c63701e5 0xf458740f387ca 0x1aa201ec3170066 0x1e2454b8c1b01f6)) (q (w 0x18c431985ad10f2 0x23043a987590c26 0x116c4648acb1162 0x2b5417d40fb8f96) (w 0x1f7401e87c50922 0x1edc3ea80a70fbe 0xb2c29180e0807b 0x240c01e828501e6))) (q (q (w 0x15bc0a48698807b 0x287c20583810e16 0x1d9c3ad849b02b6 0x1eac3d287a90d56) (w 0x169415e83a90346 0x3ec1e580030fb2 0x29e18b80330fb6 0xea43e585a506d9)) (q (w 0x1a1c3aa87ab1192 0x38618b8b0f0cfe 0x3843e2809d05f5 0xf43ef8317014e) (w 0x1f743ea80330f6e 0x41c40087ca807b 0x2e7c61f8d8a813b 0x3d41fd838501ce))))) (q (q (q (q (w 0x27450b834d029e 0x12443ee8033020e 0x2763da87d5007a 0x2743e286031b65) (w 0x2cec142403d807a 0xa7406e84730b72 0x2e246cf8a1a813b 0xc5c08386e0814f)) (q (w 0xa9c3db80a70fbe 0xb942f6836e814f 0x1704219828481bb 0xa7406e8c5714ba) (w 0x9c10040dd8922 0x1e414e812f03ae 0x17ca013c0dd0ee2 0x9c1b78c5705ba))) (q (q (w 0xa7406e877100f2 0x3242013c999031e 0x13ac24781d718ae 0xa742cb8481010e) (w 0x11ec05c835881bb 0x8cc5028523001a 0xb8435e8959056e 0x11ec04f80cc81c3)) (q (w 0xfea04fca0514fa 0x8cc2f1825b0c76 0x31a44bb86690c7a 0x3843b88079013e) (w 0xd4419c83d9031e 0xa741af85050c06 0x1ed405387c5004e 0x9e01e8207007a)))) (q (q (q (w 0x41c401833b140d 0x1ed401e80271732 0x315c0b28a5c80f3 0x1e43e2899906de) (w 0x9c01e829d065e 0x33a422e890a80f3 0x14b204fc7cb0f62 0x33a422e80c102e6)) (q (w 0xa0c15c87b10f96 0x1d7c6ce86850db2 0x1a9419d83490d2a 0xbe418183150d42) (w 0xcc6a181391006 0x1ed408385f106b6 0x1f7c013803d0faa 0x81c292407980f2))) (q (q (w 0xf401380790f8a 0xf606d87de804f 0x23243af86f319cd 0x1f543e387dd0f96) (w 0x21543d540798066 0x36c3ef85a5117e 0x1f7401980030fb2 0x1ed403c80270f8e)) (q (w 0x17c0924079804e 0x362c19a813f005e 0x23243af87070d4a 0x1f1c3e587dd08b6) (w 0x24da053c0330faa 0x1f6406d87df1656 0x1ed43ee80330006 0x3842c487b681c3)))))) (q (q (q (q (q (w 0x1f1c03c87c5014e 0x17ba03cc7b5004e 0xc8a053cd9f050a 0x1d7c3ef852f0a0e) (w 0xcc34e86a5192a 0x342c40e8dc481c3 0x224c1b040f38a5e 0x3cc3af8707066a)) (q (w 0xbc02f80ff0cf2 0xcc0708139027e 0x9c3db87c70612 0x1f2c03c87d50f6a) (w 0x3ee28085ee81e7 0x1d7c29780c90a69 0x1a8c35288050e0a 0x142c15140c98d3a))) (q (q (w 0xcc2978c330686 0xc2c47080fb0fbe 0x1f543e380fb0fbe 0x5c429740ff8f96) (w 0x4e437f875516c2 0xcc064830b0cfe 0x1f543e384ef0fbe 0x1e407980ff0f8a)) (q (w 0x2812013c7b5004e 0x3f4029888f1b62 0x165c0708139027e 0x3cc15c87b681e7) (w 0x1f543da8079004e 0x1e66a987ca804f 0xc3ec89e10079 0x1ed401987b700f2)))) (q (q (q (w 0xf63ee80270faa 0x1f543da803300f1 0x4a203cc7dd004e 0x39c1c284750ce2) (w 0x25b407a83fb0ee2 0x1ec41a6814f14b2 0x36c3ef85a51156 0x1e400187d90336)) (q (w 0x9c3ea87b5007a 0x38409f403d8fba 0xf401387cb00ce 0xf203cc7b50faa) (w 0x113c29840e1814e 0x4d4082816d0e52 0x1572079c0610126 0x120415080cd00a6))) (q (q (w 0xf7c05c80f30f62 0x2e604885f10f8e 0x1a3c110805d0e89 0xe9c6d7894714c2) (w 0x103c31786310172 0x57c51683a90c96 0x1cd43b487ab02b6 0x1b94343868314b2)) (q (w 0x1bfc34e86c50eaa 0xc5c64a8ccf1262 0x1f640cd80e10fbe 0xcc3db80790006) (w 0xf401387d50f6a 0x25dc195837680bb 0x1fac150817f0a0e 0x1ed401987cb013e))))) (q (q (q (q (w 0x17401e80270faa 0x17401e87c70572 0x32407d87de80f3 0xcc3e58067027e) (w 0x1f543da80790572 0x9e02e803d004e 0x4140b482630181 0x51c0308093026a)) (q (w 0x36dc004808c807b 0x9cc1b583510fde 0xef41ff80290872 0x1e646b283951796) (w 0x150a004c0270922 0x29145e5805d88da 0x10e2014c18b0052 0x2c3c3e2883306a2))) (q (q (w 0x169432787ab0d0e 0x1f7401980090fb2 0x943ef87b7062e 0x337c5874009804e) (w 0x14745804079862e 0x263e38009004e 0x3f43db83171b91 0xcc28e87991602)) (q (w 0x1f2c03380250fbe 0x1f1c00480270f6a 0x23608380788013 0x2601385a10011) (w 0x34c067825b1875 0xdd462b8233046a 0x27e241818b1336 0x24047c08f004d)))) (q (q (q (w 0x60c04687b68173 0x943ef87b50bae 0x1f1401387c70012 0x2363da80b900ce) (w 0x56c0af80bd0079 0x1b9c34a86a30d06 0x66c1cb8ccf0dca 0x6d201ec31700ce)) (q (w 0x1edc01e87d91afe 0x175c01481830f62 0x943ef87b50066 0x2e401387c70012) (w 0x9c2d087cb011a 0x30346a78aa68013 0x17c3a24029804e 0x5c44486170442))) (q (q (w 0x1b4c368868f0d6a 0x251c1b0826905d6 0x1bfc0ad815f0846 0x19fc51886a30d06) (w 0x153c01487df1262 0x1ed43ee87cb0066 0x5e00487b70612 0x12446068d4f1381)) (q (w 0x15c3a24029804e 0x9a40ad8687189e 0x1a8c34183ab0f56 0x24c430b88bf11b2) (w 0x1f6401487df0b4a 0xcc3db8309002e 0x1f743e587b50012 0xa66ec8026802f))))))) (q (q (q (q (q (q (w 0x5c01ec09b004d 0xa641d94017811e 0xef43e28873031a 0x13c45e580790bf6) (w 0x1e6416c85d701fa 0xa43ef8dd30fba 0x9c01987b70612 0x5c033800906b6)) (q (w 0x168401e87b50f96 0x133c0064009804e 0xa543fd8284802f 0x1f1c31b849103b6) (w 0xa608e8690804f 0xa458285071085 0x12443ef83170066 0xf63db87d50012))) (q (q (w 0x2401e80f10175 0x9c3e587d508b6 0x17e466140278fba 0x36c013403d8f8e) (w 0xf601e800880af 0xf44f080210fb1 0x1f7c3ee80090f6e 0x3312010c02700ae)) (q (w 0x15e3db80278612 0x166414881ad100d 0x7742cf83c30322 0x48c43480f100e2) (w 0x15c3e281230d7a 0x17e010835b0012 0x141c5a583f90f89 0xd9c382875b0a62)))) (q (q (q (w 0xcc3ed805f04f6 0x843db83090012 0x1f543ee87cb08b6 0x1c602b802080bf) (w 0x160a046c3c11725 0x18a404684bb0cc2 0x368417282e310fe 0x1c43e2812303be)) (q (w 0x28ea038c05f0012 0x1d6c298850701e2 0x1c413d83670e0a 0xcc3e5845b00be) (w 0x1edc18487dd0012 0x22fa02fc7d50042 0x1f7c2d287e11052 0xcc00187d901b6))) (q (q (w 0xfd2038c3090fba 0x93c3e2408d8a46 0x1edc010805f00e2 0x1dfc00440218012) (w 0x1c614d820080bf 0x243e3807700bd 0x1e6407e8be880bf 0x8402f82a70612)) (q (w 0x1f94004405f8f6e 0x8402f80778f8a 0x482010c0210b42 0x124407880290556) (w 0x82014c7c70012 0x8202fc7c7040e 0x3c400b408f814e 0x5e2488d6102a6))))) (q (q (q (q (w 0x24ac04a80931061 0x8d43f7409b80ca 0x11ec1ba83770c1a 0x51c04d87b1030a) (w 0x19bc24d815b028a 0x34d437386830dca 0x2bec4d883fb062e 0x5c3ec85dd14fe)) (q (w 0x1edc00480330922 0x23c3ef87d50042 0x1f2c3e2802900be 0x192443440178f8e) (w 0xa1452e40298012 0x169c32481ea80bf 0x5c00480290042 0x6242eb40178f8e))) (q (q (w 0x8400487c7002e 0x18ea014c057002f 0x1af40c88293014a 0x257a04dc123180e) (w 0x56c2988d810892 0x1a0c3ad86ff068a 0xc244988c95074e 0x28141fe809b0173)) (q (w 0x124283808f0fbe 0x21a45a5896d0556 0x1f2c01087b70066 0x1f14091801706b6) (w 0x1263ea80090052 0x1de024802900ed 0x2401485a70f89 0x2e2024c0490042)))) (q (q (q (w 0x2d2c2838a0507fa 0x1243db87cb0066 0x1f7c00480290f8a 0xa63ea8017011e) (w 0x84014823b00ed 0x1f645ff87c48093 0x1614545806504f2 0x2e9420c88110f62)) (q (w 0x12403b85dd0a3a 0x1f2c00b83090052 0x5e01087b70012 0x922014c0730fb1) (w 0x2fe467183470ede 0x355c69b83170b62 0x1cc05387d90fbe 0x1f1400b80210f6e))) (q (q (w 0x843e3803d0aee 0xf63ed8009002e 0x2d24129809b07f5 0x1f140918653011a) (w 0x842cb808900ae 0xd6c00480170796 0x66c63e4049807a 0x29c3ec85070fbe)) (q (w 0x2401980731696 0x1edc18480170042 0xf402480570f8a 0x2c745c940218faa) (w 0x2400b80211666 0x2407680170b42 0x50c071807c8013 0x860f08d28802f)))))) (q (q (q (q (q (w 0xce28d899500d5 0x82a01ec08708fd 0x4da024c203063a 0x30e40b7406b99d2) (w 0x1c6c38c8687100a 0x101c2008c310e46 0x22c3d84077881a 0x1f543e3818b0117)) (q (w 0x23e00c861e811b 0x1f146328d231719 0x209c2d182f91a8e 0x243e984d3103e) (w 0x1f2c01287d508b6 0x1d4c3fe87f88137 0x1f541cf809b1192 0x1f7c01580250fb6))) (q (q (w 0x1f2c3e387dd0fa6 0x25d204dc7b50012 0x60c32a86690bd6 0x2ee0048dda8173) (w 0x14545ef40bd8f8a 0x2f605e87b4819f 0x17dc30082410501 0x1bbc3c480d39946)) (q (w 0x1954203833b17da 0x1f4c08787dd019e 0x60c58c84470012 0x141c3db87c70faa) (w 0x38403b80ce81c3 0x1ed43e587d30a1e 0xbe400487c50fb6 0xc5c32283150606)))) (q (q (q (w 0x277a067c09b017a 0x21b4351873f0026 0x74a070c6ed0de2 0x2fb41a48c931556) (w 0x116c26d80e105a6 0xc54181810f054e 0x2fb41a4868481c7 0xa9c27180e10e92)) (q (w 0x1e0c06940e1821e 0x1dc3b6833b16ea 0x3841fe84070802 0x191406780e30faa) (w 0x2f418b8303062a 0x1f743e987c5021e 0x26c3da80090f96 0x2408040778fb6))) (q (q (w 0x36a40268382819f 0x128c3ec8db306f2 0x18a4315848705ca 0x1f740ef858d09ee) (w 0x137c3db8aab06a2 0x1ed400487d308b6 0x38626987cb0fba 0x2342a1846d0115)) (q (w 0x4ac3a887d90a96 0x1f7407087d5156e 0x134c04d87b50f96 0x33a436d408b8f8e) (w 0x163431586e30946 0x2aac046c3510f96 0x1f743e9845b019e 0x134c3da80090f96))))) (q (q (q (q (w 0x38618b87b705f2 0x1edc07082270fa9 0x1f1c03b808b062e 0x2aba03bc7db0136) (w 0xc0c32283730bb6 0xcec1218b0f05f2 0x20143c48bed05ea 0x1ce439e86f30d0e)) (q (w 0x43c45d84a90e82 0x243e987c5054e 0x1edc11381830fba 0x18c425f84c10faa) (w 0x1dc1f884d509b2 0x1de04d87b50f8e 0x22e004879b0fa5 0x3860048d490fa5))) (q (q (w 0x38e00480c30fa5 0x2e4079c33b1005 0x243e987c5021e 0x1a6c436816e8173) (w 0x1f4c05c8af90d3a 0x38c05cc7c50012 0x1ed43e587c70a0e 0x26c18b87b70606)) (q (w 0x37440b7811281eb 0x1a1c3fe8b751802 0x43c3af87530d4a 0xe6c0d340fb8606) (w 0x33a440c83d30916 0x1f1408787cb0f62 0x1e2c1fe80090fa6 0x2e40c187b512ae)))) (q (q (q (w 0x3d407d8c410faa 0x1f6c3e587c70fba 0x1f4c3da87c500ee 0x1edc18182f90012) (w 0x2e604d80bd062e 0x1d44311838f0fb1 0x2adc570812b18d2 0xd443ed87dd01c6)) (q (w 0x2c0407140bd8a0e 0x141c05e83170f6e 0x38607087b4817b 0x1b8c64383710b1d) (w 0x77c2c6808d0c52 0x1f743e5845b06a2 0x1b2c44d878903aa 0x1d7c3aa87570eb2))) (q (q (w 0x1f4c3ea845b0a56 0x1ed400487cb0fba 0xc5c3db82f90596 0xc5c3db822701c2) (w 0x2e43ed80bd01c2 0x1de03b809b0f8e 0x34a046c73f0c8d 0x101c20088650e3a)) (q (w 0xc0c18a864517be 0x12fc28a80bb062e 0x1f2c677810f073e 0x1f1406780090fa6) (w 0x1ed43ee809b00ee 0x1be45fd864e8173 0x19a42e989530f3e 0x43c28985150116)))))))) (q (q (q (q (q (w 0x1f4c1cf890f039a 0x1f1428387cb0012 0x1ed43ee809b00ee 0xa6c242408b8172) (w 0x23205dcb2106e6 0x2fb449186f10f3e 0x2fec1fe80bb0676 0x2c6428985150f3a)) (q (w 0xc543db86d30306 0x22c17c83170606 0x141c06787d50172 0x33bc087809b0f8e) (w 0x1f4c1cf890f039a 0x1f2c3ee87b50012 0x215a045c7c500ee 0xbe4587408d821e))) (q (q (w 0x1edc14d817f06e6 0x2fb46af858f0676 0x1cf437986870e3e 0x1f1c04581fb0e82) (w 0x43c153839f0136 0x1f1400487d319de 0x1f2c3ee80770f6a 0x1f4c64687d48117)) (q (w 0x1f2c3ee87b50012 0x11b44f5892c8137 0x1a6c03581370316 0x1f4c1cf810912a6) (w 0x18fc55b87cb0012 0xd4433485d30cce 0x1ed43348b7b0f8e 0x1dc04d83510ad6)))) (q (q (q (w 0x17205cc08b0f8e 0x1cf438f858f0316 0x141c28f8bcb0b0e 0x1ed404d8ab70172) (w 0x1dc00487d3073e 0x1f1c04587cb0fba 0xc401c8c7e80bb 0x113447f40318e1a)) (q (w 0xa9c01880398862 0x11340d34031821e 0x135426d80310f42 0x1f4c3e2810f0796) (w 0x234203bc5a50012 0x1dc04c8ac90062 0x443ec85a5019e 0x43c3ef83cb0fba))) (q (q (w 0xc600487d30f8a 0x1edc3b683170f35 0x1743da8b0108e2 0x243e9802b0fbe) (w 0x12cc1f540778f8e 0x1ec403c805300c2 0xe140c1818b0f6e 0x243e9810f09ce)) (q (w 0x1dc28c878b16e2 0x1ed43e280310faa 0xac3ef805d0f8e 0xc600487d30fb6) (w 0x163415b84ed0ac9 0x1541328ba080ef 0x1fcc01c870d0d52 0xf2c26a84db0212))))) (q (q (q (q (w 0x66c06785a50f6a 0x1f643a883150606 0x174018801100ee 0xac3ef87dd0f8e) (w 0xe600487d30fb6 0xe44f187551685 0x1f642d280770336 0x1f7c02e87c70022)) (q (w 0x1f4c01887db0056 0x322201cc7dd0012 0x62c3ec87b10b4a 0x1ed427380110256) (w 0xac3ef805d0fba 0xc400487d30fb6 0xc63e380390faa 0xbe43af8cf5104d))) (q (q (w 0x1f5456886e10d4a 0xa9c3e387df004a 0xe600487d3021e 0x1de0878ca5034d) (w 0x1da03cca9b1011 0xe408780991592 0x1eda03bc0090fa6 0x139c0c18d47062e)) (q (w 0x1f1c3ee80770faa 0x243e980310072 0x97203bc7b500ba 0x946328b510006) (w 0x287a045c7c70fbe 0x1a743b289490c3e 0x26e65285a50272 0x1f4c26a84db0212)))) (q (q (q (w 0x190c00887d90796 0x1f14269808b0fba 0x1ed402e803100ee 0xc5c5c740118012) (w 0x4243db85070173 0x139c5b881830a72 0x1f4c00887d5156e 0x1f14269808b0f8e)) (q (w 0x243da805d00ee 0x2ee28f82548023 0x1f1c3ef87630115 0x1f642d280788117) (w 0x1f7400487d30006 0x243e9808b0212 0x1dc3e28011019e 0x2bc2008c05d0f6a))) (q (q (w 0x60c68c87d10176 0x2400887d509ce 0xd44018856b00ba 0x4603b87c50f8e) (w 0x243e9850f1a91 0x152c0ae40318616 0xac01887de80bb 0x4400487d30063)) (q (w 0x1f4a03bc7db0f6a 0x1f2c3ee8009191a 0x22e1848b8e80f3 0x329436788151a49) (w 0x1a1c009408b8116 0x12343af8bd30d4a 0x1cdc297861d0916 0x9c08b11a2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178279083316243392578520743945),(1,1876169),(2,216055242866692),(3,596756619291480130677002993817),(4,1761333),(8,131951596404789),(9,168798831427554317771248825722701237919766),(11,720662262310944808),(13,15975186632399147565061),(14,37782510954693659117985814),(15,15369576500),(16,69823804943393746922299432),(17,4787215711312213236697871264686121),(18,16980385985),(19,35737819324445),(20,16174882916),(21,1139537709519003701),(24,69821074329840239516229657),(25,1031448024693031127),(26,1022627332297918447693813170216),(27,1085495069048963248),(28,558481541857452057),(29,8412152194057900466201),(30,8560302670631463428136),(32,70124560519167615516966952),(36,70126183859674299409661992),(43,85766269493301),(46,1062976521021718568),(47,1139543210701889709),(52,37783101313557161721536541),(53,1261117856490397718),(54,79723788034088),(56,7121190900159715803176),(57,16175112393),(58,110510113611816),(59,1080947480298528821),(60,8855337931937417699353),(62,84122438541352),(63,123709018439840),(64,8412278309691410784297),(65,84122371432488),(66,62871559080369843699064974),(67,110510650499112),(68,110511187370024),(70,279805582297442755326731804697),(71,3320765255824928448549),(76,4612194978517433819161),(77,1393950399653871419819800182093300796823379990),(78,1139543212245393448),(79,8892344059559316684945),(80,1253404),(81,84121028927581),(83,16980517079),(84,596756318240751974969543073945),(85,139103322161207),(88,8412152194607723388953),(89,279801652587471656092157812758),(92,37782400242685325691002902),(95,11806281034482084618249),(97,15033163863),(98,139102986428599),(99,117659958190103),(100,10367633172710677815349),(103,6510338101),(104,4169401057655868891191),(106,391848905400557597),(107,1932092072253431827),(108,53332152991769),(109,16980304073),(110,76473450326598463559704616),(111,1819489987679600669),(112,83569192435765),(116,1204276),(117,8301940157310250983464),(119,127008962437172),(121,860217768954503190),(123,1286196),(124,1089588),(129,626470203914072468239722709045),(133,51509674068472335329081600336944316420),(134,53171655409922863994545649049615736890),(140,8523427204029648134184),(143,1040437629076840488),(147,968374534258720808),(150,117659959230615),(151,139101174472878),(165,89464237222577361268318233),(166,76473450389648857067061288),(169,1085494519159013591),(171,1396163717200535605),(176,12483567771),(177,279804977834438360323194036232),(179,9335178533160573436076),(186,7261865243327452568210673878007849),(187,15348200016220776792089),(206,8191322758107861549202),(207,13134644785966536368173),(211,37782252628212985497034777),(212,95118829191208),(213,95118829854760),(214,125905692565544),(215,125905154768936),(216,127008962027560),(217,125905692565556),(219,8560320698770512724020),(220,75868987542909532200411177),(221,80274080735272),(223,1026915284114505781),(229,1042376646607885936211198812185),(231,1765472634030112814),(232,17531416839961858464342022),(236,1085494518957334568),(237,139103590604993),(238,100616522227752),(239,127005875298344),(240,127004801294376),(244,8892371100948827127849),(247,193522435891291),(248,8892371100950370779329),(249,1044926384022028328),(250,869295345208860817),(253,12618536826695666352150),(254,1031427681042202664),(255,128104984256552),(256,792724804889280552),(257,1044931881714614312),(258,8560081975006121230376),(259,1085494518219284520),(260,1044931881714384936),(261,1044931881580167208),(263,216057927548972),(266,106115154256019),(270,15385147562958698979373),(271,1040437629076996246),(273,130870204740245898366582796),(274,1031448572636569773),(276,995409880348672136),(283,138554371768461),(285,1085494518890553384),(286,72845344697677667574685705),(287,132507124637873),(290,30829748420665970717220870),(293,1130536013192290512),(294,12819341489),(296,8892362092100639424552),(300,16980361436),(301,16040190086),(307,34155954870281758744846361),(311,932355636938809479),(322,16980353230),(323,106114751782952),(324,132503634845736),(325,13577366650331427348521),(326,132504104698031),(327,106114751766568),(328,97318390079528),(329,132503030833192),(330,9335178533160573698258),(334,132504104607784),(335,132503030603816),(340,13577871053489223245841),(344,12282388532),(345,1017933926738911284),(349,139104060186676),(350,37783101291044111051563044),(354,2213847999418284032008),(355,9335115476717939490868),(356,103366039732276),(358,2292152473992968654439164059787272),(359,1860038328989442086),(364,132506252443863),(371,869298094457872424),(372,1130534363924848806),(374,1085494517548261569),(375,139101979811892),(376,16980386011),(377,124258908332187),(379,16980345005),(383,175930249584699),(391,1265580220942393389),(397,1085498367181136062),(400,139100906020916),(402,106115557072948),(403,106115556941876),(404,139101174472756),(406,139101174423725),(408,1139542659401416744),(409,139103321694260),(411,7084401006900166230069),(412,9298244486774427713589),(421,139102046986428),(423,1031430430359216180),(427,76473413563721852831326358),(445,54500396573407023767544348508111831044),(451,4612194975767178158121),(452,31133049903827740552118294),(457,15101255732),(459,3726512548007251353608),(465,1085494516071473192),(468,14020088505352818434077),(470,14942322109752514502662),(472,76473413563734498691522748),(473,596756620472148321934062755881),(474,132506252222617),(478,15503909071),(479,1040455772629557383),(481,8560113500202573299752),(483,1085494518890438832),(486,913633904873680445237696315396),(489,1004350550357254152),(491,14967087313),(495,137455128289455),(503,12396716470724299653136),(505,224306412503116),(507,72846230033291969760231464),(513,7708107968795103873711117114548284),(516,3726571094802541256709),(520,126941195970631135958433804),(522,1139543212849553460),(527,436896997912944648),(528,1139548160853319900),(530,1085494519159070926),(533,1878069771338522677),(534,1657386792527716400),(541,563009333559517271),(542,1085480223628271656),(544,6287762396230307252567783200038930),(561,85770296107069),(562,72845197002109745213046920),(566,123709689569425),(569,132506789388328),(579,128108608659496),(586,128108474212392),(587,72846340826361249666564148),(588,132506789404712),(589,10478313637150787346444),(590,125909182521497),(597,1540298698364862486),(600,122608969900183),(601,128108608430120),(603,8892375605648435896360),(610,2535578530158825217407875826237448),(612,129661795582611912733114394),(613,1080992019110232105),(614,1080992019110461481),(627,15101141152),(628,8560320698773867495464),(630,110510717607976),(635,70126220897290830319378472),(636,123710025212061),(637,76171219038349435975893189),(639,8892235975917911089192),(641,8892375573758436868136),(642,1085493966987034807),(660,89464311009554755215458329),(676,16846012620),(680,126034243265919892595023877),(682,9335137974920638832680),(685,4612172460518827008029),(687,132506655170695),(688,1085494519158644900),(692,1085495068914720932),(694,574459492967980442753128529960),(695,1585329197751697487),(698,13208620918393862373446),(700,8560325195776761331845),(703,8892267502764704342056),(707,12618536826695666352153),(709,124826092160020613624643613),(711,12101964911451361034265),(712,124828712093098680770961433),(713,60451604151969932248580121),(714,4612172442925298802710),(715,132506789158952),(717,855784546460819496),(718,1049465172316979241),(720,15101255881),(724,34156176249234388490338350),(729,33853944789819433645621292),(730,188022595969049),(731,500916249433723415501315242020418378645548),(733,869296994543583272),(735,792724803009445925),(738,139103590645965),(739,119695093370896159730745348),(740,123708011634841),(742,1013416031312617512),(744,1135037413527888044),(747,132506252402848),(748,193521630584911),(749,4095636594410358423596),(751,1085494519158989007),(752,57733181580107307199561768),(770,1085495069048840375),(771,596759038729719519000762319034),(773,1130509621624316057),(783,3320765255824928448516),(794,1067480666646577192),(800,106390084248995094684090412),(808,8892235973168259457064),(811,8707908163813708087502),(812,423386197419933721),(813,194067493494792),(814,100616052613256),(815,22065294563952729677660177),(822,213856219611140),(823,3481897),(825,13208332681418425950249),(826,9335097462319832473764),(828,224851335888900),(829,1126024165750956215),(830,37780887443024900887068680),(831,1878069770264739893),(832,31133308234815862091358230),(833,3514653),(834,213858904293420),(835,3547445),(836,3579091739246523285552),(837,1860039978256883750),(838,15385147558008749203492),(842,3481873),(843,126035017979635242799349786),(849,3514649),(850,3547417),(851,824257148368265256),(852,3320765255823988736044),(853,3547421),(854,11363757328498919055401),(855,3547423),(860,3350821),(862,100616857894952),(863,1328599824433487878),(864,1711436585126035507),(865,50476379540005569981259798),(867,3449129),(868,1771072099553237975048),(870,216060075294796),(874,224854020571180),(875,222657145061452),(880,270245118056013846),(884,911234489795985226393683623982),(885,8892371075659052679208),(889,3547447),(890,124826092304153396034289690),(891,126035128804232467466305562),(893,8560194574341714796584),(899,3547457),(902,30830929165428868883472390),(904,61147023387113680251499777186010087465),(905,176475307450376),(911,3481929),(915,139104395944136),(917,4169459609949992255536),(918,3210026233041367990301),(919,123708011323444),(925,1013416031648350361),(927,3514711),(929,93089501958331363368345606),(931,4612194980714980483113),(934,100615582834820),(941,3514721),(942,139103724642367),(946,3416421),(947,3449189),(948,3481957),(952,118209782145156),(953,3481959),(957,4612122915424361234461),(960,8301904132362797957277),(964,3481969),(965,15101321420),(969,9335178533160573698252),(970,100617260728470),(971,111225787599526599590420497),(976,3579091736498750930966),(977,1396163717603188789),(982,132506252443855),(983,68627683591982260298209931472828440601),(985,1085491219885859020),(988,1085494518890373160),(990,8892402623948134940845),(991,15238136561421620133910),(992,1031430429486719028),(993,1085494518890373310),(999,1013416031782412328),(1008,175926223011895),(1009,12618036868861838114889),(1012,41709417017795195801356150889268027433),(1015,12953575596),(1017,423386198426460182),(1018,3468379737509561810952),(1019,436896997308571656),(1020,1540284404713701401),(1021,139102651039951),(1022,3383639),(1023,3383607),(1024,4169401060404647632918),(1025,279253417023709206),(1026,3416445),(1027,6752301054681798467624),(1029,4612235513113774637133),(1030,11437445230550092947481),(1032,15973728467),(1033,1139542662422733010),(1035,51682885181459),(1037,1540282755446104086),(1041,255041944922882352690147565590),(1042,13208377720165559361615),(1043,16980345020),(1045,139102986444852),(1046,3579091739247999860806),(1050,137455128600766),(1051,255044968012316256243475070993),(1052,1044962122311000199),(1053,6936799510801379760661065411739652),(1054,34155733495842075348271145),(1055,29319919473864323361112112),(1056,1441214007528054825),(1059,1040449725517078678),(1060,1139543212245573684),(1061,16980476092),(1062,8892362091551220170925),(1063,170978420686903),(1064,2398355985748044677156),(1065,940927525705320017646215241781),(1067,34155954870293305093595158),(1069,1253428),(1070,1139543212245614780),(1073,968384434159108228),(1077,105015844151461),(1078,3416373),(1079,2951807853050911178760),(1080,139104396026044),(1081,12819292332),(1083,12987070839973862776861),(1084,3383655),(1086,9335137999664684245200),(1087,116010759012502),(1088,16980385980),(1089,76171219038349435975631013),(1092,4612235508163488948260),(1093,1097780),(1094,4169419059958408093725),(1095,14899929238),(1096,226503757905980),(1099,2629929),(1101,3449161),(1102,1585335794821480477),(1103,3579091732649990471688),(1108,139100905914420),(1110,1589839394113216572),(1111,4612122919274396909628),(1114,15385147569556372815908),(1118,10920927384338698674214),(1121,1085473625350602909),(1122,3579091739246523301948),(1123,869291495843684413),(1124,1585329197751697481),(1126,4612235510914549817373),(1127,1085498367650955437),(1129,1085494518890438849),(1130,1017928976788996268),(1131,132504104681649),(1134,7707912408426216663415356075507772),(1135,15237379927543271047187),(1137,218254266122244),(1139,1261030437330010129),(1142,1711436586065436741),(1143,391847256468676661),(1144,103366375276596),(1145,4169401049959085973529),(1148,15385147569556373078084),(1149,106115557081140),(1150,4612140932571649646633),(1151,4169459615997507649616),(1152,4169450602750603296816),(1157,436899746758729736),(1158,2287643984011888607240),(1159,3800421130838347137049),(1160,56829324605287432133439569433671221335),(1161,3210026233041032257544),(1162,21542150166),(1163,292768063860973590),(1164,1396151622304055321),(1165,16980492478),(1167,11437445226701668032534),(1169,15237402456538739040278),(1170,1139543209829457972),(1172,1261048030589820950),(1173,10920927384338228887560),(1176,1927609366165815349),(1177,137454121574547),(1178,4169401060404647632904),(1180,4612235510914549719069),(1181,14020088513050473963612),(1182,279805582297442758076450619465),(1183,11806425149670295044113),(1186,292766964349345814),(1188,1878060425019826181),(1191,328789163828887577),(1193,15237506057473788264470),(1195,106115489857681),(1198,8301940165559205372040),(1199,2878034374362090676251),(1201,117657945956485),(1202,8523413684433733386406),(1205,69288544861294173983790269972288438301),(1207,33853243727977340482420752),(1211,132506050896044),(1212,1013416030843027613),(1213,109413689344135),(1215,15237474527328594370598),(1218,91819959591047),(1219,132504104468532),(1227,963870386554085509),(1228,1139543209829392544),(1231,106115154460838),(1234,1044962122310688903),(1235,1071983718196297894),(1236,124807187562548),(1241,1085494519158644788),(1242,34155733495824480477560849),(1245,139100905988148),(1247,1612349146651205670),(1250,103366039478324),(1251,7261379967809664439706084396597321),(1252,106115154108468),(1254,8892371098750474584199),(1257,309519165702405851792303161361),(1258,132506050814124),(1259,37782510824074426181722137),(1260,1130533264211607716),(1261,11438120850210939134005),(1262,106114684526745),(1264,4612194980714175078429),(1265,15385147566807594008612),(1266,37783101282034713646080029),(1268,16980361406),(1271,1837530776884428881),(1272,1139540462862303411),(1273,13577312604387119865903),(1276,1711436585126076507),(1277,1441214007528095785),(1279,13208364209366475923529),(1282,14967038156),(1284,1139543211641258036),(1285,292768064666279944),(1286,120410953269398),(1287,153935319080968),(1288,7674777890300112208007),(1290,37782916652445147639242774),(1293,16980230332),(1295,13134644792563942072388),(1298,1950110319858892822),(1302,1711436584052023325),(1304,563012082002829357),(1306,70126220915305778919956615),(1315,1265573624208392209),(1318,15385147566807593812028),(1320,10920927381589449711621),(1325,139104395690157),(1327,9298244508218461790415),(1332,16980517069),(1333,13134644785966536564809),(1334,1396151622304153625),(1335,1067478469435760772),(1336,1441187619047645213),(1337,4169292959169311481881),(1338,14698602694),(1340,1585320401457192977),(1343,132506654875825),(1345,132506655138011),(1346,1950091627557437476),(1347,1715924790651093072),(1348,1540298698834763798),(1353,1139534964633034804),(1356,1085495067438293168),(1358,37782510954696409709248534),(1360,193520556761168),(1364,104465886789671),(1365,3579060207452598640665),(1366,16980123805),(1368,1842020078028251140),(1370,15054128499942889365591),(1371,123709756547255),(1372,1139543212379906223),(1373,14765670469),(1376,1855527031841275912),(1377,8892393620598513279152),(1378,1603340847884836900),(1379,436899197472710678),(1382,8892344075504718160017),(1383,1085491220154228896),(1384,153937466810393),(1388,1085491220154384585),(1391,137455128600798),(1393,132506252337342),(1396,28412966823211121684848665),(1397,4612122919273859915805),(1399,139103590424767),(1410,122060220809351),(1411,1080994217999245484),(1412,175926222970928),(1413,118211594215559),(1414,1261048029516054545),(1415,169328817659957),(1419,1013431976714576025),(1420,1013431975908999325),(1423,1013430877135978650),(1424,14027448510),(1426,16980254925),(1427,1013431975909269657),(1428,13577312605486161862673),(1430,2695489),(1432,15680241429891399680048),(1435,72845344589573134576918664),(1436,102816619528358),(1441,193520556802135),(1446,100616455241875),(1447,8892375602350102446216),(1448,139102114029751),(1449,139104396026076),(1450,106115154362518),(1452,16980476129),(1454,3763455582348647956519),(1461,23689633814),(1463,7563570437072225681452),(1465,139104194322604),(1466,15237433991081979469849),(1470,139104396042430),(1471,1013416031782568089),(1472,1585335794821365789),(1473,76171219011327288455594156),(1474,131957302001805),(1476,139104395731133),(1477,123709823770784),(1479,3468379732013882744854),(1483,1085491220153835665),(1485,14899724411),(1491,1540282755445891091),(1493,1085491218744877213),(1494,12618036865013211799574),(1495,125908712800453),(1497,1044962120431952038),(1500,8892344075503711551645),(1504,1085491218207924381),(1505,30527775260712291088408584),(1506,153937466564616),(1507,193520556818509),(1508,1008928926910300366),(1509,15101305038),(1512,30224768984008543076139012),(1513,31133160660864922755940356),(1515,124833028351988749761298454),(1517,1013430876397641881),(1525,1071983720074371111),(1528,10920927384338698674184),(1531,87971199082632),(1534,12101528030949210136644),(1537,10920981420936486133777),(1544,31131795439656287464644612),(1545,96718677660555613882032176),(1547,10330568524684251570193),(1550,15237474523479968129046),(1551,108211478923908318638039113),(1554,11363649245956354228265),(1555,1085491220020060320),(1557,1387177408666705956),(1558,10920927390935567114248),(1561,1585335794821341257),(1568,12987016787982040137801),(1569,436896997912944662),(1570,10920981420936351916049),(1571,1711436585125773371),(1573,11363649248705133223965),(1574,15052948535947314143303),(1576,1819484489450373164),(1577,30829748465705265861550086),(1578,106115154460822),(1580,869295345343234198),(1581,1085494517279801510),(1582,1657386792527716423),(1583,132506655170758),(1584,8892344074403931463833),(1586,139103120662711),(1588,137453853221047),(1589,139103724880047),(1591,20737351705),(1593,27203708975712865108738092),(1594,11806479219254303727645),(1596,18791194649),(1598,37782510954696407897251876),(1605,1139548159443583028),(1607,1139543211976876084),(1609,423386198627786759),(1611,1013430877135839385),(1612,4169428084752130842646),(1614,53332153073689),(1615,1085491220019617937),(1616,91819019935876),(1617,4169292960816229957649),(1619,13208377720165357772847),(1620,72846340947958439605567645),(1622,981896882443313287),(1624,252558810625198520023753211908),(1625,99139185689483229163495449),(1628,596757225119557095734436561030),(1630,1085491220020043936),(1632,132506252320928),(1633,1253510),(1635,131406270963916),(1637,12214525975),(1638,139103724880079),(1640,27649056790),(1643,14020088508101261893661),(1644,16980238526),(1646,139104396042433),(1650,9335137994714801250492),(1652,109960826658825),(1653,8781695141206782714022),(1654,125347882672165),(1655,3800421132487614603289),(1657,1139543211641258141),(1659,132506789404744),(1660,139103724863681),(1662,1139543209560957085),(1663,123709756727446),(1664,37783101313559910500605981),(1665,1860034479021023285),(1668,9335178533160573698257),(1671,3468379734762661847065),(1673,626473226597592421681140826272),(1675,27918000153),(1677,4169401057655868694553),(1678,139104328909019),(1679,123160269340877),(1680,14161658060),(1683,29319882571365127322697757),(1684,69823804943402543954854023),(1689,139104395993248),(1690,11363649245956488470569),(1691,1400675013140848681),(1692,76473413554724550590603447),(1693,16980336836),(1694,15237474527328594223145),(1696,436896996973273113),(1699,391846156621488153),(1701,116011228913830),(1702,1139543210768965815),(1706,1950114167680049193),(1707,3984960646211910934569),(1710,2398315440155648008200),(1715,1261055729318830105),(1716,12987016787982040137745),(1718,15238046466886936633369),(1720,14899077183),(1721,124829781693497784402436118),(1722,8302034753247015174345),(1723,124258908332084),(1724,7379161548077886939161),(1725,2029371555881054167044),(1726,26296534901074886106783761),(1728,1441187617906696221),(1731,1044949476249731207),(1733,436899746758729750),(1735,13577312605488510771217),(1746,72845455346594921403482248),(1749,213859374194732),(1751,11806479192864413949969),(1754,11363757354887399415837),(1756,4611933745545897779222),(1759,1085491219684319404),(1761,104465886683271),(1765,10367462021079417413654),(1767,20871061526),(1772,16980386007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c0098b6b178d 0x4243ee80090fa6 0x26a009c0090fa6 0xc2c0678a9d09b6) (w 0x243e985a50876 0x2ad421587548117 0xaf40d1808b1562 0x1f64009830b0b4a)) (q (w 0x1f7403c83cb0006 0x1ed403b80090fa6 0x2e3c3e940138022 0x96408485070012) (w 0x1f4c44084f305f2 0x4c3ea87b50012 0x2cc2d5842a8027 0x144c28a830b02ee))) (q (q (w 0x4400987df0f96 0x243e987b50fba 0x243da87d3171e 0x4400987df0616) (w 0x243da87d30212 0x16942158d1680ef 0x1f4c03b80030fb2 0x2400887b50fba)) (q (w 0x3072008c0130fbe 0x1b84009c69b0c3a 0x1f4c084830b18f2 0x231c58740778012) (w 0x1a7434d886d1246 0x4c33e40798276 0x1f2c3e98ce900d6 0xa8404f40138012)))) (q (q (q (w 0x4e3da80110026 0x1ed2045c1f10fb1 0x26e00487d318f2 0xcbc28082e719e5) (w 0x1d04352809a8167 0x143c3da87db0b0e 0x32c204dc0090fa6 0x4244018659102e)) (q (w 0x7c43ec84090a1e 0x1ed43e282a71926 0x1f4c2b587cb0a1e 0x26c00887c70012) (w 0x1f1c008849909ee 0x1eba05dc0090136 0x1b0c3ec40bd8ffe 0x7c42ee8351134e))) (q (q (w 0xe6443680bd0f8a 0x24a43fb869d0d36 0xac3ef80bb00ce 0x1f1c00887cb0136) (w 0x243e987b50212 0x42c2d789488137 0x7340cf83a5034e 0x55c3fc85b5174e)) (q (w 0x1d943ff87fd059e 0xa9c287869d0d36 0x1f6401c81390a8e 0x1ed4084801100e6) (w 0x243e987db0136 0x266406e818e8073 0x2ce3e387df0166 0xb0c17c835106dd))))) (q (q (q (q (w 0x1f4c5e38bd30346 0x243e9850f0012 0x1fe440d85b5174e 0x1a9443687fd0ebe) (w 0x1ed4084869d0d36 0x1f4c3ed829d0a1e 0x4401c87c50f8e 0x1eda05dc7d90012)) (q (w 0x2cc3e9850f1272 0x4404d80090a4e 0x5fc117846481a7 0x16410587b1037e) (w 0x2f4c007813700a6 0x12a430a80d31016 0x4243fc85b5174e 0xa742cb850f0f6a))) (q (q (w 0x2cc3e387d30fb6 0x2429380390f8a 0x26c03980bb0fb2 0x22743db40bb8022) (w 0x26c05987d30a1e 0x2ce00480110a4e 0x1d4c0598ca90a09 0x165c03980bb0ffa)) (q (w 0xe43e287c7053a 0x20d201cc0110136 0x2a641fd863d01e6 0x1ed408487c505da) (w 0x1f1c14e809b0b2e 0x243e980390022 0x442cb80390c0a 0x2c201cc09b0f8e)))) (q (q (q (w 0x1f4c3da801100e6 0xe601c809b0012 0x13d45668ce900f1 0x60c3e5839f0022) (w 0x1f4c0848db90f6e 0x1ed401287df0012 0x1e601c87d50f8e 0x1e43c5823d07a5)) (q (w 0x1edc3e5839f0022 0x243e981091b72 0xe43ea80250fbe 0x267a03cc7b50f8e) (w 0x19a431285d30aea 0x1864283835118d2 0x1ff443c8bad03f6 0x1f1404f806b0d36))) (q (q (w 0x4243ed839f00f2 0x1f543da80090fa6 0x1f1c14e87cb0072 0x1f5400887b90022) (w 0x25e203cc7c70072 0x1edc3e18a7f06a6 0x1f146778db90fb6 0x1ed400487d30212)) (q (w 0x1f5401287df0022 0x1e43e587c70072 0x17943f483de8137 0x2adc613878107f6) (w 0x60c27a801106a2 0x26c3ed80130f6e 0x42403c80250fbe 0x1f1c3da80090fa6)))))) (q (q (q (q (q (w 0x239a009c0390faa 0xa5c3d885910d36 0x443ed80130542 0x243e981090f8e) (w 0x4e03c87cb0f6a 0xc5c162819b0115 0x243e981090022 0xe43ea80250fbe)) (q (w 0x1f2c03c80670f8e 0x42009c0130f6a 0x1f1c01c87d51782 0x4e00987b70136) (w 0x52c1d086ad18a5 0x30ac256881b1256 0x1a8443687fd0cde 0x66c033869d0d36))) (q (q (w 0x22e5d587b680f3 0x1f4c08480111b72 0x943ef87b50012 0x4c3e380390faa) (w 0xfec20d83e08137 0x2b0c55b8a990792 0x242cb829d0ca2 0x1f54009847d0f8e)) (q (w 0x26c3e280110072 0x21b46da87d88137 0x1f4c63c869d00e6 0x1f7c00887b50012) (w 0x1f1c01c87d5004a 0x44045809b0026 0x4c3e380390faa 0x26e08480b88117)))) (q (q (q (w 0x1f5400988d30115 0x4e00887c70072 0x18243088b25198d 0xe7c06c40398e4e) (w 0x243e587d30fb6 0x2e3a045c7b50faa 0x22a04fc7c5021e 0x1f5400487d30062)) (q (w 0x4fa018c7b50026 0x1f12045c4df0192 0x1edc4138cfd0156 0x443da81091046) (w 0xc427987cb0026 0x1f4c3ef802b0fb6 0x77c174402b8012 0x1f6c2ee8adf0932))) (q (q (w 0x1f4c6a387c500ee 0x1ed400487cb0022 0x141c009802b0616 0x2c665989d880ef) (w 0x1f640c985610fb5 0x19c5e18d5d1046 0x2f43e289d50212 0x359c34d869d10da)) (q (w 0x141c00887cb00ee 0x243e980130f6a 0x6e42a440b38056 0xcec3ec8ae30cce) (w 0x1ec413c835d17e2 0x2cc3db84f5159a 0x1a84351866f0e0a 0x141c03b80671ace))))) (q (q (q (q (w 0x243e580110fa6 0xac18580310f6a 0x12dc3e240778026 0x1ffc3ed87a30932) (w 0x1fd434d8399073e 0x443e98109178a 0x4c3da80090f96 0x317c3ec40b380ee)) (q (w 0xe641cf87db00f2 0x4246b38ae90fea 0x4c00887d30166 0xac3da80090f96) (w 0x26c3db407980ee 0x1dc01580090fa6 0x1e2c58c402b8f6a 0xa7c0158181166e))) (q (q (w 0x14c67480670906 0x1ed43e5803100f2 0x13cc56c402b8022 0x4400487d30186) (w 0x25ba018c5070056 0x126c5c080bf080a 0x19fc341875b0dfe 0x143426f808b1262)) (q (w 0x297a03bc3090a12 0x1f645e58bc30b2e 0x4c008807315b2 0x2b0a03cc7b50056) (w 0x27542cb82930c6a 0x1f646378c4a8117 0x1843d88299109a 0x275403c80530116)))) (q (q (q (w 0x243e98d470f8a 0x1ed400983090056 0x1f7c03b87d50022 0x243e987b70062) (w 0x1ed400980110be2 0xc6283802b0796 0x33c3ea84f515b1 0xac00885070062)) (q (w 0x4c3db8d0f0057 0xc63da80090fa6 0x27a01ec5970079 0x4441382f919fa) (w 0x14043e9802b0f6a 0x4601880090fbe 0x44185802b01c1 0x276c3e240118026))) (q (q (w 0x33e408f86f3050a 0x326429987db0ebe 0x1f7c3e380110a1e 0x1f2c22d80090fa6) (w 0x309457787d88027 0x1ff4142881b19b2 0x1d7c3a98cf90d0e 0x33c42b85330fb6)) (q (w 0x1f4c3ef87c70026 0x1f743e5845b0012 0xda468f89e88027 0xae31b88270f26) (w 0xa14681833b19b1 0x1f4c3ef85270056 0x127c1f140318012 0x4ba030c2951a12))))))) (q (q (q (q (q (q (w 0x8a46898b2106a6 0x134030828509fa 0x50c5fb8997001a 0x1363ef86370006) (w 0x1ec426987531ad1 0x1340c2802b0062 0xc3ee85270596 0x4c04487d30a1e)) (q (w 0x443e380090fbe 0x2d445e4802a8063 0xc43e2865d18ca 0x443e385270112) (w 0x243ef80130006 0xb443ae87da8057 0x34d436f87ff123e 0xc3ec87c7054e))) (q (q (w 0xae01587df0026 0xc0158d390f89 0x1f7c3e385270026 0x11444e340138012) (w 0x2b1c39e87a10ee6 0x1f2c0fd8c43073e 0x17c0df402b8fa6 0x165c54c820b0af2)) (q (w 0x33743ed802b0112 0x155428787d90f6e 0x1f1c008829d013a 0xc62f880090fa6) (w 0x17e15381c90711 0x7ea030cb890a09 0x1cfc3ec8073019e 0x1f1448f86f11a6e)))) (q (q (q (w 0xc466e87db00c2 0x1f1c00487df0026 0x1ff4544864a8027 0x31043aa8753100a) (w 0x1f2c3ee80110146 0x4c06780090fa6 0xea42308a8680ef 0x6143db87b109be)) (q (w 0x1ec203cc01102f6 0x35a404884470196 0x1aac3ad849b0a62 0x137c1d487ab0f52) (w 0x3b409887b7008a 0x1e432e814317ee 0xc3ec85a50a1e 0x22400487d30022))) (q (q (w 0x1f1c3ee8077008b 0x82a03cc0110026 0x12642ee81f11106 0x8cc3f7408b853a) (w 0x6144ab8da506ea 0x14b4223845d0f62 0x1f6c0fd87fd0ea6 0x22e3e5829d0116)) (q (w 0x185424c85dd11b9 0x1ff40fd84a90fb6 0x14b43aa8753100a 0x22c04187b108ba) (w 0xa74321801109be 0x243e9850f0f96 0x24614e89dc8117 0x22e008808b0f6e))))) (q (q (q (q (w 0x17745c186350c11 0x1284268409b853a 0x2c027815109fe 0xdbc1a8866103da) (w 0x84c31a822d0c12 0x18f404d8579037e 0xc21e83fb1a42 0x22410582090012)) (q (w 0xce42cb829d1532 0x1e404580110122 0x2e00986430f8e 0x1dc03cc0030101) (w 0x1de00580130fba 0x1ec4040c2a103e9 0x1ff43e2875314f2 0x441cf81fb00be))) (q (q (w 0x243e9850f0f96 0x277400e87b680bf 0x4402f87db14fe 0x7600487d30a1e) (w 0x22e1cf897f1581 0x34f436f8d350051 0x1eda014c0090fa6 0x277422385a30ab6)) (q (w 0x177453f80370c12 0xde1e5801119ee 0x137c3db817b1185 0x1f6c01487c5153a) (w 0x4400487d3006e 0x1dda00ec0cf003a 0xa940e089bf150a 0x3c43a68c5516aa)))) (q (q (q (w 0x182c0cd86650ba6 0x1f6c00180070fb2 0x1e19c801106a2 0x4c005801d00ed) (w 0xcb435e400b8f8e 0x1f7c07e81170f8a 0x7608b87d28027 0x4c3e340298012)) (q (w 0xde00487d30016 0x116c29588ad1279 0x1f4c00880a300ef 0x47c3ed409b8012) (w 0x1f2c00887dd0136 0x1ec426f88368137 0x2d540fa87b70382 0x3f400887db0122))) (q (q (w 0x1f4c08b87c50a1e 0x1f2048c29d0012 0x24437581df169a 0x45c3e2809b053a) (w 0x1f4c3e580370a1e 0x2c07e87c70012 0x4c3e940378022 0x11400840918012)) (q (w 0x15b435e40458122 0x82c08b87c5042a 0x1143ee829d0b2e 0x243e980370112) (w 0x2c07e87c70022 0x19e462684a6806f 0x2a022c6150b56 0xd5a00ec009003a)))))) (q (q (q (q (q (w 0x1f141968b51043e 0x1f1c3ef801d0137 0x11204fc00b01fa 0x34325864f001e) (w 0x1d4c0f388050ffa 0x1dc62087db0eaa 0x143c0888115115e 0x28c3e587dd08b6)) (q (w 0x743e2821516aa 0x4400487d3013e 0x3e00580fd0f8e 0x1f6c032845d0115) (w 0x199c41a87b10a0e 0xd4404086250382 0xa43e28c5516aa 0x243e987cb001e))) (q (q (w 0x2c07e87c70022 0x45c04d400f806e 0x3f43e387d30fbe 0x2c00487dd00f2) (w 0x332a00ec00f006e 0x1f4c3ef8cdd00c2 0x235c4ee80068053 0xd4431282b5106a)) (q (w 0x190c08b87c518aa 0xdc007801d0052 0x243e9800b01fa 0xc2003c7c70022) (w 0x2e00487d3022e 0x240447f82650bb5 0x3e28781170d02 0xcec16b824502f1)))) (q (q (q (w 0x1d7c37986af19b2 0x1e8442b85310742 0x2d443e280130a1e 0x116c007845b0fbe) (w 0x209c26987cb0fba 0x109c3e9884b0b46 0x2ab43db83130602 0x286c5a887c5054e)) (q (w 0x1f7c004800705f2 0x45c02f400f8f8e 0x3c66e800b0fb6 0x1f7c50d8b510f8a) (w 0xbe43e380090fa6 0xc5c050400b800e 0x44003800b001f 0x7dc0e184408017))) (q (q (w 0x4e032827d03f2 0x1edc00ec0ed0021 0x1d6c6b44029862e 0xcec16b87b10de2) (w 0x1341b781c1030a 0x134c3ee80890402 0x59c1158231104e 0x1f1442580030c6e)) (q (w 0x1f1c3ef834b16a2 0x110c04287b0806f 0x1d7c6668d69086a 0xdc6ab8d550fb6) (w 0x8ac3e282a7022e 0x59c26985a316a2 0x18dc413884b0696 0x443ef80030fb2))))) (q (q (q (q (w 0x2c00382f90f8e 0x33c00487d30fba 0x3e0088007001e 0x3c3e380910061) (w 0x355c3e240318fbe 0x33745a885a30fb6 0xd2c3ec80311096 0xbe43e387df19ca)) (q (w 0xa4007800b000e 0x1a9c1e14007800e 0x2e24c81df05c6 0x3e5948d71127d) (w 0x18a43a681ab11a9 0xb7c1728d4b0402 0x1f6c12f81df0bd6 0x19ac2e98c1f0e56))) (q (q (w 0xa63e5845b0c6e 0xa43ef8b9b1199 0x1d4c43c87fd0a1e 0x1e2400787b10106) (w 0x2a843af87070eb2 0x3543e287dd08b6 0x243e987cb0612 0x1afa014c011000e)) (q (w 0xd444f848d022a 0xe7c3f181fb17fa 0x1f2c22d87d30a1e 0xa144f840318ffa) (w 0x8c4116800d1a52 0xb8c1008629056e 0x21cc14880f10e9a 0x3c3d880830052)))) (q (q (q (w 0x1e243af87070612 0x27943ef81df0eb2 0xc43ed81190fb2 0x2a843a987571136) (w 0x4406a87c508b6 0x243e980070f96 0x97c395400f8fba 0x6ac2c182010ba6)) (q (w 0x1d34258896500fa 0xb9431482b5056e 0x1f6c0ef850f05be 0x1d5c44d80110062) (w 0x1f2c22d8aa10ea6 0x1c06a87c50fba 0xa600780090fa6 0x20c066822f0401))) (q (q (w 0xf5c12f87b10886 0x31441f893f050a 0x3c014833b10e6 0x4643ec89e50fbe) (w 0x226c01887db03be 0x1d7c3a987570e0e 0x1f2c3ee845b1542 0x3543e2850f0612)) (q (w 0x4400487d3000e 0x137c575882c801f 0x1af407e802a8053 0x17c45a982f70fb2) (w 0x178c52d8b728057 0x1f7c01582851a9a 0xe8c3ed839f0052 0x143c3e58011001e)))))))) (q (q (q (q (q (q (q (w 0x1f4c00380d50f8a 0x1ff441d400f8012 0x1d4c088826d0332 0x1dec54e868918fa) (w 0xc2426f8aeb113a 0x19ec10b40298a1e 0x17945a982f70a9a 0x336448d82851a42)) (q (w 0xae534863716fa 0xcec06284d31189 0x1f7401487df0056 0x3543e2800f107a) (w 0x1f2c00383090a1e 0x1f12007c0090fa6 0x3c050402981a2 0x354050400f8022))) (q (q (w 0x1f1400487d30022 0x8b44f84031800e 0x77440382e30462 0x1d3435e8cc30522) (w 0x1284137403781e2 0xde01b82851986 0x197401b80ed0321 0x122c37a40378112)) (q (w 0x115c4f7895f0c62 0x15bc29883450daa 0x1c1c3ad8a7105fe 0x28c43d5879f0f52) (w 0x1f4c05084df0752 0x1f7c2d280cf0012 0x1c1ad8031006e 0x1f643ee80110a4e)))) (q (q (q (w 0x28201bc00f0006 0xc3ec8037111a 0x1f7400780070022 0x1d3437d8cc2806f) (w 0x2241d185970af2 0x3c01b80310012 0x353414240458022 0xac43980c514b6)) (q (w 0x5ac21484ae8057 0x18543d5815b0806 0x24c444486870d06 0x1a3439c86ff1896) (w 0x1ccc1f783090336 0xd842878dab0a62 0x1a3437f87551b5e 0x1edc18484df11fa))) (q (q (w 0x17c41e580090fa6 0x1f64022819b000e 0xac3ef800f0006 0x440768031006e) (w 0x1f44c282008007 0x8b4003c0e51986 0x2c843f7828f0e76 0x141c58b8b271796)) (q (w 0xc3ea80110312 0x7fc32b400f8f8e 0xc625186270ace 0x1cec003822d0fdd) (w 0xf32003c18916fe 0x169430087850aa2 0x1c12f80310fb2 0x11b420984170f62))))) (q (q (q (q (w 0x325c5c584470f16 0x243e985430a7a 0x943ef87dd0312 0x4400187d50f8e) (w 0x1fbc14780068063 0x2f2c278807f1642 0x6243e5800f0062 0xc08b87d50f8e)) (q (w 0x243e987c50022 0x1f1c008818909ce 0x1e3db80030faa 0x1a007c28f0fdd) (w 0x1bda003c01101da 0x1a018c5130292 0xc3ea8011076a 0x11b424240078f8e))) (q (q (w 0x13cc2a18b8b164a 0x1f1402b8006806f 0x33aa003c01101da 0xaa45ac40458bd2) (w 0x1f2c3ee87030f12 0x1f5400385cd0f8e 0x2ce2026c0110006 0x40c17b833703be)) (q (w 0x13449f833b1102 0x1edc18487dd09e6 0x1c00885cd0f8e 0x2f42026c0030faa) (w 0x35c16183d100b6 0x1c04382886d1136 0x159c49f83790dfe 0x8ac15286290676)))) (q (q (q (w 0x77410082e305ca 0x330c10c81ad005a 0x153c22f83090d7a 0x4643ed839f0282) (w 0x19740c387b10f96 0x17343e387d30fba 0x4400380030faa 0x77417240578012)) (q (w 0x24fc66181410676 0x1f643cb878f0e0e 0x1ec402687df00ae 0x1f2c3ee865d030e) (w 0x17343e387b70612 0xc3ea80070022 0x15e072807c809b 0x1f2026c011009a))) (q (q (w 0x5f400b865d0236 0x1c00187d5009a 0x1d343ca40178022 0x204c078862b05ee) (w 0x2932026c49d09e6 0x274c37f84d31576 0x21fc172833b06c6 0x169413f8cc303ba)) (q (w 0x1ec402687df0282 0x1f643e381870612 0x1f7424e85cd0cba 0x5c07587b70112) (w 0x4400380030faa 0x1f542e68010802f 0x5a026c0070006 0x162a02dc0070056)))))) (q (q (q (q (q (w 0x15cc12381d10c66 0xb0c36f887913fe 0x8043ec81930a8e 0x86414982a508e6) (w 0xcec35e82e30786 0xb40ee839f05ca 0x1f4c0058cc30fb6 0xc2400b82cb0012)) (q (w 0x1c32e817d0f6e 0x1f1c00880030faa 0x3c43a6404d809a 0x16c3ef804d00bf) (w 0x15c00880070f96 0xa4c65c404d8022 0x2400586bd0df6 0x11f42bf8597000e))) (q (q (w 0x1f54008804d002e 0xe343a6400b8006 0x2242cb8b4f0016 0x440038017009a) (w 0x2f6a003c0030faa 0x10dc5e5400b88f2 0x62458b85410cd2 0x1ec4278800a802f)) (q (w 0x35c00b80130f16 0xcec1a387ff0cde 0x23bc36f86e50dce 0x4400487d3161e) (w 0x1f7c18b82a7000e 0x1f7400187d5004a 0x1f1400880a10f96 0x1f1c01387c48017)))) (q (q (q (w 0x2e00880a10016 0x1f4c0c38d7d0f61 0xc3ea80110012 0x2e5c3d84013800e) (w 0x1cb466082790f16 0x1c00487d30026 0xc3ea83b50f8e 0x1f1400880a10022)) (q (w 0x2bc3a1400b8016 0x19422f80c1015a 0x1a5437f886d04f6 0xc2400389fb0e06) (w 0x5e17880368027 0x9e223828b02e9 0x14ec3c5839110a5 0x21e43ed84cb004e))) (q (q (w 0x1bfc402886d0dfa 0xc244fd87030f12 0x5c3ef87470fb2 0x1edc00987b1030e) (w 0x17243e387dd0f96 0x2c00187d50022 0x24cc0a84027800e 0x124c31e8b1f05e6)) (q (w 0x8c2d1842a806f 0x11b429d878b0722 0x1bfc013854b006e 0x1d1c3ec830913f6) (w 0x1ec40c380170fbe 0x1f743e587b70026 0x1f5400885c90f8e 0x8e003800b0006))))) (q (q (q (q (w 0x1f7c01184d3070d 0x4c3d88187002e 0x1f743e580070f6e 0x1f5400885c90f8e) (w 0x44076800b0006 0x4c1da80108027 0x2a200bc0030faa 0x14f2011c78b0a32)) (q (w 0xfec6908b1f02c2 0x14e44ea84770426 0x441cb87d90046 0x1943db83090016) (w 0x1f1c00382790f96 0xc3ea87ad002e 0x257c34b40238026 0x11540e28c110b66))) (q (q (w 0x1b1c32683d103ee 0x6641bc88051136 0x89437f87010336 0x197c310862f0b3a) (w 0x233c10c83b306ba 0x178c4ea833b0cc6 0x109c28f846b15c6 0x2c00985f11796)) (q (w 0x1943e9839f0612 0x1f1c00382790f96 0x1f7c26987b7002e 0x1f543ed802309e6) (w 0x2e5a013c0090006 0x1ec40c38cc10f16 0x1f540088027006f 0x197a013c0130006)))) (q (q (q (w 0xcec125858519da 0x147c2358ae315be 0x9c18487cb000e 0x1f1c00187d50026) (w 0x8a00bc7b7002e 0xc3ea80171796 0xc3ea8011006e 0x2cb41ae40178026)) (q (w 0x199c1cf833b07aa 0xfec541863d0fb6 0x309c29f8bb9088e 0x8c65e878a8047) (w 0x1c3e9806504f2 0x34cc3ef830b0f96 0x2c5e087c70012 0x1f5400b817d0026))) (q (q (w 0x1ec2005c0110006 0x4c008800b193e 0x5c27a80030faa 0x1f62005c0030faa) (w 0x1f1a009c9e1093a 0x1f6200bc7df004a 0x9424e87c7111a 0xc3ea800b000e)) (q (w 0x8e3db87dd0022 0x1edc01180130fbd 0x4400187d5000e 0x4e00e87dd0016) (w 0x1cb43e3818909cd 0x4400487d30f8a 0x2600580030faa 0xcec3378aa91179))))))) (q (q (q (q (q (q (w 0x66c62588510dca 0x1c0a080730fb2 0x1edc0c487c70612 0x1f54008800b0026) (w 0x1f1c13c80090006 0x443db80070312 0x2c27380030faa 0x4401b80030faa)) (q (w 0x1e00187d50026 0x5f463084f9159d 0x1f540058013000e 0x173a001c0110006) (w 0x1e1058563051e 0x2669d826f07f5 0x12005c46907f5 0x1aec5fe848d002a))) (q (q (w 0x1ff401a889b0fc6 0x14cc01787530eae 0x215c22d839f113e 0x72c3804005811a) (w 0x4e10880488023 0x248a00ac47b07f5 0x361c1e4401d9ae6 0xa1c2dd402387c2)) (q (w 0xbe23b87b2804f 0xd635485a91b1d 0x2f2a005c4750015 0x165c0398ad914be) (w 0x27341c6800c806f 0x1262cb84ed169e 0x139c14f80e70319 0x12646983c70092)))) (q (q (q (w 0x11ac28f824b15bd 0xc42d404d884a 0x85c00182b280af 0x177c0ec8251175e) (w 0x16e001854b1366 0x12541dc807507cd 0x186001838b1116 0x7ca032c00301d1)) (q (w 0x1ce24381e1134a 0x1de00181271115 0x53203cc00301ed 0x15c3da407d8006) (w 0xc42487dc80ff 0x41c6e78a6c8103 0x1a843c485b68107 0x9d413484dd09ae))) (q (q (w 0x245c6c58139055a 0x116c08383430106 0x1f142a780790f6e 0x2043ed87c700ee) (w 0x1843e587df00fe 0x85c41c800c80c3 0x6c46bb867500ca 0x1244030854b090e)) (q (w 0x18600181af0fbe 0x6bc194807d0761 0x3e400680730006 0x18419480e91352) (w 0x18600181af0fbe 0x184039cdd90fa9 0x21243ef40618fbe 0x99c3ed407d8006))))) (q (q (q (q (w 0x206001801f0f96 0xc3421781c31a4d 0x23cc4a7890b05fa 0x19c166827b14e6) (w 0x20407787c508b6 0x1f43ee80790f6e 0x18400f87cb0f8e 0x1f7c039800300fe)) (q (w 0x1840ed87de80c3 0xe4190828880c3 0x7c2dc847310e2 0x143c00240398006) (w 0x7c3e580390fba 0x3bc01440058006 0xe43ee80050fb6 0x15c3da801f0f96))) (q (q (w 0x1f1c3ef80610fa6 0x7466840058006 0x31ac08787db073e 0x22a4198878b0f8a) (w 0x13cc4408b530b8a 0x7c3e580050faa 0x1843e980570f6a 0x1f6a002c0030fbe)) (q (w 0x1f144548cef1572 0x7c3e5802b10e2 0x346c3ee401d8006 0x7c3e5801d0053) (w 0x1843e980570f6a 0x7600180050fbe 0x97c3ed801106cd 0x179c43e860d0b0a)))) (q (q (q (w 0x18e41638baf08d6 0x21742108a0905f2 0x7c3e5854f0b72 0x1843e980570f6a) (w 0x1f5427980050f8e 0x4600187df003a 0x31ac38081cb0fb5 0xbe4454878b13f6)) (q (w 0x1f7413d88810b8a 0x743ea84f30022 0x1f2c2a787c7000a 0x1f4c02b87b5003e) (w 0x1600187df00c2 0x43c6c584d31055 0x7f43ee87c508b6 0xca400f87cb013a))) (q (q (w 0x4600180250faa 0xa4001832910e1 0x1401287d50022 0x1f7c00f87cb0fa6) (w 0xc03080570f6a 0x18041328710800b 0x248c5f582d48023 0x96001872e803b)) (q (w 0x23b428a851318e5 0xf3c25584ad0692 0xa608b87fd1246 0x16ac2708a2d0021) (w 0xb440e18c508023 0xd2436a403985aa 0xfcc36b8039068e 0x122c26c80308073)))))) (q (q (q (q (q (w 0xe6c00880388063 0x4608b828b0052 0x83413885ad0dd1 0x112c36680390efa) (w 0x45c018801108a6 0xc07c4011900a 0xe6083807e8053 0xc02bc0f70f6d)) (q (w 0x704427891880c3 0x1ce002831100fe 0x14c674829f07ed 0x1840398a0f0006) (w 0xc03f801f0fba 0xcf41a085b280e7 0x1d7c32783611866 0x1a9418788050e0a))) (q (q (w 0xc44039869d0d46 0x142a7806109be 0x1ce001801f0f96 0x1f1c14e801312ed) (w 0x15a402d8a0500e6 0x6bc16587dd08e6 0x4e2009c0030faa 0x2e043af86a50072)) (q (w 0x4c22d80790f6e 0x1f2c03f80050faa 0x1f4c1c98003003e 0x35043ea40138006) (w 0x16e03f80130073 0x3e41058ca10405 0x6bc0328473053a 0x20043ee40738006)))) (q (q (q (w 0x1e43db84df00e6 0x143ea805b0f8e 0x7c009810f0f96 0x2c3202dc00300fe) (w 0x2b343d883431b96 0x43c3e584f50f16 0x118c491889080fb 0x1f2c1cf810f00fa)) (q (w 0x1fc00f8013000a 0x11cc0d785690686 0x1f6a03ec00300b6 0x16c239807d009a) (w 0x43c4918cd0809b 0x16e03f8343073e 0x1f6c00f87cb0026 0x174c598407d8006))) (q (q (w 0x1604350845f04fe 0x6ec021813d0f62 0x6dc0f0820500a6 0x106c2e780e90456) (w 0x121c02e84e90b46 0x14321807d0a96 0x7c08787cb035e 0x1343ee801300fe)) (q (w 0x14c03840438006 0x1a6c38c813d0b1e 0x174c2838668809b 0x248c4a981fb0676) (w 0x243c0e0804d0ffa 0x12943e587db073e 0x2694003404d821e 0x17427481b70836))))) (q (q (q (q (w 0x14321854b090e 0x13400181af00ca 0x10c3e380730fba 0x1fc0d7801f0026) (w 0x33fc01940078006 0xe740e74013911e 0x86c3398571041e 0x19bc16985290c36)) (q (w 0xd241a387ff10f2 0x2434364869b0d42 0x1fc0338107141e 0x1c00f87cb0392) (w 0x1f2c03389350006 0x137c03f801f000e 0xce0018061000a 0x7a431e85210cd5))) (q (q (w 0x2322021c1530bba 0x1f6c02187dd0cb6 0xb2c00284df0066 0x1c00f87cb00ce) (w 0xc3e9806100fe 0xcc1c987d48067 0x222a019c0030fa6 0xcc67787db0abe)) (q (w 0x7c3e5800700fe 0x1ffc00840438006 0x1a6c350871f0f12 0x19c09e80118d3a) (w 0x1402187dd19de 0x43c03c87b7000e 0x1fc00f80330f96 0x9346e140078006)))) (q (q (q (w 0xce0ee820303e6 0x4e00980290ee1 0x23ec6e182870401 0x7740fe81af069e) (w 0x93440340438006 0x1f1c3ee85930b36 0xe7c019804308e6 0x3e43e982f9001a)) (q (w 0x6bc03b81fd00ca 0x1f6c158801f0f96 0x1fc00387c501de 0x1d7c32040338006) (w 0x1a941878345067e 0x137c188813f1416 0x4c3ea80790f6e 0xcc03380070f8a))) (q (q (w 0x1400f87cb00fe 0x1dc2009c7d30006 0x1f1c3e08c5901f2 0x1f1415887d30026) (w 0x2c2009c003000e 0x1a6c35087bf0e3e 0x16f41cf81091ace 0x19c1e989d50366)) (q (w 0x4c1cf807f0066 0x3bc3ed801f0f96 0x10e00180070f8a 0x72c3808c7500ad) (w 0x153c02187dd04f6 0x1f6c3e58033000a 0x4c00387c501de 0x16001807f003e))))))))) (q (q (q (q (q (q (q (w 0x1f045e285910d35 0x19c00980050f8e 0xac400f87cb0066 0x1c3e280ef0fb6) (w 0x2f5a002c00300fe 0x291c60b40078ffe 0x1bc03d800c8027 0xce00182c8803f)) (q (w 0x692021c0030649 0xc158404d8006 0x15e001832880a7 0x23ea02ec00311e1) (w 0xc4dd40718006 0x1ee00189a880e7 0xea03ec0031055 0xc4c3403b8006))) (q (q (w 0x21600189c48103 0x323a044c0031249 0xc645408b8006 0x24600189c8811b) (w 0x204dc0031525 0xc15d40018006 0x27e0018326813b 0x35da050c00312d5)) (q (w 0xc17740a38006 0x2b600181a88153 0x140a057c003092d 0xc02040b18006) (w 0x2ce00183928083 0xcca05cc0030829 0x35e43e940038006 0x1f3c00783768177)))) (q (q (q (w 0x2102007c09f0306 0x11bc00a409f8e26 0x2140064015819a 0xa4006408580ca) (w 0x2b410040bd80ca 0xa741b740bf851e 0x143ec40c180ae 0x1244032819c8187)) (q (w 0x30b444b8d80818b 0x1a14358804c8193 0x8e1c280228197 0x18b415280830f89) (w 0x1fc2b5854d0922 0x143e987df0c6e 0x129405580388107 0x1fc3e287df0106))) (q (q (w 0x96c11b80cc8073 0xf414f84fb0c22 0x11f42cb818d010e 0xc444eb403d800a) (w 0x1e4043c7b70107 0x1f1403f8039019f 0x1fc09980c481a3 0x1f4c06887d50a3a)) (q (w 0x1f742d28a1481a3 0x1e2c1c28d8681a7 0xdc2cb84e7007a 0xd6c1a180d308fa) (w 0x190c03c87b70622 0x1edc09980830faa 0x43c01c80c300f2 0xe606887c500fe))))) (q (q (q (q (w 0xe43e5805b01a1 0x178402e40398f8a 0xb7c01f8873015a 0x14c05e81dd05c6) (w 0x316a01cc039007b 0x33c3e2405b8732 0x177405c87df00fe 0x1f6c3e9823b0faa)) (q (w 0x28943af40838072 0x1f4a05cc5d90a22 0x55405c40cf81b6 0xbf41348d8b1a4e) (w 0x116c3f08b09061a 0x41c48a8343020e 0x1f743e28dd90faa 0x1f2c04180790f6e))) (q (q (w 0x1f4c03f87df019e 0x21c05987d48107 0x1f4c03f80790106 0x350403f40838f8a) (w 0x1f12043c7c50106 0x33a448940b99a82 0x183c024825f053e 0x12642ee8a83005e)) (q (w 0x20c01c87db0f8a 0x1fc09980870faa 0x1edc18885948093 0x169403f810f00f2) (w 0x20c25280ab0fbe 0x1f743e280870faa 0x12600287d90092 0xcc006803f0bc1)))) (q (q (q (w 0x1dc4b1805300ca 0xb7c43980ad00be 0x14c3ed81df05c6 0x2b12019c0390092) (w 0x169450f8825011e 0x1d405887ee8073 0x165c05780bd06de 0x1f743e387cb053a)) (q (w 0xf5c1f1403f8066 0x2f42768863160a 0x23e41bc80650946 0x36c3ef80290922) (w 0x16fa024c0050fb2 0x2b1401380751616 0x15343ed80a3017a 0x169424880330f8e))) (q (q (w 0x143ec80db0fbe 0x29d451a80bc804f 0x12442598847076e 0x335c2b78b6e80bf) (w 0x281465389f9145a 0x2c143aa876f0f4e 0x2f42a380490ed2 0x137c02f87db004e)) (q (w 0x1e43ef87b70b4a 0x143ec849101b6 0x1284004818e804f 0x2a403e80bd1a26) (w 0x1f7c03c80570c6e 0xcc3e3807f0266 0x409b4009800a 0x240433686a504d6)))))) (q (q (q (q (q (w 0x2ad44f7802d0ebe 0x32c35886b9017a 0x28b466b8019009a 0x137c40288f913c6) (w 0x2d0a000c5a50876 0x43aa404989be 0x2403c87b70092 0x1f2c01387d3021e)) (q (w 0x17c43ec807f0f8a 0x60028527007e 0x12e400a80a51409 0x13c0258047141a) (w 0xa340368217017e 0x1534051829d017a 0x124401987c7040e 0x17442514009800a))) (q (q (w 0xa423d860714de 0x10c2f28977140a 0x1e40c7800900e2 0x29c103854d0146) (w 0x20403f81330922 0x2600280330f8e 0x271a00ac0890181 0x1d4c535852d0892)) (q (w 0x1ff43b280310ee6 0x143c3fc87390e7a 0x137c3ec8547073e 0x10405e4027800a) (w 0x12645c18213015a 0x543ef80270fb6 0x243e980790f6e 0x1fc3e387dd053a)))) (q (q (q (w 0x141e585270066 0x15c3fd8a1a8013 0x9e24887c70fbe 0x8743c489f30141) (w 0x137c48087550eb2 0x9c014c5a510ee 0x1f6422d80790f6e 0x82013c0050066)) (q (w 0x4b40c785990376 0xa3c056807b0082 0x2f40b38d130426 0x15c31b80a91436) (w 0x1943e380790fbe 0x14019807f0266 0x9c03c87b70052 0x242f8845b0fb2))) (q (q (w 0x1429380010796 0x1e2c28f80228003 0x168401b859708fa 0x2601987c7002a) (w 0x33a405984c50fa5 0x1f6c08380090f96 0x1f5401280170f72 0x1fc3e387c50fba)) (q (w 0x1400080330fb2 0x201466b80a08013 0x25c22c8410802b 0x52010c5ab09c2) (w 0x1d9401c8ca709c2 0x317425740238a8e 0x128c30f84890a2a 0x9e1bc84d309c2))))) (q (q (q (q (w 0x1b040e6834905ad 0x1cfc3c18027002a 0x1ddc3ba88790de6 0x287c56280190046) (w 0xc440287650b4a 0x1445d980b6802b 0x8e0f083bb008a 0xff4251878b1ae9)) (q (w 0xa650f803906f2 0x1e2c1bc88110945 0x1aa42e983fd0042 0x1e9c66b8a2d006a) (w 0x209401487690ece 0x24ec26487a88053 0x122c31881490a26 0xde1828c46806b))) (q (q (w 0x1e1439c84d9004d 0x14dc5088bca804f 0xde401380350052 0x16843e987d90b4a) (w 0x143c2876f0f96 0x19e40a28158804f 0x1aa41f98319012a 0xd626c80348053)) (q (w 0x1e9c01080370051 0x1dac3b487670d56 0xb42d28027143e 0x1f4c3b78825006a) (w 0x143ec87cb0b42 0x287c1bf8038804f 0x840d086a88053 0x88a00dc0930036)))) (q (q (q (w 0x64354831904ee 0x1e9c01b801b06fe 0xa43b587690ece 0x329c013809300b2) (w 0x151c00a876f104a 0x45c01287b10b4a 0x1fc05e80750f8a 0x139c2d087d3006a)) (q (w 0x1f1c00787b70f96 0xcc00087d5002e 0x5600280090fb2 0x6e03a84b30045) (w 0x2f400d80150fb5 0x4cc3e585a1025a 0x43ea807f004a 0x31200ac0330f8e))) (q (q (w 0x43c651401b8a3a 0x8e24688de8043 0xe6c38f837b055e 0x1ac437869b0d42) (w 0x1ec403183cb0fb2 0x841be8005021e 0x1f6403f845f0062 0x4da010c0050f62)) (q (w 0x1f4c08780210d3a 0x1edc00a80630036 0x9400b800f0f62 0x1f1c3e287d50266) (w 0xcc000800900fe 0x2604880bc8003 0xc6a000c03d0001 0xea007c5d30676))))))) (q (q (q (q (q (q (w 0x1f6a00ac001000a 0x1fa010c1c100b6 0x843fc402795a2 0x1ff4287868b1a7a) (w 0x54013869b0002 0x1f543ee87c500fe 0x1f7401587de8043 0x1fc63c803a804f)) (q (w 0x432014c0050002 0x2a840f78bc70852 0x1c143af87f905fe 0x1a6c35186a50ffa) (w 0x1fc01d850f0052 0x840028001004e 0x2600487c6804f 0x8400480270fa9))) (q (q (w 0x16843e940218f96 0x1a6c4e68d6c804f 0xd0c05e8c7900de 0x1e401387c5031a) (w 0x8403f813309ce 0x9e3ee800106b6 0x1ffc003800f1019 0x1ec40e488e70d36)) (q (w 0x43c469818b0fb6 0x1f4c27387c50f8e 0x168403f80270fba 0x2b62003c0010042) (w 0x3e1c284a10f16 0x1bc007897b12b9 0x139c03c818d017a 0x1c029807f0266)))) (q (q (q (w 0x243ee835b0042 0xea003c7cb000e 0x1f5400280010172 0x984609400f80fe) (w 0x30b417f81ef0c82 0x114433787050ebe 0x107c35086a30d4a 0x1f643ef8bc51556)) (q (w 0x14000803b00ce 0x1fc007802b0faa 0xcec4d34021800e 0x1a6c3458b750382) (w 0x1fdc2ee813d0732 0x1f1405d87db0a1e 0xf2c00084a5018e 0x1f5400a800100ce))) (q (q (w 0x84004800700fe 0xcec00e40158fba 0x177456f86690c42 0x4cc00d87d2803b) (w 0x763ff801c8043 0x4f4574869b0a0e 0x33bc08780670fb6 0x1c01087c50002)) (q (w 0x1ef2010c01500fe 0xef41d9402784be 0x175c0c68bcb0532 0x403c8dbf05b2) (w 0x1f6c08484c48053 0x1f6404587df00ce 0x2352015c0050002 0x7040f186c9004e))))) (q (q (q (q (w 0x141c31086231222 0x2b8c334883507f6 0x454185dd00a6 0xfec1df80bc804f) (w 0xc441ae825f0f7a 0x2b7c31080790f6e 0x2a0c2ee808b0fbe 0x21ac126805c8063)) (q (w 0x21cc018878b0f7a 0x1c14013833b06aa 0x2f1434d86a30ffa 0x1f4c01585dd0212) (w 0x19c09983cb0052 0x541ad800700fe 0x1f6a010c0010042 0x41e587c50176))) (q (q (w 0x1e2c00e869a804f 0x18343f785c3178a 0x8fc017810f0f86 0x177454187c50f8e) (w 0x4cc00d87d3004e 0x54003800100ce 0x84004802100fe 0x2c1c6c340078fba)) (q (w 0x2f431b82f71a12 0x5600284f316b2 0x1f243e680db0fad 0x6e00080050076) (w 0xe341c28cad0019 0x7c00583e907d6 0x133404d89330926 0x1400086370a9a)))) (q (q (q (w 0x42413d8916801b 0x2d743fb401d8002 0x408480c90d92 0x37c22683ac8043) (w 0x1544a28c9d0fe6 0x15ac00e83450042 0x4244da87b1001a 0x1f5413d85f10a1e)) (q (w 0x403c87b70fb2 0x6c3ef800f000a 0x363e5800700fe 0x1f642d28d0100c1) (w 0x140008007001a 0x7c028400d8faa 0x4b40f280b50776 0x139c04684cd031a))) (q (q (w 0x2f431b801500ca 0x16843ef84f30006 0xd6c2f880050002 0x2202001c7cb0266) (w 0xc007c7df00e6 0xe003807f001a 0x1e2400c842d0c3d 0x1bfc3818a4d116a)) (q (w 0x1a463a84d909c2 0x169403c87b70622 0x1c001827b0fb2 0x1f52001c0050002) (w 0x3600080050076 0xc0338163000d 0x1fc06187d50002 0x19c04f87c4802b)))))) (q (q (q (q (w 0x4001800700fe 0x1edc1888a728033 0x6403f800f00f2 0x400a8003000e) (w 0x110c22286628007 0x1ec4005801f019a 0x8ac26980650026 0x18dc50d8167170a)) (q (w 0x347402b809d00fa 0x1f143ea87cb0fbe 0x1c2f8800d0f8e 0x4002807f0006) (w 0x15c04880848017 0x2c02987c70fbe 0x1764386400b8006 0x34f43af87f9038e))) (q (q (w 0x1a6c35287fd0d16 0x143c04c843b15a2 0x1f6400080070b4a 0x1f54002807f0f8a) (w 0x24005807f001a 0x346c3ea40098006 0x1c004807f001a 0x8c47140098002)) (q (w 0x29440cb8d7b0b8e 0x1ffc3378c451806 0x239c3e2869b0d42 0x424016809104fa) (w 0x139c0c580bd0f62 0x1f4c03c87b70fb2 0x2400187c70166 0x14000800700fe)))) (q (q (w 0x19c0088bc4800b 0x5c3e2800119de 0x143e580790f6e 0x2400180b30fa6) (w 0x1b22005c07f000e 0x4243d881c104fa 0x2c0298025133e 0x1f4c00287cb00ce)) (q (w 0x1fc00487c70166 0x8003000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h63 h64 h74 h79 h92 h106 h108 h122 h123 h127 h128 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u124 := (R (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2742580 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1036 u92 92),(R u37 Z1907 37),(R (R Z2885 u52 52) u64 64)⟩,⟨Z183,Z1203,Z2056,Z3335⟩,⟨Z515,Z1506,(R u106 Z2374 106),Z3616⟩,⟨Z818,(R (R Z1734 u33 33) u42 42),(R Z2645 u123 123),Z3825⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u21 Z1086 21),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨Z287,Z1228,(R u106 (R u74 Z2161 74) 106),Z3436⟩,⟨Z547,Z1533,(R u127 Z2420 127),Z3658⟩,⟨Z902,Z1774,(R Z2699 u124 124),Z3874⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨(R Z378 u16 16),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u37 Z2281 37),Z3506⟩,⟨(R u74 Z592 74),Z1558,(R (R Z2486 u108 108) u128 128),Z3724⟩,⟨Z936,Z1811,Z2794,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z158,Z1187,Z2031,(R u127 Z3257 127)⟩,⟨(R u65 Z446 65),(R (R Z1390 u92 92) u123 123),Z2349,Z3564⟩,⟨(R u74 Z698 74),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2588 u122 122),Z3765⟩,⟨Z972,(R Z1865 u108 108),Z2839,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1040 u92 92),(R u37 Z1911 37),(R Z2907 u128 128)⟩,⟨Z187,Z1215,Z2064,Z3341⟩,⟨(R u15 Z519 15),Z1512,Z2383,Z3620⟩,⟨Z822,Z1751,Z2677,Z3829⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u85 Z1105 85),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨(R Z294 u69 69),(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z3456⟩,⟨(R Z559 u79 79),Z1539,Z2437,Z3665⟩,⟨Z920,Z1785,Z2766,Z3878⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1144 21),Z2016,(R (R Z3180 u58 58) u64 64)⟩,⟨Z400,(R (R Z1336 u92 92) u122 122),Z2299,Z3512⟩,⟨(R u15 Z622 15),(R u15 Z1570 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3742⟩,⟨Z945,(R Z1817 u97 97),Z2798,Z4105⟩⟩,⟨⟨Z164,Z1191,Z2044,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨(R u106 (R u74 Z495 74) 106),(R u21 Z1456 21),Z2358,Z3570⟩,⟨(R u15 Z735 15),Z1635,(R Z2593 u122 122),Z3780⟩,⟨(R Z983 u81 81),(R Z1869 u108 108),(R u127 Z2849 127),(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1060 85),Z1931,(R Z2911 u128 128)⟩,⟨Z247,Z1220,(R u121 (R u106 Z2093 106) 121),Z3380⟩,⟨(R u15 Z525 15),Z1516,(R u15 Z2391 15),Z3641⟩,⟨(R Z827 u79 79),(R u106 Z1755 106),Z2685,Z3835⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),(R u37 Z1970 37),(R u57 Z3111 57)⟩,⟨(R u15 Z318 15),(R u121 Z1265 121),Z2214,Z3488⟩,⟨(R Z564 u79 79),Z1544,(R (R Z2459 u16 16) u64 64),Z3674⟩,⟨Z925,Z1796,Z2771,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨Z139,(R u85 Z1166 85),Z2022,(R (R Z3205 u122 122) u128 128)⟩,⟨Z404,(R (R Z1364 u28 28) u59 59),Z2325,Z3521⟩,⟨(R (R Z665 u69 69) u79 79),(R u127 Z1586 127),Z2560,Z3756⟩,⟨(R Z957 u17 17),(R Z1841 u52 52),(R Z2804 u117 117),Z4129⟩⟩,⟨⟨Z175,Z1195,Z2048,Z3319⟩,⟨(R u106 (R u74 Z500 74) 106),(R u85 Z1481 85),(R u106 Z2366 106),Z3578⟩,⟨(R u15 Z743 15),(R (R Z1655 u92 92) u128 128),(R (R Z2616 u52 52) u59 59),Z3787⟩,⟨Z1001,(R u37 Z1879 37),Z2859,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1076,(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨(R Z270 u5 5),Z1224,(R u121 Z2106 121),Z3408⟩,⟨Z532,Z1520,(R u127 Z2411 127),Z3652⟩,⟨Z897,Z1765,(R Z2694 u124 124),Z3861⟩⟩,⟨⟨(R u1 Z104 1),Z1128,(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1282 u81 81),(R (R Z2221 u108 108) u123 123),Z3496⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z1551,(R (R Z2482 u108 108) u128 128),Z3718⟩,⟨(R Z930 u81 81),Z1800,Z2790,Z3959⟩⟩,⟨⟨Z152,(R u85 Z1170 85),Z2027,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u74 (R u65 Z434 65) 74),Z1379,Z2339,Z3545⟩,⟨(R (R Z692 u10 10) u16 16),(R Z1600 u79 79),(R (R Z2567 u52 52) u58 58),Z3761⟩,⟨Z968,Z1848,(R (R Z2830 u53 53) u63 63),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨Z179,Z1199,Z2052,Z3327⟩,⟨(R u106 (R u74 Z505 74) 106),Z1500,Z2370,Z3596⟩,⟨(R (R u15 Z749 15) u16 16),Z1712,Z2630,Z3816⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1895 101),(R (R Z2881 u52 52) u64 64),(R (R Z1015 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1037 u92 92),(R u37 Z1908 37),Z2888⟩,⟨Z184,Z1204,Z2057,Z3337⟩,⟨Z516,Z1507,Z2375,Z3617⟩,⟨Z819,(R (R Z1737 u33 33) u42 42),(R Z2646 u123 123),Z3826⟩⟩,⟨⟨(R u65 Z67 65),Z1102,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨Z288,Z1231,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3437⟩,⟨Z548,Z1536,(R u127 Z2425 127),Z3660⟩,⟨Z903,Z1775,Z2753,Z3875⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R u101 Z1999 101),Z3158⟩,⟨(R Z379 u16 16),(R (R Z1313 u10 10) u58 58),(R u37 Z2285 37),Z3508⟩,⟨(R (R Z616 u92 92) u108 108),(R u15 Z1559 15),(R (R Z2487 u108 108) u128 128),Z3733⟩,⟨Z941,(R Z1813 u97 97),Z2795,Z4055⟩⟩,⟨⟨Z159,Z1188,Z2034,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨(R u74 Z486 74),(R (R Z1391 u92 92) u123 123),(R Z2351 u42 42),Z3566⟩,⟨(R u74 Z709 74),(R (R Z1630 u16 16) u64 64),(R Z2589 u122 122),Z3775⟩,⟨Z980,(R Z1866 u108 108),(R u127 Z2840 127),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1041 u92 92),(R u37 Z1912 37),Z2908⟩,⟨Z188,Z1216,(R u57 Z2076 57),Z3347⟩,⟨Z520,Z1513,(R u15 Z2386 15),Z3632⟩,⟨Z823,(R u106 Z1752 106),Z2679,Z3830⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1106 85),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3458⟩,⟨(R Z560 u79 79),Z1540,(R (R Z2456 u44 44) u64 64),Z3666⟩,⟨Z921,(R Z1787 u33 33),Z2767,Z3879⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),Z2017,(R (R Z3181 u58 58) u64 64)⟩,⟨Z401,Z1341,(R u101 Z2304 101),Z3515⟩,⟨(R u15 Z631 15),Z1580,(R u121 Z2516 121),Z3746⟩,⟨Z946,Z1818,Z2799,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z172,Z1192,Z2045,(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u74 Z496 74),(R u21 Z1461 21),(R u106 Z2361 106),Z3572⟩,⟨(R u15 Z736 15),Z1640,Z2594,Z3783⟩,⟨(R Z985 u81 81),(R Z1870 u108 108),(R u127 Z2850 127),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1062 85),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨Z258,Z1221,(R u121 (R u106 Z2096 106) 121),Z3388⟩,⟨Z528,Z1517,(R u15 Z2395 15),Z3644⟩,⟨Z883,Z1757,Z2686,Z3840⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1110 85),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨(R Z323 u5 5),(R u121 Z1268 121),(R (R Z2217 u108 108) u123 123),Z3489⟩,⟨Z565,Z1545,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3689⟩,⟨Z927,Z1797,(R Z2776 u53 53),Z3930⟩⟩,⟨⟨Z141,(R u85 Z1167 85),Z2023,(R (R Z3206 u122 122) u128 128)⟩,⟨Z405,(R (R Z1365 u28 28) u59 59),Z2329,Z3524⟩,⟨Z671,(R u127 Z1588 127),(R (R Z2562 u52 52) u58 58),Z3758⟩,⟨(R Z959 u17 17),(R (R Z1842 u44 44) u52 52),Z2806,(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z176,Z1196,Z2049,Z3321⟩,⟨(R u106 (R u74 Z501 74) 106),(R u85 Z1490 85),(R u106 Z2367 106),Z3579⟩,⟨(R u15 Z744 15),(R Z1656 u128 128),(R (R Z2618 u52 52) u59 59),Z3789⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2862,(R (R Z1011 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),(R u21 Z1077 21),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨Z284,Z1225,(R u121 Z2109 121),Z3432⟩,⟨Z541,Z1527,Z2413,Z3653⟩,⟨Z898,Z1770,(R Z2695 u124 124),Z3866⟩⟩,⟨⟨Z113,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨Z353,Z1288,(R Z2222 u123 123),Z3500⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1553,(R Z2483 u108 108),Z3719⟩,⟨(R Z932 u81 81),Z1801,Z2791,Z4024⟩⟩,⟨⟨Z154,(R u85 Z1171 85),Z2028,(R u127 Z3251 127)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1381,Z2343,Z3546⟩,⟨(R (R Z694 u10 10) u16 16),Z1606,Z2579,Z3762⟩,⟨Z969,Z1851,(R (R Z2832 u53 53) u63 63),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z180,Z1200,Z2053,Z3328⟩,⟨(R u74 Z506 74),Z1501,Z2371,Z3613⟩,⟨Z815,Z1724,(R Z2641 u123 123),Z3817⟩,⟨Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2882 u52 52),Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1038,(R u37 Z1909 37),Z2889⟩,⟨Z185,Z1206,Z2060,Z3338⟩,⟨(R u15 Z517 15),Z1510,Z2379,Z3618⟩,⟨Z820,(R u106 Z1749 106),Z2674,Z3827⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),Z1957,(R u121 Z2941 121)⟩,⟨Z289,Z1235,Z2170,Z3439⟩,⟨Z554,Z1537,(R Z2430 u79 79),Z3661⟩,⟨(R Z904 u17 17),Z1782,Z2764,Z3876⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1141 21),(R u101 Z2000 101),Z3178⟩,⟨Z396,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u37 Z2287 37),Z3509⟩,⟨(R u15 Z619 15),(R u15 Z1561 15),Z2488,Z3735⟩,⟨Z943,(R Z1814 u97 97),Z2796,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z160,Z1189,Z2042,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R u106 (R u74 Z489 74) 106),(R (R Z1392 u92 92) u123 123),(R Z2354 u42 42),Z3568⟩,⟨(R u74 Z710 74),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2591 u122 122),Z3776⟩,⟨Z981,Z1867,(R u127 Z2841 127),Z981⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1044 21),(R u37 Z1913 37),(R Z2909 u128 128)⟩,⟨Z189,Z1217,(R u57 Z2080 57),Z3352⟩,⟨Z521,Z1514,Z2387,Z3635⟩,⟨(R Z824 u79 79),(R u106 Z1753 106),Z2680,Z3831⟩⟩,⟨⟨Z88,(R u85 Z1107 85),(R u37 Z1961 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u15 Z305 15),(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),Z3460⟩,⟨(R Z561 u79 79),Z1541,(R (R Z2457 u16 16) u44 44),Z3668⟩,⟨Z922,(R Z1788 u33 33),Z2768,Z3881⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),Z2019,(R Z3183 u58 58)⟩,⟨Z402,Z1358,(R u101 Z2310 101),Z3517⟩,⟨(R u15 Z634 15),(R u127 Z1583 127),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3747⟩,⟨Z954,Z1822,(R Z2802 u117 117),Z4124⟩⟩,⟨⟨Z173,Z1193,Z2046,Z3317⟩,⟨(R u106 (R u74 Z498 74) 106),Z1470,(R u106 Z2362 106),Z3574⟩,⟨(R u15 Z737 15),Z1646,Z2613,Z3784⟩,⟨(R Z988 u81 81),(R u37 Z1873 37),(R u127 Z2852 127),(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1066 85),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨Z261,Z1222,(R u121 (R u106 Z2100 106) 121),Z3395⟩,⟨(R u15 Z530 15),Z1518,(R u15 Z2400 15),Z3645⟩,⟨Z894,(R u106 Z1758 106),Z2689,Z3841⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),(R u101 Z1986 101),(R u57 Z3124 57)⟩,⟨Z332,(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3491⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z1546,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3690⟩,⟨Z928,Z1798,(R Z2777 u53 53),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z149,(R u85 Z1168 85),Z2024,(R (R Z3207 u122 122) u128 128)⟩,⟨Z406,(R (R Z1366 u28 28) u59 59),Z2332,Z3525⟩,⟨Z681,(R u127 Z1592 127),(R (R Z2563 u52 52) u58 58),Z3759⟩,⟨(R Z962 u17 17),(R (R Z1843 u44 44) u52 52),Z2812,(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z177,Z1197,Z2050,Z3322⟩,⟨(R u106 (R u74 Z503 74) 106),(R u85 Z1493 85),(R u106 Z2368 106),Z3589⟩,⟨(R (R u15 Z747 15) u16 16),(R (R Z1657 u92 92) u128 128),(R Z2620 u59 59),Z3791⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1889 101),Z2875,(R (R Z1013 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u21 Z1078 21),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨Z285,Z1226,(R u106 (R u74 Z2150 74) 106),Z3433⟩,⟨Z542,Z1529,(R u127 Z2414 127),Z3654⟩,⟨Z899,Z1771,(R Z2697 u124 124),Z3868⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1131 21),(R u101 Z1996 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z369,(R (R Z1310 u28 28) u58 58),Z2276,Z3501⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1554,(R (R Z2484 u108 108) u128 128),Z3721⟩,⟨(R Z933 u81 81),Z1808,Z2792,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z155,Z1180,Z2029,(R u127 Z3252 127)⟩,⟨(R u74 (R u65 Z440 65) 74),Z1384,Z2344,Z3551⟩,⟨(R Z695 u16 16),(R (R Z1627 u16 16) u28 28),Z2580,Z3763⟩,⟨Z970,Z1854,(R u127 Z2837 127),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z181,Z1201,Z2054,Z3330⟩,⟨Z512,Z1503,(R u106 Z2372 106),Z3614⟩,⟨Z816,Z1728,(R Z2642 u123 123),Z3820⟩,⟨Z1027,Z1905,(R Z2883 u64 64),Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1039 u92 92),(R u37 Z1910 37),(R Z2906 u128 128)⟩,⟨Z186,Z1213,Z2061,Z3339⟩,⟨(R u15 Z518 15),Z1511,Z2382,Z3619⟩,⟨Z821,Z1750,Z2676,Z3828⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u85 Z1104 85),Z1958,(R u121 Z2942 121)⟩,⟨Z293,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),Z3454⟩,⟨Z558,Z1538,Z2435,Z3663⟩,⟨(R Z906 u17 17),Z1784,Z2765,Z3877⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),Z2011,(R (R Z3179 u58 58) u64 64)⟩,⟨Z399,(R u74 Z1331 74),(R u37 Z2291 37),Z3510⟩,⟨(R u15 Z621 15),(R u15 Z1565 15),(R u57 Z2490 57),Z3739⟩,⟨Z944,(R Z1815 u97 97),Z2797,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z161,Z1190,Z2043,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨(R u106 (R u74 Z492 74) 106),(R Z1393 u123 123),(R u106 Z2356 106),Z3569⟩,⟨(R u74 Z715 74),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2592 u122 122),Z3778⟩,⟨Z982,(R Z1868 u108 108),Z2842,Z982⟩⟩⟩,⟨⟨⟨Z35,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1915 37),(R Z2910 u128 128)⟩,⟨Z191,Z1219,(R u57 Z2083 57),Z3378⟩,⟨Z522,Z1515,(R u15 Z2389 15),Z3639⟩,⟨(R Z825 u79 79),Z1754,Z2683,Z3832⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1108 85),(R u37 Z1969 37),Z3105⟩,⟨(R u15 Z308 15),(R u57 Z1251 57),(R Z2196 u59 59),Z3467⟩,⟨(R Z563 u79 79),Z1542,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3670⟩,⟨Z924,(R Z1791 u33 33),Z2770,Z3908⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),Z2020,(R (R Z3184 u58 58) u64 64)⟩,⟨Z403,(R (R Z1363 u28 28) u59 59),(R u101 Z2316 101),Z3519⟩,⟨Z651,Z1584,Z2541,Z3749⟩,⟨Z956,(R (R Z1839 u44 44) u52 52),(R Z2803 u117 117),Z4125⟩⟩,⟨⟨Z174,Z1194,Z2047,Z3318⟩,⟨(R u74 Z499 74),(R u85 Z1475 85),Z2365,Z3577⟩,⟨(R u15 Z740 15),(R (R Z1654 u92 92) u128 128),(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨Z989,(R u37 Z1875 37),(R Z2855 u117 117),Z989⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨Z262,Z1223,(R u121 Z2102 121),Z3401⟩,⟨(R u15 Z531 15),Z1519,Z2409,Z3649⟩,⟨Z896,(R Z1761 u97 97),Z2692,Z3854⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),(R u101 Z1987 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R (R Z350 u69 69) u79 79),(R u121 Z1277 121),(R (R Z2220 u108 108) u123 123),Z3495⟩,⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z1547,Z2476,Z3716⟩,⟨Z929,Z1799,(R Z2778 u53 53),(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z150,(R u85 Z1169 85),Z2025,(R Z3209 u122 122)⟩,⟨(R Z429 u10 10),(R Z1367 u59 59),Z2333,Z3534⟩,⟨Z691,(R u127 Z1597 127),(R (R Z2565 u52 52) u58 58),Z3760⟩,⟨Z967,(R (R Z1844 u44 44) u52 52),Z2813,Z4139⟩⟩,⟨⟨Z178,Z1198,Z2051,Z3325⟩,⟨(R u106 (R u74 Z504 74) 106),Z1496,Z2369,Z3591⟩,⟨(R (R u15 Z748 15) u16 16),(R (R Z1658 u92 92) u128 128),Z2624,Z3792⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1891 101),(R (R Z2880 u52 52) u64 64),(R (R Z1014 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1080 21),(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z286,Z1227,(R u106 (R u74 Z2152 74) 106),Z3434⟩,⟨Z546,Z1530,(R u127 Z2416 127),Z3656⟩,⟨Z901,Z1773,(R Z2698 u124 124),Z3873⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1132 21),(R u101 Z1997 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z372,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u37 Z2278 37),Z3505⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R u15 Z1556 15),(R Z2485 u128 128),Z3722⟩,⟨(R Z934 u81 81),Z1810,Z2793,Z4040⟩⟩,⟨⟨Z156,Z1182,Z2030,(R u127 Z3253 127)⟩,⟨(R u65 Z443 65),(R (R Z1389 u92 92) u123 123),Z2345,Z3563⟩,⟨(R (R Z697 u10 10) u16 16),(R (R Z1628 u28 28) u64 64),Z2586,Z3764⟩,⟨Z971,Z1863,Z2838,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z182,Z1202,Z2055,Z3331⟩,⟨(R u15 Z513 15),Z1504,(R u106 Z2373 106),Z3615⟩,⟨Z817,Z1731,(R Z2644 u123 123),Z3823⟩,⟨Z1028,(R u37 Z1906 37),(R (R Z2884 u52 52) u64 64),Z1028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
