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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644276252) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 1695823) (lf 1728691)) (node (node (lf 92919001325703) (lf 16644374568) (lf 92919001325703) (lf 92919001325703)) (lf 8855301943827497320592) (lf 12617996332616565440534) (lf 3293455)) (node (node (lf 30238247673863) (lf 15772221512) (lf 30238247673863) (lf 30238247673863)) (lf 106115557187765) (lf 15101321437) (lf 3227973)) (node (lf 811043) (lf 56630687883271) (lf 909419) (lf 3457393))) (node (node (node (lf 872488965) (lf 16107044894) (lf 872488965) (lf 872488965)) (lf 3288702989) (lf 53331750412361) (lf 14020088513050138345532)) (node (node (lf 42333143932933) (lf 105565330604086) (lf 42333143932933) (lf 42333143932933)) (lf 1482805) (lf 14832853203) (lf 3359007)) (node (node (lf 963853893275631750) (lf 131956428636256) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738356146207) (lf 130307766132901) (lf 3342667)) (node (lf 95119098552453) (lf 1646665) (lf 110016824868412175078228012) (lf 3539325))) (node (node (node (lf 2617319431) (lf 13423108168) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 123709085556937) (lf 2072769)) (node (node (lf 7674638256168252850312) (lf 117660629778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015642742935) (lf 14832853149) (lf 3522857)) (node (node (lf 10404369013426501156891) (lf 2031723) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 175926223011888) (lf 1071984270166999238) (lf 3293535)) (node (lf 56628540203047) (lf 1044949476249747592) (lf 132507192058063) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 2031779) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 14698602707) (lf 3195139)) (node (node (lf 1286297) (lf 15302418532) (lf 1286297) (lf 1286297)) (lf 1548349) (lf 12913153249393756454942) (lf 3408183)) (node (lf 10551960982613777399830) (lf 11953940561512599404548) (lf 132506789388489) (lf 3359079)) (node (lf 22542605918217) (lf 6241787981) (lf 16175177937) (lf 10469269532)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274616862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 5436465167) (lf 8389615707)) (node (node (lf 110510650499205) (lf 12080144436) (lf 110510650499205) (lf 110510650499205)) (lf 3691421747) (lf 122060220809366) (lf 3375385)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 106115557138605) (lf 1013431976714698912) (lf 3293511)) (node (lf 1859747) (lf 118211393167559) (lf 1958123) (lf 3359091))) (node (node (node (lf 4630618117) (lf 11275624488) (lf 4630618117) (lf 4630618117)) (lf 12685025453) (lf 62127843418185) (lf 2056431)) (node (node (lf 112711552868493) (lf 117659958689846) (lf 112711552868493) (lf 112711552868493)) (lf 1387141674136125476) (lf 1810525) (lf 3227941)) (node (node (lf 1253401) (lf 15301697636) (lf 1253401) (lf 1253401)) (lf 11732412989545260630046) (lf 1062975421309026468) (lf 3408215)) (node (lf 125906229502117) (lf 12101424440460528091144) (lf 139104127590605) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 132505178579089) (lf 1974497)) (node (node (lf 1237139) (lf 12885778496) (lf 1237139) (lf 1237139)) (lf 104465886920854) (lf 16980353229) (lf 3260715)) (node (node (lf 1286173) (lf 16644964464) (lf 1286173) (lf 1286173)) (lf 565315) (lf 1071983720075411622) (lf 3440993)) (node (lf 88859811120685952352403462) (lf 745551) (lf 16040714415) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446953) (lf 1728709) (lf 3293443)) (node (node (lf 12147990661) (lf 1597547) (lf 12147990661) (lf 12147990661)) (lf 68723570860085) (lf 123710025162959) (lf 3522875)) (node (lf 106113677893785) (lf 13490495621) (lf 128108474212521) (lf 3506535)) (node (lf 1333088032240467976) (lf 7315497029) (lf 1007715) (lf 100066027552796)))) (node (node (node (node (lf 1597573) (lf 548894) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 14027448519) (lf 2056411)) (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 3691405331) (lf 1794139) (lf 3490073)) (node (node (lf 100615582834835) (lf 15772336214) (lf 100615582834835) (lf 100615582834835)) (lf 139100905971869) (lf 15504023779) (lf 3457353)) (node (lf 29139809902597) (lf 118210990497927) (lf 68727060930661) (lf 3187075))) (node (node (node (lf 1155205) (lf 12215148598) (lf 1155205) (lf 1155205)) (lf 11611185293) (lf 53331750363153) (lf 1827007)) (node (node (lf 9961593105863934074886) (lf 12214689846) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1499191) (lf 68725987057741) (lf 3227943)) (node (node (lf 153933305790472) (lf 138553766936676) (lf 153933305790472) (lf 153933305790472)) (lf 12819325111) (lf 1612349146651181126) (lf 3539287)) (node (lf 8412526037914533249156) (lf 128107132035271) (lf 8855504637150434525356) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 8855446076609906966728) (lf 16980582625)) (node (node (lf 10537345171) (lf 138551351017536) (lf 10537345171) (lf 10537345171)) (lf 4228341787) (lf 1826911) (lf 3309875)) (node (lf 1279072875734867994) (lf 1614019) (lf 128108608659625) (lf 3539297)) (node (lf 127004935774343) (lf 1794253) (lf 62129722499121) (lf 125354526933016))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783081) (lf 52232641470535) (lf 3514795)) (node (node (lf 810733705035399300) (lf 2031811) (lf 810733705035399300) (lf 810733705035399300)) (lf 68723839311925) (lf 14967038159) (lf 3375425)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 136904835670185) (lf 3342701)) (node (lf 128104447402149) (lf 14027432133) (lf 811059) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 15033171998) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 16040714439) (lf 68726792364093)) (node (node (lf 6198790635083801870468) (lf 15772057652) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12148170899) (lf 6376087579) (lf 3391773)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 35738356244535) (lf 1603340847750594628) (lf 3195211)) (node (lf 55528894275589) (lf 127008023044231) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 1613957) (lf 1597475) (lf 1613957) (lf 1613957)) (lf 4228259887) (lf 123709085573321) (lf 137454927200446)) (node (node (lf 10035389090457605734408) (lf 138550679928886) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1396146124410372118) (lf 12839366271999406604316) (lf 3408169)) (node (node (lf 87971199107208) (lf 16644882534) (lf 87971199107208) (lf 87971199107208)) (lf 1441187619047702576) (lf 128108608643271) (lf 3277149)) (node (lf 56628003282983) (lf 1044949476249747652) (lf 62129856897071) (lf 10200793112))) (node (node (node (lf 11208417415) (lf 1925283) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 5839151123) (lf 16175079617)) (node (node (lf 1286291) (lf 14362894422) (lf 1286291) (lf 1286291)) (lf 12685107379) (lf 53332690001951) (lf 3473717)) (node (lf 14832345229) (lf 1613893) (lf 136904835915977) (lf 3424613)) (node (lf 8486285992611741450374) (lf 1794243) (lf 13577312605488510795824) (lf 131951596797976))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030833321) (lf 1540282755446358086) (lf 3211529)) (node (node (lf 47830433718291) (lf 123158724870216) (lf 47830433718291) (lf 47830433718291)) (lf 33538661785629) (lf 193520556818524) (lf 3506497)) (node (lf 1335331) (lf 56630687899719) (lf 9150666052579047833768) (lf 3342703)) (node (lf 1044931881915957412) (lf 13758931085) (lf 2056403) (lf 126454307012636))))) (node (node (node (node (node (lf 286725) (lf 138548935098396) (lf 286725) (lf 286725)) (lf 385069) (lf 5436465223) (lf 137454121795762)) (node (node (lf 110511187370119) (lf 138549740404776) (lf 110511187370119) (lf 110511187370119)) (lf 8855301943827497287824) (lf 118211661586583) (lf 3457297)) (node (node (lf 47830433718279) (lf 131954818023496) (lf 47830433718279) (lf 47830433718279)) (lf 103916399665309) (lf 15101321377) (lf 3293509)) (node (lf 1351843) (lf 98530627489893313900199942) (lf 876643) (lf 3482023))) (node (node (node (lf 2483101701) (lf 2031646) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 62127843434569) (lf 1711436585126035516)) (node (node (lf 9887797121270329483268) (lf 12214362166) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1387141674136125476) (lf 16846135515) (lf 3522847)) (node (node (lf 963870386017198226) (lf 16644833376) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638576148511) (lf 1062977070778040516) (lf 3178833)) (node (lf 125905692598437) (lf 44535120453701) (lf 139104396091621) (lf 3383707))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 132505178579145) (lf 2040049)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 104465887019174) (lf 15101305037) (lf 3162411)) (node (node (lf 10404369013426501148690) (lf 2031851) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953575585) (lf 1071984270166999206) (lf 3318163)) (node (lf 56628540137479) (lf 1044949476249731208) (lf 132507192058031) (lf 100065759117336))) (node (node (node (lf 22541666164743) (lf 16912449571) (lf 22541666164743) (lf 22541666164743)) (lf 35737416605713) (lf 14430134419) (lf 3227907)) (node (node (lf 12147957893) (lf 15435874371) (lf 12147957893) (lf 12147957893)) (lf 35738222026805) (lf 12913148743045081579550) (lf 3473719)) (node (lf 10551960982613777399822) (lf 13758963909) (lf 132506789388457) (lf 3408231)) (node (lf 26940786647049) (lf 7315529805) (lf 16175177905) (lf 10940022812)))) (node (node (node (node (lf 1106053) (lf 12080021534) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 6375989319) (lf 8389615675)) (node (node (lf 92919001325701) (lf 13087703092) (lf 92919001325701) (lf 92919001325701)) (lf 3959857203) (lf 118211594469526) (lf 3408153)) (node (node (lf 47830836371463) (lf 125358687682646) (lf 47830836371463) (lf 47830836371463)) (lf 139101174472885) (lf 1859683) (lf 3375433)) (node (lf 1351717) (lf 127007486189767) (lf 1925347) (lf 3391859))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 62128917192781) (lf 2056415)) (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328817643556) (lf 68725987057755) (lf 3309861)) (node (node (lf 153933305790472) (lf 15772450916) (lf 153933305790472) (lf 153933305790472)) (lf 106115691405495) (lf 1062977070777794724) (lf 3424599)) (node (lf 125906229436549) (lf 1477220814650114056) (lf 139104127590573) (lf 105562780467216))) (node (node (node (lf 4765048839) (lf 15301640227) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 132506252353737) (lf 1974465)) (node (node (lf 1269907) (lf 15772155968) (lf 1269907) (lf 1269907)) (lf 855784546461073558) (lf 14832738461) (lf 3309867)) (node (node (lf 51131384569883) (lf 138554572243056) (lf 51131384569883) (lf 51131384569883)) (lf 581699) (lf 132506789404901) (lf 3473761)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 109961363914776))) (node (node (node (lf 40133852209157) (lf 105564391079976) (lf 40133852209157) (lf 40133852209157)) (lf 62125695639569) (lf 1810629) (lf 3326211)) (node (node (lf 1286277) (lf 16107044931) (lf 1286277) (lf 1286277)) (lf 68723570860061) (lf 15101321431) (lf 3211583)) (node (lf 123705863938201) (lf 125907571875973) (lf 136905372803273) (lf 3539303)) (node (lf 1333091880732508168) (lf 5167947789) (lf 1007699) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 1597470) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 14966989007) (lf 2056379)) (node (node (lf 110511187435657) (lf 125356405981236) (lf 110511187435657) (lf 110511187435657)) (lf 92484965266054652776169490) (lf 6376104027) (lf 3522841)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 139100905906333) (lf 8634112179769926238370) (lf 3490121)) (node (lf 55528894308389) (lf 127007083520135) (lf 62129722662989) (lf 3219847))) (node (node (node (lf 11074117765) (lf 12885426211) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 62127843385361) (lf 16846282943)) (node (node (lf 113261375774854) (lf 15772074038) (lf 113261375774854) (lf 113261375774854)) (lf 34638307581975) (lf 53332555702301) (lf 3309863)) (node (node (lf 153933305790472) (lf 15435915366) (lf 153933305790472) (lf 153933305790472)) (lf 12819292335) (lf 1612349146651181094) (lf 3359067)) (node (lf 8412526040113556504708) (lf 114912455614601) (lf 9298240007368015970476) (lf 16644177936))) (node (node (node (lf 10134610055) (lf 876579) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 8855446076609906966672) (lf 16980385985)) (node (node (lf 12147957907) (lf 13422362691) (lf 12147957907) (lf 12147957907)) (lf 8254873627) (lf 53332690034775) (lf 3375413)) (node (lf 10478164998020038606860) (lf 1630403) (lf 136905372803303) (lf 3162467)) (node (lf 127005875364007) (lf 1695939) (lf 1657386792662171728) (lf 126454038577176))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849705) (lf 52232641470487) (lf 3547567)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 35738221912093) (lf 1843297) (lf 3408193)) (node (lf 123708011454617) (lf 1630279) (lf 9150666052579048063176) (lf 3211631)) (node (lf 128104447402121) (lf 14832771277) (lf 679987) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 15301640222) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 13893165199) (lf 1711436586065690716)) (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (lf 12550856883) (lf 8255135771) (lf 3440925)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 35738356244511) (lf 1603340847750594596) (lf 3244363)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 68726792429645) (lf 3441021))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 132505178595529) (lf 2072825)) (node (node (lf 114910844690577) (lf 12885450816) (lf 114910844690577) (lf 114910844690577)) (lf 1396149973036613654) (lf 12839492372788972978204) (lf 3424553)) (node (node (lf 17044376608787) (lf 138553901154406) (lf 17044376608787) (lf 17044376608787)) (lf 175926223028284) (lf 128108608643239) (lf 3293533)) (node (lf 30239321546759) (lf 936859236700815496) (lf 13503521126143666798638) (lf 10200834072))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 1761491) (lf 1135043461647171776)) (node (node (lf 1482899) (lf 15033172035) (lf 1482899) (lf 1482899)) (lf 16845889723) (lf 53332689936415) (lf 3506485)) (node (lf 34636696870935) (lf 55530505183301) (lf 136904835915945) (lf 3457381)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 1657386792661942320) (lf 16644243480))) (node (node (node (lf 84122371432583) (lf 11275165736) (lf 84122371432583) (lf 84122371432583)) (lf 106114751733905) (lf 1540282755446358038) (lf 3178765)) (node (node (lf 17044108140551) (lf 125357748158536) (lf 17044108140551) (lf 17044108140551)) (lf 68723570810925) (lf 1585320401457348688) (lf 3522881)) (node (lf 303139) (lf 47833655336967) (lf 9150666052578913616040) (lf 3375473)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 2056371) (lf 10469859356))))) (node (node (node (node (node (lf 155655) (lf 286750) (lf 155655) (lf 155655)) (lf 876591) (lf 6376005711) (lf 2040040)) (node (node (lf 110512261111943) (lf 100067638165556) (lf 110512261111943) (lf 110512261111943)) (lf 8855301943827363070096) (lf 122609976533143) (lf 3358995)) (node (node (lf 47832447000599) (lf 16644636744) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021045) (lf 15101305041) (lf 3342661)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 1007723) (lf 3506545))) (node (node (node (lf 4630585349) (lf 16912449566) (lf 4630585349) (lf 4630585349)) (lf 7315234829) (lf 62128917192783) (lf 16980599005)) (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (lf 169328817643570) (lf 16846151899) (lf 3178789)) (node (node (lf 963870386017198214) (lf 138553498501216) (lf 963870386017198214) (lf 963870386017198214)) (lf 34638307647519) (lf 1062977070778040484) (lf 3211601)) (node (lf 125906229469349) (lf 40136939708425) (lf 132507057823949) (lf 83572547584016))) (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 11879702695) (lf 114912724066449) (lf 2040033)) (node (node (lf 1812127763) (lf 125357211287616) (lf 1812127763) (lf 1812127763)) (lf 104465887019158) (lf 16980386013) (lf 3195179)) (node (node (lf 120407060603027) (lf 16912449643) (lf 120407060603027) (lf 120407060603027)) (lf 869299194305052832) (lf 1044962122311188646) (lf 3375457)) (node (lf 88858040197222780681601030) (lf 647245) (lf 16040911055) (lf 105563317338136))) (node (node (node (lf 40133852209159) (lf 16912769148) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446957) (lf 14698569875) (lf 3252619)) (node (node (lf 1253509) (lf 15436636262) (lf 1253509) (lf 1253509)) (lf 35738222026781) (lf 123710025195735) (lf 3506487)) (node (lf 10551960982613777367054) (lf 125907840344261) (lf 136904835899593) (lf 3424615)) (node (lf 1333091880732508196) (lf 5436448781) (lf 16175145169) (lf 92369446043676)))) (node (node (node (node (lf 1204357) (lf 12214255646) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 7449731143) (lf 2072827)) (node (node (lf 110511187370117) (lf 109963242962996) (lf 110511187370117) (lf 110511187370117)) (lf 3557187603) (lf 122060220711062) (lf 3424537)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 103915996946589) (lf 6913040483) (lf 3408201)) (node (lf 29140078370853) (lf 113812943986823) (lf 2056427) (lf 3252619))) (node (node (node (lf 1122437) (lf 12080930868) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 53331750395921) (lf 2056383)) (node (node (lf 17043571204103) (lf 125356540198966) (lf 17043571204103) (lf 17043571204103)) (lf 12148170917) (lf 53332555816989) (lf 3326245)) (node (node (lf 153933305790472) (lf 131956697071716) (lf 153933305790472) (lf 153933305790472)) (lf 106115691372719) (lf 1892455) (lf 3473751)) (node (lf 6641602578041397330052) (lf 1477224663142154248) (lf 130307497500845) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 15302156388) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 123709085524113) (lf 1843393)) (node (node (lf 1466515) (lf 131954281152576) (lf 1466515) (lf 1466515)) (lf 4228358203) (lf 16980353181) (lf 3326251)) (node (node (lf 51131384569869) (lf 16913465468) (lf 51131384569869) (lf 51131384569869)) (lf 680003) (lf 136904835916005) (lf 3490145)) (node (lf 100616656707719) (lf 1695949) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446929) (lf 14765670596) (lf 3350935)) (node (node (lf 1482909) (lf 16107724912) (lf 1482909) (lf 1482909)) (lf 35738221977645) (lf 15101321423) (lf 3277119)) (node (lf 106113677893777) (lf 15369609413) (lf 136905372803241) (lf 3178861)) (node (lf 1333091880732491784) (lf 7315628109) (lf 1007667) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 13422362654) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 16040730831) (lf 2072701)) (node (node (lf 110512261177481) (lf 126455917625396) (lf 110512261177481) (lf 110512261177481)) (lf 12282405043) (lf 6241869851) (lf 3277083)) (node (node (lf 100615582834823) (lf 16644751446) (lf 100615582834823) (lf 100615582834823)) (lf 9298023808194401632412) (lf 1876069) (lf 3539273)) (node (lf 55528088969221) (lf 127008023109831) (lf 62129722662957) (lf 3375485))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 62128917192721) (lf 16846151871)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 1396149973036711974) (lf 68725987057693) (lf 3326247)) (node (node (lf 18790686728) (lf 15772467302) (lf 18790686728) (lf 18790686728)) (lf 1581121) (lf 1612345298024710182) (lf 3391835)) (node (lf 1368103) (lf 128106595147913) (lf 1957999) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 1728595) (lf 16712081633)) (node (node (lf 1253523) (lf 13423370312) (lf 1253523) (lf 1253523)) (lf 94905178124558541550665754) (lf 53332690034719) (lf 3391797)) (node (lf 1279072875734867980) (lf 1728707) (lf 132506789404873) (lf 3375461)) (node (lf 127005875298439) (lf 1794255) (lf 1657386792662171696) (lf 10201423896))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 47834326425623) (lf 3383707)) (node (node (lf 17044108140563) (lf 16913031292) (lf 17044108140563) (lf 17044108140563)) (lf 68723839311917) (lf 53332690051153) (lf 3440961)) (node (lf 1008911880453062808) (lf 47834058006599) (lf 9150666052579048063144) (lf 3244399)) (node (lf 97318121808009) (lf 15906513101) (lf 1666398938913718322) (lf 123155772080156)))) (node (node (node (node (lf 873787397950718084) (lf 15435874334) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 16040714383) (lf 1711436586065690684)) (node (node (lf 24740957921293) (lf 16644472884) (lf 24740957921293) (lf 24740957921293)) (lf 12282388627) (lf 104576584825608357357961242) (lf 3490077)) (node (node (lf 118209782145159) (lf 15033262176) (lf 118209782145159) (lf 118209782145159)) (lf 35738356211759) (lf 1603336999258325028) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 68726792429613) (lf 3473789))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 114912858284177) (lf 2072817)) (node (node (lf 7674566190327676371080) (lf 13087801408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015642841239) (lf 15101305051) (lf 3457321)) (node (node (lf 32437673631771) (lf 16107044971) (lf 32437673631771) (lf 32437673631771)) (lf 1441187619047702576) (lf 128108608413863) (lf 3342685)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 13503516619794991923246) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 1794259) (lf 3162371)) (node (node (lf 10537345157) (lf 15033983072) (lf 10537345157) (lf 10537345157)) (lf 12550824091) (lf 52232909938719) (lf 3522869)) (node (lf 52231030431771) (lf 55530236715013) (lf 128108608430249) (lf 3506533)) (node (lf 1384489) (lf 1679437) (lf 1657386792527724592) (lf 138548666662936))) (node (node (node (lf 92918464454791) (lf 15771959336) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607913) (lf 1540278906820018198) (lf 3293453)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 68723570810909) (lf 193520556818512) (lf 3547567)) (node (lf 319523) (lf 56629748359175) (lf 1925227) (lf 3408241)) (node (lf 1044928033423917192) (lf 14832738445) (lf 1859795) (lf 15771861020))))) (node (node (node (node (node (lf 286727) (lf 1335326) (lf 286727) (lf 286727)) (lf 876603) (lf 7449747535) (lf 2056315)) (node (node (lf 92918464454789) (lf 105565196386356) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 122060220809414) (lf 3490067)) (node (node (lf 47830836371475) (lf 138551887888456) (lf 47830836371475) (lf 47830836371475)) (lf 139100906021021) (lf 15101304993) (lf 3227975)) (node (lf 1466531) (lf 98531217821735768159698950) (lf 1941739) (lf 3539313))) (node (node (node (lf 2483134469) (lf 11274616867) (lf 2483134469) (lf 2483134469)) (lf 11879686309) (lf 53331750395977) (lf 1139548160517701820)) (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 169328347856932) (lf 9224371956933029675162) (lf 3195173)) (node (node (lf 963870385950048390) (lf 126459138850916) (lf 963870385950048390) (lf 963870385950048390)) (lf 11732417495893935505438) (lf 1044961022799544484) (lf 3359063)) (node (lf 125905424130181) (lf 1477224663142154308) (lf 132507057823917) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 15033172003) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 123709085556881) (lf 2040001)) (node (node (lf 10109185075051814371347) (lf 126456722931776) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 100617260679318) (lf 15101304989) (lf 3244331)) (node (node (lf 102265051635858) (lf 16913358972) (lf 102265051635858) (lf 102265051635858)) (lf 1597507) (lf 1071984270166769830) (lf 3408225)) (node (lf 88859811084653856798556166) (lf 745549) (lf 16040911023) (lf 10201096216))) (node (node (node (lf 40133315338245) (lf 98967321215016) (lf 40133315338245) (lf 40133315338245)) (lf 35737416572945) (lf 1810643) (lf 3260675)) (node (node (lf 1482905) (lf 1925187) (lf 1482905) (lf 1482905)) (lf 68723839311931) (lf 15101321435) (lf 3522871)) (node (lf 88521223381137) (lf 15369576645) (lf 136904835899561) (lf 3457383)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 8892402629997261095088) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 12885426206) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 7449862223) (lf 16980599003)) (node (node (lf 110512261111941) (lf 117659824472116) (lf 110512261111941) (lf 110512261111941)) (lf 3959873587) (lf 999917328870719638) (lf 3473689)) (node (node (lf 47832446984199) (lf 14362173526) (lf 47832446984199) (lf 47832446984199)) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 55528357437477) (lf 127008023060679) (lf 1941613) (lf 3449251))) (node (node (node (lf 11074084997) (lf 12214255651) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 62128917192777) (lf 1958111)) (node (node (lf 25840603766799) (lf 126456051843126) (lf 25840603766799) (lf 25840603766799)) (lf 103366241173668) (lf 68725718605853) (lf 3211559)) (node (node (lf 18790686742) (lf 16644866148) (lf 18790686742) (lf 18790686742)) (lf 12953575607) (lf 61029808136231) (lf 3490135)) (node (lf 8412490009117514285188) (lf 1477224663142137864) (lf 139104127393965) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 132505178546321) (lf 16980582641)) (node (node (lf 12013723795) (lf 16644571200) (lf 12013723795) (lf 12013723795)) (lf 8254890043) (lf 9298167940976811278492) (lf 3178801)) (node (lf 1279055281468424204) (lf 811075) (lf 128108608659657) (lf 3514795)) (node (lf 127005875314855) (lf 1679555) (lf 62129856946257) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 91882494582086001678942224) (lf 1761367) (lf 3416479)) (node (node (lf 1482885) (lf 2031683) (lf 1482885) (lf 1482885)) (lf 35738221977629) (lf 14967070935) (lf 3350935)) (node (lf 106113677861009) (lf 15369543813) (lf 132506789159081) (lf 3309933)) (node (lf 92919941079177) (lf 7315496973) (lf 811091) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 14362001438) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 14966972615) (lf 68727731888189)) (node (node (lf 110512261243017) (lf 12080472116) (lf 110512261243017) (lf 110512261243017)) (lf 12550840499) (lf 6376087635) (lf 3293467)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 1564735) (lf 59930162274341) (lf 3162443)) (node (lf 55528894341157) (lf 127007486173319) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 1351813) (lf 548899) (lf 1351813) (lf 1351813)) (lf 3288719399) (lf 101553901283135817486237712) (lf 16040845503)) (node (node (lf 10035389090457605750792) (lf 16644489270) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1396149973036711958) (lf 68725718491165) (lf 3375401)) (node (node (lf 10805780631) (lf 131956831289446) (lf 10805780631) (lf 10805780631)) (lf 35738356260913) (lf 1612349146650951718) (lf 3178845)) (node (lf 30239724216359) (lf 128107132035209) (lf 62129856897103) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 1335403) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 6107619411) (lf 16711950529)) (node (node (lf 12147990675) (lf 14362001475) (lf 12147990675) (lf 12147990675)) (lf 12819341499) (lf 53332690001999) (lf 3424565)) (node (lf 10805813389) (lf 1859779) (lf 132506789404841) (lf 3391845)) (node (lf 6715398561535624495238) (lf 1925327) (lf 13577312605488510795824) (lf 15771828248))) (node (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318390276241) (lf 52232641372183) (lf 3178761)) (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (lf 68723839311901) (lf 1585320401457348688) (lf 3473729)) (node (lf 1008911880453062800) (lf 56630151028807) (lf 8855486620552901755048) (lf 3285391)) (node (lf 792726454291169416) (lf 15906480325) (lf 2056419) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 1925150) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1712209) (lf 1711436586065559612)) (node (node (lf 42333143965709) (lf 138550545711156) (lf 42333143965709) (lf 42333143965709)) (lf 6863008549520194945170) (lf 14967087323) (lf 3522845)) (node (node (lf 819738705199775878) (lf 15772418144) (lf 819738705199775878) (lf 819738705199775878)) (lf 35738356211743) (lf 1603340847750348836) (lf 3293515)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 110016382146554406048989228) (lf 3506557))) (node (node (node (lf 1543577607) (lf 13422362659) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 123709085573265) (lf 2072801)) (node (node (lf 7674638247921714299016) (lf 109964048269376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617327796375) (lf 16980353243) (lf 3506473)) (node (node (lf 50029859676187) (lf 16108052592) (lf 50029859676187) (lf 50029859676187)) (lf 175926223028272) (lf 131407143297191) (lf 3211615)) (node (lf 56627600613383) (lf 1044945627757707400) (lf 16175194343) (lf 92369177608216))) (node (node (node (lf 7305658333200028598407) (lf 2031651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605737) (lf 1728659) (lf 3187075)) (node (node (lf 12147990681) (lf 15301640259) (lf 12147990681) (lf 12147990681)) (lf 16845856923) (lf 52232641437727) (lf 3359031)) (node (lf 52231030431767) (lf 11953832472922519257092) (lf 136905372803301) (lf 3539301)) (node (lf 26940786663461) (lf 5436448837) (lf 16175194349) (lf 10469228572))) (node (node (node (lf 110510650499207) (lf 131952670539816) (lf 110510650499207) (lf 110510650499207)) (lf 132503030800529) (lf 1540282755446259734) (lf 3326221)) (node (node (lf 47830836387863) (lf 13422649416) (lf 47830836387863) (lf 47830836387863)) (lf 68723570745373) (lf 193520556802128) (lf 3178821)) (node (lf 417827) (lf 56630687948871) (lf 893035) (lf 3441009)) (node (lf 1044931881915957384) (lf 8707854109071898083468) (lf 1859763) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e24a7c31f0675 0x135c23c495186f2 0x1334400495386fe 0x255617082ef0c4e) (w 0x255e346878f0e91 0xa54162495989f2 0x1d5e3cc875692b7 0x1c9c23f495d8efa)) (q (w 0x4cc4afc6890cea 0x11fa4b1c4d912c3 0x13c4243496589b2 0x25a63d1872692cf) (w 0x1e8c36f496b8e16 0xadc4b7c68912db 0x1e5a4b8c289025e 0x25d63a389738f32))) (q (q (w 0x25e627c89778c36 0x25ee03180690011 0x1a224bec5ff0a85 0x260623d897f92d2) (w 0xada4c1c5f308f5 0xe2424649858512 0x25cc3be498789d2 0x262e2e9861b1313)) (q (w 0x26362f982ef0549 0x14c24b2c0ff12c9 0x1e6434c498f8a1a 0x26463cc86f28d33) (w 0x191c4c9c63b11a1 0x265e3c98718932b 0x17d24ccc7a30e89 0x18123c4c6750f12)))) (q (q (q (w 0x1e3c36b499b8ab2 0x267632088ce8daf 0x26864ca899f929a 0x268e3b387830e59) (w 0x1c9a4d2c5690a45 0x266623c87279332 0x1be43a6c74f0e99 0x1b524d4c4fd134f)) (q (w 0x1d3427d49ab9322 0x126c1698142935b 0x19bc36a82a685a7 0x26be1c7848a8937) (w 0x11b24d8c7990e8d 0xe4424649b386c6 0x26de4b686f0936b 0x8624dcc0e70fcd))) (q (q (w 0x1b7c15a49bb84ea 0x12a42c78626937b 0x27061458328937f 0x1dea4e1c0e710cd) (w 0x22124e2c7610f46 0x15c430249c781ce 0x272e4db833e9393 0x224a338c6710d39)) (q (w 0x1d1427e469d86ce 0x1b2c3a1871e939b 0xb1a4e7c2090796 0x36c00e49d1839a) (w 0x27561c8801c93a7 0x1b36104866d0d99 0x14724ebc29d0589 0x3844dc49d98be2))))) (q (q (q (q (w 0xefc1f883c09373 0x2776113821893b7 0x724efc7990da9 0x1b6a478c86111e2) (w 0xcc410c49e18e9e 0x27964d5834093c7 0x7f24eac35313a9 0x1d824f3c183030a)) (q (w 0x27a63aa87618f46 0x14d24f5c601058d 0x1b2c10449ed93d2 0x11940a284a68d97) (w 0x201c409801c828b 0x204e25a815488cb 0x6140c382c71061 0x27c64db833a93df))) (q (q (w 0x1b7e33a86df0571 0xa944f9c6d70f35 0x27d625a82fd0c3e 0x187a4fbc78f0f35) (w 0x274a4fcc2ab13e6 0x279415549d381de 0xa924fdc19304d2 0x24c09c49fd9356)) (q (w 0x28063be85dc93ff 0x180a501c45b0911 0x26443cb46258c4a 0x1bd2502c33b1323) (w 0x16ca503c6bb0f1e 0xd9c2934a0987ee 0x283618f87b89417 0x1caa507c4a908d9)))) (q (q (q (w 0x1e3c387472b8f1e 0xeb4509c7491423 0x198a50bc4fd142b 0x286600486c70f1a) (w 0x148c29382330b65 0x8b411982009437 0xc3c10c4a1d8b66 0x1aee3c786ba861f)) (q (w 0xc141874a1f8efe 0xc3e4bb84f6860b 0x25de33787970c3d 0x13fc510c9750c3d) (w 0x289614482a29447 0x146a513c78d0e35 0x16a42914a298bd2 0x28b614482b49457))) (q (q (w 0xc1e18383130431 0x19aa517c1930a39 0x178c504466b8cda 0x14941008527045a) (w 0xa6c30145e3834a 0x1cbe3a7872e8cdb 0x64c0f24a098dca 0x28ce14d82189463)) (q (w 0x13fa4d8c9b10da9 0x269c19d4a3592ea 0x266427c4a3789f2 0x26c64d882a49333) (w 0x28e645685911169 0xcea502ca050c3d 0x28f61528a3b9356 0x13e251fc42f09fd)))))) (q (q (q (q (q (w 0x1c9c27c4a419442 0x2916504847e9487 0x1872523c6130431 0xbc41a08a499322) (w 0x282650482b89497 0x2936082828908fe 0x1c4a4b1c0ff12c5 0xeb435f8a4f8e9e)) (q (w 0x2946134842f03d6 0x4d4349c6730d25 0x9a42c88a4a94a7 0x295e079813294ab) (w 0x296633286630011 0x4d233ac6751379 0x1644481495992b2 0x1bc09949bd91f6))) (q (q (w 0x297603a83aa94b7 0x4ba52fc6cd0ef1 0xfa430d4a6181e6 0x299614a82ae94c7) (w 0x1b9a360c6730d81 0x10bc1d646e78ce6 0x1b72534c07514cf 0x28641044a6b8ce6)) (q (w 0x29b60d48a649433 0x822537ca1309fd 0x17ac30d46c78d8e 0x29ce2f4851894e3) (w 0x86238dc71b0795 0xc0c10c4a758602 0x26443114303861a 0x1e063c18780861b)))) (q (q (q (w 0x13fc2ee8a778e96 0xc5c268863894f3 0x10bc5378a6694f7 0x29fe50983a694fb) (w 0x252a540c63b1261 0x1a2a541c63b0c86 0x1c32542c6d50f32 0x9a45184a878eae)) (q (w 0x177433987869513 0x1e0c38846738df6 0x4d4545c68f0e23 0x13fa546c07514ce) (w 0x2a4609a8a8f92ae 0x198e332866312f5 0xaea332c5ab0a49 0x25bc099497b81fa))) (q (q (w 0x197c32e80089527 0x197e37983408cbb 0x1a3c35ec7830d79 0x2826504847c952b) (w 0x1a32523c58d148d 0x2a5e37a868d8f1e 0x2a6e19f8a99825e 0x203254ec31f0575)) (q (w 0x2a141534a9f81fe 0x13f2551c1351543 0xa9253fc42f14fe 0x1812552c66f0daa) (w 0xdbc2934aa78a7a 0x2aae2f9847c9553 0xd04556ca970265 0x1d40994aaf80ea))))) (q (q (q (q (w 0x2ace1348a4a9563 0x28b255ac19303d1 0x17b430f4ab793e2 0x1e5c55dc2a51573) (w 0x1d1c337c66f0daa 0x2ce12680b28dab 0xa92126c2f1156d 0x20923cbc69113c2)) (q (w 0x1c9c27e49e189b2 0x2a2c0994ab788fe 0x2af607f88149517 0x2afe40a80751011) (w 0x180a560c0751569 0x202a561c45f053a 0x294c3a84ac589b2 0x1e7c36d8aba94a7))) (q (q (w 0x2b1e18f8a2c9577 0x186a51dca3b0545 0xb743014ac98b22 0xbec30e42dd85be) (w 0x1c9c27b42df8b32 0xf2c4cb873e9597 0x9b419e499789c6 0x2b3e1338340959b)) (q (w 0x29d2568c2fd0fd5 0x26dc15d4a758612 0xfdc2924ad3867e 0x1b040f24ad58a4e) (w 0x2b6607f881895af 0xd0256dca990681 0x17c428d4add85ee 0x1d64570c2a715bf)))) (q (q (q (w 0x1e6c37e878f0dba 0x2a4c4bd46dd8f42 0x2a5409a497b81fa 0x7aa571c07503d6) (w 0x17bc2984ae580ea 0xeb2574c47d15cf 0x4fc4e74aeb8866 0x14442a24aed827a)) (q (w 0x482578c54d15df 0x862579c00d0016 0x27dc3ac4af58b8e 0x2bde274848693ef) (w 0x122a57cc03714c9 0x2bf608d8afb88c6 0x23c257fc45b0915 0xd642944b018236))) (q (q (w 0x2c162b286049607 0xeb2583c0ff101d 0x1741634a8b9516 0x17bc29a4b0980b6) (w 0x274e1a989d29617 0x1dfa586c5110a85 0x1d942ea8b0f8f1e 0x2c4612581d88ecb)) (q (w 0x2c4e30089eb058a 0x2c423b2c7650a65 0x122c16382c51612 0x25742ea4b118232) (w 0x2c5e2f48530962b 0x1d723acc78f0eb1 0x1e0c3b3478f8e9e 0x2c6608c89ee8ecf))))))) (q (q (q (q (q (q (w 0x164430e4b119622 0x2c761b985489637 0x2c7e245853d058d 0x1e0c3ad4b218232) (w 0x2c8e01681388eb7 0x1c3a592c54d0c09 0xb0a387c5dd161e 0x2c2c23e4b0f83a6)) (q (w 0x2ca619782c2964f 0x2cae48983791205 0x15124eec24713b9 0x1c4c1d64b2d80a2) (w 0x26242ee47138e9e 0x17fc1574b2f8c36 0x19ae33580089663 0x5440aa809d15d9))) (q (q (w 0x2cce272848c813b 0x208259ac1d5058d 0x278a59bc8b5021a 0x85418a49e38666) (w 0x256c12582c69673 0x14342994b3b852a 0x2cfe2758488967b 0x177237dc6fd0df5)) (q (w 0x143429a4b418866 0xcbc4ad4b4386f2 0x1e3e3c78690968b 0x48e09280130245) (w 0x2c62092c0590585 0x14442a04b198562 0x1644186833c968f 0x2d2e13588cc9693)))) (q (q (q (w 0x1fe2351c6fd0d45 0x1fc25a6c93b05ee 0x1c025a7c90705ee 0x2ca513c3cb144e) (w 0x61c14f405580aa 0xa7e1a9839e8167 0xe721cfc5890b95 0xd5c289439d86a6)) (q (w 0xe6e1a9839a8a27 0x75a1b8c35106e1 0x6140ed41d7830a 0x7660c281d883b7) (w 0x16ca2d8c5870b61 0x60c0d745b38b0e 0x6b60c181ac835f 0x6ca0d8c1830361))) (q (q (w 0x60c4ee41b38306 0x16862bf85a08b97 0x7122cfc57f0b3d 0x5f40e441c582fa) (w 0x71e0be81c68393 0xd82149c17f0525 0xd2c1c143618692 0xe1e1a583868707)) (q (w 0x66a1c2c34b0709 0x16042dd419b82f6 0xd7e1a4835e8b77 0x143a2dec5810b79) (w 0x5ec0ce450f8b06 0x27762c38a1c833b 0x270250ec2b11621 0x19a400449c18512))))) (q (q (q (q (w 0x198633080088cd3 0x31a004c6670011 0x1a1c06346678d0a 0x1a163618208818f) (w 0x822343c6c50411 0x1b4414942098d92 0xb5637482d48527 0xf2a361c7170795)) (q (w 0x1c741e546c58e32 0x1b4638f83ca8d93 0x12721e5c7210795 0x1cd424e46e98e66) (w 0x143e3a9850e893b 0x1a822fac78b0be9 0x1e8c33346a18f46 0x1ba63d186e88ccf))) (q (q (w 0x17d224ec7990939 0x1e0c34145f58f32 0x1a463a786908d07 0x1a7a063c74f018d) (w 0x1bf416a469f8dfa 0x1a163c8868485ab 0x143a361c7910d85 0x1e4c353450f8f22)) (q (w 0x19863c986608d4f 0x1b12343c7930d0d 0x1e3435446c58f26 0x1ac63c686b08d53) (w 0x1c1a37ec78d0e01 0x1ddc00447018f1a 0x8263bb82088013 0x19f2364c7770d91)))) (q (q (q (w 0x1d0c340467d8e86 0x1a5e3a186968d03 0x1c22381c7430e05 0x1d0c39d47078e86) (w 0x1c5e3a187408e13 0x1b42334c7430cd1 0x1bbc35646d18e86 0x1ad637786b48d5b)) (q (w 0x7233fc6ef0cfd 0xd5400e43d387a6 0xd461a8801c86ab 0x72377c8390039) (w 0xd1c00e471991d2 0xd4e1a9801c868f 0x721abc3570039 0xf6400e43cf879e))) (q (q (w 0x1c76437801c87b3 0x7238fc8e10039 0x22f400e472191aa 0x1cd647a801c8e67) (w 0x7239dc8ed0039 0x229400e474191b2 0x1d3e472801c8e87 0x723a9c7c90039)) (q (w 0x222c00e477791ba 0x1e2e3d7801c8f07 0xf6a00ec7ef0039 0x20f41ed401b8036) (w 0x4600883da8f1b 0x1e3200bc01707b5 0x62428943db90b2 0x1bbe0bc86ee8a27)))))) (q (q (q (q (q (w 0xd1a38cc8570e31 0x6241ab43479076 0x143e0c0850e86af 0x1c7a38ec8290e39) (w 0x2104390471f909a 0x1cce41a87328e43 0x1cea39ac8650e69 0x21143a0473b90ba)) (q (w 0x1d0e41887428e83 0x1d4a3a7c8510e9d 0x21243bb47538f7a 0x1e0e41687828eef) (w 0x723c5c7a70f15 0x159c2f1401d8fc6 0x1e360c98ae08bc7 0xa8a28fc1930a3d))) (q (q (w 0x200a3c8c19313b2 0x28623c9c2ef05e2 0x6443ccc28d0516 0x1e423d1c2ab054a) (w 0x23c23c8c9df0eae 0x250c00880170036 0x1ebe3ab851a8f4f 0x29541a085e90de6)) (q (w 0x23c23e4c1930b22 0xa8a3f1c1150222 0x1e6c535875915be 0x64c2c8861d0f42) (w 0xc7c08682b68fdf 0x20e60e785449063 0x1c7241ec9e30589 0x2d02437c0d501ca)))) (q (q (q (w 0x273a445c26d0b22 0x14742bf822307d2 0xde444a48a58a36 0xdec52c48bd911a) (w 0x235623d847f08b2 0x236617882f70fcd 0x23764f581cd06a9 0x238640a831f114d)) (q (w 0x2396146813b0ccd 0x23a608a81110f05 0x10d40f68a1f0bb9 0x146a476c26b00de) (w 0x17a447ac6d90eb6 0x64c3f782a313b3 0x3f44114a558b22 0x2c464f282a295c3))) (q (q (w 0x1f2613482f10f91 0x1fbe3f785ed14a9 0xd7a52ac037055d 0x146436181950dfe) (w 0x12c421784250a36 0x188c2ee85e90c12 0x1d5c4b987811636 0x16441a086f30dee)) (q (w 0x17a430d4b4184d2 0x2d463ab89730a36 0xeba5a9c42f075d 0x13442474b5594de) (w 0x6e40df8a1896af 0x109421583ca9433 0x2d6e2fd862696b3 0x2cf25aec5930ba5))))) (q (q (q (q (w 0x26fc2ee4b5f837a 0x135427c49bf89fe 0x4cc15981ea96c3 0x2d96134834096c7) (w 0x2d9e2bf85810ba9 0x2da60be817b03c9 0x2d8a5b5c07f11e1 0x16825b1c6c10d26)) (q (w 0xada5b6c6d10ede 0xcbc4064b6f8522 0x2dce27787a696e3 0x2aa5bac68d0269) (w 0x3f40994b7787f2 0x2dee077873296f3 0x1b1a5bec0f7025d 0xc6418e8b630cc6))) (q (q (w 0x1bec1a082f3067e 0x1a4c5be86c116d2 0x2dfe0de85348cc7 0x259a5c0c38d0775) (w 0x13244d94b838712 0x32c07789d4970b 0x12fc27784a7090e 0x21845c18b850f4e)) (q (w 0x4ca5c3c60d08b6 0x2e2e3498b8995c2 0x2dd43a4877f137d 0x2e1c4828075085e) (w 0x1cca4dfc9150c1a 0x2e3600880170036 0xebc0f685170bb9 0x24125c7c075085e)))) (q (q (q (w 0x1e044978b8f170e 0x1bd437b86bb1422 0xc2c48a88cf0682 0xae2185c9bf05c2) (w 0x16042e949bf8376 0x146c4254b918afe 0x4d25c9c17b0302 0x1a8c0b04b9580ea)) (q (w 0xc2c13489a0972f 0x164428c430b8c2a 0xd3c46f88f31733 0x1b345ac4b9b8692) (w 0x186c27f8609059e 0x8243764b9d8c46 0x186a166c2cd064e 0x2e765ce8b9f8b0a))) (q (q (w 0x13fa5d0c0ed0fd5 0x2e765ce8ba38ba2 0xbac5d2c60b0c3d 0x2ea60768800974f) (w 0x2d6436682eb02a1 0x1a7c41184d515da 0x13fc3d084250856 0x250442f8b9d09f2)) (q (w 0x2e76130825711de 0x1a4c5a881e30269 0x2ea45ce87510e8e 0xc2c4a6892f0b22) (w 0x2e7625a8ba883c7 0x3bc1c880db11e1 0x116c26884869757 0x1840954bad922a)))))))) (q (q (q (q (q (q (q (w 0x3cc3d383630776 0x2e0c243848b09de 0x25345ce81e2975f 0x10bc53c41e38616) (w 0x16e40dc87649763 0x2eb427d4bb38bd2 0x17743c2874d1756 0x36c5b54bad922a)) (q (w 0x13bc3d383630776 0x2ecc49c838f090e 0x10d45ac87b30d9a 0x23bc4a0885f083e) (w 0x2eb422d8b8301de 0xb3c076880105fe 0x2454311861b0c12 0x47458042cf8b22))) (q (q (w 0x177420f8bae9603 0x1e7434987811756 0x2ec448282cf0f42 0x24bc2c8891508b6) (w 0x2e740f1830b129a 0x1c8a0f1c30b129a 0x121a167c4370d86 0x160c28d430b871e)) (q (w 0x2e7e2bf8b9e96d7 0x2eae0be817b03d1 0x16745d6c21f0c45 0x2ec61738ba4975f) (w 0x166c1ef8a730c35 0x1260248534976b 0x2ede11d82371679 0x102c5dcc40f0a61)))) (q (q (q (w 0x2ef603481349777 0xd7a023c0470091 0x143428c404987be 0xf241e38436977f) (w 0x2f0e1f280a29783 0xeb25e2c3ed0a31 0x15fc5b54bc780ea 0x2f26539861c96d7)) (q (w 0xd425e5c4210759 0xc6c19d403b8076 0x5c38f4bcd85ce 0x2eb25e7c0110036) (w 0x1a40f64bad8446 0x116c4d74bd1832a 0x2f5607687e897a7 0x7b25ebc0ef0e69))) (q (q (w 0x151a5ecc135152a 0x60c01d4bdb8b7e 0x2e364658b8c8077 0xeea5eec0fd0571) (w 0x6c1a94bdf80fe 0x1b443b7859e97c3 0x2f964ab813297c7 0x2f9e12a825f0d95)) (q (w 0x170e2e181d30a85 0x6c00880170e81 0x284c1d74be99222 0x2dd437a4a1389fa) (w 0x2ec44c88bcc96eb 0x208a5f5c9cf132e 0x2fb62138beb09aa 0xb44271871717cd))))) (q (q (q (q (w 0x1a7c19d815302ba 0xf9431187a10df6 0xbdc20283c70b36 0x138e17b8ba882a7) (w 0x1c5e3a886fb0682 0x2c02194c6ed0651 0x134448a8a0301de 0x1d45ba4bef916e)) (q (w 0x1d452b4bf18682 0x14ec48282cb17e7 0x1e9c22485e70aaa 0x144c2df863909de) (w 0x273c200845b0c06 0x182418b858f0b36 0x290419d86230c0e 0x22dc14a88ef1286))) (q (q (w 0x94c3a886930df6 0x2ec412a82670f66 0x24bc27c874712e6 0x138c12f885f1282) (w 0x2fbc0f18949122a 0x14ec38b84f88a77 0x281c0f5453b97de 0x2e7429d4717867e)) (q (w 0x50c0a8453b919e 0x187c5f386090d2e 0x25cc4a78b7d1762 0x1d1c37d86930d3e) (w 0xb525bec2f70ea2 0x1a1c3d08319051e 0x182424c87250c3e 0x10140a98beb086e)))) (q (q (q (w 0x200417b8b7d09fe 0x23bc4a0885f01da 0x54e12f825504ce 0xb560768b7d1001) (w 0x1c964a0885f09fe 0x54c392840517d9 0x250442f825504be 0x14ec5ce81e311de)) (q (w 0x2ea20a9c92f119e 0x23bc4a087510cc6 0x265c0db8bdc8cc7 0x17b4304859d17d6) (w 0x25cc5da861f0c46 0x1bc4379896d0eae 0x13fc27184050682 0x23bc4a0885f0cc6))) (q (q (w 0x1d454844e3973a 0x24bc0a984e28e4b 0xb520a9c53b119e 0x2e7427c894110be) (w 0x54c5ce84f90cc6 0x18e20a9c53b119e 0x2c0424442d58bee 0xe4408e848a89c7)) (q (w 0x110c1b183ba8a77 0x122c277804d0f4e 0xe4422d8b83090e 0x198e50a84fe8bef) (w 0x253250aca5309f9 0x1bd419d4b7d8c7a 0x54c5be4b9d8d1a 0xeba0a9c1e31292)))))) (q (q (q (q (q (w 0x18825d4c68f0e22 0x87410f851b0bd2 0x18864b987570446 0x78c5dac64b1291) (w 0xd741d5415382a6 0x2fae26487a683c7 0x1d425f6c1bd03d1 0x2a4c15d4b8b9716)) (q (w 0x2fbe4fb85189527 0x2fd62cd83df0c36 0x1e9a185c45b0615 0x47a5fbc43b0886) (w 0x1224243805b01b6 0x190c0a94bf988b6 0x1e3e3c7813497f7 0x6be5328af9035d))) (q (q (w 0x47a5fec5530c09 0x2ffe244848700b6 0x256231ac6350c05 0xdc2600c46d0952) (w 0xac45fc4c038022 0x1b9c3b54c058252 0x12d417b8a04980f 0x2926524833a940b)) (q (w 0x300233ac6750d6d 0xc7c40d4c0188b6 0x25ee18f897a9813 0xb0a605c9a709f1) (w 0x14e429e86030c5a 0x121c14a86050aee 0x774094845b17f2 0x2a5654a81328a73)))) (q (q (q (w 0x6d40798bf983d6 0x303614a82c312b6 0x6d43468a57058d 0xc5c19f87170dea) (w 0x229c1348295181a 0x2fec29c4a579206 0x3bc390453982a6 0x36c2bb8b1f023a)) (q (w 0x229c14a845b0c0a 0x22fa607c1dd00ea 0xd645094a5794ae 0x10bc600cc011823) (w 0x474077873a9827 0xa543028577163e 0x116c06d8c13116a 0x13446078a5703ba))) (q (q (w 0x14e65fd81530a72 0x2a6a52bc1dd157d 0x9a452b831f01fa 0x295e03a88bf1206) (w 0x2ab255fc5bd0ba9 0x238440a833f01fa 0x22fc48182690562 0x16442ee4c0f94ae)) (q (w 0x28443c08b8e9827 0x2e3e37a86f70d76 0x14e260acb63067d 0x52c27c4c05980a) (w 0x1bd43a481610676 0x1ffc344868d0d42 0xc7c07e80ed0266 0x295c46684d11042))))) (q (q (q (q (w 0x305e6028bfb0a72 0x13f43a886fb1829 0x13446004c1584d2 0x303c6028c17085e) (w 0x14e65fd853914ae 0x114252bc4190c71 0x10b427f4bfb8822 0x300625a84f8885b)) (q (w 0x30160c38183055d 0x14e2607c373091d 0x13f229cc1530c8e 0x3bc00e4c1792ae) (w 0x1d5c28c4c1981da 0xe241c88be09837 0x307607687de97c3 0x16f260fc2f71681))) (q (q (w 0x6f40db842514be 0x1e0415d85dd0baa 0xcfc37886f712da 0x9a42c882e705ea) (w 0x1fb43f087ff1682 0x3f418f80ed0ff6 0x3086076880294bf 0x308452f80ed0fed)) (q (w 0x297e31d8bd51742 0x2e86378896d056d 0x308619d8bd58bda 0x307a611c2f7140a) (w 0x22e445a88a31162 0x2a0a612c8a1115a 0x29dc27d4c239846 0x182430d4c278bba)))) (q (q (q (w 0xc3618683409853 0xc32615c2f50b32 0x30b62c884b505ee 0x3062617c07f0781) (w 0x93c0eb4c3181b6 0x297a619c5450a82 0x54c321863b184a 0x190c52f8c1c984b)) (q (w 0x144e2c5851294bf 0x180a5a5c2671695 0x2bf424383570c56 0xd1c38c8c1e983b) (w 0x2dec38f8c358e76 0x14ec06d8c1917ae 0x20325bdc0ef08b6 0x15ac31d8b7b184a))) (q (q (w 0x2dee29c81530c0a 0x2f5e410831f1845 0xc7c60cc1bd15a5 0xaea611c8251276) (w 0x302437881bd12da 0xbdc6168341124e 0x18ec5eb82691846 0xd8c5ef83ce97af)) (q (w 0x1eac5c680db088a 0x13bc0798bd7106a 0x15642b584870916 0x116c5c180ef0c0a) (w 0x1c7c61a873497bf 0x2f7c1c880db0e66 0x18142b5863b14be 0x309a5efc2b101de))))))) (q (q (q (q (q (q (w 0x23342c884b5086a 0x3cc5eb88c511a2 0x2d2c243848b09a2 0x30b439d4bd78c76) (w 0x36c399871f0e6a 0x18ec52f8bd70722 0xac4077845b0ab2 0x2dec5ef856b1696)) (q (w 0x14e629c81530c0a 0xac424189ef1625 0xe4406d83528907 0x77c2ea4a5f81de) (w 0x77e3c0851b167a 0x14e2589c46306a9 0x22a229cc1530c8e 0xc5c3c38c0d16c6))) (q (q (w 0x2e3c2c8833f0bba 0x244c48b842f04d2 0x23dc03a86430c76 0x54c29c890b1182) (w 0x307c07687f2967b 0x235c302856b1226 0x230459e8917121e 0x14e629c81531216)) (q (w 0x14e629c863b02a5 0x14e259ec0fd102d 0x13f20a9c1530c8e 0x14e621083a70816) (w 0x121a5a5c0650265 0xcfa52fc45b14be 0xc7c4114b63976e 0x2e3e1bb8bb896f7)))) (q (q (q (w 0x166e1ad859b0a31 0x2ee607e831f056d 0x13f25ebc373090d 0x2f545024bbb9776) (w 0x2f5607e831f129e 0x59607e831f02c9 0x2f7e18e81c10569 0x14c2604c1c30571)) (q (w 0x2eec606c4070806 0x308e3b985ba9777 0xd2c1a483a711a5 0x30b61318340984b) (w 0x121a61ac4db09f9 0x3f454e4c3789de 0x15045538542953b 0x30ee178861c9873))) (q (q (w 0x12f4064801106a5 0x30f602d846d0986 0x16c20b84850735 0xff40ac80aa890b) (w 0x2f4060822b0062 0x56620b829e8157 0x2cb2115c0510739 0x25d427d43fd809e)) (q (w 0x30fe2f5847a965b 0xbc42c88bef0c45 0x13e4393847a97df 0x310631882c88e4f) (w 0x310e245848900ba 0x4642444c4588b6 0x31264b48950988f 0x312e08c89eb0915))))) (q (q (q (q (w 0xd52626c4350bb9 0x13643934c4f8106 0x314e20b839c98a3 0x118c62ac48b0912) (w 0x16dc1bb853098af 0x316e08b813898b3 0x290462ec5eb0e4d 0x28d651a862298bf)) (q (w 0x1492585cb0b12a1 0x13f22d3c5a70352 0x14442924c6189b2 0x1534288852298c7) (w 0x36c38e4c658b1e 0x4944ad4c6781de 0xde423f4125852a 0x31ae12985d498d3))) (q (q (w 0x31b62a685111871 0x235407c81030cd5 0x2e62637c71b0796 0x1aa438d4b998a1a) (w 0x268c29a4c718336 0x31d61ac846c98e7 0x11b263bc45b08d9 0x1d845744c7986ce)) (q (w 0x47457f4ae992d2 0x31f6286851a98f7 0x134c63fc4570e4d 0x25d43114c818956) (w 0x12c42cb8a3f1907 0x2eb65d68340990b 0x5fc15a4c8785ea 0x41423e4c8982fa)))) (q (q (q (w 0x323628886029917 0x1502647c03908d9 0x6b2648c5c50716 0x17142a44c938466) (w 0xd3c1a58b7e992b 0x32662668626992f 0x1d7a64dc55911c5 0x25fc0974ad795ae)) (q (w 0x32760828c8b12ff 0x327e24484170915 0x32863c486d30549 0x328e36c875b0a39) (w 0x32964718c9710d9 0x22ea4b3c39512cd 0x2e8419d4ca78c8e 0x32a6133833e9743))) (q (q (w 0x325a655c5b50a61 0x121a64bcb9b13d2 0x16c2444cad88b6 0xc7c19f4caf890e) (w 0x32ce22d8cae9963 0x12342098461002d 0x1641e089db0916 0x16424549db809e)) (q (w 0x14644ae85d2996b 0x9a42178a00996f 0x146443688d30eae 0xd3c1a4855b0ab2) (w 0x16b40d64a018b22 0xe9c5438b9a9973 0x236a65dc3490696 0x325c4364cbd8c8a)))))) (q (q (q (q (q (w 0x15942b5857111d6 0x32fe14482a4992f 0x238a660c45b1709 0x10ec1e14cc38a6a) (w 0x331e1438602998b 0x20c2664c393077d 0x129a665c94f136e 0x23ba666c4e70c22)) (q (w 0x10cc2ed4ccf8c8a 0x11846574cd184da 0x335606a834699a7 0x181264bcc971935) (w 0x284437a4c9b8ab6 0x336613485da99af 0xa8a2ecc7810bb1 0x25ac6124cdb85e2))) (q (q (w 0xd34469842f12a2 0x159c2a68ca492d7 0x1c2c3ab87611736 0x2042652cc250e1a) (w 0x32943024cdd89b2 0x1812652c8a30c2a 0x228c6528c97992e 0x325c4694ca58c2a)) (q (w 0x228c30a8ca5085e 0x26ba451cccf11b6 0x276c2a24c9788c6 0x276e2ac838f1866) (w 0x228e451863b11e5 0x276a652c0e519a9 0x190c4754ccf8a22 0x228e47788a319ab)))) (q (q (q (w 0x158466fc3670771 0xeea670c3890876 0x12340418ce38826 0x44c1a34ce5822e) (w 0x116c24480e5022e 0x33a626c84f899cf 0x31da675c39d090d 0x11842444ced86ce)) (q (w 0x33c608c8a0299df 0x148a679c29d058d 0x17f4649c5271926 0x5ac66e88da99eb) (w 0x33de041813899bb 0xcf267cc60511dd 0xbf437d88bb04d2 0x4e4479876b0686))) (q (q (w 0x13c18b863b0a6a 0x18044f582c5036a 0x228c08a834f0696 0x33f637d834099f7) (w 0x29bc6124cff84d2 0x234c28388db085e 0x293c55d45078952 0x1ec3d684330752)) (q (w 0xd2c283813900c2 0x228c08a88d30692 0x45462245078952 0x23cc17e85068f5b) (w 0x1fb467d846d0c76 0x39c07083471112 0x238c43680d501ca 0x159c592856511d6))))) (q (q (q (q (w 0x141e4778cf90abe 0x1202537c3170671 0xb1c079881109b2 0x3116451834d0696) (w 0x11b444484a917dd 0x6d46228601052a 0x238c4b487610a6a 0x2e6c45d8a010eaa)) (q (w 0xd2c31d864711e6 0x228c46f834f0692 0x141e47785070c0a 0x237e475864311dd) (w 0xcbc16445078a0e 0x228c3d68ca49403 0x141e65e850711ae 0xb1a3d6c4c508d9))) (q (q (w 0x141c4774c45839e 0x13c0288c4a8a0f 0x236453782c89897 0x39c65280e1009e) (w 0x235a537c8a30272 0x12d467387ed19ba 0x29bc27e84ff09a2 0x1c5438886fb0e96)) (q (w 0x21b42178269184a 0x1814322856711b6 0x23bc283836711a6 0x22ec32388ee8a0f) (w 0x75465245078a0e 0xd2c0da853511c6 0x11e2471c8a3069e 0x29be1a6834b09b2)))) (q (q (q (w 0x29bc318848911ad 0xb2432288db1022 0x25a43b088e313d6 0x228c4778b9b0eaa) (w 0xaaa283c5070c2a 0x29be3af88e394d6 0x237a612c56d0c09 0x18ec47745078a0e)) (q (w 0x3292283c50711e6 0x141e4518507022a 0x72246fc0970271 0x8c40d64ca58d62) (w 0x3376178833a997b 0xae2673c0890775 0xe645894cf99306 0xaba589c48d0912))) (q (q (w 0x26ea67dc1a5052e 0x9040e249bb84e2 0x20e2680c5310a6a 0x6c3a948398a22) (w 0x340e3eb8011002e 0x341621c8441002d 0x25b40828983056d 0x1e641524d0792d2)) (q (w 0x30de2308c368f33 0x20e22d6c5ad0a51 0x130c4d948398aa2 0x43c4df819c9a13) (w 0x1b2c36386690d52 0x94420e839e937f 0x342e2c8851a84a3 0x336e0bd817f19b5))))))))) (q (q (q (q (q (q (q (q (w 0x2da24e5c31f1395 0x3436134833f140e 0x211a687c2f70fc1 0x1af45d548478c8a) (w 0xbdc5204d118d1e 0x343442d4d13896a 0x1bbe07786ee9a1b 0x2e740974d158192)) (q (w 0x1f8417b80f3173b 0xc5c31d886301da 0x1f8606486ef024a 0x212c4138b4110b5) (w 0x20dc2b285710ad6 0xde44b14d1790a6 0x16468a4d1980ea 0x1f8441982951652))) (q (q (w 0x73406d86ee8fc3 0x1bbe3f08295058e 0x344603a8d110269 0x20fa68acd17108d) (w 0x209c3028d151a22 0xb8453a88330dde 0x18ec431885502f2 0xcea377c7e11676)) (q (w 0x1af437b80ed1a1e 0x343242ac0751756 0x209c42a883f0ad6 0x55c05f41f183e2) (w 0x7c430240c18182 0xa5437782af058e 0x256c31d8863062e 0x2d1441941f18fc2)))) (q (q (q (w 0x14d20f8c7e103e2 0x1bbe0c0817d06f2 0x213c2a68d0b1095 0x1d143ab87610dde) (w 0x6040bd8c610e8e 0x237424146ef885e 0x122458980d31612 0x256c31880e3091a)) (q (w 0x1eec14a81790232 0x18243c4417983e2 0x1dc33c86c508ae 0x79c2ee842b086a) (w 0x1d5c2db86c10efa 0x2e4c3b2875f0eaa 0x209c427859104d2 0x2c144e485591096))) (q (q (w 0x5e442186ef107e 0x190c419885b0c0a 0xc0bf817d0c8e 0x20dc0c0817b000e) (w 0x201431d886310a6 0x122a001c84703e2 0x2c8450e40078232 0x5e608e89d080ef)) (q (w 0x2c32001c00310bd 0x1bc09a417d83a6 0x74e625813882ff 0x282a0f3c26916d1) (w 0xc7c40241f18bfa 0x1bbe37384839912 0x209a3ddc63b10bd 0x1bbc3af41e783ce))))) (q (q (q (q (w 0x159c42585910a36 0xc417818102f6 0x5ee30287bb10c6 0x2da435b896d0905) (w 0x20bc0bd882704d2 0x190c42d40038006 0x191c41940038006 0x2d5a001c00302f7)) (q (w 0x1ae20c0c0f306e6 0x12d427f44838f5e 0xe001885e8ddf 0xe6a180c30119f5) (w 0x1eee2a187af8832 0x212c5c9859110b5 0x20aa3f0c5670ada 0x277c001c00319b6))) (q (q (w 0x209e1fa8522900b 0x16c2415c5bf1871 0x154c41545b1845a 0x20be3d0861e9057) (w 0xe31d800310c5 0x1b643ad87e103cd 0x216c40286b90006 0x5ec31d88630c86)) (q (w 0x44c64b40038c0a 0xe001885e82f7 0x143a0f3c5070f8d 0x116c64f4507869e) (w 0x1f1e0098c568a1f 0x2fd23f0c57f16d9 0x95c5d9480587c2 0x20de1328c2a9067)))) (q (q (q (w 0xa0e141820b0509 0xa1644080950f65 0x20fe440808511e1 0x28ba421c0c915f5) (w 0x29ac15348478a1a 0x19d40f2484b8512 0x2d7c0de8bb70486 0xa2424d86b88ceb)) (q (w 0xfa41af484f8326 0x147428d8025074a 0x213c0f4884b0ebe 0x6f429a86cb0e06) (w 0x64c14486750a1a 0xe960018b5f0b02 0x19d638d86fd06bd 0x33e2425c199054d))) (q (q (w 0x11f2427c96d12d2 0xde4429c45901f2 0x216e65182a690ab 0x217e21785911469) (w 0x1434431c3790a61 0x28be082813091bb 0x180a57dc92b179d 0x1040e24b0d8c1a)) (q (w 0x2c8607c847a838b 0x164451f8b510e8d 0x1b1439f84e096af 0x1cfe1bc847c89c3) (w 0x17bc1ad85930a31 0x42414882b896d3 0x2db612085bc8523 0x207a314c6290c05)))))) (q (q (q (q (q (w 0x12d4400481f89b2 0x2eae5148b1a9727 0x2bd62a4858915e9 0x2ece11b82410bb5) (w 0x187a3c6c7570f19 0x1742464bb785ea 0x1442464bcf80b2 0xda46734bf5809a)) (q (w 0x3fc26e847a9857 0x315e07f81329897 0x322627e83e109f1 0x272576c00315d9) (w 0xc3d1409d8006 0x28660018a188f47 0x1972452c0031149 0xc004465d8006))) (q (q (w 0x198600186608013 0x2962335c0030cd5 0xc3344a598006 0x1b2e00186ca8cd3) (w 0x1b1a366c0030d99 0xc34246c78006 0x1a1e00186868d0b 0x2352104c0030411)) (q (w 0xc4e748d58006 0x2f9e0018be6939f 0x31ba166c0030599 0xc3cc4c6f8006) (w 0xe00189be8f33 0x18124dfc421139d 0x1acc0e34c978ace 0x1b2439c4ca38cd2)))) (q (q (q (w 0x58402281628d93 0x5861be8534808b 0x98e1678263139d 0xb1a1bec42f11ed) (w 0x64c439473992fa 0x2440fb4cdb9216 0x8cc11385e699cf 0x1e432e8676844f)) (q (w 0x67433486aa8cef 0x343631d88b899f3 0x1dda687c42f0bb5 0x247c00d8011002e) (w 0x345633583ca9a23 0x345e231811b0911 0xa2468dc193054d 0x347e1f983ba9a3b))) (q (q (w 0x34861b18c8f005a 0x348e30081190589 0x12e636187370971 0x349626b84d30e35) (w 0xb2441e81cb1465 0x349e4f186389467 0xadc694c9b7129d 0x6d458e4d2b863e)) (q (w 0x34be08282b69a5b 0x6d42a44d318512 0x2f1c6968ae49a67 0x150a696c58b0b12) (w 0x34bc4594d358a96 0x34be1578a65050e 0x34de2a1805d0a81 0x34e638d87010709))))) (q (q (q (q (w 0x1ff269dc119058d 0x32409c4d3d81c2 0x35060de8a2c9a7f 0x62c48085650a49) (w 0x162c2c381e515ca 0x2c0e0c58b029a87 0x33ae659845b19d5 0x146a6a2c599139d)) (q (w 0xde41d34ad795ae 0x1b045088d2c9a8f 0x34b62ee87870efe 0x22626a4c105109d) (w 0x16442ea4d4b82a6 0xae42f98c8a9a9b 0x17d622c85f49a9f 0x4e26a8c10908f5))) (q (q (w 0x32c1a94d538232 0x116c3d640398072 0x355622d8c8e8197 0xbb43664d57898a) (w 0x37c18a4d5985c6 0x1d438b4d5b855e 0x357617a89ce8e2f 0x2c9a585c3791615)) (q (w 0x251a593c381021e 0x159c31d892b0b22 0x66c35486c69abf 0x358e08c82c89ac3) (w 0x32d26b2c07503d9 0x1d845854cb580ba 0x1b343bc4b0b92d2 0x35a602e839c9acf)))) (q (q (q (w 0xe926b5c5b9139d 0xba40c98c7d13d2 0x27a62c887ef05f6 0x54a4f8c9f11a61) (w 0x1aec15d8d43020a 0xcfc37886f512da 0x25a439f4d4384d2 0x35be33486b29adb)) (q (w 0x12c46134d719a02 0x1b344e784d116b2 0xc5c18e85b70c72 0x350e6a187651902) (w 0x77a6b9c42f1359 0x1e6c3ce87610eb2 0x34f20efc50d0f2a 0x1c4c3b44d3d896a))) (q (q (w 0x25442f788628e27 0x35de4e288629aeb 0x1b9c6974d798ba6 0xcdc3a8818b1132) (w 0x2d5c53c82e105e2 0x34be2178a35147e 0x4144f88a7b156d 0x2c2a4f8c5890b1a)) (q (w 0x13f450b8745038a 0x226417889f1103e 0x1b443fe86b301da 0x34bc25584b50962) (w 0x16dc1bc88e70afa 0x14342178d790b72 0x31224f8c9011256 0x13dc18787450bd6))))))) (q (q (q (q (q (q (w 0xe9a53dc42f103e 0x29ea543c519150e 0x232c4f887d71a7a 0x273a4f8c901127e) (w 0xc3c5d88a7b8c12 0x16e4132846d0952 0x174c2ee83590b6e 0x25cc3c0859b0a32)) (q (w 0x13f43a3874b0eae 0xf5c22d8ceb09a2 0x24d428688e70afa 0x133a1ebc901085e) (w 0x2442624c46d01c2 0x247c4a389f107ae 0x232c322863b1abe 0x24ac2ad89350c8e))) (q (q (w 0x15b449f85710ace 0x24fa1ebc60510fa 0x302c1a0487d8c86 0x27c62688c26927f) (w 0x22cc0de81051a85 0xb8417a82e7035e 0x8443e48b411132 0x239c2be85890b1a)) (q (w 0x232c1eb826903ba 0x24d4488850d0c8e 0x18ec4a385910ab2 0x21f430285651256) (w 0x273c0c78b50835f 0x182c30488330e8e 0x25e427c842b084a 0x1644473857d184e)))) (q (q (q (w 0x1f5c40f8d3d0423 0x9a431d8947035e 0x21f432388cb07ae 0x24d448885651256) (w 0x352a0d7c6050ab2 0x22622bec92b0f92 0xc5c5a482f114be 0x34f410884d10c72)) (q (w 0x18ec4a3857d0fae 0x9a442c85890b1a 0x24ac2ac893507ae 0x6bc23786050aca) (w 0x6be43e86471196 0x14542bb85911a59 0x84648085cd03ba 0x14a4360818b03d9))) (q (q (w 0x284c27e83590ea2 0x343a2bec58b0b0e 0x28443c08bc70a5e 0x1c5c19f86f50dee) (w 0x15f42688639062e 0x844495854d126a 0x16242c6863b128e 0x21f421782690c0a)) (q (w 0x191c46583d700ea 0x1ff2108c1af1202 0xbc417b889901be 0x1f5c1eb82690682) (w 0x1bec31d89470422 0x240421784fd0ea2 0x21f432388cb035e 0x1d3469e84fe81bf))))) (q (q (q (q (w 0x18e418b833f0df2 0x18ec4a380df09a2 0xf5c13485890b1a 0x240421786471196) (w 0x8443eb887d035e 0x16542c989ce81bf 0x37c322891e835f 0xcfc54b8c5681bf)) (q (w 0x1ee03d81388423 0x28fa1ebc1930545 0x15c1ce457d94a6 0x14340c98d0a8b0f) (w 0x162e0c585288b13 0x1db22c6c59d18e1 0x97c0f645958d0a 0xf9c27f4717831e))) (q (q (w 0x13fa3b6c427075e 0x1f5e213835b178a 0x29623fec075075d 0x186a40fc6c70376) (w 0x2d62419c6090926 0x216627c84fd0956 0x21f607c81030cd5 0x226630582e90c39)) (q (w 0xd6c54348b3939e 0x239e622839c9197 0xbd4480c2650671 0x10c0208d4e9223) (w 0x1a1c357491f820a 0x37c4a1492b838e 0x24d62f4853281bf 0x136408689831061)))) (q (q (q (w 0x10b6258842c9287 0x2c9a4a3c10f14b1 0x90c2994a138386 0x107c1dd4a53847a) (w 0x2a5e21784f694bf 0x2c9e03181030261 0x103e20784050bb5 0x7a40f682370391)) (q (w 0x302e3758326978b 0x24f2622c60b0c39 0x28645444c718ba6 0x64c17782aa9a17) (w 0xa4e33482929a5b 0xaaa697c3750795 0x1b2a69ec2ed032e 0xb9c6224d43851e))) (q (q (w 0x353e65286c69a97 0x15126afc32f0589 0x61410c4d7983aa 0xb14163832b065a) (w 0x160c3c44d7b81be 0x15545ed4d7d8b0a 0x100c20685d28aab 0x7ac12085d69aff)) (q (w 0x16fc5a345d784ae 0x95c3634d818a96 0x15842954d8384c2 0xc843634d858b46) (w 0x1ad40e44d878636 0x7261ba83790796 0x177235ac5ed0c35 0xcc65e4d8987d2)))))) (q (q (q (q (q (w 0x36241e54cbd8a52 0x6141614d8996b2 0xbe41554d8b830e 0x16fc69a42f9831a) (w 0x41c0634d358a22 0x152c29140c78276 0x2dbe0848b6e9b1b 0xe126c7c5ab0359)) (q (w 0x14446c64d91837a 0x86606f82189b1b 0xc1a2f1c0df0bc5 0x37c181430781be) (w 0x286e06f8a1a8607 0x172a53ac0df14e9 0x37c4f145cb81be 0xc1606f830493c7))) (q (q (w 0x4241ec0df1079 0x37c00b401181be 0x6e06f801a802f 0x30f2601c0df1805) (w 0x37c5f04c3d81be 0x276e06f89da97c3 0x333a4ddc0df1375 0x37c6824ccf81be)) (q (w 0x349e06f8d269a0b 0x1e2206fc0df1465 0x1e0a3c4c60b051e 0x9a42ee4a338022) (w 0x365618e86ca9b27 0x365e4e7832309c1 0x28ca6ccc0950775 0x1c72519c01b002e)))) (q (q (q (w 0x34026cdc0110036 0xbc43114d01808e 0x367e2f682a29b3b 0x368617182ed0d95) (w 0x187a6d1c2f70fc9 0xdec23e4da59b3e 0x4ba6d4c10f1b4f 0x42c6d34dab81fe)) (q (w 0x36b60d28a649b4f 0x7206fc9e301bd 0x36be008801b002e 0x12726d8c3f50779) (w 0x65c151449d8c12 0x2dc41624db385da 0x2c1e07f80f3160e 0x16f45b6831d1459))) (q (q (w 0x2db600b8d9a945b 0x176a195c32b0431 0x8f40e34b718b72 0x2dbe1488b6f038f) (w 0xc042b489bb0401 0xcb41954301834a 0x26ee1f083a68657 0x15126b7c0251add)) (q (w 0x366e2ad87bb8f76 0x176a6dac9a30e7d 0x13644114db794ee 0x10fc22387a69b73) (w 0x111e574877a887f 0x4ba574cc731915 0x199410c4c73820a 0x36f61368b489b77))))) (q (q (q (q (w 0xc1467d8b311b75 0x2cc60fe8201048a 0x2b220b6c16d0689 0x284c335434594e6) (w 0x16ca509c9530796 0x149c539c52507ee 0x36ee37d878699f7 0x2cc60d289e71661)) (q (w 0x2a1a4d1c9a311b9 0x37062178dbf8b22 0x284e4b487611425 0x135c212837f156d) (w 0x371632388c69b87 0x371e2dc81c10a65 0xcfa6a2c5971a89 0x101c2ea4dc99b76))) (q (q (w 0x96c19f44078bba 0x2ea65d481329b97 0x20826e6c7110759 0xd942954dcf81fe) (w 0x13b43d34dd18b4a 0xe3400b44e789ce 0x374e0818b4a89db 0xefc1e18411053d)) (q (w 0x375e43e83ca9bab 0xd026ecc37b1a29 0x4ba6edc4ff134e 0x268c4a84ddd950a) (w 0x377e58483529347 0x8040fe824503b5 0xae411e82cc83b7 0x16542cf42459a62)))) (q (q (q (w 0x10bc5658950859b 0x174c1ac8c648b2b 0x319621a84fe9597 0xcea6f0ca591b0d) (w 0x4441634b7596ea 0x37963588d249bc7 0x379e0c1818503f1 0x37a61c0837f1a29)) (q (w 0x17726f5c6730671 0x18544d04ded8f02 0x19e635386789bdf 0x3132353c2650681) (w 0xc646ca4df184da 0x37ce67e87869b2b 0x4ba6fac0950401 0x29dc27e4df78d12))) (q (q (w 0x15944564a778ba6 0x1ebc6194df9914e 0x37ee3c08d0e8f5f 0x2f140f686b11b05) (w 0x93e12782c89bfb 0x4c23d1c2f90f45 0x8bc0d64dff950a 0x148c6c785269c03)) (q (w 0x380e08688229b1f 0xdae1b581ab0a4d 0x279a702c0590a89 0x38264208e07812e) (w 0x2760aa809f0139 0x1c8204fc0ff1045 0x382e00d8011002e 0xaaa54fc105153d)))))))) (q (q (q (q (q (q (q (w 0xd945154e0d950a 0x318e2a58c629457 0x208258acb1518f9 0x18c0994e0f89b2) (w 0x37447481389c23 0x1d450a48e982ce 0x385614589ce9c27 0x24ca70bc42f1c25)) (q (w 0x16042c18b671aee 0x50624c81408b07 0x368224cc95d1b25 0x171c0be4d7784b6) (w 0xc846528d8682fb 0x35aa70cc31f194b 0x1046524d6b8b6e 0xcfc54481ed05da))) (q (q (w 0x9a437d86c10682 0x26a41a040418326 0x32960c682a29353 0x374201ac03516ed) (w 0x115c6254b778ac2 0x31e22c80c69897 0x351269cc34b1a71 0x15fc0d74d458afe)) (q (w 0x37461a58de8835f 0x2c1a6b5c5811ad5 0x145b74b078562 0x7261bd81c896df) (w 0x31426c4c3491b11 0xd2c0e44c5181fe 0x36265b38d888393 0x4d2517c075145d)))) (q (q (q (w 0x301c29a4de980e2 0x386e36f8688980f 0xa9a6b3cd670b79 0x18fc4914e1d8322) (w 0x2ba42f88a089c3f 0x171461c4ae9820a 0x4ca710c5110a9a 0x25b44b4868d123e)) (q (w 0x1b3248fc6f10dea 0x38961328e2384b6 0x150a713c39306a5 0x38a60c281890b7e) (w 0x5c00d801106ad 0xe1638383849c57 0x38b66d580ff1301 0x64c5514e2f9046))) (q (q (w 0x36ac4114aa380ea 0x4ba719c68b1c63 0x377415349819302 0x260271ac28d01f2) (w 0x4ba4c0c45901f2 0x6643cc495f92be 0x1e3271bcd3d0556 0x8f4518478d93be)) (q (w 0x1e3437986b9067e 0x1a42c786691b42 0x38d45ec895500c6 0x64c13489fb0c1a) (w 0x23bc440892f1292 0x2272518c63b1282 0x18f45188e398c76 0x384c26c881a9463))))) (q (q (q (q (w 0x202271dc8fb085e 0x18ec3ed4e3d9b56 0x363a518ca311c7f 0x39061b38a0b006e) (w 0x864336845d0f4d 0x8cc306817d1922 0x28ac1b38a0b0a46 0x5f643085110a9e)) (q (w 0x384c5d984930391 0x10bc5718a3f0eda 0x18f44a48269151a 0x1a4c38887810ea2) (w 0x241403a81350d1e 0x387c45b894102fa 0x22020beca310c76 0x1ee20bec17d0c76))) (q (q (w 0x176c3c2874d18c2 0x31b4134842f0b6a 0x1f2c32787cf0fb2 0x1efc2a68e410ca2) (w 0x28c4288817d0fb6 0x1db66db84fc82fb 0x13f4518c957025d 0x36de26c80ff1923)) (q (w 0x2aa20bec17d1bdd 0x1d346744e41806e 0x61c0c282c69c87 0xcec6bb833e9c8b) (w 0x14442a78a0a9aef 0x392664d88229c8f 0x33a47244e4b81fe 0x392c09786930ea2)))) (q (q (q (w 0x8241944e498952 0x7ec1b185b08653 0x62c04a855d077a 0xa9c3d989051072) (w 0x107c21a842f06e6 0x136463089651306 0x18f431389491046 0x1a4c4b487510c1a)) (q (w 0x326c04f812f0d12 0x16c60be81cf1c92 0x38ba41cc4bf17d5 0x8625f5c2a50be6) (w 0x36e45f54247848e 0x5f42d882e11936 0x1a4464d8e308b63 0x16c60be85b10db6))) (q (q (w 0x5f42d88c9b1245 0x16c464d889c8b63 0x18ec45b45b182fa 0x1a3a2d8c5b117d7) (w 0x18fc2d84dcd9b9a 0x14440d38aa88b63 0xb9417986ca9c5f 0x115c5b4871a9c93)) (q (w 0xcfa725c47b11aa 0xa2c1524e4d84b2 0x16c464d87da9c9f 0x3643c1417d82fa) (w 0x394606c88f08b63 0xbb4155821d0681 0x3956639817c9ca7 0x25b414488311045)))))) (q (q (q (q (q (w 0x18ec0be8e550d12 0x26820bec6151342 0x5f471c4e55866a 0x395e4cd88f882fb) (w 0x4bc72cc957147d 0x39761ee89ce9cb7 0x1f6a72fc8310f71 0xd420bec63b02fa)) (q (w 0xdb41ed80170036 0xd6c6ec436f86de 0x11e26ecc3af075a 0x25821a6c34b069a) (w 0xeaa730c06506f6 0x40c7304e6387be 0x64c0c680029cc3 0xe15888a30512))) (q (q (w 0x4ca732c2891771 0x115c23d4e67982e 0x354622c8d509cd3 0x26a2735c4b3139d) (w 0x17a4d4c42f04d2 0x17e1cb8549083a 0xe5e06a80e50eed 0x5a20eccbf116d)) (q (w 0x346a736c3f1082a 0x11b2737c6e113be 0x39ce25f8e7188ba 0x4ba73ac1bd109d) (w 0x9c0ce4e779c36 0x341c3448daa9cf3 0x263273dc4d9063e 0x36ac716868b13be)))) (q (q (q (w 0x4bc5428cbe9c5b 0x4143cb812e9cfb 0x260c15247978512 0x1a2c34489df12d2) (w 0x3a0607f8e7f825e 0x39d2741c6010585 0x29144184e75821a 0x250a418c289021a)) (q (w 0x24124a1c96d12d2 0x180a522c7b300e2 0x2a1468d4e8588ba 0x25a44c14e878266) (w 0x373409a4e898d12 0x383670681349b9b 0x17bc6034e8b85de 0x2142504ca090572))) (q (q (w 0x2822415c1891056 0x2ba60828ae90be6 0xde45744c07837a 0xd442364e8d837a) (w 0x316422b8d149d1f 0x3c268ac73f10aa 0x6f448d4e918192 0x2a865508a2e9d27)) (q (w 0xd52745c1931d15 0x12cc27f4e9587b6 0x1eda74cc4271d2f 0x14345dd4e9b81da) (w 0x250e4a187449d3b 0x3652602cc051059 0x3a7e1a0833b04ca 0x12ea74bc42b1d2d))))) (q (q (q (q (w 0x64c15546c98d92 0x3a8e14583d69d43 0x263a752c06910f9 0x3a8a753c5b706fe) (w 0x2a245d981af1b42 0x97c1a04a899b26 0x197437f4da185e6 0x115463a83aa9d47)) (q (w 0x2052754c95106f2 0x12b45ac4eab89b2 0x372a756c4fd09f2 0x1b4474f8e49063a) (w 0x392e1ba8e4a9b97 0xd9c04b85690785 0x614673878a9d5f 0x6400780150306))) (q (q (w 0x426084894699cf 0x251e2c088dd1265 0x31c62bf858118e1 0x2d0c36282411845) (w 0xd82120c94711ba 0x251e1d683a7004a 0xef2758c5fd1455 0x2cc21dec56906ce)) (q (w 0x15a45054b318ad2 0xd9c71383be9d67 0x60c717809701aa 0x3ac45c24e279c8e) (w 0xefc208829f002e 0xd9c04b8eaf1ce6 0x3ac60088354970b 0x297275ace8d1039)))) (q (q (q (w 0x315c4054eb786f2 0x39467a4eb980ea 0xf0c02883b89d77 0x3afe177833a9d7b) (w 0x1b1c33481091811 0x1d4a604c3191b2a 0x110c0084ec181de 0x1ac0f14ec38876)) (q (w 0x2c8622c8b2083c7 0x35c61bc88551ae1 0x31f2725ce4b08fd 0x1e0454444998932) (w 0x1bdc36889df0d76 0x135c26986f30dea 0x9a421789a90682 0x12642c7859312aa))) (q (q (w 0x183431e8949085e 0x24144a0812903ce 0x24bc44089390326 0x37bc31d8923113a) (w 0x3b1668c880e9513 0x3b1e3ed8d191045 0x35c64b487611ae1 0x13f4032806b0e8a)) (q (w 0x1b3a764c379142e 0x2522137c26f0d0a 0x18f431d8881151a 0x1b3e54483791c7e) (w 0x1b3c544c63b1271 0x1b3c31d89228d9f 0x3b2e31d89048d9f 0x3b1a367c63f0d9e))))))) (q (q (q (q (q (q (w 0x1b3c491888101ce 0x1be46e546cf8c76 0x3b2c3678a889d8f 0x10042de46cf8c7e) (w 0x1b3431387791072 0xbcc172858f0486 0xd046c98cd905c2 0x1d2c37d8781067e)) (q (w 0x183413489410ea2 0x16f663088228487 0x90e217852d0486 0x364c3c2874d0b79) (w 0x10bc1888c990b1e 0x2002188c60d1246 0x18544d083110486 0x90e4a488811246))) (q (q (w 0x208c188c94318c1 0x1043a845bd916e 0x16f4158882318c2 0x10bc121889d1342) (w 0x1b3c29686151292 0x220449789411246 0x7b2020c63d120a 0x9a45a98d930a2e)) (q (w 0x1e0438886bd085e 0xd044d583d68487 0x18ec020451785de 0x16f63c8865e8083) (w 0xe7a020c63f0081 0x12a4676465f8832 0xe3c2ae85448d9f 0x1e462758a028ef3)))) (q (q (q (w 0x250e49e842f18e1 0x190c4a28ab31279 0x26ae2c2857f0c76 0x33c2494cb251251) (w 0x10bc47f4a8989d6 0x21ec3c089c918e2 0x292c61d82690f3a 0x190c4648945127a)) (q (w 0x16142bf86470c76 0x27240a9887a9567 0x3b43fd4ecb960a 0x1e143a68a3f096a) (w 0x3b2c47f842f1722 0x18ec4a28643127a 0x191448e8ab3112e 0x2502559c7d51282))) (q (q (w 0x3843fd4b918c76 0x13444bc4ecb896a 0x33c476585850afe 0x2e44544891d128a) (w 0x2ace48788b11566 0x2e4644b8c3b1191 0x2daa5a3c5c1168d 0x2d6427d4ecb8eae)) (q (w 0x136c27d4ecd8d9a 0x207e0db881e9d9f 0x11b2768c58f1875 0x9a428b4ebb9d76) (w 0x3b4e4b986228a2f 0x167a1f7c3ef0145 0x12d442f43e987d2 0x23740cb8d6a8b3f))))) (q (q (q (q (w 0x1cb43ab876718fa 0x17ac304847d0e52 0xde42c8861d188a 0x23763ca87550b36) (w 0xb2a108c31f0421 0xe242434ed580ba 0x3b663ab8bbe9daf 0x3b5a47ac8f51a35)) (q (w 0x1d45f24d1b89d2 0xd9c2b4852a97cb 0x47408d83509daf 0x70c1c08ae89db7) (w 0x321c5d886c68387 0x3b7e30686269dbb 0x3b866c0805d1a69 0xf2a652c2fb1949))) (q (q (w 0x96c1674ee38956 0xd54243425984b2 0x1dc42d042cf86a6 0x10ac5ae45a18d9a) (w 0x2d762a685268ee3 0x28de26c84b5146d 0x187c772c6091a89 0x3b92773c4b5174e)) (q (w 0x2c2c3a24ee58c16 0x174a774cc6109b2 0x143446e4eeb9ad6 0x1cfc24b824091bb) (w 0x1d5c4b487610b36 0x2a2c3458689080a 0x143429689610266 0x324090424186f2)))) (q (q (q (w 0x17b4768852a892f 0xbc415582a50316 0x25a44c6873e9da3 0x4bc345868913be) (w 0x3bb60a98872931b 0x3bbe27884ef1465 0x28ea649c55f1925 0x28ee144819305e2)) (q (w 0x149c29283650b65 0x18ec43287c9109a 0x21740c48183041a 0x61c1068d5a9de3) (w 0x76a6adc2170306 0x20a42b880970ef2 0x21746ad87830f92 0x18ec321871f10ca))) (q (q (w 0x6140c18b19160a 0x3c00c87330312 0x190c7784779802a 0x2441404ef18aca) (w 0x5410681f903b6 0x76e10981850306 0xbc41368df319a1 0x94c6f985d49de7)) (q (w 0xbc42c88ef319ce 0x37cc64b884c9be7 0x3bce53582a49be7 0x19144248d0f0f0e) (w 0xa246f9871d04d2 0x540078b190e86 0x18ec43282f10032 0x37cc321873a9be7)))))) (q (q (q (q (q (w 0x37ce00c8015001e 0xa2413489e50549 0xc7c40349e585e2 0x21242178deb100f) (w 0x3bd62c882f10c8a 0x339e129826d19cd 0x3bd40ed85671099 0x27944148ce70a5a)) (q (w 0x1d0c432864310ba 0x18ec6ad87831632 0x6439987790e42 0x150a77ac015001e) (w 0x20a477a88510ab6 0x16d4321885d13ca 0x1d0c43287831be6 0x61458c863b1ab6))) (q (q (w 0x1de439087330312 0x1de600c8015001e 0x1f24426854d19f5 0x6240c1820d0c2a) (w 0x190c43049e590ba 0xce617883389633 0xce467dc63b10c9 0x1e0c6a0896d0de2)) (q (w 0x1ccc134886101ce 0x217400a800f0032 0x4245044d5b9632 0x79465281910d8e) (w 0x215c41d86b70da6 0xc6418e81bd0512 0x12c459746b786f2 0x134c0368d451426)))) (q (q (q (w 0x2124217895114a2 0x19142db85e90bde 0x1d8414885370a6a 0xde435b896d12d2) (w 0x1f244268ef10e42 0xc7418c863b10ca 0x20ec0de82691ab6 0x211458c885d10ae)) (q (w 0x218407387830ef2 0x3c00c87330f7a 0x311453d406d802a 0x108c5ef8db30c3a) (w 0x25b44ef89730852 0x164437886f31bd6 0x215c41d82f10672 0x1c7c4038cfb0512))) (q (q (w 0x76c2b885670e42 0xac4036882919ce 0x217407387830e66 0x643de852d1632) (w 0x1b6430800f002a 0x2ada0edc2690e39 0x382229bc379085e 0x1c7c3e488290ae2)) (q (w 0x136429b8841160a 0x18ec43286451092 0x1d0c722846501e6 0x1de4422873300da) (w 0x5443080e70f06 0x2c6442e8019001e 0x156c703406d8f7a 0x6240c280151b36))))) (q (q (q (q (w 0x1c744f28cfa8d6f 0x2c6403688510d6e 0x21843bc80e70f06 0x3c00c87330f7a) (w 0x168c631406d802a 0x1c8640387428d6f 0x6240c280150f75 0x1ef61f389ba8ef3)) (q (w 0x17462c885d1128d 0x1492403c4eb1959 0x122a422c1890306 0x116c08c8cf118a6) (w 0x26ee18f8a3c909b 0x6240c185611415 0x284e323806c93cb 0x2f5a53dc42f0ddd))) (q (q (w 0x284c4784b1989a2 0x284e00a8019001e 0x20b2597c39d091d 0x60c56a4bd79862) (w 0x37246874ad58312 0x149456a85b298a7 0x1bdc2c88dec95ab 0x94c2b3833f0e3e)) (q (w 0x2a2c03081f713ce 0x6140c189ef01e6 0x54007833500da 0x335c19f49e78032) (w 0x23c2631c26914d2 0x339e00a8019001e 0x1c720edc1db18a5 0x15242ad837318c6)))) (q (q (q (w 0x5400780190a86 0xcd40368189030a 0x642ad81da98c7 0x21820edc015001e) (w 0x3b418a4cfb8c76 0x1bec66e882d180a 0xcd410b820d0ea2 0x30c210bccfb10ca)) (q (w 0x279c4144315802a 0x10bc6988379151a 0x3374378896d10c2 0x33ec432833500da) (w 0x1d045308a0293cf 0x337437a868d13ce 0x85c21784fd09a2 0x33ec432833500da))) (q (q (w 0x279e00a8019001e 0x12d44f383151059 0x33ec4328217147e 0x1de422d8628842f) (w 0x214463185b503b6 0x6240c38861042e 0x362c39041878742 0xc5c00a8019001e)) (q (w 0xdd423f4187830e 0x60c1068ad483b7 0xbf43f741898312 0x61c3238834842f) (w 0x54007801911e2 0xc5611d85d2830f 0x30a2390c70506bd 0x15940c448518956)))))))))) (q (q (q (q (q (q (w 0x279e1348bd88313 0x7f46f380950501 0x1d5c56f884a8503 0xa0256ac19913be) (w 0x84c0c28183041a 0x191c673420d8ae2 0x2d0410688288427 0x1c7c43288571076)) (q (w 0x61c4208ce70312 0x3c10987330b9a 0x2f5a0c3c019002a 0x21940c382f105ee) (w 0x3c00c82130e66 0x61e673863b002a 0x61e0c386451091 0x23c20c4c26d0681))) (q (q (w 0x5400c800f030e 0x61c1a98806830f 0x84e31d87a6841b 0x61c1e783d307b2) (w 0xa241788ba08503 0x25b44c28742900f 0x3cc178833b0de2 0x210614a8c1c9077)) (q (w 0x210424580e7023d 0x21060c3835506a6 0x1d4a41dc83b0915 0x20ec0798119173a) (w 0x21043c182f10916 0xa0439a835506a6 0xc7c2324281830e 0x210614a8b0c9077)))) (q (q (q (w 0x283c42bca3109f1 0x1d4c0c3835506a2 0x122c26880f30232 0x34441aa8353090e) (w 0xf641e783d3041a 0x20ec3a1420d830e 0x3662106c281041a 0x191c5c64281889a)) (q (w 0xf641e9820d1077 0x26164788187079e 0x286a56fc5591865 0x17a447a4b8d8aca) (w 0x64c36e8ac90d6a 0x18545c6871f0b22 0x12a41e783570b9a 0x61c1a8835508da))) (q (q (w 0xd5c143862491eb 0xf3c28b883a8c4b 0x2f5e0c383d907a6 0x2f5c57d85651b1d) (w 0x1cd4266801d0c4a 0xd441ab846d11ea 0xf4c0ee82a106aa 0x23c40c383d9079e)) (q (w 0xf3c1e983d91c16 0x65c6cf401d830e 0x1192312c2df05f6 0xd54747446581fe) (w 0x25422948f5830e 0x23c204ac3b9077e 0x173404a8bd78ae2 0xf64705835306a2))))) (q (q (q (q (w 0x1c740c383cf07a6 0x2f5c1df4bd9803a 0x2f6426380f1012e 0xa84705835306a2) (w 0xf4c47a801d0e3a 0x760c383d9079e 0xee404a850508d9 0xd541a983510b9a)) (q (w 0xf4c1ec8e0b0ae2 0x30c204ac187079e 0xb845324505896a 0x16445a886230316) (w 0x25447848f592e6 0x10942698dd6812b 0x2f6614a860297af 0x6f43a785590a89))) (q (q (w 0x20ea602c357036a 0x2d7c6b583df1b26 0x1d9c3c08519031e 0x1b84371875716a2) (w 0xf3c1e983d9068e 0x302228cc591030e 0xc7456b818f032a 0xad4323873304d2)) (q (w 0x2fa41a387190522 0x1d3c38e8c05130a 0x382c04a82b115be 0xd4c1e783d307b2) (w 0x182c28c8357030e 0x16442f685e90c12 0xd4430a8b8d0e3e 0x2b7c3a7871d0b9a)))) (q (q (q (w 0x382c04a87a70562 0xd4c1e783d307b2 0xae215ac357030e 0x1b2c147878908ea) (w 0x63c0ca82910cd2 0x16e429a851b0702 0x77c37387610eb2 0x2b243d087950f36)) (q (w 0x2b7c3a782b50a1a 0xd4c1a38719180a 0x1c7c2c880950e3a 0x382c30a87a7171a) (w 0xac42e6835706a2 0xf3c1e9898517d2 0x4820efc18707b2 0x1e2c20f83bb0126))) (q (q (w 0x18b46f88d93058a 0x1c744c286470e66 0x2541a886451a22 0x743c182950c06) (w 0xf3c1e983d91c16 0xd5c0c3835306aa 0x181c564879d0f02 0x77c3a182950c06)) (q (w 0x1e9c5c6871f0b22 0xd541a883570b9a 0xf3c1e983d91c16 0x185400e8783030e) (w 0x61c1aa8351141e 0x741098734803b 0x61c1e783d307b2 0x25a43b08d14803b)))))) (q (q (q (w 0x2543a284fe812b 0xd741ad81050386 0x1644286842f150e 0x34420efc50506f2) (w 0x1c7c0ef82138c8a 0x741a386050ace 0x39c3a98c9b0e9e 0xf3c1e9898517d2)) (q (w 0x1cd40c3871907b2 0xad62b38a1a83bf 0x2bea0efc63b03bd 0x1d1c03088f50bc6) (w 0x14142178a3f0cc6 0xde41ab8b0d0e6a 0x741aa8c9b0e9e 0xf3c1e9898517d2))) (q (q (w 0x1d0c14a818707b2 0xf3c1e9821303be 0x31ca0efc18707b2 0x10439a85051cb2) (w 0xd5c3a18c330a9a 0x1d4c0ef83a106a6 0x26145f4801d01ce 0xf3c1e986451a22)) (w 0x109c18707b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(3,968389381894627481),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657599221734449224),(26,108313439338637),(28,896324638614970502),(29,108312969494662),(32,1139536063473451095),(34,10551960982613777399815),(35,1612345298024325127),(36,1459210814321369092),(42,13825794191),(47,69823804943402543954854023),(54,12886237208),(59,70427862038360383542329497),(61,720660063086321799),(74,37726271150004487929155316509889382422964443594756),(78,47189744013587044282383003897085272081),(79,136345280520215),(85,8154397717272777048200),(89,837769598330101906),(96,7674638254518985408648),(99,15827698255900247826451),(101,139103322169540),(111,824253301151514774),(132,14647106643980540108804),(145,117659959230615),(146,104465887043719),(160,10404391531424638009371),(162,9224371956933029240979),(169,8412530502476195242009),(172,1035950524204638342),(176,13208332681418627137543),(178,86441664383096057816621070),(182,7121298999746992775313),(188,968374537145360519),(189,1040449724912705683),(190,1139537711398584407),(191,153934379556881),(192,968389374981496855),(195,1335409),(196,1441214007528095761),(205,10773132750418941878276),(206,10773348923201055662084),(214,810742502202318980),(215,279807395833728110513388732462),(216,1026919682362613892),(217,1026919682631049348),(225,463918594066161671),(226,10846928735012546469897),(227,10847144917140509089798),(228,2150158273491089243907087965470759),(233,7932924198398115102855),(235,819750800968704134),(236,1035923583082487942),(237,12617996332616364138518),(239,75262310753553959351255153),(241,12101519016052702519301),(243,548888),(248,1044961021792952484),(260,1806001728584532012),(262,7932757550916841644097),(264,26296534901072136656592904),(265,616563961745632196370776490097),(267,4612194980714175078429),(268,102266259734690),(275,8892402627796626940069),(277,1035941177416278153),(288,20771459319061096181005341308726984712),(289,1052283189273656539128162230280),(290,3456759799952473744267448106246252182475317270),(291,860289795288826018),(294,4611978786491718869030),(295,1076464776828543126),(296,131957436235919),(300,17614096561584327188257083269163917359),(305,1248986025796747394734326425294449235749904430),(311,277330607474187983474303238160),(320,8301940165559205568657),(321,1080969475564830864),(322,1117003217700716560),(328,1396163716931960851),(329,163425616602537183589726994436),(335,1035945575865442438),(346,623997044287571273169042440361),(358,277331515939669825596911108140),(359,8191322731717166416004),(361,1270082716897075218),(362,130857119236286),(366,124258908332187),(367,14020088513050473570349),(380,1387137825308483613),(384,69218419633349396719222920),(385,851279847053607069),(386,1139514621721690274),(387,1139514621251829917),(389,127008492937417),(390,4612172457769041362992),(391,37783433354953239219109968),(392,3579060207452061884447),(394,13577312604387119865903),(404,32038858770779428822024222),(405,869299743725289634),(412,11806479192865823432752),(418,940942028867029695485570678852),(419,80273342496835),(422,188022797295683),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459208065542299652),(432,1459221259950268420),(437,8560320698774204096645),(439,125908712800453),(440,1026932878649892996),(446,7896107245602079424593),(449,12027664488512367419398),(450,14942322109752514502662),(451,12027736550504854511622),(459,123155571064928),(461,963883583378350214),(462,1035941177416278150),(463,1080995317645164718),(466,886396201694690895436865437737),(478,8449545644995675234440),(485,15053020595190753755202),(487,923326993851793540),(489,932334193106534532),(491,11363649245956354228265),(492,986377388634980484),(493,119860593524899),(500,13429734148748914237484),(503,9887945740058032709636),(510,1044962122310688903),(515,1657386792527716400),(519,1657386791655301168),(526,1387245036886261813),(534,1585335794821341201),(543,1117016417277452433),(547,13614192578987347722262),(562,5387052824446862827543),(577,1337628469735735332),(578,122608969900183),(587,117657945956486),(588,279807093676109723846278717476),(589,229251731570724),(590,126035128804232467466305562),(604,262472305979671133941301526556),(624,262472306053458110236139733022),(625,9150584977888808198276),(627,136354543165644),(630,981896882443313287),(642,815225208222523485),(643,213861857525859),(647,14430101654),(649,15436906723),(651,34155880939179279707873309),(655,13134568224770857803817),(667,34155954870293305093595158),(668,12987985061900918005828),(669,968389382095954055),(682,1085494517279801510),(702,4169401060404647632904),(705,8486011239493997764656),(707,1035941177416278159),(708,107599010140683813456879657),(709,1062975421309026341),(710,1393944955634461165888940487110925186152833028),(714,279805582297442758076450619465),(717,13134644785966536564809),(719,37783101282034713646039069),(720,307042076882518952194490089516),(723,8892375604550803300525),(726,8449626711987856973988),(728,810734253583138868),(729,1135039063399170220),(733,1648379043718479918),(734,30527885995230375845429289),(737,8892375605650314944687),(741,105015844151461),(744,6653432572926306143524798847303729),(747,911213333594141958286417928200),(748,15680241429891399680048),(762,15385134050510213890067),(763,1117025213169082503),(784,15385147562958698979373),(786,114859316620751259287593005),(788,131406807842994),(794,1017936125426655410),(814,1751936540138848260),(815,1080995317645107374),(816,1769950938648330244),(817,3579082725450735730696),(818,9335097462319832473764),(819,15237379927543069720595),(820,1823994134176776196),(821,1842008532686258180),(822,1126024165750956215),(823,1878069770264739893),(824,3514653),(825,1445717610041311280),(826,262470492037476336092465086468),(827,178283314408939000453610389508),(828,2400521),(830,3318029),(831,3350797),(832,3318031),(833,3481873),(834,1751958533056086060),(835,1769972931565568044),(838,3449113),(840,3514649),(841,3547417),(843,3318043),(844,3416349),(846,905331839077220404),(847,3547421),(848,3383583),(849,3547423),(851,1441214007528095789),(852,3252517),(854,3350821),(856,3252519),(858,1711436585126035507),(859,1139543212379906212),(861,3449129),(862,3481897),(864,3547433),(865,14352044320389790793794),(866,14499618272979467206722),(867,1783483730447679532),(868,307041169708493860410606764060),(869,1819512527466643500),(870,1842030525603495980),(871,125908511432797),(872,14942340130748496445506),(874,1589839394113028149),(875,3449141),(878,1715930838434488356),(879,1860016886029533206),(883,3547447),(884,124826092304153396034289690),(887,1585335794821365789),(893,3547457),(894,3252549),(896,3252551),(897,3318085),(899,3318087),(900,3318109),(903,1481746407060275248),(904,3481929),(905,1616836251590639624),(907,10920927390935567114248),(908,80273342496875),(909,14610298737421724516418),(910,756685010740740136),(911,1026900988382969956),(912,1837510434241421316),(914,3579082725450735493145),(915,3579091739247999860758),(917,3449175),(919,3514711),(921,864771401797632064),(922,1134987379439861884),(924,8781695141205171814550),(925,1080944183911415920),(927,12618036865013211799574),(928,963850593599782998),(929,819735405523927094),(934,3514721),(935,1035908187637710950),(937,684627416702812184),(939,3416421),(940,3449189),(941,3481957),(944,3383655),(946,34156213174254881468710950),(947,3481959),(950,4169459609949992255536),(952,13577312605488041173069),(955,1008886589873487968),(956,1044962121505898659),(960,3481969),(961,810728206269186100),(966,1878060425019826217),(967,23958069256),(968,15101255830),(969,1134992872366907445),(971,391846156621488153),(972,6247244621162532862840330510188548),(977,6247244621162532862840330309050374),(979,136354073264332),(982,139103322128580),(983,4848070369274782622717381442863238),(989,70126220951341722898841734),(990,1477231810236194886),(995,1035946125218201747),(996,4612194980714980483113),(1003,107607384908447333017559113),(1008,307042076661112988414421516332),(1009,1116993323170717828),(1015,4612194980714644938793),(1022,12101424440460393652249),(1026,4612235513113841639501),(1027,4611978786491718869014),(1033,10478313637150787346444),(1039,2150098843603716459575852614696964),(1043,8560320698774741164228),(1045,136905372229734),(1047,1945623766688825404),(1048,28412966809700322802835487),(1049,1711436585126060123),(1051,563012082002829357),(1052,139104865722574),(1054,824256599887724694),(1055,9150490364358582894632),(1056,1139534964633034933),(1057,14430027923),(1058,129757943210147),(1059,13134545706772720951337),(1061,1387164214124494853),(1062,8486470657789723353222),(1063,15237433991081509568534),(1064,1711436585126076507),(1065,1540278906014343187),(1066,12618036865012607426579),(1067,436900847075663894),(1068,1010265462141191375150966882370),(1069,3726683693039764258852),(1071,37783101282034714921214012),(1073,13208364209366475923529),(1079,92369245487144),(1086,15089828501747556081668),(1093,111225787599526599590420497),(1100,1711436585125765173),(1105,1491011),(1106,59152694578462176571797440854736879652),(1113,517249969098023311461261407400700556984364),(1118,8486403092793753395252),(1125,32644723813294626161893446),(1130,983027757818548728225922727940),(1132,810733703222796349),(1134,560806112165308058487474028812812339814422),(1135,905316444572688534),(1136,900819985864597567),(1137,238048294379556),(1138,124824616379946375282081811),(1139,510091749819185802653262332038),(1140,55314997782385084049981492),(1142,34156139337704901708029969),(1144,136349240836228),(1152,11806425149670295044141),(1160,11806479219254303899693),(1167,11843201538727361036295),(1172,136904700682340),(1173,262474118076930293647676858374),(1178,1612356293946564646),(1183,3579091739246523285552),(1185,1657456611449118793),(1187,99143871148963304418385990),(1191,1441187618913443871),(1192,12618036868861838114889),(1193,12618036870511105556559),(1194,76473782579684604398510133),(1195,2892057),(1196,436900847075663880),(1197,104465887043734),(1198,3023205),(1199,423386198426460182),(1200,3468379737509561810952),(1201,3579060201952221798408),(1202,12618009843414641926169),(1203,127008023134415),(1204,3383639),(1205,60450460408816211336028227),(1206,3383607),(1207,2547993),(1208,279253417023709206),(1209,3416445),(1210,3121505),(1211,1878069772278267964),(1212,4612235516962065334364),(1213,2398324448454548594696),(1214,1071984270166614182),(1215,23018545174),(1216,51682885181459),(1217,1540282755446104086),(1218,968354193227153521),(1219,1013428127551529110),(1220,3121521),(1221,37783433377478385121067088),(1222,255041944922882352690147565590),(1223,1612349146651205702),(1224,3121473),(1225,136902083575872),(1226,16711123008),(1227,262472003637517751443241058334),(1228,3579091739247999860806),(1229,16711999689),(1230,16980574272),(1231,16644014144),(1232,1015872),(1233,33249260523596731722121289),(1234,8707894651363880632489),(1235,2892097),(1236,34155733495842075348271145),(1237,1121455135449849897),(1238,1932097572764876880),(1239,1040449725517078678),(1240,194067829268530),(1241,120960373596361),(1242,999917328266346631),(1243,2629943),(1244,10268082204),(1245,2398346975800010883103),(1246,8855464086055177527368),(1247,17614238560735380151456110419145769004),(1248,11732412986796280234014),(1249,92369244815400),(1250,3023207),(1251,100065826226228),(1252,16711753897),(1253,1400655221931507743),(1254,226505905651792),(1255,262470492037476332793191841836),(1256,824256599686299783),(1257,109413554995334),(1258,7933005284632488460420),(1259,104465886789779),(1260,1391679912071176228),(1261,75264155684704446714396840),(1262,76171182140357687318487176),(1263,3416373),(1264,1134975282328625239),(1265,105015642783906),(1266,132506520723619),(1267,4169256917176542240776),(1268,37783101291044110716018729),(1269,116010759012502),(1270,1607841698397339686),(1271,10939973686),(1272,67401783894118327093166128),(1273,3121461),(1274,4612235510911798231069),(1275,3121509),(1276,4612235508163488948260),(1277,4169419059958877954089),(1278,176475643224114),(1279,905311496300576913),(1280,106115154362518),(1281,14899929238),(1282,4612235510912603635741),(1283,2629929),(1284,31133049903827740552118294),(1285,1044961022799585444),(1286,684582881716527128),(1288,3449161),(1289,1335320),(1290,436900846270357512),(1291,3579091732649990471688),(1292,2150190453584585897409895756611588),(1293,76171182117838041390874820),(1294,69521167673649411661299865),(1295,3023145),(1296,1589839396126556220),(1297,4612235510914415722556),(1298,1387141674270367780),(1299,11990861078954968186946),(1300,1603349094557589540),(1301,9335097462319832735945),(1302,906265804603555089398026919989),(1303,10330568534580795875353),(1304,23689633814),(1305,981897982156111924),(1306,4612172460519632535612),(1307,309514329482496960372395991069),(1308,8855464076159572877366),(1309,37782658398028115369959465),(1310,292768064666509362),(1311,1585329197751697481),(1312,4612235510914550038588),(1313,188572754493532),(1314,1117002668414541833),(1315,138000387637410),(1316,4612235516959917588540),(1317,4612235516959917514800),(1318,28412966809694825110355993),(1319,3514697),(1320,279803768023161519357078847496),(1321,1612345298024652847),(1322,103366241173637),(1323,1126021966526472382),(1324,1787965337157812228),(1325,1261030437330010129),(1326,12101392913613734617113),(1327,905332389907071057),(1328,18791718937),(1329,14020088513049064480837),(1330,103366375415972),(1331,12101573072442572193800),(1332,99136086609449551411879961),(1333,3547445),(1334,1031427681043259565),(1335,196266852524068),(1336,1711436585126035539),(1337,623994323909329235073576566948),(1338,869298644079460514),(1339,4169459615997507649616),(1340,4169450602750603296816),(1341,12987070839973862776861),(1342,4169401060404648001544),(1343,4169401061504159629380),(1344,136904499495012),(1345,16711123056),(1346,2531609),(1347,32644723813294625893433412),(1348,123709488029849),(1349,2951807853050911178760),(1350,4169401049959085973529),(1351,154487894016080),(1352,436899746758729736),(1353,2287643984011888607240),(1354,163279154626568),(1355,12987016787982040137801),(1356,21542150166),(1357,292768063860973590),(1358,11437274089914821238809),(1359,100061396803607),(1360,215423631761244701193729769497),(1361,3726571094802541387801),(1362,229252201357362),(1363,136904701436071),(1364,1044961022799282309),(1365,1540278906014556182),(1366,176473294159880),(1367,22065294554938933353062422),(1368,1261048030589820950),(1369,7181353014),(1370,10920927384338228887560),(1371,3579091736498750930966),(1372,1711436584052031539),(1373,1927609366165815349),(1374,900767759061950487),(1375,911234489795985226393683623982),(1376,89464237222577360865640473),(1377,137454121574547),(1378,810701265616691252),(1379,11437274089915827929119),(1380,14020088513050473963612),(1381,911199133069738041490151178309),(1382,11806425149670295044113),(1383,1441187618913329169),(1384,7084252354570109820981),(1385,2398355982998929981462),(1386,1878060425019826181),(1388,1008859098927800343),(1389,292766964349345814),(1390,1441220604597764125),(1392,136343133036567),(1393,328789163828887577),(1394,10920801280799883444249),(1395,1612349146651058246),(1396,3800421130838347137049),(1397,12101573059248230899720),(1398,2150128559605231334346751075393563),(1399,1044962122512515238),(1400,1121523316177813670),(1401,117657945956485),(1402,69823804902881143901438114),(1403,1013428127752904902),(1404,103366375415941),(1405,1026940575633997924),(1406,118210789040275),(1407,14430027926),(1408,1117010917370028164),(1409,1062975421307985957),(1410,16711983305),(1411,6752310019544418820119),(1412,109413689344135),(1413,15237474527328594370598),(1414,139103389237426),(1415,1040435979809603759),(1416,2398346974700297912356),(1417,8523395679379461947524),(1418,34156213174254881670037540),(1419,1612356293946564678),(1420,118211593625671),(1421,14020088513050473963580),(1422,1071983720075149383),(1423,70428452356703584127434902),(1424,1540282755445891091),(1425,87971199107205),(1426,16711999717),(1427,1261055727171215367),(1428,106115154460838),(1429,8855401035659521876039),(1430,1715924790651093072),(1431,569519521387309359252768997510),(1432,9335083936124767641736),(1433,1013430327111630998),(1434,1040432131183132807),(1435,1080963973643952151),(1436,9298023808193663434908),(1437,100617462079638),(1438,963817602948472855),(1439,123709488251030),(1440,2535581006945598197911548173189161),(1441,13208332683068834390054),(1442,106115154485398),(1443,8892375605650516467910),(1444,309519165702405851792303161392),(1445,1261048029516054535),(1446,9298194926832661831741),(1447,9298059818841827450941),(1448,15385147566807594008612),(1449,12101573072442572177416),(1450,3579082725450735714312),(1451,37783101282034714921213988),(1452,123314603042287727034376258),(1453,1139540462862303411),(1454,9187519006130528878756),(1456,1585320401323122719),(1457,108210667235642776568184879),(1458,1441214007528095785),(1459,202317723689008),(1460,13134590742770001485897),(1461,195720251220004),(1462,981897982156013608),(1463,93702598165064096694992915),(1464,13577312601638340788271),(1465,1117015317564473548),(1466,292768064666279944),(1467,1085493418036633764),(1468,1261038134314082312),(1469,136343804436535),(1470,16644972668),(1471,13208332681418425950249),(1472,7674777890300112208007),(1473,118211594543305),(1474,626467786062473783473385840793),(1475,1139547059596632245),(1476,1261144238796775432),(1477,1589907011594821640),(1479,13208332681420103868489),(1480,114855037223830736656498795),(1481,1116978477884252253),(1482,153936527171609),(1483,15975303740284385574934),(1484,13134644792563942072388),(1485,1603420021110743107),(1486,292768064666279958),(1487,208915598762076),(1488,2398355985748178911254),(1489,12987016794579311231025),(1490,1711436584052031547),(1491,1711436584052023325),(1492,2951807851951399550984),(1493,940942028867029695485570416676),(1494,114859759342597481028878381),(1495,14020088501504192159789),(1496,1711436584052072507),(1497,1657386790648406055),(1498,16644579440),(1499,14020088513049064382509),(1500,11437274089915626545177),(1501,13209454080476299665487),(1502,153934379556869),(1503,1603340847884836932),(1504,12396716470724299653136),(1505,9887819639268466335748),(1506,732949363068065805943653335046),(1507,12101424440460527869977),(1508,114861087508179586625601596),(1509,12101501004952929615880),(1510,1441220604597854239),(1511,122060220457095),(1512,10920927381589449711621),(1513,127008023060630),(1514,309514328670817699280801996825),(1515,153825244086837302079562842845804893495300),(1516,1126024165750923445),(1517,1085495069048881318),(1518,11437229051169768464409),(1519,11437445232199360462895),(1520,65894390187793823386845316),(1521,2271899778577775274351287710793772),(1522,1589810803387867158),(1523,14905446628855839596585),(1524,981902380337037398),(1525,16980033590),(1526,10920936392636995239944),(1527,309519165702432888233877053493),(1528,2693517401725944012825),(1529,1261090913690918937),(1530,122060220211335),(1531,1117025213370474697),(1532,1771072099553237975048),(1533,8855446076609772716231),(1534,16712081639),(1535,8191322758107861549202),(1536,1585335794821480477),(1537,8412697195593711812805),(1539,3800421130838347161625),(1540,28317776302992558027903688022702974432708674076676),(1541,14462535618802949144606),(1542,1612345298024800335),(1543,999917328870326343),(1544,7268454065887834087432),(1545,13577366650332836921392),(1546,2292152473992968654439164059787272),(1547,154487894032464),(1548,31132238211059700178690070),(1549,1878060425020194884),(1551,2535581006945598197911548173033501),(1552,4538191810197216223254),(1553,1765472634030112814),(1554,16712081577),(1555,34156139337734042524713008),(1557,936859236700397701),(1558,1441187618913361937),(1559,8560226109437932347527),(1561,70126220951332925597876358),(1562,1585320400517718047),(1563,14698602694),(1564,1121527164670107874),(1565,14020088513050138124341),(1566,68009825913684786888851607),(1567,1540298698834763798),(1568,122607828779158),(1569,968389380887724167),(1570,1711436585125773371),(1571,999917328870596761),(1572,76170591758966841065111705),(1573,1540281106178498585),(1574,13577312604388260708369),(1575,63778253305456582278062212),(1576,3579082729299630088217),(1577,34156213124698790678741040),(1578,8486470663288422318214),(1579,1261055726500126728),(1580,13208377720165357969481),(1581,968361891083649159),(1582,4538335942979625869334),(1583,37782510954696409709248534),(1584,1585320400987488287),(1586,1585329197751697425),(1587,99517077700648),(1588,12618036868861838041110),(1589,1657421977235603564),(1590,136905171460325),(1591,465523892125557326400555437718122614956036),(1592,202326246514768),(1593,153937466810393),(1594,14765670469),(1595,14765711556),(1596,125908847050953),(1597,118210789040263),(1598,1603340847884836900),(1599,3579091739248268337174),(1600,563003285842878486),(1601,1589839395187032124),(1602,4612194978516762697788),(1603,14020966716625669070893),(1604,193520556818509),(1605,12617964804669589348377),(1606,1126026915805282482),(1607,14765670533),(1608,436900846270357526),(1609,616566985794377865346520776836),(1610,1040455772629680294),(1611,16711983273),(1612,1139548160517439645),(1613,16711999657),(1614,391858252256043033),(1615,118211594543254),(1616,4501446951832616607794),(1617,252559716987521837668862312452),(1618,11363757328498919055401),(1619,16710656064),(1620,1441187619047546897),(1621,1612420065151172678),(1622,14899929286),(1623,122060220809351),(1624,1441187618577842207),(1625,14899929223),(1626,118211594215559),(1627,34156213174253781957345348),(1628,71637304344289428509073540),(1629,9298185895992430764099),(1630,71335072983970160288530573),(1631,169328817659957),(1632,139102650998985),(1633,13208904638571102101542),(1634,8892375592454497796232),(1635,137454121795635),(1636,8560329692229227577479),(1637,3210026235790281293855),(1638,1013430877135978650),(1639,75264155698215245596508328),(1640,13577312605486161862673),(1641,122060489285767),(1642,16711024707),(1643,2695489),(1644,13577312605486631624745),(1645,8412679160296561352741),(1646,1441220604597878837),(1647,1044961021591625926),(1648,1085493418707771593),(1649,8228180212511533465736),(1650,64987400661665223802036359),(1652,1585320401323089951),(1653,1035949974515990728),(1654,125908847091913),(1655,122060489285782),(1656,122060220588185),(1657,100616455241875),(1658,70126147096801536703266948),(1659,905311496300576903),(1660,247607956756593339174915981316),(1662,238048629981232),(1663,1950120765420961833),(1664,886453927976544622506294968343),(1665,981897982155882520),(1666,1013429776953188487),(1667,15237433991081979469849),(1668,123709152665801),(1669,27039040427022260400586103174857123343236390338564),(1670,136901412487222),(1671,13577312605487772540976),(1672,1008926177124515936),(1673,4612235510914549817373),(1675,122060220588179),(1676,31133418915280303409061913),(1677,1013428127752904905),(1678,1387164214258737193),(1679,8154384229017440518280),(1680,945868635180155013),(1681,968389931113570457),(1682,119687567288493311217205314),(1683,9224444015624163000482),(1684,1400655222267109407),(1685,2398346975799809400854),(1686,11363649248705133223965),(1687,1010191111911895880212456988738),(1688,11437373172956055117849),(1689,1071983720075411495),(1690,132506655170726),(1691,1071984270166999175),(1692,262474119257666047147497807878),(1693,968374537145335961),(1694,1387164214929825837),(1695,87971199082632),(1696,11437445230550093045801),(1697,14905446623357811671084),(1698,309519165997544756919495245870),(1699,12101528030949210136644),(1700,15237433991081509568537),(1701,1711436585125814331),(1702,13577366650333441073200),(1703,262474118076966323544475885574),(1704,1540282755446136851),(1705,968374535937269896),(1706,14765711493),(1707,139103322169477),(1708,15089914069593136472110),(1710,20771337592410081520240230993746149422),(1711,106115154460822),(1712,262460819671553603842240454660),(1713,968378385771577497),(1714,10920801280799883427865),(1715,33551602663459632861003820),(1716,1035941177416278183),(1717,279808000370424893023302664236),(1718,15237474523479968129046),(1719,10883889788148015767558),(1720,562163585951727637223389267108929155940356),(1721,15827815375333311086665),(1722,108211478923908318638039113),(1723,122113314206249757130080309),(1724,8560329705973257527431),(1725,869295345343234198),(1726,227056332455986),(1727,1657386792527716423),(1728,132506655170758),(1729,14610330271413866733609),(1730,9335137994714801275044),(1731,14610298723676822274079),(1732,1010270297401675909507230244912),(1734,1085497268072390852),(1736,807160482324201356930176049158),(1737,13577312604387119996969),(1738,14905446628856175190060),(1739,144295676237479092629783422816950273032236),(1742,14020088505352482988085),(1744,1441187617906696221),(1745,6198808639032118452264),(1746,114859316620739711664037924),(1747,12617964804669790478343),(1748,12617964804669790674951),(1749,153937466613785),(1750,1031427681043259561),(1751,981897982155915292),(1752,71637415024765417651994760),(1754,13245226163519336554518),(1755,436896997979709465),(1756,136345952182359),(1757,3023169),(1758,309519165702405851792303161361),(1759,309519165702432881637142872132),(1760,309519165702432890982991708228),(1761,4169428084752130891798),(1762,136904633532480),(1763,13208377720165357772847),(1765,53171412006152339592386521244270780445),(1766,360328107061878792),(1767,1080925489058750487),(1768,262474421489161483201370275844),(1769,1261055729318699015),(1770,70126184003803232857030790),(1772,3657466509065925752195006043365936717879115780),(1773,3579082725450198777904),(1774,20736843798),(1775,7342628397935618048132),(1776,2150098845719631791801134055735300),(1777,824256599484997779),(1778,89162190343223924555874370),(1780,153936527040529),(1783,2072640),(1786,8560194570494699405457),(1787,27649056790),(1788,9187527987482803634230),(1789,15680241429890661425200),(1790,49183728018801218013165088064927760390),(1791,169876224393224),(1792,851279296895164548),(1793,136345280765975),(1794,8560329705973257265287),(1798,270245117116489736),(1799,1080925489730412631),(1800,1261030437330010119),(1801,3579091732649990234137),(1802,2150158270771006118239079124811820),(1803,4169401061504159391769),(1804,262474118335261271873208705030),(1805,1265541735216627734),(1806,1387137825644027909),(1807,16980574304),(1808,136904701681871),(1809,123616834497173789994262572),(1810,15089945617330784911409),(1811,8560329707622726181017),(1812,132506722295971),(1813,124809201172684),(1814,28412966787175725985407001),(1815,1044962122512277637),(1816,153948271599641),(1817,228715062288409),(1818,391842307055493139),(1819,6247244631740855199448113017634822),(1820,16980017204),(1821,564561108374528710765984423961),(1822,1261100260479270937),(1823,16979787800),(1824,127558718603397),(1825,1932097572630618143),(1827,127008962584740),(1828,14905446628856040898589),(1829,484618917284410936155224662267531169546244),(1830,1441187619047596049),(1831,169328817692725),(1832,136349979033732),(1833,1441321209911746605),(1834,1581180),(1835,1121523315841433672),(1837,4169401060404647632918),(1838,507587455961990950708201242668),(1839,93697359222181074143952920),(1840,423386198627786759),(1841,12101428946259380060168),(1842,11437274089915827871769),(1843,3579091732646768853000),(1844,1540282755714834454),(1845,17614238568165740544017971682778382365),(1846,1076480171736342663),(1847,1400675013006606377),(1848,14765744324),(1849,16980336836),(1850,124825391327875843876003871),(1851,247725469846413334),(1852,10773348923201055662093),(1853,3579060199205053390873),(1854,270246217768968214),(1855,3468379732013882744854),(1856,3468379732013882794009),(1857,116011228913830),(1858,137454121869490),(1859,30527332525343722908598280),(1860,1265563178176503830),(1861,30527775260712291088408584),(1862,3800421132487614603289),(1864,810733705035440260),(1865,8486511133003174191143),(1866,65894242622850078675615876),(1867,1585329197751574557),(1868,1585320400316342301),(1869,99516003090456),(1870,13209454080476500992079),(1871,122113314206249757130063927),(1872,1387164214594281513),(1873,1463706163987136516),(1874,123615875086324775648419849),(1875,13208377720165559361615),(1876,846850126905439822500034322440),(1877,900773258164101192),(1878,1010265461698437987236542169117),(1879,1031438677367398553),(1880,65894242622850079749456006),(1881,1031448572972048548),(1882,69516444690103015127105561),(1883,99135717629532080812924953),(1884,84631448592743880913657881),(1885,70126147137333933349601433),(1886,1044949476249731207),(1887,1441187619047645213),(1888,815235105236762648),(1889,1085487370991116421),(1890,475400108504501305866216349721),(1891,71115989949248703876587916558055432221),(1892,140212620182001502745039476981979731525657),(1893,229255355867172),(1894,479136350120297425260986009463997570859052),(1895,12986944727638283509791),(1896,940927525705320017646215241781),(1897,1878069771338743868),(1898,7342659925882862485639),(1899,1062975419631083684),(1900,1878060425154437188),(1901,7932987261437885997188),(1902,980563370873363782899528638510),(1903,139104060407996),(1904,132506655170695),(1905,1010196854899879905402200621122),(1906,37783470270965980770877486),(1907,63140865380791356107833936900438474781),(1908,31133418915284153847300127),(1909,61146779985817524438604509915531132972),(1910,68916667739741308687400985),(1911,1004420928095289396),(1913,238048294379570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210439a85050af9 0x1c7403a83570426 0xd54073875303be 0xf4c3228d11003a) (w 0x84e0c383d9079e 0x1d2c39a8505147d 0xde41d687110c76 0x344421782130e9e)) (q (w 0x39c3a980750c8a 0xf3c1e9898517d2 0x1c7400e818707b2 0x14346df41df83be) (w 0x11d66b688dc8427 0x119468186451891 0xd1c64d874f08ea 0xf4c4c28be906aa))) (q (q (w 0xad438f801d07b2 0x61c1a883cf0c2a 0x1ccc17885cd06ae 0x11960ef87830c8e) (w 0x1cd223acc9b0e9d 0x119623285058c76 0x28446ec80650129 0x1e6c2db84730ea6)) (q (w 0x262c18780e10f2a 0x11b425484cf0c36 0xd541a883470e32 0xd6c22b84590bd6) (w 0x34442178a8706ba 0xf4c4c28be906f2 0x16440c383d9079e 0x191400e85ef0e6a)))) (q (q (q (w 0x17341ab82b50e3e 0x61c1e7835108ca 0x37f204ac63b08ea 0x2ad453385d30a5e) (w 0x1df403a8b27145e 0x1d4c34586b90e1a 0x2fa438c80e10f1a 0x1914688842f130a)) (q (w 0x61c1ec83cf07a6 0x77c3c18193003a 0xba46d780950e3a 0xf3c1e987ef05fa) (w 0x77c3c1818707b2 0x77e2c880950e3a 0xde46248a8d0ea5 0x2bec50d854d0e9e))) (q (q (w 0xd5c2e6861503be 0x1914688835506a2 0x1c7400e898517d2 0xf641e983cf012a) (w 0x764788505030e 0x15242a081cf0af5 0x77e2748cae812b 0x11f215ac4e5195d)) (q (w 0x184474243478bd6 0x11ce4138a1a88cb 0xa545a280591651 0x34c071874088eb) (w 0x44408a87408a0b 0x14345298b628a33 0x66c33c80788af7 0x2d9203cc0050002))))) (q (q (q (q (w 0xbdc2f1c6231322 0x25cc55c83d68cf3 0x25cc6d2471993be 0x17a430f471f93be) (w 0x2dbc6f28d508e67 0x1d060c98e348e6b 0x35c23a7c5931195 0x7b23a9c06b00ca)) (q (w 0xdd44b04789952a 0x12c427f478b89ae 0x399a41dc427104f 0xe545a348cb80ea) (w 0xd9c67a8c7891bb 0x23d601b81b10aca 0x2a824b0cb651505 0xbc470649858512))) (q (q (w 0x283e38f87469317 0x28960828dff1449 0x792517c5a50a45 0x9a46294a6784d2) (w 0x6f41bc8a089543 0x2ae613483389413 0x216a56bc4d90a6d 0x108455b4adf8a1a)) (q (w 0x386c0994afb89ae 0xa8c2f68b1a968f 0x1d7c3ad8a6b0f3a 0x36725afc59118fa) (w 0x12325b1c5910f42 0x1d45f64b6f99c6 0x2fa67028c32971b 0x2a5603a8a951569)))) (q (q (q (w 0x2fb626584c10021 0xaaa1cac39515ed 0xba440f4af785fa 0xbfc2cc8622980b) (w 0xf7e1ef8360983b 0x33ba56fc19315bd 0x14445ae4c2989ca 0x30c64b98ed096bb)) (q (w 0x143442381bd13d9 0x87c10e82aa93db 0xdc0668352843f 0x18ec32289249893) (w 0x318e1448a3c98a7 0x178a671c4f318a5 0xf542674ce791b2 0x159466f4cfb879a))) (q (q (w 0x2f841c4801099bf 0x104c1f98a3297c3 0x12d44dc4d03893e 0x222c6dd8ca89a2b) (w 0x30866108a489ab7 0x35b608b81130f05 0x364a35ac6b50571 0x18ec44f4d718092)) (q (w 0x363e22a8c509b17 0x37a26ccc74d0eb9 0x3c26cdc431151e 0x2e543e04d9f8016) (w 0x36963c3869310ce 0x13da6d7c43509f5 0x10d460b4a219442 0x120c5e84a5b94b6)))))) (q (q (q (q (q (w 0x191c44e4483832a 0x305e13085dc97a3 0x33424484a50c05 0x3632252c45b0192) (w 0x36ce1b78d8d8b4a 0x122a6dfca3109fd 0x1e0c07883991ada 0x375e77784889b93)) (q (w 0x334e61b8cd30739 0x3796035806514b1 0x22426f3c4c11465 0x37b644e8deb8c8a) (w 0x186c1b0859707d1 0x14343b786ff176e 0x1d4c334865d0bd2 0x198c1d3806500d6))) (q (q (w 0x1d24508874712e6 0x13fc3a2896910aa 0x273a1f4c895117a 0x16446c9476f92a6) (w 0x226c5dbc89312a7 0x362c20f85e50aca 0x37c65e88887113a 0x35126f9c6431139)) (q (w 0x16e42db83291896 0x364c19f82f505ce 0x226c1348b6519b2 0x1e0444b88891be6) (w 0x25a44e488670e96 0x13fc3a886fb0e8a 0x37b46c5841f0952 0x37fe44e8bd1110e)))) (q (q (q (w 0x226c5db8b251139 0x219c6ff88951be6 0x13fc3a587811392 0x362c6f6841f0952) (w 0x2ede5e88887113a 0x13fc3a886931d71 0x22346f6841f0952 0x219c64d83e89bff)) (q (w 0x22245db888d1bfe 0x362c6f684a9083e 0xfa65e88887113a 0x362c30a80e119f5) (w 0xfa43e08ded09e6 0x24c4744bb7913a 0x1e743c08df08127 0x18144e4862310ce))) (q (q (w 0x224c2c8809311b2 0x226c2288453160a 0x37b427983f30952 0x22745e888871b16) (w 0x24c2f286048127 0x22141f487c1176e 0xfcc6f34093913a 0x15945a0889287d3)) (q (w 0x22244e4860510ce 0xfa446c8d8b112e 0xfcc321889b08a2 0x22746c58ded09e6) (w 0x202a1f4cbd1110e 0x3843e044519cf6 0x24c5e8888708a2 0x37b427983e919f6))))) (q (q (q (q (w 0x24e44e8d8b0c2a 0xfa61f98bfb1959 0xfa2228c4111959 0x340c049888f0c86) (w 0xfa66f684f3113a 0xfa424383b10c09 0x223c2288a330942 0x340c1f9889d0126)) (q (w 0xf542728cea8127 0xfa6630880a8763 0x14c2250cd8b1139 0xafc24745e59ad6) (w 0x2f8424642bf8c02 0x2ede04183ba91d3 0x2372046c08d189d 0x10c1c348dd8a96))) (q (q (w 0x122a1c3c3a7075e 0x46c16343af8732 0xe442454bfb853a 0x24c2364c4f88b6) (w 0x32bc77783630776 0x22341c88c4f009a 0x134450b4c4f88b6 0x340e245848906e6)) (q (w 0x35b26f3ced90ef9 0x13544e74d6d81ca 0x37fe30589ce9be3 0x224c66c8c9710cd) (w 0x4fc09e85911ad6 0x1e040a88623183a 0x1d1c3a5869f12e6 0x226c21784fb0ea2)))) (q (q (q (w 0xbdc44a8c4f1be6 0x38406a8dc906a6 0x375c1ee80e51372 0x122c41688891016) (w 0x34546b68a0309a2 0x362c322889108b6 0x35b65e88887113a 0xd4a2d8c0eb0b61)) (q (w 0x32b46598a030192 0x375e34881349b93 0x129a6cfc0131b3d 0x16c201cc46d0072) (w 0x10244e744a7989e 0x59454e84fd047e 0x1a4c350896d0ea2 0x4bc17a82e70d12))) (q (q (w 0x22746c584ab173a 0xf7426888971112 0x3f427588911dde 0x221418f8d6d0f82) (w 0x5965e888871016 0x38e43f384b5113d 0x8fe2758891094e 0x29740f185390b19)) (q (w 0x1c443a88bbf0a3a 0x1a2c34786930eae 0x9dc06f41e38a1a 0x1ea403a80c110ce) (w 0x78c4168de9026a 0xdcc02b8051112a 0xfc463d8893075e 0x16c41ac836d1db6))))))) (q (q (q (q (q (q (w 0x225c4448c8f08da 0x3bbc0b283dd105a 0x116c6b687c10952 0x12d43f384ab047e) (w 0x3572060c4eb1122 0x2f3419f83410642 0x30606084a081bf 0x59622d8c8f1b91)) (q (w 0x30641684a90182 0x1c6a0f1c4211869 0x396c44d423f9bca 0x3cc32288910c86) (w 0x35b43e0889d1406 0x2f22204c88d0182 0x1df4253c75712e6 0x175229cc5910ba6))) (q (q (w 0x3b6c5e9458d9bce 0x8a412346a186d2 0xed4115422985ae 0x34ca115cc9f0916) (w 0x9a466c81eb0b6a 0x91e65e83fe83d7 0x340216bc02506bd 0x25a423f84790bde)) (q (w 0x105c52b45ef8ec2 0x3ec6f0489f8736 0x3ec52c4a5781ea 0xc6c34240fb81ea) (w 0x27943bc4a5d8642 0x5a5e4c18710ba 0x180c22e836f145e 0xe6c02d82cb05b6)))) (q (q (q (w 0x169c10c82950a7e 0x17045e485110b86 0x149c554835085b7 0x169e2ef85228a7f) (w 0x15140ea853f0076 0x2f2406d851105b6 0xd4c0d5853e85b7 0x14442a1854103aa)) (q (w 0x1cea2e0cbc901b6 0x14fc0d585c3803a 0x6a423485268e77 0xb2c31989e30c06) (w 0x1cec0ea854500b6 0x2f2406d82950a22 0xd9c2d344698b82 0x14442e0846905b6))) (q (q (w 0x148c2ef854085b7 0x1cec0d5803b06a6 0xee28880db0a7e 0x217442285df0a85) (w 0x144401d8185030e 0xec1cc8d788077 0x217201dc51105b6 0x2ab45b24185830e)) (q (w 0x2c2409082c6830f 0x378c6ef4121852a 0x4820d5c29501c6 0x61429e81ab01b6) (w 0x274a090c03b0a96 0x152c0c281210732 0x132431341218076 0xb6e0d485ac8357))))) (q (q (q (q (w 0x61414a89e30585 0x61407783cf03aa 0xb6c06d803b0a96 0x29b216dc51106da) (w 0x5a234c32b14ea 0xa54232c5c508ca 0x14440ea854905b6 0x45459a41218242)) (q (w 0x48407785c285b7 0xee06d803b0a96 0x48608c8b950fb1 0x35e06b80e90b85) (w 0x367a074c36f0a45 0x14f6300846d0996 0xdbc0748cb916b9 0xf4a29fc54d0a22))) (q (q (w 0x172a2a5c0d501ca 0x36c76045a78536 0x99e1338adc8b5b 0x188c11c83e3139d) (w 0x321c5d883410676 0x2ef45938a588b83 0x13f425589be8b8b 0xae22e5cc8909f2)) (q (w 0x2bf20e3c2b7038e 0x18ce0bc811b11ce 0x181c2f48cab0c71 0x239e2858b1c90bb) (w 0x26fe25e84c30f4d 0x612415c82b0309 0x27940c24a2f9c52 0x29b62a88e2e93cb)))) (q (q (q (w 0x1462112c22507dd 0x60c62443ef8232 0x146607685b08307 0x389a2d6c0e70b59) (w 0x118415a45b18ad2 0x11861968468856b 0x74a234c57f0b41 0x104c22841d3822a)) (q (w 0x16862d88b8488a3 0x23522d8c37515f5 0xbdc51b48d5869a 0x8161028258946f) (w 0x3a8212cc0750ea5 0x814131475393be 0x98e5cf8edc840b 0x17021a6c34d1c95))) (q (q (w 0x15fc5c845c1973e 0x2bee1b28d8c955b 0xf2a584c2f51859 0x41443e82931afa) (w 0x81c61d810301f2 0x21f41e5857f0b0a 0xa4e00885c2840f 0x1d0a58ec20b1671)) (q (w 0x1e1a98355000e 0x1d0e30484930c3d 0x2cba593c21d0a35 0xa92597c0130236) (w 0x45c3bb4b3985fa 0x13ac6574b858226 0x102c11e8d969723 0x322c69882b908f6)))))) (q (q (q (q (q (w 0x414144896d12d2 0x11a623485d2973f 0xb2a5e4cde50d8d 0xc1c64c4c2d823a) (w 0x312613d8df4860f 0xeaa5f2cbe5147d 0xeae75183ad07be 0x31e21efc0ff1049)) (q (w 0x30ca643c45d097a 0x2f7c604439b8736 0x302656b882497bf 0x322e1b28db10a45) (w 0x253264ccd251d59 0x3252655c92519c6 0x45c67b4c9586e6 0x32f614a82c69973))) (q (q (w 0x24fa4acc07512b1 0x146444d88d904d2 0x23664ac8c4f0c86 0x30444e8a0309a2) (w 0x3a9409a4c4f81e6 0x16741864cf7825e 0x209a186c25f05ea 0x135c26983cb16b2)) (q (w 0x313c54c482790b2 0x1be43a68827111e 0x226a42cc8971112 0x398c1d64c4f9be6) (w 0x1dcc3ba86c51bca 0x9b456e45bb8b76 0x27fe0b789fe8eeb 0x17743c2874d07d1)))) (q (q (q (w 0x16444cd888d085e 0x30444782690942 0x340607f818687d3 0x227444a83e91bd5) (w 0x34ce322889c87d3 0x156428c8393185d 0x10bc21a888d0f52 0x339c53c889d083e)) (q (w 0x16441f48d331122 0xfa644a82690942 0x4d467b870505ad 0xfa45e888868ab3) (w 0x1f9c25a8ce687d3 0x221c250859101c2 0x2274322889117a2 0x3a9c103812e985f))) (q (q (w 0x65444784550d26 0x30423687870ef6 0xf9c6b58d4d162a 0xb9c13483e90952) (w 0x30bc3e08b4105ea 0x164442888971112 0x1c0c02441958942 0x14ca024cd4b0d96)) (q (w 0x122103c5b90372 0x364c6a6818f0b72 0x1d5c4b9877b18fa 0x9a42c887630ec2) (w 0x2c5620584fa8093 0x339e2c8885116b1 0x10ac5a082f51ad5 0x352e2c88d4b10a2))))) (q (q (q (q (w 0x10bc0ee8da51b25 0x65458a83829abb 0x1b343838ce7104e 0x1d9410381bf0d96) (w 0x2d0417a82e7131e 0x1d343be897306b2 0x120c2c680490f0a 0x225c44485910a1a)) (q (w 0x1f041348d4d07d2 0x2f4444384a1185e 0x35aa024cd331122 0x16444288ac90962) (w 0x1e046b88bbe832b 0x16443cd879d0eb2 0x18e21c1c6cb0e06 0x654303861713e2))) (q (q (w 0xcfc18b83831a96 0x16d42dc86cd10b2 0x2d0417382f50092 0x222444b8d331122) (w 0x30bc3e082690906 0x221c2c883e90a1a 0x37b2024c4a117a2 0x30bc25085911aba)) (q (w 0x1265e888870092 0x224a0cac3751795 0xe0e44d85650092 0x22341f4cdf30c0a) (w 0xb9c1478ba08907 0x41412d8a9a8943 0x185e0828a988b1b 0x24443668a31104d)))) (q (q (q (w 0x22142c681050942 0x22246c58bd1110e 0x16364428617112e 0xada30bc105123d) (w 0x1d964b689691556 0x1bec4b986a904c5 0x1d1c17a819b04b6 0x217c5ab8a790ea2)) (q (w 0x226c2178a3f0b22 0x224c4e4888d184a 0x362c3228891192e 0x7740608bd1110e) (w 0x105c3194263803e 0x5e43c18afd1a2e 0x170c08e8c4282f3 0x5e4300829d184a))) (q (q (w 0x1f020bcc9c904c6 0x17b46b686e71772 0x13dc187880b0ea2 0x3045e8888709a2) (w 0x16443228891085e 0x226c4498dc91b16 0x20b4302856d0ace 0x22144e4888d04c6)) (q (w 0x23643e0417982f2 0x362c32288911ada 0x219c0608bd1110e 0x219a060c4d102f2) (w 0xe0a0bcc17907d2 0x30420442638ad6 0x29f444d40c182f2 0x1d432288910c86)))))))) (q (q (q (q (q (q (q (w 0x22441d1872482f3 0x190c44d43838c8a 0x5e61c1817887d3 0x22521c1c5c51a49) (w 0x13d444d8ea90aa6 0x25a425483ad151a 0x4d434787110d12 0x2244060888f00ea)) (q (w 0x7ac44d44098c8a 0xdcc45e83a30aa6 0x11b42fe83a10812 0x4d434787810d7a) (w 0x1d41ac81790952 0x2f4444380c1111e 0x224c02483e883d7 0x1f9c07581eb19ea))) (q (q (w 0x5e425484b508da 0x22446c581dd06b2 0x39c451941798c8a 0x1ea40498411088a) (w 0x18403783c3077e 0x23d40f8406f84c6 0xbc50541eb88da 0x2b72017c5fd19ea)) (q (w 0x4d43f386910df2 0x337c1e180510a32 0x9a444981eb0126 0x2f4444381dd0092) (w 0x1be03782631b16 0xd640bc888d07d2 0x7ae4e4886682f3 0xcdc53c41f182f2)))) (q (q (q (w 0x28fc3a389730c46 0xbd456d4263885e 0x98c25889cf04ca 0x163418c831d1a8a) (w 0x16c46408c251136 0x222444b8885020a 0x22445e888871b16 0x219c060888f0c8a)) (q (w 0x98e0f8888d02f2 0x14342178ac51d91 0x309444a88931136 0x98c64d82b1192e) (w 0x5e443381f1111a 0x2244060888f1112 0x22f410941798c8a 0x325c64d8893112a))) (q (q (w 0x5e4060888f1b16 0x1914448842f0742 0x1c5430c8cfc83e3 0x369413487fd1b26) (w 0x4a46c581f110ce 0x10bc0bc8bd1110e 0x219a0f8c6451122 0x351c44a87fd1936)) (q (w 0x7c451f87491422 0x10bc0bc80c1111e 0x5e644d86451122 0x226c024869d00dd) (w 0x2232037c179111a 0x1bc43381791392 0x272475d406f9be6 0x15941b383c30126))))) (q (q (q (q (w 0x313a049c06f0f82 0x7ac04988930092 0xbdc2cf404980c2 0x159c44989b90127) (w 0x221c6c588670c0a 0x226c03787c117a2 0x223432288910c86 0x33fc3a841798092)) (q (w 0x26e417b84b509fe 0x1914448842f1b16 0x1244468bd1110e 0x1f04321889b02f2) (w 0x12d46ed404980de 0x36d45bf417985ee 0x7c650485f10be6 0x7ae446848303d5))) (q (q (w 0x1be03789b90f81 0x1bc25a80490cc5 0x12632288911b16 0x84e3a385eb12ed) (w 0x224c59288bd0091 0x190c44d842f0126 0x2f444438d8b0742 0x30444786451122)) (q (w 0x285a024c1eb00de 0x2662037c42106ea 0x1d12060c4d308ae 0x3fc56b41eb84b2) (w 0x864523866c84b3 0xcde306865a84c7 0x12d417b85c109fd 0xfa62cc8c168747)))) (q (q (q (w 0x2272204c1011695 0x106c2c340498092 0xf6e1ed8be08837 0x298a241ca750091) (w 0x77c00b451987ce 0x136446541df856a 0x161e18f8c62856b 0x16364e7825b17c5)) (q (w 0x2dca052c0a5017d 0xebc2e145c589e2 0x198e08b83ae8c67 0x170a336c0d30b85) (w 0x1c96075869d81b2 0x350230dc6dd0c35 0x248236ec2891cde 0x5144ea47838cae))) (q (q (w 0x25220a2c61109de 0x13bc67747a98c8e 0x1f9e1c683b88f83 0x170a405c0ef0091) (w 0x20b657e8c7b01d6 0xa740bd84631439 0x32e446f8b230b86 0xa342fa417b8232)) (q (w 0x17402783ba8beb 0x47408d85c290b3 0x221622d8d0890cf 0x221e027804d0591) (w 0x46c57e8c2917c1 0x223607680489113 0x2d72447c0e70fb9 0x6b42a6851114e6)))))) (q (q (q (q (q (w 0xe645f483ae9123 0x10bc5658b529127 0x15342888c390b6a 0x15342888e40912b) (w 0x226e50784f8912f 0x225638887811129 0x292c37985ed1549 0x30ea44ec26916ca)) (q (w 0x27cc61d48bd8bda 0x237e521847e91b3 0x2d4a47ac2f110bd 0x1ac1ae8ad50e1a) (w 0x1d1c2858c1a9223 0x11b427e8c3906b2 0x59422d84d10c5e 0x25de3498a60923f))) (q (q (w 0x2e524dccdd31c6d 0x1d44f8c2430d1e 0x37f40258a689413 0x1d435c870d156a) (w 0x72386c78d0326 0x25e2505c0eb01b2 0x2fb2507c60909a6 0x22824b3c45b12ce)) (q (w 0x18ec32388b912a6 0x1e06a800692a7 0xebe22d83af01ca 0x1df42c882f71da5) (w 0x254c68687e91142 0x323c25489670c8e 0x116c1d78117000e 0x21a459288ad030a)))) (q (q (q (w 0x22d4455842f1936 0x2282003c99b114e 0x271c3e489538c8e 0x1c45480411172) (w 0x326c4348b25115a 0x2282003c99b116a 0x191c43488ad1412 0x22ac00387c3114e)) (q (w 0x2c9464d88b51336 0xbac12b89ce800f 0x29e41ad837505fe 0x2d5453e8a35141e) (w 0x164403a842f096a 0x1e322800685d7 0x34c1f78b350039 0x1b32069c29501c6))) (q (q (w 0x236415242ff85ea 0x236617885f30bd6 0x26e245ec8bd0549 0x1f243f5496784b6) (w 0x9a45f849b98fee 0x287607387d8938f 0x28ce5a28475092d 0x1ffa521c333161d)) (q (w 0xc5c5ce82f701da 0x1d441d14a479b9e 0x1a4c531c9730df2 0x240c558868b0d22) (w 0x12d442b84d71336 0x252c4668c8111d6 0x35c3ff48579242 0x252c523812510ae))))) (q (q (q (q (w 0x4a42378a33119a 0x248431d81531b9e 0x2c3a06bca1d10fe 0x266c020432d865a) (w 0x97c12a85ca943b 0x1bcc3a38bcd0682 0x13644cd89030ea6 0x191c46682f11042)) (q (w 0x24f44758921125a 0x191406b804910fe 0x326c50e894b000e 0x13444ac4a33964a) (w 0xebc50187d912b3 0x28cc48981850242 0x21fc00386db0d22 0x48632289211936))) (q (q (w 0xeba319c8670c65 0x12a409043af8232 0xa741eb8633191e 0x28cc48982870c02) (w 0x191406b804905e2 0x24b464d887f000e 0x2fcc3ec4121964a 0x1d4c03b8b1f0d16)) (q (w 0x252c178860508b6 0x24b4090887f119a 0x1244a58a331226 0x326c003864501ae) (w 0x240a03bc8cd164a 0xeba03bc0771336 0x18ca090c007030a 0x1ffc26680d9191e)))) (q (q (q (w 0x4843ec80751d16 0x1dc4cd890308b6 0x12443f892d119a 0x326c003864501ae) (w 0x1de5198913164a 0x219c319829d163d 0x1de323807681af 0x1d3427e8477030d)) (q (w 0x1be42178075151a 0xbc45b288fb1216 0x1d2c27e41218f92 0x2a34121878908ee) (w 0x241c0c9842f00ea 0x4841348931122e 0x336c03a89e68243 0x124090817d11ee))) (q (q (w 0xebe0ca8dd88243 0x22642ee8e23104d 0x1a4c4b987810ea2 0xd021ebc68b0d1e) (w 0x1d4437d8a6b12ce 0xbc4097887d104e 0x389223bc5911222 0x1e8441383411132)) (q (w 0x277c535874d0de6 0x209a4b3c2f10db6 0x24c3f24a3399ee 0x1a8406c8871148f) (w 0x614647846d0c66 0x266c43846a188b6 0x1e7c3a68a3f14e7 0x164435084a91b3a))))))) (q (q (q (q (q (q (w 0x1a8643b886b1106 0x2a9647d87c9120d 0x3cc4658b191515 0x10bc555c0751a06) (w 0x24c07687e4956b 0x1a84024899b10e2 0x191c441887710d6 0x1c64d8b250c76)) (q (w 0x2a9c62046a180ee 0x1c22d8a030916 0x2b2632387c4958b 0x1f442d680490f92) (w 0x2b2e31d87dc8b5b 0x2b1408c811d0b5a 0x1a8403b8007164a 0x2bf60a980488b5b))) (q (q (w 0x2c3e217845b1555 0x2c3c45f863b1549 0x16b403b80ef0092 0x266c0038ac510ce) (w 0x38622d6c6a1164a 0xcb453a46a18096 0x353a196c29515f2 0x2a543c482370096)) (q (w 0x64c21780751516 0x16b632385ac846f 0x242a15ac0ff0569 0x2c9403b85ad1c76) (w 0x2dac42883ae94eb 0x1afc3ab8973149e 0x19a43598bc50d72 0xebe03a80f90206)))) (q (q (q (w 0x14b41d78ab30e19 0x10bc59286151976 0xba40c985911222 0x8da1d7c0770fde) (w 0x8de3f782e905f6 0x8dc638895d16d5 0x10bc0c9852d075e 0xad4412423780ee)) (q (w 0x4a4150817d075f 0x1c3632388c08d7f 0x29d411b842f0d7e 0xa842d681290242) (w 0x8de5928c9b00ee 0x8dc35fc647117d 0x1dc64d81290242 0x48659282a10b5a))) (q (q (w 0x191c45f80411549 0x1f2448b423791ee 0x27844d449119182 0x1f74070879312bb) (w 0x3843f549e18f92 0x29d22cfc59f14eb 0x23442cf8a7585fa 0x18ec48889e10f8a)) (q (w 0x2c9464d85ad046e 0x1fda2cfc12100ee 0x24c40bc89e181c2 0x231448582690082) (w 0x8dc217859f0fa2 0x2c9464d85ad0242 0x13644d4412180ee 0x266c3238120846f))))) (q (q (q (q (w 0x167e50e88728243 0x24c552c0e10fc9 0xf5a562c64710d6 0x16444b384771a7a) (w 0x191c43543d7885e 0x21c456287bf07ae 0x21cc436887b1336 0x1dc2d6859f1106)) (q (w 0x326c592812110ee 0x1f9452183028243 0xcb4441886b0126 0x19b4438804115f2) (w 0xa540c2899b05b6 0x10bc539430390ee 0xc0c3df88091b6e 0x10bc0bc430390e6))) (q (q (w 0x23ec3fb832d84d2 0x12d433c43d7918a 0x11dc50487f088ef 0x24c3db459f8b22) (w 0x28262cf87cb12cf 0x22fc46482eb0fd5 0xf5c50487c51176 0x266c07680e705d7)) (q (w 0xeba1ebc3030c8e 0x223c4cd8907085e 0xebe31d830307ae 0xebc0a980d30f99) (w 0x16b409080490606 0x1dc0038c9b164a 0x1d5c4b98baa81a7 0x38c33641218b22)))) (q (q (q (w 0x1fd216dc29505b6 0x1ae409082f701da 0x2fc2181c2691aca 0xc0c0c58a6505c2) (w 0x9a448c82db0f9e 0x191c4618e5710ea 0xb6c50e892485b7 0x3bc06b42db9212)) (q (w 0x35e16d845b0c0a 0x1f2416dc6471185 0x12443a8c530607 0x1c03b891901ae) (w 0x34c3228b251936 0x1de17789fa800f 0x1a069c5fd135d 0x2fb4647400797fa))) (q (q (w 0xa240c9885a81af 0xf5e16889ce875f 0xd122d6c4d31cd1 0xd162c8875712e6) (w 0x19b61a28747147d 0x61e17b8075030d 0x25a438887351bb1 0x1a24347835b12da)) (q (w 0x16c464081331752 0x1cd608282b11146 0x71a0edc1db18dd 0x1b44359812f12de) (w 0x16c414482b11146 0x32fa0e3c065020a 0x1be45d6485b85e2 0xbd4345869112e6)))))) (q (q (q (q (q (w 0x128618c84a092df 0x43e087837b08fd 0x282625586091441 0xefc2a38e6d0781) (w 0x28861788586943b 0x170a16fc2df1165 0x3843fa48b3822e 0x21d43f782fd1487)) (q (w 0x2b16073804894e7 0x195c3e7891914e6 0x18142a9854d0f06 0x1bca3c1cc531936) (w 0x16441ac8b65094e 0x18742f68e5e94e7 0x1bc4379896d12e6 0x1f343ec859116ca))) (q (q (w 0x1edc17b8a7318ee 0x1f24024800701da 0x1efc32a87d90fa2 0x19e43db4a739936) (w 0x1efc53984a9098e 0x1f643e885911936 0x19443ee8b250caa 0x19463c187cf0f8a)) (q (w 0x2464539c7c91589 0x2ff44908c53164a 0x1e0c32888c310ea 0x22cc58946519936) (w 0xbc41448ef28f07 0x194632286509167 0x323c06a866306a1 0x301257cc45b18ee)))) (q (q (q (w 0xa8c15888a305f6 0x21ac53a87ee9633 0x326c59288c5158a 0x2c4a53ac8cd1342) (w 0x225c3c1c7830226 0x2ff453a4b138c5e 0x14fa53acac90c8e 0x2cc1e8c46507a2)) (q (w 0x12d474d4465841e 0x1f2c11b87b88a7f 0x1f443e4888c846f 0x2c7e64d87bf14ea) (w 0x2cd63ea8c1f0f6d 0x326c3df87d1163e 0xac4451865114ea 0x1f6258fcb25000e))) (q (q (w 0x188a58fcb1f0c86 0x2ff44964b418f42 0x266c47d8311085e 0x19440038b251036) (w 0x2c944854b4594ea 0xdf42ee4b45968a 0xcfc37b87811336 0x21cc5a282690b22)) (q (w 0x29d4003831f1936 0x2ff4489437d8ca2 0x30ea1bec81706fa 0xc7c4034a299452) (w 0xac44108b37100f 0x1f246658808966f 0x2cde14482f1166e 0x2b12188c42f0621))))) (q (q (q (q (w 0x2c7c53a8c9b166e 0x2ff4003837d168a 0x16d4687881486fb 0x1bdc6368ccf0f02) (w 0xbc43e48b651036 0xdf432880070562 0x29d464d880904d2 0x2cd258fc821158a)) (q (w 0x2c7c3dc4b3581da 0x1c5108048963f 0x14fa59bca75163e 0xcd403684a915f2) (w 0x14fe3288a7506fa 0x364a57cc0e7166d 0x8325a2c59119ce 0x225c44986290532))) (q (q (w 0x1f44288854d18da 0x2ec441b86cd168a 0x1bdc0db89730f02 0x116c19f8ad30de6) (w 0x2be43ea87bf04d2 0xdf464d82b11146 0x194453a8007063e 0xa6658f8b370a7e)) (q (w 0x1c15880d313b5 0x39c59a87be81a7 0x29d400382b11146 0x14fe64d8b370ca2) (w 0x1f2c63685b51541 0x14fc57c87bf0fa2 0x326c14c80f301a6 0x2c7c003831f06fa)))) (q (q (q (w 0x31b2069c65114ea 0x29d419a806d1626 0x1b61be80d30fb2 0x1b44968a3b1589) (w 0xc7c06987d910fe 0x29d40038c9b163e 0x2c94540406d97fa 0xc4441240d380da)) (q (w 0x145c07088028533 0x1241448bfd1296 0x1b4069888301ce 0x18ec0038c9b14ea) (w 0x39e08f8c9e81a7 0x1b603680d31595 0x3ac2069c1051679 0xdf622084391a0a))) (q (q (w 0x19e229fc0111d29 0x368c44146518b22 0x24f423b87fa9127 0x114a4edc57f128a) (w 0xee41df83f300fe 0x13402c8a1c9477 0x177c422815280b3 0x154c3bc854308de)) (q (w 0xd5c2e18353154e 0x326c03687770e3a 0x30ca2efc0db01de 0x3bc1ab85c30aa6) (w 0x326c00382b10bbe 0xbac46840ef81b6 0x177e43588c1119a 0x1a4c03a878b14c5))))))))) (q (q (q (q (q (q (q (q (w 0x240c3ff868b0d22 0x54c1758c81025e 0xbae09482b11146 0x21c443b8a4710fd) (w 0x1d412142eb85d6 0x24c44a589070d1e 0x54c08282eb025e 0x1f9404988828487)) (q (w 0xbae438887710fe 0x90e09485df0486 0x90e12180411dd9 0x32b465a862f0a91) (w 0x191c12145df88b6 0x154c64d806d000e 0x61c16d42438a9a 0x24843fa810518a6))) (q (q (w 0x90c43a88f91212 0x326c2a9806d000e 0x3bc2ef80ed0487 0x1ec418f8d5a8bbf) (w 0x248440c8c531186 0x1de643a88f91232 0x54c175c2eb10d5 0x18ec0ba80bd0ef2)) (q (w 0x122c02680530c8e 0x4a4003824308de 0x3b42a98c9b00da 0x11b41b883f907e2) (w 0x3bc00585df0bfa 0x90a0bac6050a9a 0x3b407781750732 0xe642a340ef8c0a)))) (q (q (q (w 0x90e1348adc82eb 0x3ba1b8c89310d5 0x3be4cd80490c8a 0x314a149c0170525) (w 0x24643fa88c30ca2 0x54c0828be48bbf 0x2c94003806d0bbe 0x54c08288568bbf)) (q (w 0x1c2ef89210ffe 0x191c32284a900da 0x18142a98b2501de 0x21d2077c63b0092) (w 0x326c31d80ef05d6 0x2c944cd86470c8a 0x241a077c6050aa6 0x240c0a9859f0082))) (q (q (w 0x23e445f88fb10e2 0x2c94302855301de 0x191c3228c9b00da 0x12407680491336) (w 0x3be00d82928083 0x54e130818f1ac9 0x54e0a98a1f182d 0x134c2558609061d)) (q (w 0xd5c0e881748527 0x14fa0bac55b1872 0x12b463f42eb802e 0x24c485430f89a6) (w 0x245c3f988c11226 0x167e24f80ee8a7f 0x14440058a6d0735 0x4d4542884a8bbf))))) (q (q (q (q (w 0x1324077477980d6 0x134450144c9897e 0x110622080ee8f17 0xae2422c0691d0d) (w 0xa243738a6b1632 0x1a5416989f490af 0x3dc08080210012 0x4bc409815101fa)) (q (w 0x1b6c3488671026a 0x228c59c82fd096a 0x10400382890562 0xdbc601400980da) (w 0x59461e84bd0986 0x6144cd8cad1406 0xe5622d83950caa 0x191c40c894f1185))) (q (q (w 0x2ce44ef86f305fa 0x1c020828918a6 0x2448b46958c8a 0x832449c6950c76) (w 0x26546598a03019e 0x225c63686290c5e 0x220a067c45b0a22 0x2aac441420d9936)) (q (w 0x116c036842f1936 0x18ec004899b120e 0x18a45fe894a8c53 0x18ec34a88930012) (w 0x5d606c81748013 0x3400580e701ad 0x1b409480070562 0x18bc0ba400d88b6)))) (q (q (q (w 0x3724551888301af 0x1c02082891262 0x18ec4cd890710ca 0x252a073c00d00da) (w 0x18ec0738bfd019e 0x21aa067c63b1006 0x23146e48aa301ae 0x20d400380410512)) (q (w 0x1b44cd88bf001a 0x28a2006c7eb164a 0x1b64535875b0f42 0x208206bc2f10546) (w 0x156c40440e797fa 0x23d425487ef123e 0x20ac02082f10b22 0x206c470842f0a5a))) (q (q (w 0x1c158831f01ce 0x2c9451e80cf1336 0x1c144800d05e2 0x260208009019e) (w 0x3f4006c0751d0d 0x255c63240cf8512 0x191c00440e782fe 0x5d627583948013)) (q (w 0x230c17889bb1031 0x314c003828902ea 0x2600486470082 0x1040698807102d) (w 0x18ec48b806d000e 0x26004870d0012 0x34e30e89f3197d 0x2a2c344804b0dbd)))))) (q (q (q (q (q (w 0x5d608080650266 0x1cd2151cde50265 0x32041448779038e 0x326c43d41c7820a) (w 0x12c41ad866c872b 0x14b41ca81c68c3b 0x10bc0048041000e 0x35f20e3c06d0c3a)) (q (w 0xba4344881f08e2 0x2ac446587411516 0x1d43f78153152a 0xac4451842f038e) (w 0x243bc8591020a 0x1b402080070512 0x207c765868a82a7 0x1d0409982fb05d2))) (q (q (w 0x1d40c987ef152a 0x1de408282b11146 0x191c46441c78512 0x34c02082f1072b) (w 0x11c602080070b0a 0xd6c2f58609173d 0x25cc25386251636 0x228c345868913be)) (q (w 0x41409785910562 0xae411e892a8c3b 0x25c4097868912da 0xb7a002c289000a) (w 0x5d41a38b690846 0x20cc651837b1b52 0x34c415c834d047a 0x1d5c4b9896d12d2)))) (q (q (q (w 0xac4451868b0d12 0xa243bc8591020a 0xba4002812f038e 0x71c238861d05f6) (w 0x24082852d02a6 0x1644020800700da 0x1a44258855882a7 0x1b84372851f16a2)) (q (w 0x207c42b82b90ebe 0xac445188450e82 0x5d60c981050512 0xba40ba865711f1) (w 0x1f243f788bf05f6 0x54c47f8c9b10e2 0x1b400380410b22 0xf420a9c0091336))) (q (q (w 0x83c0598af10832 0xa8431d800b1122 0x15343d780130082 0x1444004846f1336) (w 0x23ea0bac0070562 0x71e0a9899b164a 0x1b94107c691025d 0x5d40da8e7685bf)) (q (w 0xa2464d887718da 0x173400381050082 0xd36036800902a6 0x1164333815d0281) (w 0x26140c8800311aa 0x25a436386cb0d2e 0x25b415c81b71a62 0x39f2001c289020a))))) (q (q (q (q (w 0x3294494800305d2 0x1a2c34489df1672 0x71c1a680750266 0x24082828902a6) (w 0x506020800700da 0xe6c448801308c9 0x1b8a0a9ce210bbe 0x5d40da82b9112a)) (q (w 0x10414481dd00ea 0x1b42e68007020a 0x31b4004899b120e 0x83431d814118a6) (w 0x220a0bac63b0282 0x5d44988c9b001a 0x1041448141120e 0x24082899b0c76))) (q (q (w 0x21fa006c00700da 0x50600685530ab6 0xa2459c8ca50005 0x5d606788208007) (w 0x154c2a68141125a 0x1b400680070082 0x326c0ba887e8283 0x3403680070082)) (q (w 0x14440a98c6c80db 0xa84158806d125a 0x34237899b0c76 0x326c00380410282) (w 0x240a003cbfd0012 0x266c006800717fa 0x17741f08d6a800f 0x14345f740098baa)))) (q (q (q (w 0x1060de8a66801b 0xe2036c3691ba9 0x251a01cc60f097e 0xaba0a0c5910b2e) (w 0x31da0a9c1a90612 0xe445db417586de 0x116c236886f07e6 0x31cc3df41a986c6)) (q (w 0x191c44041c79386 0xc2652a8048841b 0x33921a6c06b0261 0x1d0c2e0439b8712) (w 0xf861bc85ee87a3 0x17d2232c3671d75 0x210c38e44718c16 0x347a28fc45b1a42))) (q (q (w 0xd8c28f846d009a 0x116c5c18b6d15fe 0x1914440451f986e 0xdc4178888c8a9b) (w 0x2e721b8c86b0c2a 0xdc4435831f01fa 0x277c65f4553841a 0xcec3df86f31386)) (q (w 0x21ac18f83710aa6 0x327c5b64553841a 0x8433b45598f82 0x4bc09a80c5007e) (w 0x1a4c34f881302a2 0x21c46b98aba8ab7 0x1f940d484d1096a 0x270c43780e11966))))))) (q (q (q (q (q (q (w 0x191c1b8864310fe 0x96c3cc41a99106 0x1bec5358341043e 0x28543a8806b00ca) (w 0x33ac21784d109fa 0x1c43d886d10e2 0x27d210fc64710d6 0x273c37686091382)) (q (w 0xb4412d820915da 0x109441b8cdd0682 0x7c6e484d109f6 0x96c365867d0146) (w 0x33740c4834105a2 0x204c0a8866f0de6 0x20dc3f286710e9a 0x31dc25484cb1576))) (q (q (w 0x21ec436821f06c6 0xdc41ee83cd1052 0x2022104c64710d6 0xc5c0928869129e) (w 0x87e323886b0676 0x28fc43883910a3d 0x12d410f86f90e9a 0x1240768c670fca)) (q (w 0xdc40d487bf0412 0x191c441864310fe 0x1bd43468e3c8353 0x135c600420990e6) (w 0x1a4c4b789cf0ea2 0x41418c81c7061e 0xc5c11c812510d2 0x12d4104833b0682)))) (q (q (q (w 0x3b463387bf0fca 0x21ec43683711386 0x124439864710d6 0x82642a823e838f) (w 0x6a41ee81c71105 0x30625580c0843f 0x296211fcde50269 0x40c07c8d250042)) (q (w 0x4bc09a8c011026 0x2aec34587470ce2 0x1dba28fc4b50cde 0xd042f9828b0472) (w 0xa9472984ab19ba 0x277c33789690df2 0xbc434586890d22 0x21ec4368e3d0bbf))) (q (q (w 0x21ac1ee800710f2 0x8841eb45ef8c8e 0x54411c84d309ae 0xcec1a08c011026) (w 0x2aec37987470ce2 0x88617884b50cde 0xf7443d886d154a 0x17bc3df864710d6)) (q (w 0x6a4441821f10e6 0x13fc1f281548353 0x19bc55d87470ce2 0x3843f284b50442) (w 0x21ec43689c306e2 0x87e323886b1106 0x45c64f84ef16d9 0x21cc22d886f195e))))) (q (q (q (q (w 0x3b3210fc1a9043e 0x544132832102ba 0x21fc66e8bcd0682 0x190c37987470ce2) (w 0x12a4248866f1576 0x3ac64787e5099e 0x474633871d0092 0x13cc43d886d0192)) (q (w 0x191c1b8845b10d6 0x6a4404855310d2 0x6a422d85591106 0x8864ad80488353) (w 0x2e744348e7f062e 0x21ac07f855309b2 0xf5e323837110e6 0x3a64216855b0f41))) (q (q (w 0xf1c37987470746 0xe8e25a851f0cde 0x71a1e3c3d71011 0xe8c0aa84ff07ca) (w 0x21ac43d886d096a 0x1a64323837110e6 0xe8e34987510d16 0x1a2c2ef84b10cdd)) (q (w 0xf141d187e487af 0xf5c02481c701da 0x1c43c887b10da 0x191c1b8887310d6) (w 0x4bc07983c681db 0x87c3df81a901da 0x165c51a40ed9106 0x13bc66941a98856)))) (q (q (q (w 0x177c09a41c787aa 0x394c70a82a4843f 0xdc619d83410472 0xe8e30484ab1481) (w 0x25cc3a88ba30c45 0x2b6c097868b0d26 0x28142f68a3c878f 0x8433443e585de)) (q (w 0x4d40aa810101ee 0x1a4c34f8e9f025e 0x56c19440218df6 0xcec097825b05a2) (w 0x1bec41b802115ba 0xbdc34f81510d26 0x4060cf80488043 0x122059c2a10165))) (q (q (w 0xa84078419f855e 0x36e06d804881e3 0x122071c0e30091 0xab40244295852a) (w 0xa5e14b8048855b 0x6b20d2c1a50091 0xa840d841ad8542 0x6ce15081b28363)) (q (w 0x122157ca650091 0x2cec0244305860a 0x10b65c380488653 0x33d2092c1250091) (w 0x274c02445538542 0xc0618080488ab3 0x1222adcdad0091 0xa840be436b86d6)))))) (q (q (q (q (q (w 0x177e598804882fb 0x3a422f7c2a11925 0x2f6402445f58542 0x18761508e008c1f) (w 0x12223ac4750091 0xec02446299082 0x118623080488077 0x14f2317c2a11559)) (q (w 0x1cec024453d8542 0x91e15082468ccf 0x122336c2a11b3d 0xa840174677997a) (w 0x1a564478048805f 0x122282c5050091 0xa84232404982a6 0x130426580ee82a7))) (q (q (w 0x119603a857c8543 0x23c219bc3370c71 0x349a371c07f1856 0x1bcc0c446ed8b6a) (w 0x184c14b86028e3b 0x2d9433786f2852f 0x10e621c84408c27 0x199a220c9b71539)) (q (w 0x14442a783b90726 0x1442ac473581b6 0x23c239dc3b90786 0x25323a0c0db1016) (w 0x22041348add0c7e 0x32465782ce8edf 0x1e44275845b1aae 0x233c3b78948859f)))) (q (q (q (w 0xbfe17382fe8edf 0x1e445c880c911e1 0x1e74428477988b6 0x2efc65b875b1ad6) (w 0x1644365870305ae 0x65c5af42d78a1a 0x1644069470385f6 0x6a2069c60b05d2)) (q (w 0x1e5c48a47af8962 0x187c2548ced0f2f 0x24bc65f8a6b0f42 0x2414174860b01a6) (w 0xf9c67382d681a7 0x1c0c5df86230d9a 0x2c5429842d78b22 0x17a477284250b6e))) (q (q (w 0x24bc367861f0c46 0x23bc4a080d305ae 0xae40e08131120a 0x1d6c348874d0f42) (w 0x1b6c535896d0ec2 0xa2465f86d30db2 0x220216bc91501a7 0x2f744a481bd0ade)) (q (w 0xeec1c7893905ae 0x3f409580610786 0x1b6c4b686911046 0xa2417e8b390da6) (w 0x2bfa16bc915120a 0x1b3e1dd8531809a 0x36c40588f10722 0x33041f9894d05ae))))) (q (q (q (q (w 0x17142358915120a 0x1efe40082d7922a 0x1f9624f83f30f4d 0x11b2403c0eb1ca1) (w 0xefc1c4845b0fca 0x207e22d8b829013 0x17f4072861d0a51 0x17ac689461d88da)) (q (w 0x277c4b988bc9053 0x13ac71689149057 0x23946f2483389a2 0xc2c07989050256) (w 0x20cc6d589150f22 0x1a2c46c82651b0e 0x20ac379833b15ba 0x248c47786d30b0a))) (q (q (w 0x29ac3d08623096a 0x20ce2f682ef1672 0x20cc41ac6491291 0x1e8431184b51246) (w 0xbbc2f68b3914d6 0x5641b182809067 0xa7a0acc4eb09ce 0xd401883bb0ef2)) (q (w 0x9441cf80bf0416 0xa1433681590c72 0x100462c8905089a 0x9945b287b3139e) (w 0x19244a4876f0312 0x52409488331272 0x94c18b8763066a 0x1bcc19d8add0472)))) (q (q (q (w 0x17a42c286071056 0x23bc25b860b0c12 0x1e8431184b51246 0x17b41778b3914d6) (w 0x3641e740319046 0x2214444403581d6 0x195447841598032 0x116c29d8d550b86)) (q (w 0xf6c245415982b2 0x346c0ef811f1852 0x261c599801683bf 0x116c0ef42818722) (w 0x6a0acc88502b2 0x221406489871852 0x45c140415982b2 0x354509846d06a2))) (q (q (w 0x221422d812901ca 0x1ea4466415982b2 0x12f440f80ee83bf 0x26fa140c1590986) (w 0x5641408655103e 0xa061118b2682b3 0xd145d3802b1ac1 0xd462c8897316a2)) (q (w 0xdba1a1c3430c71 0x116c0658c9f1852 0x16942b085228197 0xbbc5d0436586ca) (w 0x69429543db8512 0x191c48a444d8ad2 0x158476183c2897b 0x181e32289148b4b)))))))) (q (q (q (q (q (q (w 0x1fcc53584b51681 0x242c2c880e1054a 0x181461285671226 0xa243038909122a) (w 0x1dbe4608ac505e2 0x1dbc3bcc63b122d 0x272447b476f922a 0x309448a47a9922a)) (q (w 0x13545e68d6a9067 0x174c0cb881709f6 0x1d643c0874d0a36 0x1e6c3ce879f0df6) (w 0x2fbc311835b0f42 0x1644178850d11ae 0x23044198913085e 0x24243d48c971216))) (q (q (w 0x2454003890d0c0e 0x20ce07087f28f53 0x181c48487a9096a 0x27423d4c9150ef2) (w 0xa54071850507de 0x191c3b788a90f52 0x1de448a43ef922a 0x16dc77388328a0b)) (q (w 0x10bc6878d930b72 0x25cc3c08b0511ee 0x2d9448586f30dee 0x242446b891105e2) (w 0x9a4003890d0c0e 0x141430a84bd1182 0x2b1448a83ef10e6 0xfbc321891287df)))) (q (q (q (w 0xc641d243ef922a 0xeec1c6854a874b 0x279406a808d06ce 0x252444e894c897b) (w 0x181e3c985059102 0x1dbe3f482fd1171 0x10723d4c1730271 0x188c3d08a6b058e)) (q (w 0xbf43d48923096a 0x181c4678801129a 0x91c070858f0b52 0x216402d8ac508ce) (w 0x153c25e82eb053e 0xf0c1dd85650ac2 0x17f430083671d5e 0x2794046845b08ba))) (q (q (w 0xfcc267441d81aa 0x181e4d68aba897b 0x1ea617e882309b2 0xbf43094833896a) (w 0x20cc4004841896a 0x54c2b2894d1246 0x12f422d83ef083e 0x35422e841d06fa)) (q (w 0xfd42d9415393ca 0x27244d281a317ee 0x11742fe83671d66 0x1c7c379437d883a) (w 0x3840a94833959e 0x1044008415386fa 0x17c4103879886fb 0xaac152818d0322))))) (q (q (q (q (w 0x210e12b8b708f33 0x211617e84b50cdd 0xbaa42bc4ad1cd5 0x26941df83f50822) (w 0x11742fe83670ad2 0x107406a89e5011a 0x154c515837c90b3 0x6aa1bec5fd077e)) (q (w 0xbac26483f50c3a 0x189a0d5c45d0bf2 0xfd62fc84670c3a 0x18e44d083171951) (w 0x9ac2ee87870df6 0x163c44089490f66 0x105421e841307ea 0xdf42b285610356))) (q (q (w 0x17e41b381530c2a 0x279420e841f011a 0x23642c80d508ba 0x54e0de810d15a5) (w 0x3ba046c08d1589 0x321c2618d051702 0x170c0418c7906ce 0x6ae04680e501aa)) (q (w 0x2aa1bec43d1701 0x3322055c3bb00ae 0x127c25e43f58a9e 0xe6c24683bb0992) (w 0xe6e04181170722 0x114c09c80bb03fd 0x33ec1f9805b00ba 0x15a42d08eaf077e)))) (q (q (q (w 0x170c0d5839b0106 0x38463c80e501aa 0x253205dc367011a 0x107649188010f52) (w 0x114c58289ff0cb5 0x6ac208805b0992 0xfcc07280d50b86 0x1072208c08d18f2)) (q (w 0x119e20f84a90992 0x210c04e82ef1339 0x1d443a5869f0f02 0x208c4a084d909f6) (w 0x100421e8cfb0f66 0x24e4400888108ce 0xefc2b289231292 0x4a40f3841f0822))) (q (q (w 0x20c1fa84a9158a 0x170c0d5839b07de 0x38463c80e501aa 0x27605d8367011a) (w 0x10d43d9816f0155 0x253442088cf083a 0x252440088810992 0xeec2b2838d1246)) (q (w 0xfbc05d809d0786 0x170c04181ab0736 0x3841b38ac501aa 0x23463c84a901ca) (w 0xee40418352813b 0x25c2f740ab8786 0xd4c4788357077e 0xd9c56280d513ca)))))) (q (q (q (q (q (w 0x2ee04e856101ca 0x2741cdc5610c09 0x104420e83ee8823 0x5c1df84bf0722) (w 0x38456280bb0106 0x31e41f9841f0952 0x1584055843b0896 0xd9c06a808d01ca)) (q (w 0x3a2041c09d13ca 0x2362678e2b0b46 0x200445b82fd1449 0x2c1416387db129a) (w 0x178476b818b03de 0x245204ec0610106 0x158404e80ab8c0a 0x2642fa80cd091a))) (q (q (w 0x127c25f802d01e2 0x112c227843b011a 0xd9c1df83b907e6 0x23204cc5610106) (w 0x15841b38cc11ce6 0x7d40d6409d99c2 0xf0c2f0852a8177 0x15841b3802d006e)) (q (w 0x3a42fa848881d3 0x4aa074c45b0106 0x5441f2841182b6 0x1b6c34d88cf0d22) (w 0x208c57b86d70c96 0x2ddc0c584a90c86 0x12f41e18061099e 0x15840ac809d093e)))) (q (q (q (w 0x200449182fd06ce 0x3a41cd87db129a 0x2760418159013a 0x3a61e68afb053d) (w 0x179c3d0858f1b39 0x6b457b81f514d6 0x106432c8227119e 0xa7c1d9802d19f6)) (q (w 0x12a42b083671baa 0x62c400809d0132 0x60c64641f5929a 0x26fc046845d0946) (w 0x3a42b081f50716 0x179a074c09d0132 0x10646ea82270176 0x20e40be8bf7006e))) (q (q (w 0xd9c0748e730b46 0x245404180990ac2 0x192467d40bb813a 0x2ec7238d85053e) (w 0x2ee04e809906ce 0xa7c322864f19f5 0x26404e80bb000e 0x3c204cc0830cda)) (q (w 0x11b42fe845f1c82 0x158404183670132 0x21466280168133 0x11742a9835506ca) (w 0x11b407580d90bfa 0x2642b0836713ca 0x5c21d87e6813b 0x3a62f085228177))))) (q (q (q (w 0x3641a983570772 0x132c26080bb13ca 0xd9c2b08099013a 0x60c01685a48307) (w 0xd9c04c809d0982 0x23204ec88d0133 0xd541dc846d0896 0x27941a983cf07a6)) (q (w 0xd9c04c80db0ac2 0x110c75e408d813a 0x202c1b3808d0176 0x31ca046c5610132) (w 0x2ee27f809d92ae 0x2ac3ed8923116e 0x12a46438ddf0106 0x32bc2ff8ebd083e))) (q (q (w 0x27942b0880b07b2 0x264236849f01b6 0x1814046845d06ce 0x2a3c0bf40ab8ac2) (w 0x20fc3ed89230f66 0x20c30280ab077e 0x117423684a9190e 0xf6475e844f083e)) (q (w 0x36c4f2880b011a 0x3a41b385610132 0x202c04683d91d7a 0xd9c4f2809901b6) (w 0x8d8ac2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,562197647966791730944219014152751562432537),(2,17614339893547377029035551396523589651),(3,2040039),(4,61146779985817524549330004855967055916),(6,309519165776233375327597371445),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496881),(16,8782592877547060166862239162408985),(23,574473397017020715467392753717),(24,614056042955797040141665804313),(26,112710814769286),(28,76472749431397802812129414),(29,127008962437172),(32,89464680079549716725309476),(34,10551960982613777399815),(35,1612345298024325127),(36,1031430429486719028),(42,13825794191),(44,70126220915305778919956615),(47,69823804943402543954854023),(54,70126184003803228830482565),(55,3579091736498683846664),(59,4169419059958408093725),(60,178279083316243392578520743945),(61,720660063086321799),(65,15369576601),(70,16175112393),(73,37783101282034713646080029),(74,5030631864864080937448332884230327),(78,194069641224217),(79,136345280520215),(82,62870636581019528467644549),(89,837769598262722613),(93,3579082729299496067097),(96,563003285842878534),(99,15827698255900247826451),(101,1139536614907371670),(103,30528070417631267571097625),(105,2765585068224828878098497921366063722329743382),(107,37782916814576383022219300),(109,1204276),(111,53171655395067583412431608611286155295),(113,10268745780),(115,4169401060402500149265),(118,1135044006570106920),(119,131956026753228),(120,702645114552483893),(125,14647012049144898576388),(128,95119098552372),(132,14647106643980540108804),(135,12617996332615961337863),(144,15385147569556372815908),(145,117659959230615),(146,104465886666804),(160,812186593374793230411010482246),(162,544759813907196506535418372228),(169,255041944627720937812699455519),(172,15101255881),(176,13208332681418627137543),(178,122060556394658),(182,7121298999746992775313),(186,1031445275578392782),(188,4612122911576070422557),(189,8855405539813670256793),(190,1139537709519003701),(191,153934379556881),(192,968389374981496855),(194,1966243),(195,309519164669266573278274854934),(196,1441214007528095761),(202,12101501009351378804744),(205,10773132750418941878276),(206,10773348923201055662084),(207,103366039732276),(210,125905424130100),(212,4612194978517769363516),(213,1080989819751440537),(214,774711505958502453),(215,279807395833728110513388732462),(216,1026913085091250229),(217,1026915284114505781),(225,463918594066161671),(226,10846928735012546469897),(227,126458535796936),(228,2150158273491089243907087965470759),(233,968374535937269895),(235,819750800968704134),(236,1035923583082487942),(237,465523892125557326400481637227177852452868),(239,16107044928),(241,1585320400450560031),(243,548888),(245,7159945635359025090816309471682569),(248,31133049917346786107006998),(258,152464114477142015958780081212701322723377),(259,13208377720165357707305),(260,465523892308099012833420471533647876530185),(262,12953387048),(263,28789907478),(264,26296534901072136656592904),(265,1589839394113216572),(267,4612194980714175078429),(268,102266259734690),(271,170158797820741757707687475590031625887752),(272,104465886789684),(274,1207024624592855044),(276,105016045478050),(277,8597218684474540343433),(283,4056858288658010304705499165433880),(287,14647975842557651525650),(288,20771459319061096181005341308726984712),(289,11806479219254303727645),(290,3456759799952473744267448106246252182475317270),(291,4787215711312213236697871265628213),(294,4611978786491718869030),(295,1076464776828543126),(296,131957436235919),(300,34155954870289455863029785),(305,8338874177855457427618),(307,11806479192864413949969),(311,277330607474187983474303238160),(320,1603336999258169389),(321,1080969475564830864),(322,1117003217700716560),(328,1396163716931960851),(329,4612172460519565484112),(330,12282388532),(331,124258908332084),(332,623959260669640769709443391543),(336,131956228079773),(337,119996218102232281298157586),(342,12013838388),(343,103366375276596),(346,29319661219451688064376857),(351,8191322751510859112615),(358,277331515939669825596911108140),(359,139103322169506),(361,1270082716897075218),(362,130857119236286),(363,5030589769759866134149238947553305),(365,136904230830144),(366,124258908332187),(367,20871061526),(373,981900731069595794),(380,1387137825308483613),(383,15089999660526313381934),(384,69218419633342799179481140),(385,616561844022212776850608267305),(386,1139514621251829812),(387,9335178530957926088861),(388,103366039478324),(389,127008492937417),(390,4612140932571649646633),(391,436899197472710678),(392,34155733464316877956636703),(394,13577312604387119865903),(404,100617059221556),(405,869299743725289634),(406,37783101264007120459997213),(411,74962256325242260932788414),(412,11806479192865823432752),(417,1126030763626078369),(418,15385147569556373078084),(419,1540298698364862486),(422,1261048029516054533),(424,567611759503734255397161606097245829398557),(425,896305396087570564),(427,124804368744580),(431,1459208065542299652),(432,1459221259950268420),(437,8560320698774203703348),(439,125908712800453),(440,53175367076025051668119190958271594549),(446,7637857377802727260295),(449,46525130028079125448353584975555272722),(450,14942322109752514502662),(451,812187196989031197201966637124),(458,16710983744),(459,123155571064928),(462,1035941177416278150),(463,1080995317645164718),(465,563003286044237884),(466,7261357684283166105865730734260265),(469,6652877960071084024494451570294788),(471,3726683693039898501161),(472,1035951624051941576),(478,8449545644995675234440),(483,309519165554831899202492243990),(485,15053020595190753755202),(488,63144820480370397701593158669165928508),(491,46691668915620048241965111134101405749),(493,2398355982999265452054),(495,1134975281656963095),(496,1022627332297918447693813170216),(498,4612122903329531928605),(500,13577366650331427348521),(503,14362550358),(506,8523427196882553733255),(510,1044962122310688903),(515,1657386792527716400),(516,1261048031529345031),(519,1657386791655301168),(520,10330460425098115620872),(525,126457260597391),(534,1139547059596632116),(540,1080987620258488521),(543,1117016417277452433),(544,11843102459536431374361),(547,13614192578987347722262),(550,8707894637619649519668),(552,14430118095),(560,8449478085502699847732),(562,4169401060404647763993),(564,61147003104704680988952183158996320300),(568,126035128822244115048996883),(569,76171182117838041390915780),(570,106115154108468),(571,37783101313559910500605981),(577,869298643609600052),(578,122608969900183),(587,117657945956486),(588,279807093676109723846278717476),(589,229251731570724),(590,126035128804232467466305562),(592,562985691509088278),(594,124259512541331),(595,15385147566807593812028),(604,262472305979671133941301526556),(606,9298167940976811319452),(612,139104328851662),(624,262472306053458110236139733022),(625,9150584977888808198276),(627,136354543165644),(630,981896882443313287),(642,623996742055841585053963878453),(643,213861857525859),(647,14430101654),(649,15436906723),(651,34155880939179279707873309),(652,1711436586065436741),(655,20771337609743962153329685008660799513),(664,118210788663431),(667,34155954870293305093595158),(668,37783101322569309785456700),(669,968389382095954055),(670,7564047874164373119029),(671,5111761500255745718640966422413385),(677,113810326364294),(678,15100870696),(682,1085494517279801510),(684,109412279697460),(685,1031427681043161140),(701,13209309965288424874031),(702,4169401060404647632904),(705,8486011239493997764656),(707,292766964819337247),(708,107599010140683813456879657),(709,1062975421309026341),(710,148380726276937133354443399985792811409452),(714,279805582297442758076450619465),(717,13134644785966536564809),(719,1080986520948162764),(723,860288146155643045),(726,1540284404982276118),(728,436896997912944662),(729,1135039063399170220),(733,3657474677504591375429968020534579862396149778),(734,30527885995230375845429289),(736,63144820480369490933441471402446692412),(737,131951194325124),(738,136354408882380),(741,58488567378209363114513462012817031212),(744,6653432572926306143524798847303729),(747,911213333594141958286417928200),(748,15680241429891399680048),(751,9335083936123962064948),(753,37783101313557161721692201),(754,59485244978705468047328412357676711980),(762,702645114888028213),(763,1117025213169082503),(771,37782510954696409239486517),(775,1126024165750923316),(777,37783101241484723941187625),(779,1445703312832929799),(781,37783433354955438107828260),(784,15385147562958698979373),(786,114859316620751259287593005),(788,1139534964633034804),(791,14020390255875379257397),(793,72544072541029185182908548),(794,1017936125426655410),(808,37783101282031964329943069),(814,1751936540138848260),(815,1080995317645107374),(816,1769950938648330244),(817,1040449725516685447),(818,9335097462319832473764),(819,594281345004146868788713799732),(820,1823994134176776196),(821,1842008532686258180),(822,85772108619829),(823,1878069770264739893),(824,3514653),(825,1445717610041311280),(826,262470492037476336092465086468),(827,100616455241780),(828,37783101313557161721536541),(830,3318029),(831,3350797),(832,3318031),(833,3481873),(834,1751958533056086060),(835,1769972931565568044),(838,3449113),(840,3514649),(841,3547417),(842,138546787024920),(843,3318043),(844,3416349),(846,131951932522628),(847,3547421),(848,262474118556631218402674139167),(849,3547423),(851,1441214007528095789),(852,3252517),(854,3350821),(856,3252519),(858,940928126220081600452744232982),(859,1139543212379906212),(861,3449129),(862,3481897),(863,136902620020800),(864,3547433),(865,14352044320389790793794),(866,14499618272979467206722),(867,1783483730447679532),(868,307041169708493860410606764060),(869,1819512527466643500),(870,1842030525603495980),(871,7933036810931808010375),(872,14942340130748496445506),(874,1589839394113028149),(878,3800484176835083935785),(879,1860016886029533206),(881,74961075566974058556956809),(883,3547447),(884,124826092304153396034289690),(886,9224371936588910051439),(887,1585335794821365789),(893,3547457),(894,3252549),(896,3252551),(897,4612194981816908029997),(899,3318087),(900,3318109),(902,136903559659584),(903,1481746407060275248),(904,3481929),(905,1616836251590639624),(907,10920927390935567114248),(908,126035128835757662777286697),(909,14610298737421724516418),(910,1873559571755663377),(911,15385147558008749203492),(912,1837510434241421316),(914,16107413638),(915,3579091739247999860758),(917,3449175),(919,3514711),(921,1711436584522055740),(922,594281042772610921781959868468),(924,8781695141205171814550),(925,8560226109437798268980),(927,12618036865013211799574),(928,16644096052),(929,1711436584253612092),(934,3514721),(935,34155881087812912630276166),(937,1878056573977665577),(939,3416421),(940,3449189),(941,3481957),(944,3383655),(946,15237402456538739040278),(947,3481959),(950,4169459609949992255536),(951,9297978754047796494389),(952,13577312605488041173069),(954,11806479219254303629329),(955,1008886589873487968),(956,136903559970902),(960,3481969),(961,72544072572557129944342660),(964,1771072098453726347272),(965,14429634655),(966,1878060425019826217),(967,23958069256),(968,15101255830),(969,1134992872366907445),(971,9150548863869235142681),(972,59489200073339399239978221249753325574),(977,6247244621162532862840330309050374),(979,136354073264332),(982,139103322128580),(983,563012082338471996),(989,70126220951341722898841734),(990,1477231810236194886),(991,5030589769762042899497230298177561),(992,14698602646),(995,1035946125218201747),(996,4612194980714980483113),(1003,107607384908447333017559113),(1008,307042076661112988414421516332),(1009,1116993323170717828),(1010,1117015317967151310),(1015,4612194980714644938793),(1022,12101424440460393652249),(1026,4612235513113841639501),(1027,16644284550),(1028,614088385411302510548898840712),(1029,1089588),(1033,10478313637150787346444),(1039,14430101705),(1043,1010265462141191375150966825026),(1044,4612122919273859915805),(1045,15385147566805177827381),(1046,1080982121357959325),(1047,1945623766688825404),(1048,28412966809700322802835487),(1049,309512817513543179895493132305),(1050,16644841584),(1051,563012082002829357),(1052,139104865722574),(1053,1585335794821341257),(1054,824256599887724694),(1055,9150490364358582894632),(1056,37783101264002721608179741),(1057,13577312601638340780073),(1058,1878069770600226845),(1059,13134545706772720951337),(1061,1387164214124494853),(1062,8486470657789723353222),(1063,15237433991081509568534),(1064,1711436585126076507),(1065,1540278906014343187),(1066,12618036865012607426579),(1067,2150175606465101724096830399414301),(1069,1387177409069375541),(1070,13208868660355175080006),(1071,37783101282034714921214012),(1073,13208364209366475923529),(1075,1080982120351064196),(1086,15089828501747556081668),(1091,104465886683271),(1093,111225787599526599590420497),(1094,1286196),(1100,1711436585125765173),(1101,37782510954696407897251876),(1103,9224335917139552092294),(1105,1491011),(1106,59152694578462176571797440854736879652),(1113,1950127362490687541),(1125,29319919473868719998050326),(1134,1085494519158989007),(1135,3579091739247999762454),(1136,900819985864597567),(1137,238048294379556),(1139,1071983716048068679),(1140,67103426737414140121596054),(1142,34156139337704901708029969),(1144,136349240836228),(1152,11806425149670295044141),(1160,623986464415239727803475075113),(1173,262474118076930293647676858374),(1178,1612356293946564646),(1183,3579091739246523285552),(1185,1657456611449118793),(1187,99143871148963304418385990),(1191,1441187618913443871),(1192,12618036868861838114889),(1193,136901411995702),(1194,76473782579684604398510133),(1196,8227684756620749119513),(1198,5111474263405697185459760263561257),(1199,423386198426460182),(1200,11807037671655411777577),(1201,3579060201952221798408),(1202,12618009843414641926169),(1203,3164432269724704623774054180462616),(1204,3383639),(1205,60450460408816211336028227),(1206,3383607),(1207,1265580220942393389),(1208,279253417023709206),(1209,3416445),(1210,3121505),(1211,29059375129),(1212,4612235516962065334364),(1213,2398324448454548594696),(1214,1071984270166614182),(1215,23018545174),(1216,51682885181459),(1217,1540282755446104086),(1220,3121521),(1221,4611978781542641246216),(1222,255041944922882352690147565590),(1223,1612349146651205702),(1224,3121473),(1225,136902083575872),(1226,16711123008),(1227,262472003637517751443241058334),(1228,3579091739247999860806),(1230,16980574272),(1231,16644014144),(1232,1015872),(1233,33249260523596731722121289),(1235,2892097),(1236,34155733495842075348271145),(1237,1121455135449849897),(1239,1040449725517078678),(1240,194067829268530),(1241,120960373596361),(1242,999917328266346631),(1243,2629943),(1244,564558692109422070631152033820),(1246,8855464086055177527368),(1247,136354543149262),(1250,3023207),(1251,4169292959169311481881),(1253,1400655221931507743),(1254,226505905651792),(1255,262470492037476332793191841836),(1258,7933005284632488460420),(1259,104465886789779),(1260,1391679912071176228),(1261,76171181775497390843240489),(1262,76171182140357687318487176),(1263,3416373),(1264,125354594041884),(1265,105015642783906),(1266,15369576611),(1267,4169256917176542240776),(1268,37783101291044110716018729),(1269,116010759012502),(1270,31133566412668951580811305),(1271,10939973686),(1272,279804977834438360323194036232),(1273,3121461),(1275,3121509),(1276,4612235508163488948260),(1277,4169419059958877954089),(1278,176475643224114),(1280,106115154362518),(1281,14899929238),(1283,2629929),(1284,4612122919274396909628),(1285,10537189489),(1286,684582881716527128),(1287,4612172460519632625751),(1288,3449161),(1290,436900846270357512),(1291,3579091732649990471688),(1292,2150190453584585897409895756611588),(1293,76171182117838041390874820),(1296,562985691240636447),(1297,4612235510914415722556),(1299,11990861078954968186946),(1302,906265804603555089398026919989),(1303,15571148963),(1304,23689633814),(1305,58491711198744486762382038505126961177),(1306,4612172460519632535612),(1307,37782510923156367232720925),(1308,8855464076159572877366),(1309,4868352776762629605346744353718407),(1310,292768064666509362),(1311,1585329197751697481),(1312,4612235510914550038588),(1313,123155570753564),(1314,1117002668414541833),(1316,4612235516959917588540),(1317,4612235516959917514800),(1318,28412966809694825110355993),(1319,3514697),(1320,279803768023161519357078847496),(1321,1612345298024652847),(1323,2150098845719631791801134525636612),(1324,1787965337157812228),(1325,34155733495824480477560849),(1326,14352044306644888551455),(1327,905332389907071057),(1328,18791718937),(1332,99136086609449551411879961),(1333,3547445),(1335,196266852524068),(1336,1711436585126035539),(1337,5645266698637729603625),(1339,4169459615997507649616),(1340,4169450602750603296816),(1341,12987070839973862776861),(1342,4169401060404648001544),(1343,4169401061504159629380),(1345,16711123056),(1347,32644723813294625893433412),(1348,123709488029849),(1350,4169401049959085973529),(1352,436899746758729736),(1353,2287643984011888607240),(1355,12987016787982040137801),(1356,21542150166),(1357,292768063860973590),(1358,11437274089914821238809),(1359,100061396803607),(1364,1044961022799282309),(1367,22065294554938933353062422),(1368,1261048030589820950),(1369,7181353014),(1370,64987510945757365258231833),(1371,3579091736498750930966),(1372,96718677764131257546350633),(1373,1927609366165815349),(1374,900767759061950487),(1375,911234489795985226393683623982),(1376,89464237222577360865640473),(1377,137454121574547),(1378,1253428),(1379,11437274089915827929119),(1380,136899398729752),(1382,11806425149670295044113),(1383,1441187618913329169),(1384,7084252354570109820981),(1385,2398355982998929981462),(1386,1878060425019826181),(1387,34155954870289455863029782),(1388,1008859098927800343),(1389,292766964349345814),(1390,1441220604597764125),(1391,3800484180133484576809),(1392,136343133036567),(1393,328789163828887577),(1394,10920801280799883444249),(1395,1612349146651058246),(1396,3800421130838347137049),(1397,12101573059248230899720),(1398,2150128559605231334346751075393563),(1399,1044962122512515238),(1401,117657945956485),(1402,69823804902881143901438114),(1403,1387177408263913501),(1406,8412152194057900466201),(1407,14430027926),(1408,1117010917370028164),(1409,1062975421307985957),(1410,16711983305),(1411,6752310019544418820119),(1412,1441220604597739537),(1413,15237474527328594370598),(1414,139103389237426),(1415,7932608911784213291033),(1416,2398346974700297912356),(1419,1612356293946564678),(1421,14020088513050473963580),(1422,1135012671898640540),(1424,1540282755445891091),(1425,87971199107205),(1428,106115154460838),(1429,8855401035659521876039),(1430,1715924790651093072),(1431,569519521387309359252769267859),(1436,1387177408264028189),(1439,123709488251030),(1441,13208332683068834390054),(1443,2029367048981818032136),(1444,309519165702405851792303161392),(1446,9298194926832661831741),(1447,9298059818841827450941),(1448,15385147566807594008612),(1452,123314603042287727034376258),(1453,1139540462862303411),(1455,37783101291044111051563044),(1456,1585320401323122719),(1457,130568600713360667660787765),(1458,1441214007528095785),(1459,202317723689008),(1463,64987400661665223802011784),(1466,292768064666279944),(1468,1261038134314082312),(1469,136343804436535),(1470,16644972668),(1471,13208332681418425950249),(1473,118211594543305),(1474,8265109703064537825376),(1476,1261144238796775432),(1477,1589907011594821640),(1478,89464311009554755215458329),(1479,13208332681420103868489),(1480,123709488251015),(1481,1116978477884252253),(1483,15975303740284385574934),(1484,13134644792563942072388),(1485,1603420021110743107),(1486,292768064666279958),(1490,1711436584052031547),(1491,1711436584052023325),(1492,2951807851951399550984),(1495,14020088501504192159789),(1497,1657386790648406055),(1498,16644579440),(1500,11437274089915626545177),(1501,13209454080476299665487),(1502,153934379556869),(1504,12396716470724299653136),(1505,9887819639268466335748),(1507,12101424440460527869977),(1508,2150116177182228783602249391816713),(1510,1441220604597854239),(1511,122060220457095),(1513,127008023060630),(1514,309514328670817699280801996825),(1515,153825244086837302079562842845804893495300),(1517,1085495069048881318),(1518,11437229051169768464409),(1519,3456759802611396243640586916833859183545827332),(1520,8043748802220925706402),(1521,2271899778577775274351287710793772),(1522,34155733486834874482630678),(1523,14905446628855839596585),(1525,16980033590),(1530,122060220211335),(1532,1771072099553237975048),(1533,118209782268051),(1535,8191322758107861549202),(1536,1585335794821480477),(1539,3800421130838347161625),(1540,623959260669667796805705342998),(1541,14462535618802949144606),(1542,1612345298024800335),(1543,999917328870326343),(1544,7268454065887834087432),(1545,13577366650332836921392),(1546,2292152473992968654439164059787272),(1548,31132238211059700178690070),(1550,14020088508101261893661),(1552,37782916652445147639242774),(1553,1765472634030112814),(1555,34156139337734042524713008),(1556,123709756727446),(1558,7932955736241568268423),(1560,1032535088612438157988750434357),(1562,1585320400517718047),(1563,14698602694),(1565,14020088513050138124341),(1567,1540298698834763798),(1568,122607828779158),(1570,1711436585125773371),(1571,999917328870596761),(1572,8560194579840548241553),(1573,1540281106178498585),(1574,13577312604388260708369),(1576,3579082729299630088217),(1577,16711123040),(1578,8486470663288422318214),(1579,1261055726500126728),(1580,13208377720165357969481),(1581,968361891083649159),(1582,4538335942979625869334),(1583,37782510954696409709248534),(1584,1585320400987488287),(1588,12618036868861838041110),(1589,1657421977235603564),(1591,465523892125557326400555437718122614956036),(1593,153937466810393),(1594,14765670469),(1595,14765711556),(1596,125908847050953),(1597,118210789040263),(1598,1603340847884836900),(1600,563003285842878486),(1601,1589839395187032124),(1602,4612194978516762697788),(1603,125909182669001),(1604,193520556818509),(1605,70126147164360480325681288),(1607,14765670533),(1608,436900846270357526),(1610,1040455772629418055),(1611,16711983273),(1612,67798660490777699302040510613112242205),(1614,391858252256043033),(1615,118211594543254),(1616,4501446951832616607794),(1617,252559716987521837668862312452),(1619,16710656064),(1620,1441187619047546897),(1621,16912449632),(1622,14899929286),(1623,122060220809351),(1624,1441187618577842207),(1625,14899929223),(1626,118211594215559),(1627,34156213174253781957345348),(1631,169328817659957),(1632,139102650998985),(1633,13208904638571102101542),(1635,137454121795635),(1638,1013430877135978650),(1640,13577312605486161862673),(1642,16711024707),(1643,2695489),(1644,13577312605486631624745),(1646,1441220604597878837),(1649,16711950460),(1652,1585320401323089951),(1653,1035949974515990728),(1654,125908847091913),(1656,122060220588185),(1657,100616455241875),(1659,15090697708023262289945),(1660,247607956756593339174915981316),(1661,1135030266232430748),(1664,279800745413419528413704822792),(1667,15237433991081979469849),(1669,27039040427022260400586103174857123343236390338564),(1671,13577312605487772540976),(1672,1008926177124515936),(1674,689119468974743604),(1676,31133418915280303409061913),(1678,1387164214258737193),(1681,968389931113570457),(1682,119687567288493311217205314),(1683,9224444015624163000482),(1684,1400655222267109407),(1685,2398346975799809400854),(1686,11363649248705133223965),(1687,1010191111911895880212456988738),(1688,11437373172956055117849),(1690,132506655170726),(1691,1071984270166999175),(1692,262474119257666047147497807878),(1693,968374537145335961),(1695,87971199082632),(1696,11437445230550093045801),(1697,14905446623357811671084),(1698,309519165997544756919495245870),(1699,12101528030949210136644),(1700,15237433991081509568537),(1703,262474118076966323544475885574),(1704,1540282755446136851),(1705,968374535937269896),(1707,139103322169477),(1708,15089914069593136472110),(1711,106115154460822),(1713,968378385771577497),(1715,33551602663459632861003820),(1716,1035941177416278183),(1717,279808000370424893023302664236),(1719,10883889788148015767558),(1722,108211478923908318638039113),(1723,122113314206249757130080309),(1725,869295345343234198),(1727,1657386792527716423),(1728,132506655170758),(1729,14610330271413866733609),(1731,14610298723676822274079),(1732,1010270297401675909507230244912),(1735,7784962898852659322905),(1736,807160482324201356930176049158),(1737,13577312604387119996969),(1738,14905446628856175190060),(1739,144295676237479092629783422816950273032236),(1740,2924897),(1741,436899746288967697),(1742,14020088505352482988085),(1744,1441187617906696221),(1747,12617964804669790478343),(1749,153937466613785),(1751,12987016787982040137745),(1753,8892371100950639263949),(1755,436896997979709465),(1756,136345952182359),(1757,3023169),(1758,309519165702405851792303161361),(1759,436899746758729750),(1760,309519165702432890982991708228),(1761,4169428084752130891798),(1762,136904633532480),(1763,13208377720165357772847),(1764,122060220416132),(1765,53171412006152339592386521244270780445),(1766,360328107061878792),(1767,1080925489058750487),(1768,262474421489161483201370275844),(1771,28789907464),(1774,20736843798),(1775,7342628397935618048132),(1776,2150098845719631791801134055735300),(1778,14647043593583743614985),(1783,2072640),(1784,17614238573113873849913672600012554271),(1787,27649056790),(1788,9187527987482803634230),(1789,15680241429890661425200),(1791,2535605765745977991584529250631724),(1793,136345280765975),(1798,270245117116489736),(1799,1080925489730412631),(1800,1261030437330010119),(1801,3579091732649990234137),(1803,4169401061504159391769),(1806,1387137825644027909),(1807,16980574304),(1810,15089945617330784911409),(1816,153948271599641),(1817,228715062288409),(1818,391842307055493139),(1819,6247244631740855199448113017634822),(1823,16979787800),(1825,1932097572630618143),(1828,14905446628856040898589),(1830,1441187619047596049),(1831,169328817692725),(1833,1441321209911746605),(1834,1581180),(1837,4169401060404647632918),(1838,507587455961990950708201242668),(1840,423386198627786759),(1842,11437274089915827871769),(1847,1400675013006606377),(1850,124825391327875843876003871),(1852,10773348923201055662093),(1853,3579060199205053390873),(1854,270246217768968214),(1855,3468379732013882744854),(1856,3468379732013882794009),(1857,116011228913830),(1860,1265563178176503830),(1861,30527775260712291088408584),(1862,3800421132487614603289),(1865,8486511133003174191143),(1867,1585329197751574557),(1868,1585320400316342301),(1870,13209454080476500992079),(1871,122113314206249757130063927),(1875,13208377720165559361615),(1877,900773258164101192),(1878,1010265461698437987236542169117),(1882,69516444690103015127105561),(1883,99135717629532080812924953),(1886,1044949476249731207),(1887,1441187619047645213),(1890,475400108504501305866216349721),(1891,71115989949248703876587916558055432221),(1895,12986944727638283509791),(1896,940927525705320017646215241781),(1898,7342659925882862485639),(1899,1062975419631083684),(1900,1878060425154437188),(1901,7932987261437885997188),(1903,139104060407996),(1904,132506655170695),(1905,1010196854899879905402200621122),(1907,63140865380791356107833936900438474781),(1908,31133418915284153847300127),(1909,61146779985817524438604509915531132972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26622f845d05d5 0xc02055c05b1da9 0x36c47840e9810a 0x7d667488228307) (w 0x2452113cc511045 0x1fc1be429f9b72 0x22403f869c85d7 0x39c41f4355811a)) (q (w 0x131c49180d901d6 0x1f6c04689490952 0x36da1b2c7b30106 0x1934491438b886a) (w 0x2344a4838b0737 0xd9467689150f66 0x208c04187db06aa 0xd96178861286ab))) (q (q (w 0x20fc25484cd129a 0x17f406c80eb08da 0x233c046894906ce 0x163c2c588328767) (w 0x220437185e30f66 0xbc41db8569076a 0x132c266894d1436 0x2344a483670952)) (q (w 0xece06c83b3119e 0x41414481bd168d 0xb1c2a788b71272 0x214027883f005e) (w 0x3ac48a8601009a 0xecc676846d1416 0x2344a4836701b2 0x223404187db00c2)))) (q (q (q (w 0x38746e8402f86aa 0xe2c6258983050a 0x250407f84d912c6 0x3c4061882300c2) (w 0x1a244b489df005a 0x24e434987511d2e 0x1a2c422894d02fa 0xbc4008061026a)) (q (w 0x20c3ed808d1292 0x23c06d883e8187 0x1a340bf42859102 0x1a0c05c417f8dea) (w 0x4d4073868f029a 0x9a421a817f0312 0x22403f81828173 0x233c14280b90f66))) (q (q (w 0x1f6c017880100c2 0x30c04689490106 0xa3c13086cc8173 0xae45fc83cb0472) (w 0x4140de8dc31526 0xdac1fe8182829b 0x53449c85110a9e 0x23bc45b8105061e)) (q (w 0x1a244b680c31282 0x4d434987511d2e 0x200404187db00c2 0x5360468949005e) (w 0x118440588870305 0x2e406189e5029a 0x3a40478182829b 0x30c05c814d041a))))) (q (q (q (q (w 0x327c2cf40b993ca 0x23476b83fb1406 0x1222061c45b19da 0x245422d83a105ae) (w 0x3a45fd88b681d3 0x20fc06480c303de 0x200404187db1102 0x24540168ced005e)) (q (w 0xcbc16540c38172 0x1ae40c581e9036a 0x2104422852b119e 0x20e43d3894d07f6) (w 0x138c1158c9f093e 0x3344d780e9116e 0x25241b380db0192 0x18404187db011a))) (q (q (w 0x116c676802f1002 0x30c05c8915005a 0x2fd43df88b68187 0xb406185c30a76) (w 0x2e448a8ced08b6 0x20c3ed808d0742 0x6f45fc40b9805e 0x118416440c3820a)) (q (w 0x1a3404f812a8193 0xb2c18b8ca90dea 0x22dc14a80c9119e 0x24e43d9826b0186) (w 0x1cd403f804d009e 0xb4078883f0b86 0x1f6c4a4836713ca 0x10e401780610106)))) (q (q (q (w 0x56448a808d190e 0x2aea016c0b91246 0x20c3ed80611bae 0x253417e846d0952) (w 0xbc400845f0f5a 0x248c1b3802d01b6 0x219c110402d8172 0xa54024883c805f)) (q (w 0x11d424b404f93ca 0x1184405802f009e 0xbe4f28083011a 0x30a027c68918e5) (w 0x1a1c330826100d2 0xa3c52983270dd6 0xaec15c82910be2 0x6f4027896d0ec2))) (q (q (w 0xbc23781228173 0x1efc24340c38106 0x2454676845b111a 0x1f6c1d0805b0186) (w 0x30e041802f116e 0x23440580db0b85 0x2e60e180b88193 0x286a061c0c30191)) (q (w 0x23c41c98c8b0c82 0x14442a7836b01b6 0x336046802d06ce 0x2e402784d91ce9) (w 0x252408280cd1272 0x25043ed88ef011a 0x20c01788b7066a 0xb44f283011102)))))) (q (q (q (q (q (w 0x22343df89b48173 0x2e448a8ced0192 0x20c3ed83a10186 0x1d02017c02f116e) (w 0x10e41dd89bf071a 0xb41b3808d190e 0xbe017839a8173 0x6f4061cb7b15a5)) (q (w 0x377c13488b7020a 0x15a449c86011102 0xeec39a8c791016 0x2e406d89150e76) (w 0x279464381590872 0x1f6c046894906ce 0xbc467802d0106 0x27ac64e88b68173))) (q (q (w 0x16c02e846d08aa 0x1f6c676891506ce 0x27942ac83730106 0x24fc2cb8bd680bb) (w 0xbdc23b8179078e 0x3b7c034894d096a 0x23bc0c5852113ce 0x233c13489231282)) (q (w 0x1b7c02740cd9292 0x22dc1438105037a 0x13e06682af033e 0x3cc0828329116d) (w 0xb844a68adb060a 0x2204134804f02f2 0x15a420f88011272 0xefc1dd888d0a9e)))) (q (q (q (w 0x2794676891500ba 0xb404187db06ce 0x2344a480b91246 0x2452027c02f119e) (w 0x1f6c22a845b044e 0x12a405c89230106 0x1a341c1405d809e 0x2b6c37a859701f2)) (q (w 0xbdc56e8477127e 0x1ecc1be84c9129a 0x36c073880111e2 0x23bc1b3888d1016) (w 0x2e4491802d1282 0x20c3ed804f0952 0x252401788cf04d2 0x3cc06140cd811a))) (q (q (w 0x22dc16b81bd091a 0xfd429d88011272 0x2454064888d0722 0xd9c1d08269019a) (w 0x248c01680830fb6 0x233c04689490172 0xbe02e804f005e 0x11342ef83fb13b9)) (q (w 0x13c01788810ad2 0xbe016808d06ce 0x1412027cdb91245 0x233a02ec94d05e2) (w 0x163c02e80b98c9a 0xd0a061c2470b52 0x18fc02e40cd8bf2 0x14a42c780cd119e))))) (q (q (q (q (w 0x10642e18509006e 0x30c04c838d082e 0xbc63c85fd08be 0x10e41e185690776) (w 0xb40468923190e 0x184c05c403786ce 0x1314400894d05fa 0x220401b84a9098e)) (q (w 0x321c21c83c30ad2 0x2344a483671246 0x20ba01bc02f005a 0x1e641978a6b10ba) (w 0x4ac0698063116e 0x23bc1d08a0301e6 0x173c58b405d9282 0x28a04cc6230c3e))) (q (q (w 0x29ac57b82f90322 0x2d6433f80990f42 0x13ec1ee8823027e 0x17426885c51b5e) (w 0x19c40aa81510ec6 0x245442088cf1576 0x21143a3868b1466 0x17644088ef1282)) (q (w 0x28e1dd8c370979 0xdcc1c7805d1271 0x220451989150146 0x12a4279894111de) (w 0x21143a3868b0292 0x69c624405d929a 0x280c22985f50cb6 0xd9c1e1880907e6)))) (q (q (q (w 0xbc016808d0106 0x15a401b84f319f6 0x30e0d4851e8147 0x17406180a31229) (w 0x23bc046894906ce 0xb44a080830fb6 0x12a44a68037005e 0x36e462f405d8292)) (q (w 0x17fc4a68b070147 0x41405140c3866a 0x28e4a680c3116e 0x29041d1825b1bfd) (w 0x233c41b8db9127e 0xd9c2b48a1b0146 0x1f6c0d4894111de 0x2344a4894d0106))) (q (q (w 0x21f462f40a3806e 0x226c1d181910796 0x6a405188811b72 0x132c200881f122a) (w 0x23bc02e88010542 0x25244a080830fb6 0xbc4a68037011a 0x1a4c718405d8952)) (q (w 0x207c48a81f50ea2 0xa8404187db006e 0x23402e82fd1002 0x176254802f129a) (w 0x36e44bc85eb1331 0x2002051c373129a 0xe4c05184b50e4a 0x286c2918c8b0b1e))))))) (q (q (q (q (q (q (w 0xb41b385110a9e 0x33b448a894d011a 0x11e2051c03700ba 0xdfc4b4876115ce) (w 0x23c2061c4d70b6e 0x33606c803d01d6 0x34e26c80ff12bd 0x12c42cb8a7118a1)) (q (w 0x4bc74482a681d3 0xdc41180ff09b2 0x33b448a80830fb6 0x3fc6ee802f00ba) (w 0x245441180830fb6 0x237a091c05d19da 0x25341c080cd1726 0x1f6c07f80a31272))) (q (q (w 0xdc41184d90106 0x33602e8ced122a 0x36dc440841f0779 0x34c52c83730322) (w 0x1e7c074871b019a 0xb44a088ef041e 0x3fc6e18c81005e 0x2344a4894d1046)) (q (w 0xdc02e8ced122a 0x28c49c80830fb6 0x20c3ed89810246 0x245401b882309b2) (w 0x3a202ec05d19da 0x28e26c8c8912ea 0xdcc1de841f1921 0x1f6c01b802d12be)))) (q (q (q (w 0x20c3ed809f0106 0x6444f3899c819b 0x2524066888100d2 0x1f6c02e802f011a) (w 0x9c15540cd8106 0x9e34c89df029e 0x33601b8db90199 0x13341c485f516dd)) (q (w 0x33448a8ced1072 0xb40418367003e 0x20e2016c05d005e 0x33602e8ced103e) (w 0x1a240668e311229 0x36da069c0830fb6 0x25945908dd10856 0x25042d6882309b2))) (q (q (w 0x2344a48037005a 0x245402e817d1272 0xbc0698969019a 0x245404f80830fb6) (w 0xb604187db019a 0xde18f810d07b5 0x153443a863b01d9 0x108c2e940cd9102)) (q (w 0x3a65d9893481a7 0xec2076c20501bd 0x46c2474123800e 0xbc41e8414d88c6) (w 0x31a448a414f880a 0x116439f417f920a 0xac44518bdf0566 0x164c33587208353))))) (q (q (q (q (w 0x7be28e851b004a 0x37c2102c55b0199 0x582106c5cb03c6 0xa340c887991432) (w 0xa9415585f10516 0x83e0348e0c82c3 0x4d42978dfb0d1d 0x9a403a8a8d15c6)) (q (w 0x8ae2c78a76844f 0x88609284970441 0x332123c05115fd 0x69406642018402) (w 0x44c08b88f0834b 0x1ee0b7807a850b 0x24ba146cc970199 0x20406642b3805a))) (q (q (w 0x1c08987c68103 0xb5e64184fa8227 0x188a180c0071039 0x1d1a182c2fd096a) (w 0x17a42f24327908a 0x30745d3861f027e 0x1a7c4b9876102a2 0x36bc3a887470e8a)) (q (w 0x17141ee8bb5096a 0x2b1409481e705fa 0x24e441180e11002 0x4e40b989230cc6) (w 0x45c03d86470f66 0x253203dc37309a2 0x191c03d83298c82 0x33203dc11715fe)))) (q (q (q (w 0x1ec24441fd83fa 0x434427407b822e 0x330401c8be08687 0x288a01cc39108b6) (w 0x18ec4114355896a 0x142c581436b904a 0x13bc27880ee86fb 0xe0e3a183a28703)) (q (w 0x10e21c4c56f0199 0x1c6e2438b8896 0xe4e20987e4871b 0x18ba1d8c00719d5) (w 0xf346d943b38b0a 0xede2318b2e876b 0x359a1dcc1850f05 0x15fc16643bd8b02))) (q (q (w 0x2560038094859b 0x2f8a1e3c1850ccd 0xd2433a43cf8afe 0x1be26b806e8693) (w 0x26521e8c2f11055 0x12ac50743d392c2 0xf6e2cb85d087b3 0x20f2111c2230b19)) (q (w 0x3321f9c2b113de 0x9d406643f58ada 0x9de13b80cc84eb 0x33213cc2790199) (w 0x40406641a18342 0x9c613880cc8203 0x33213dc27b0199 0x159c066427d84fa)))))) (q (q (q (q (q (w 0xff62b880cc87f7 0x332200c5630199 0x15a406644058aa2 0x105e2ab80cc8827) (w 0x33220ec55d0199 0x9cc066427f84fe 0x24604880cc84e7 0x33204bc0970199)) (q (w 0x21c066408b8116 0x1f603e80cc810f 0x332042c0850199 0x72c06641f383e6) (w 0x7460e880cc8397 0x3320e7c1cf0199 0x69c06641a38346 0x23e04780cc834f))) (q (q (w 0x3320e6c1cd0199 0x7dc06641f983f2 0x7fe0ff80cc83ef 0x75a066c1fb0199) (w 0x7740ec41d783ba 0x6b60ee81ac83b3 0xa0a0d8c1dd0361 0x7742bc41fb83ba)) (q (w 0x10e60ee85768507 0x120eec1dd0ae9 0xbc41eb400581ee 0x10ee2c085ba87af) (w 0x149a221c4ab16c1 0x8cc0d6444b834a 0x1512226c5230a4e 0x20c45f444f839e)))) (q (q (q (w 0x75e12581d688a7 0x92e47886430b85 0x16fc51783530a81 0x18121a9c3570b86) (w 0x105c1a9435787ea 0x8c15343538b86 0x68419540238262 0x92a098c1fd0586)) (q (w 0x1c499432b839a 0x9cc10c445f9282 0x23a4482427384f2 0xf361ea83cd10c2) (w 0xc7c13489cb1a81 0x118e2128ece87ab 0x1b2233c9fd1d3d 0x33cc125406d8016))) (q (q (w 0x7ce045808103e6 0x38dc03280470255 0x292c34587630472 0x17b428683d11492) (w 0x201a023c2f1054a 0x2ca2243c45b0a76 0x441254497839e 0x2baa008c01b002e)) (q (w 0x5e48287b3148a 0x7b40df802b0755 0x1cac35d885515ca 0x284475b807506f2) (w 0x5c66b81888037 0x16dc06941898f66 0xeae5bd8c2081a7 0x6b224fc1cd0585))))) (q (q (q (q (w 0x14a41ff82310066 0x4e408a824a8067 0xa7412541ad9a7e 0x6b4443824a8463) (w 0x128e55e87ca87ff 0x12fe0d680810495 0x2c8c0e980d10495 0x348c65a8c5483a7)) (q (w 0x7da262c1190592 0x16443c644c78342 0x1ee040807a8993 0x13360e6811d0591) (w 0x1dda282c2ed1201 0x512285c80b01b6 0x5160758c370982 0x130608a81110495))) (q (q (w 0x2fec162833303b1 0x122c6b48c408a3b 0x327c0038119188e 0x18c45e781d88a3f) (w 0xb1c16283fb0666 0x148600381190c0a 0xc7c56389b71571 0x23c042824a8a47)) (q (w 0x14be38e87b08a4f 0x29ac16d8591008d 0xfd44908b990ebe 0x246c48e88db0c0a) (w 0x30b2023c7cf000e 0x27b414388ab0c6a 0x18ec492804715be 0xd641b789190a26)))) (q (q (q (w 0x3444265888d08da 0x143c1b98d69073a 0x23e448d8aff1406 0xe7622d8007038e) (w 0x22ac28683af008d 0xd641b78edb1232 0x344407584cb08da 0x1c48d884909e2)) (q (w 0x3ac6e4404788b6 0x71c47c8849008e 0x248c446839d000e 0xe761fe8604808f) (w 0xff632189210606 0xa8433782eb0a5d 0x11cc2fe846d0952 0x191c75e88c305e2))) (q (q (w 0xff448c856506ce 0x223407580d90496 0x185449186431242 0x132e321892087fb) (w 0xa92291c5231031 0x1d8443182a58be2 0x14be37989df0de2 0x277c17781bf0f45)) (q (w 0x14d20dfc5b90de6 0xde429781bf054a 0x277c378876105de 0x13144848b650de6) (w 0x1c48d891d11b6 0x246404188f905de 0x314c32189210f92 0x6fe32388c31156)))))))) (q (q (q (q (q (q (q (w 0x1bcc3b089df02c1 0x278c19c821b0de2 0x20c47c81bf062e 0x248413487c91232) (w 0x236c4558c530c86 0x1c48d891d1092 0x191c46187f505de 0x148c49041bf9246)) (q (w 0x6f432388c30abe 0x248c003891b037e 0x1e843998b7e837f 0xa963698a6b0ec2) (w 0x7da19ccaed02a1 0xb24455452384a6 0x161c5c28cb50c62 0x3941cb8ac51b92))) (q (q (w 0x314c17b884908b6 0x9dc4f1452f8fea 0x7340c582c903ee 0xe5c562817716be) (w 0x14d642481f30272 0x22ac2a0c0371589 0x1c48d83350a6a 0x1fd417b83f51242)) (q (w 0x2464629852f1212 0xfee491860507f6 0x22ac1cbc115072d 0x14bc48483fb0a82) (w 0x2fa1fdc7f51246 0x73450044498892 0x69c5544115822a 0xeea0d3c4050a22)))) (q (q (q (w 0x33041b1846d097a 0x207c22d8c371a22 0x12f41c88558897b 0xe4429844bd9092) (w 0x323c2fa450b8a16 0x12f628584bc8a5f 0x2d9437989df1861 0xd9c2b286471186)) (q (w 0x190c49083031232 0xc0e47c839d05fa 0xc0e181863b1249 0x3114304818f0011) (w 0x164458d81210cf2 0x1e04379897304d2 0x63e17b8b650dee 0x4c203dc45b00f5))) (q (q (w 0x9c40d982190536 0x73c0ff81fd04ea 0xa6c1394131883a 0x6b20d9cd3b03fe) (w 0x31ec125450b81ca 0x9a460c45319bbe 0x11362fe844c8a83 0x91a2a2c45b18a9)) (q (w 0x46c28e4247809a 0x14d4629451d853a 0x2464003891b0c8e 0x18141fa8921051a) (w 0x2b1407087f505de 0xe5e1cb86471186 0x6a21fdc3fb1031 0x2d7c3818b430332))))) (q (q (q (q (w 0x24844b689690ec2 0xbc41fa86d3147a 0x314c302891910b6 0x1c48d891d051a) (w 0x22ac14486471186 0x6a656288f9072e 0xb2416385a703fd 0xb240e58218872f)) (q (w 0x72e41e89e30536 0x24920d4c39d0351 0x248448c863b14e6 0x230c302856b0aca) (w 0x10e21fac1a90c8e 0x1c28a86050c86 0x6fa1fac3f50352 0x6a43028c5301c2))) (q (q (w 0x248c56283f51232 0x73c20b81fe8353 0x7fe14e8d5e837f 0x92c13a808b098d) (w 0x17fc300829d04c6 0xfd624b8115039e 0x189444c86871815 0xba472744c78b22)) (q (w 0x11f4205847a8a6b 0xfa41de85d288f7 0x150c20e889e88fb 0x171c2fd85ff15ea) (w 0x4540e7820b042a 0x45619783f5092e 0x92a0ffc11103fd 0xe5c0fe421581b6)))) (q (q (q (w 0x15360e6808507eb 0x15941b3844d08d9 0x16740cb851a889b 0x153e0c581f68a37) (w 0xd0a2a8c32f0999 0x238c3b5434389b2 0x2e442ac45538326 0x155e275845b195a)) (q (w 0x156e49d8e8d1171 0x5cc0ff80e507fd 0x5412543ff865e 0x39425f400f801e) (w 0x31ba00ac17301aa 0x25442f984571c3a 0x204045824a82e7 0xe5c0d0832a8117))) (q (q (w 0x7ce0f981388657 0xe5e0e6807d03ed 0x12fe52b86691aed 0x19da2aec94311fd) (w 0x24222afc1cd023a 0x38941e541a98352 0x158e1d989448ac3 0x159e132806b14ad)) (q (w 0x3baa2b4c5b50c71 0x15ae25584b10c32 0x351c1d685190411 0x25a41bc842f0186) (w 0xeb62128c348413 0x5ac04b80dd0359 0xb0411481f68adb 0x5b613d816c8583)))))) (q (q (q (q (q (w 0x6fa0d4c1a90f9d 0x444198808b04e6 0x73c4be87390586 0x174a0dfc5bf082e) (w 0x17fc227427b8ad2 0x16c3dd4331892e 0x73c19782c90662 0x34da198c4970bfe)) (q (w 0x23c1a9444f8b8e 0x16d44734353810a 0x15a63b887bd0fae 0xcbc0e78d630229) (w 0x43c6a88ca2822b 0x16c1fa456f864a 0x101457787bb00a2 0x37822b8c1cf0a22))) (q (q (w 0x93c69345759b4e 0xafa105c20b0666 0xb2416286390cbe 0x1bb42e9420b8416) (w 0x93e306858f0b56 0x83215fcd6b08d1 0x9a465842c59076 0xba42698a088667)) (q (w 0x10bc5d98d4f0392 0x19720e4c37b06f2 0x1bfc342850708e2 0x7a412b819106c2) (w 0x1d40e48ac115ca 0xdec1bc842f07d2 0x22642eb847c8393 0x6541bc81c90b2e)))) (q (q (q (w 0x10bc03a8a690ffa 0x3b840eb41c992e6 0xba45d241d79a6a 0xdee18d820c83d3) (w 0x33041c080391959 0x21c2e14039830a 0x303c3de407d80fa 0x52407586c910ce)) (q (w 0x11bc1588ab308b6 0x11a63c0856a810f 0x219c2c78c6b0149 0x534247830700fa) (w 0x61422d84190b92 0x2fa052c5b50c1a 0xe7c03e80a70492 0x94405283b701de))) (q (q (w 0x29e07a84be814b 0x39424580d513a9 0x3320a6c45b0232 0x3a0c2c1a50802) (w 0x662ab800f8032 0x123c16583990461 0x2752118c1cf10ce 0x92600780eb01b2)) (q (w 0xb3a128c0e50495 0x275c12542cf801e 0xbbc521430790ce 0xede1788ad0873f) (w 0x16404780350be9 0xd8c1c78bd3077e 0x22a01ac41d001e 0x105c0e781b317f6))))) (q (q (q (q (w 0x82c2d785c48833 0xb240e7863b1dbe 0xc4c00781cb0c1a 0x1ee2105c00f0396) (w 0x29ac72943138232 0x3c20c448b8df6 0x29142188a148833 0x1a9a25fc9050f66)) (q (w 0x35dc1908a5d1ab2 0x208c1d687510df6 0x252439b873d0e12 0x185436484bb1282) (w 0x18f447789410292 0xc7c07e89708977 0x141e07087db1046 0x2552043c3c5010d))) (q (q (w 0x1bec3c2833b049e 0x18540438715149e 0x2414306894911de 0x3c1ee85c50072) (w 0x123415e8638849f 0x32dc58683730b6a 0x24bc289850d150e 0xaf649c860d08b6)) (q (w 0x293c18b878504f5 0x23bc30a8087049e 0xe4482860d1292 0x21e1ee85c507da) (w 0x28443c0874d0ad1 0x1bd437b86f90eae 0x1e143b8424f8de6 0x96c1c383bd149e)))) (q (q (q (w 0xcfc282870705c6 0xf142178d770676 0xc5c075823084f7 0x14b40e7824f04f6) (w 0x11bc043892f057a 0x22dc2e2845b1282 0xf741f383ed0a0e 0x2524482842f0976)) (q (w 0x208a043c63d0072 0x1f6c45b82319cca 0x16bc0e5424f81c2 0x3c306833b12aa) (w 0x9ec18b820a84f7 0x292105c0eb10ce 0x2c2052c039082a 0x1140b1868104b6))) (q (q (w 0x18e418b8d77067e 0x17140778823014a 0x18344a0824f0416 0x1d4435186e70df6) (w 0x10bc27e874b0f02 0x12fc05a8949120a 0x11607087db0072 0x255412d83bd0455)) (q (w 0xcec19f850505c6 0x13f43a886fb0c1a 0xb2c14e8632814b 0x22dc07581cf10ce) (w 0x29418b8823063e 0x10bc22d80450a5a 0x12544a48039120a 0x21c1e484910926))))))) (q (q (q (q (q (q (w 0x2bfa022c63d0952 0x13f41b9875112ee 0x112043c42f14fe 0x295c09740458c76) (w 0x1bec349848b1d7e 0x2854411875100d6 0x23bc4a084d109fa 0x2b6c18d8560814b)) (q (w 0x131405940b1973a 0x3b7c318860305b2 0xdbc33183f70a26 0x122464f824b0f4e) (w 0x183414280d50f82 0x116c2368c8f0072 0x17d405284888167 0x10bc64780b30fb6))) (q (q (w 0x116c4008039120a 0x92a052c63d1292 0x2ce22d80d50cc6 0x11602284a90149) (w 0x29600885130949 0x1f6a022c63b0089 0x58e40080ef81c2 0x208c105c0fd1a55)) (q (w 0x58c17888b70512 0x8ae022894d096a 0x1c6c5ce80f5047d 0x1be4346874d03c6) (w 0x3d61788cdd0dea 0xfe41f880bf097d 0x2ac14d853d04e6 0x2bfc2a2841b048e)))) (q (q (q (w 0x13442e280eb1602 0x138a055c00f0252 0x3d418b80ab191e 0x2504482822b1046) (w 0x200425584b111de 0x253425a816308b6 0x201a055c4a9008a 0x121416540bf8bee)) (q (w 0x2f6c2a1897d05aa 0xc5c18f88b7039e 0x2414477894101ea 0x2ac41185bf082e) (w 0x12ac2588163017e 0x1144a684b51002 0x34c37e83da8157 0x9942b08d8706ee))) (q (q (w 0x1bec50887810682 0xc6c3a887490e96 0x78e202852482c7 0x2bfc5808587116d) (w 0x8ae07588230492 0x13cc19a80ab0cb5 0x219c62040ab808a 0x22d404388a6847f)) (q (w 0x323c1ac84d1047e 0x3c63b816508b6 0x93c11f87c2849f 0x32d40708c8f02ca) (w 0x93e007845b0e4a 0x1ee441080871029 0x134412782f10b0e 0x38463b835902ca))))) (q (q (q (q (w 0x7342a2424f801e 0x161c3f48867047e 0x323c12780070fbe 0x3c178816508b6) (w 0x9ce1b18380849f 0x31dc13984b5049d 0x93e00784a902ca 0x131441285871171)) (q (w 0x1f7407086310f26 0x93c483894b010e 0x31dc268835904e6 0x3c00384a902ca) (w 0x3d40b184fc810f 0x37a0b1c42f05e2 0xc6c2b08d450ce6 0x58c07a84db0642))) (q (q (w 0x1140434163885e 0x11605583570156 0x1a4c4658bbd14ad 0x273c3a8842109b6) (w 0x3d418d832106f6 0x3cc143883c810f 0x97c0c68aaf1622 0xc7c45b80870436)) (q (w 0x23bc4a082f101ea 0xed43d340ab801e 0x2ac41140f591ba 0x200411580ef120a) (w 0x335404340ab85e2 0x1d470b898b031a 0x64c5378846810f 0x13c41b788fb01df)))) (q (q (q (w 0x2acc04388fd038e 0x1c178846f0b0e 0xf42043c35909a2 0x1a2c0c68193079e) (w 0x384c09a8e0d0842 0x205440880751c2e 0x59463b84d1010e 0x12ac055800f05e2)) (q (w 0x12a402284b50962 0x8ae3218380810f 0x59463b824f86c6 0x12ac0558087001e) (w 0x12a402284b50962 0x1fe407087d2810f 0xaf64f087d084f7 0xaf4115c36d0455))) (q (q (w 0x31dc1ac827b01de 0x3c00382f102ca 0x12c425580ab010e 0x21e02284a9096a) (w 0xe44a48e171209 0x11426880ab8c7a 0x1ff215ec087129a 0x1b241f383ed0e1e)) (q (w 0x13d426a84db04d2 0x11431e80ab1292 0x21c4a688ef1282 0x24e415e830b120a) (w 0x89c4a440ab9046 0x21c4a682bd8c7a 0xb2e0558905008a 0x11b42868359075d)))))) (q (q (q (q (q (w 0xb4243892f116e 0x12a440080ab0596 0x2522055c45b008a 0x1a4435b86f916ca) (w 0x3a2c09a818b125e 0xbbc48280751c1a 0xb2c2978bd28597 0xb2e0a4845b0252)) (q (w 0x241216ac63d1291 0xd6407742bd857a 0xaf4016892f08da 0x2ac17782cb1272) (w 0x253402284a908b6 0x16dc3f040ab810e 0x1e0417c85dd19b2 0x2d9437986f713be))) (q (q (w 0xaf61778269085e 0xb448288ef05aa 0xbbc1ac80ef125e 0x24e44a680e11002) (w 0x11b405984b3095a 0x116c0708c8f1002 0x1f6c04380450952 0x1b0468540ab8156)) (q (w 0x16f43af82ed05c6 0x24ea165c269108e 0x1c04382d98c76 0x93c48342e38156) (w 0x31dc07087dd044e 0x18ec007894b02ca 0xd9c483424f8952 0x12b44fd8931057a)))) (q (q (q (w 0x200c3c98c770966 0x93c25488f31296 0x2ac04380450c76 0x4640e9404585c6) (w 0x1484300851e83a7 0x2a0a127cb050232 0x21c05580450b9a 0x314c1398046808b)) (q (w 0x3c0b28c7709d6 0x11425480e10c86 0x1c009851c810f 0x33b41b180a48027) (w 0x17d40788545193e 0x116c63b8c8f0cda 0x21c25480a5800e 0x3bc11589188157))) (q (q (w 0xd641cf80071236 0x3c0b28c7707f6 0x22c62d40f18c8a 0x323c06a824b0a06) (w 0x9ce007845b02ca 0x12a404380f10155 0x19243924087808a 0x21c491845b1722)) (q (w 0x159c09a40ab808a 0x1a2c19d8341025e 0x14bc3c840f18de6 0x11449184a908b6) (w 0xa12055c0870156 0x2ac3c8828581ca 0x11602280871246 0x1d43c740879bde))))) (q (q (q (q (w 0xd5c11f40ab908e 0x186476c868a857b 0x228407e8e7d025e 0xd8c45f80ab057a) (w 0xdbc0088cb5118a 0x13bc27883590496 0x323c05280d9101e 0x231c22d816518ee)) (q (w 0x3c00384a911a2 0x31dc1158164814b 0x11a434740ab801e 0x8ae73e812f05d2) (w 0x21c56486470149 0xac1b040a5808a 0xb8e02289a0857b 0x4c45fd808f107d))) (q (q (w 0x252047c00f039e 0x3ac40040958b6a 0x248c043894d096a 0xaf415342ed814a) (w 0x1a2c5d489df054f 0x126a15ec34d00d6 0x4bc17d868b033a 0x3f414482bd1cfa)) (q (w 0x67628a8823129a 0xaf62a8832f060d 0x1b0c35586ff0339 0x23bc4a084db0da2) (w 0x248c4a4842f1046 0x10bc41180fd1922 0x8320cec9231292 0x226460985d30476)))) (q (q (q (w 0x25cc3c087510c4a 0x1a2c347869313be 0x24bc0978591085e 0x25244778941033a) (w 0x208c07e8923129a 0xeec20f822a833b 0xd8c49c883f0e06 0x24bc3d3803501b2)) (q (w 0x174124881f028a 0x12c4477819d120a 0x22dc07e89490956 0xbb441187db057a) (w 0x21c4a684b51002 0x29402288cf1246 0xc944e74035801e 0x3f473e897105d2))) (q (q (w 0x67417d8e7c833b 0x192c01a419d81fa 0xd60528045119e 0x1b0c4ef86ff054d) (w 0x2ac45d484db0d16 0xa2407e80cf1196 0x47439240cf80ea 0x134470b420d891a)) (q (w 0x22dc5468373041a 0x25042178823019e 0x2982067c94911de 0x24bc2648aff0d16) (w 0x33c482805d0492 0x12ac258894d1292 0x33e4a684b51002 0x114106c64b119d))))))))) (q (q (q (q (q (q (q (q (w 0x21c3ed8035019e 0x5d201ac0a51246 0x2e2043c4e509d2 0x33e01a80a5808a) (w 0x33a0bac7ef125d 0x59201ac0350c8a 0x38440040cf801e 0xb8c115c4b502cb)) (q (w 0x29605280351246 0x230c3f584b51325 0x3840528647008a 0xd60528645006a) (w 0x24bc047885f1209 0x3a44e74045834e 0x1d843c08c591ad6 0x17a4304860b0b32))) (q (q (w 0x288c51a87450e96 0x24142178a3f190a 0x1b0a047c8ef1282 0x1bfc4118463027e) (w 0x5445cc83eb06be 0x1a7c3ac874d1026 0x6643d0879b0f3e 0x24bc2c88b5f060a)) (q (w 0x24e404783a1005a 0xbf44778941006a 0x24142c882b2814b 0x1d1c3d08a3f060a) (w 0xbf465f866f14d6 0x22dc02282bc81d3 0x253417e80a501d2 0x248c01a88010c82)))) (q (q (q (w 0x396c48240459292 0x297c6df40a581fa 0x1e9c1b180d9107e 0x2e0c124814501d6) (w 0xd441180fd014a 0x296007845b1292 0x112074c8511dd5 0x2963ed8923014a)) (q (w 0x1c9211dc42b139d 0x11405288b70aa2 0xe44a640458c96 0x19a46ca8d76814b) (w 0x4d420480f700d6 0x1bec2178dbf0916 0x3de51f87510d26 0x28fc3a886e70461))) (q (q (w 0x248c4678949120a 0x22cc3d04231806a 0xe44a685911b3a 0x252401a802d125e) (w 0x1f6c1188045119e 0x3145e44231808a 0x36fc09a823905a2 0xcec72981510682)) (q (w 0x29c41140c585de 0x122c09a803f00d6 0x1d4437d86931b7e 0x24144a4842f147e) (w 0x25044778923119e 0x845b140a7806a 0xb44978039129a 0x25244778941006a))))) (q (q (q (q (w 0x121c40040218fb6 0x8c445b80a70042 0x863ed8045119e 0x29e345884516f9) (w 0x1d4427c814f09fd 0x1a4434989730df2 0x57c411414f8d16 0x1bcc3a38cdd09f2)) (q (w 0x53c178866f025e 0x18f44a6803511de 0x1140108923119e 0x119448240218fb6) (w 0x24bc10b80a4808b 0xd44008045005a 0x252401089230fb6 0x1f6c01a8044814b))) (q (q (w 0x1164a480211246 0xd8c22286cf023d 0x3ac0088b0101b2 0x9240a2881f15fe) (w 0x25342c888ed0f66 0xb449781930072 0x248c3ed80a5008a 0x11600789490042)) (q (w 0x241403a80a70269 0x1f6c49180450042 0x29e31e8044814b 0x403484110285) (w 0x2f9c33e8697044a 0x8341f2826715ba 0x2e9c182861f0c12 0x19c43d0815102aa)))) (q (q (q (w 0x2aec379868b14d6 0x253417e884515ee 0xb44978193014e 0x250401a8801014a) (w 0x11401089230fb6 0x233c3258044814b 0x4d40a78b7c814f 0x23bc01a890500ea)) (q (w 0x248c3ed80a7017e 0x8605280450042 0x862022c8cf0c9a 0x3c24140a5801e) (w 0x2fe00789e2814f 0x2bd206cc00f0ab1 0x3c6e4411f801e 0x866007846082bf))) (q (q (w 0x8a2118c00f0a95 0x3c1314229801e 0x98e007873a8473 0x6fa153c00f13a9) (w 0x3c0a241bf801e 0xace0078530828b 0xb020d9c00f0365 0x3c09842bd801e)) (q (w 0x72e00781ca8263 0x53208ac00f0229 0x1924010400f801e 0x355c2fa80ca829b) (w 0x104416940cb8042 0xc4112800100d6 0x1a5c3548e7913f2 0xb4436586c70cfa)))))) (q (q (q (q (q (w 0x1dd456e833b04b6 0x19c4379815102aa 0x2aec33788370d22 0xd428a80cb129a) (w 0x1f6c4a489051282 0x6022880105de 0x116c6ab85f5167d 0x19420840cb8042)) (q (w 0x5445358e371046 0x19c452487a104b6 0xc46ce8a4b0d22 0x32c4a685911576) (w 0x20041778001125e 0x1144778941006a 0x64a489050fb6 0x1c92018c2cf0041))) (q (q (w 0x196010845b1722 0x20d2000c14d0002 0xbbc018894d0c26 0x11401080351002) (w 0x5640a680650002 0xa142a240018042 0x32bc26886068043 0x253417e80350042)) (q (w 0x2004491800108b6 0x8407280b28043 0x2414491842f0002 0x942010c9491bde) (w 0x233c03d803181aa 0x19601c8020808b 0x24ba022c0450001 0x200402282170106)))) (q (q (q (w 0x1944a689490002 0xbbc2c340218042 0xe5a022c8011046 0x5dc2b982770346) (w 0x2040e681ad07ea 0x72c08c884d01ca 0x402288b70232 0x22da032c021066a)) (q (w 0x1344678882307aa 0xd0437c874d09f6 0xd449c806504d2 0x8440082ef0002) (w 0x248c4a48905085e 0x1ee022802080cb 0x1522040c39904a1 0x17fc040848f0c6e))) (q (q (w 0x2fec16482c713d6 0x1ec45b8119039e 0xee203dc0650002 0x1d3427d84d101ca) (w 0x1ec13483410df2 0xd4482842f00ca 0x200417789490002 0x3672032c9230042)) (q (w 0x208c2c8894f1322 0xb44978039129a 0x1ee1778949006a 0x22da040c4f10799) (w 0x84032807b001e 0x208a007c0011002 0xbbc3c880f31a56 0x200400780b90512))))) (q (q (q (q (w 0x22dc54480008043 0x192c007c00f0042 0x18f40074021919e 0x1ee022802080cb) (w 0x5dc13c80a90891 0x2a608c8d530396 0x13ec6d0842115d9 0x1d34379832102a2)) (q (w 0x2aec42283e50ce2 0xf7405480b385de 0x1944a685c51046 0x2bfc123805709a2) (w 0x250401a884d19e2 0x2414007880111de 0x22dc08c8021066a 0x15e491800100f6))) (q (q (w 0x403d8419116d 0x2ca02bc057001e 0x208c26885c507ba 0x2504477803519e2) (w 0x22dc02b8801120a 0x1944a6800100f6 0x3c32489230042 0x15405487a680af)) (q (w 0x4640d980810f82 0xe2404b8045116e 0x402b83a1001e 0x226a02ac021066a) (w 0x24bc268894d0326 0xd40468cf10c7a 0xbbc02b800f0002 0x15402288b71002)))) (q (q (q (w 0x15c0ac89230042 0x22a000c00101c2 0x3512007c13901a2 0x118c42184fb09aa) (w 0x861358435189a 0x1560de831f0499 0x64c30d89d91a39 0x29ac34f80c480af)) (q (w 0x1ee17e835480cb 0x19ba040c63b0001 0x228c07b88b905e2 0x2054ca3f0e8e) (w 0x191c00040b3851a 0x1e042cd80e8818b 0xba417d875712e6 0x28fc42f87470e96))) (q (q (w 0x23142c8850d085e 0x1c45d88c711a2 0x35a4005823e8197 0x143c50185450152) (w 0x1c6df80f315fe 0x1d1c4b98563085e 0x2cc06280cb147e 0x2e0408001006a)) (q (w 0x1d1c079878b09f1 0xbc40a7866f025e 0x23ac4a58647119a 0x401a80810016) (w 0xbc436a84fe8017 0xc4c19c87b68153 0x1f0c1cb85450e4a 0x62c129825b0f4a))))))) (q (q (q (q (q (q (w 0x304c44580d310b6 0x1d643c0851b18fa 0x1e6c3ce8a6b0d3e 0x346ce835b0f42) (w 0x164432387c505e2 0x1f7405987d10a1a 0x1f4c3ec842f0102 0xd400581e70faa)) (q (w 0x2a0a005c001000e 0x2332059c615161e 0x4d40a780c58c8e 0x2c3c4a588eb00ea) (w 0x10e430240b38166 0x191c1b287c48197 0x2cc31d87dd0fb2 0x2e00080350016))) (q (q (w 0x1c941af83dd099d 0x96c36684cd0e0a 0xd0429a88a7062e 0x1bec53588b319ba) (w 0xd640cc87a118ee 0x26f40068b5f0c46 0xbc441b828d11f6 0x23fc2798647117e)) (q (w 0x240c00381c711fa 0x401a863b120e 0xd9445f400d8016 0x20448389030c8e) (w 0x401a800b001a 0x19bc07888188017 0xd446d88c305e2 0x23e2006c00118a6)))) (q (q (q (w 0x130c00840818c8a 0x32043c4e9010e 0x1f3c490891d0c8e 0x191447c80010016) (w 0xb5a005c0010016 0x280c07084d1076e 0x39400e400d8c8e 0x36006801d822e)) (q (w 0x191c46288d10b22 0x10bc31d8113051a 0x1e4c4d884fa8167 0x7450180e109a2) (w 0x3200ec42f0512 0x3614688b91472 0x34622d81190a3d 0x10bc059801d0019))) (q (q (w 0x36068863b0226 0x23344108a211169 0x191c068800d1296 0x216c455400d8c76) (w 0x36743d080d114d6 0x230c48c8c530b22 0x191c01a800d1242 0x360058001051a)) (q (w 0x140465982310761 0x2c000800d04e6 0x20542c388a6801b 0xbc432388bf01a2) (w 0x3445f863b120e 0x3600580010c8e 0x74a00ec2a5197d 0xedc00e40b382ce))))) (q (q (q (q (w 0x45c57f837301c2 0x7632380e50496 0x231c089863b11a2 0x2282074c647000e) (w 0x3a632380e901a2 0x1c49d8a211039 0xf5400e882481ef 0x3a4089863b01ee)) (q (w 0x3441b288b8803b 0x1ed4059880281a3 0x18ec06840b39172 0x208200ec0e9003a) (w 0x32a02ac93700aa 0x252a065c007049e 0x2334003863b00aa 0x7406588b50c8e))) (q (q (w 0x34000800b006a 0x36000839d0017 0x7659c89f30609 0xa8439284511d79) (w 0x15667683670aca 0x3842065c1591241 0x273c0508a5901f6 0x28612b82611b06)) (q (w 0x17742ea842b1ad5 0x62c0c6852b0b1e 0x6e46a2801c81a3 0x3444fc81e50bda) (w 0x4f409f813b0142 0x19c4231881302a2 0x1a2c35c87470efa 0xedc40788451576)))) (q (q (q (w 0x15941b380550fd6 0x265432388c91176 0x209200ec1df071a 0xa240de8e6f17ba) (w 0x1c45c893b1262 0x3a632388c48143 0x4202bc057115d 0x1dbc0a282a11366)) (q (w 0x16443f7805713d2 0x207c22d80a101d2 0x7401c81df000e 0xedc29d8a0a80af) (w 0x231446887ef08b6 0xe400e80570c8e 0xe43ee401d83be 0x740ac82da80af))) (q (q (w 0x4fc068401d9592 0x1e040a882ab027a 0x1bcc37b869913be 0x200c41283d304d2) (w 0x1c49d894b11e6 0x1a45e140d18f26 0x297409584fb0cf6 0x3684133815b02ba)) (q (w 0x1bcc1f2881302a2 0x208434886710e9a 0x184c55d866f0ffe 0xd9c02a879301a2) (w 0x744d5863b0aca 0xc342a983a480ab 0x24dc45a892d0dba 0x1c05082f106ca)))))) (q (q (q (q (q (w 0x28602a801d0c76 0x24c403b8a0b1005 0xa411240d19296 0x19c42f6881301ae) (w 0x64c55d80ef13f2 0xbc438c86f3159e 0x1ffc124882c8053 0x337452e867b0052)) (q (w 0x208418687190de6 0xbc41b28937125a 0x116c01c853b01a2 0x11bc1588ab3000e) (w 0xa600e80550142 0x1914490836518a5 0x15a014c029003a 0x1f6458287d10f92))) (q (q (w 0xd4006801d0052 0x114a006c0010016 0x1eaa00ec6470742 0x188c1db802102ce) (w 0x2d443a3877d03d2 0x16440c9812903ce 0x230c2c4875b0f3a 0x22840bd8645101e)) (q (w 0x74462899513d2 0xe7432381df071a 0x2c041800c803b 0x1f2401c893a8043) (w 0xa60038937124e 0x1f2402ac63b1049 0x15e01483d51036 0x22b43e480391171)))) (q (q (q (w 0x8d41f940a180ae 0x126429d858f0c02 0x10d40d8824b03f6 0x2cc06e815702ce) (w 0x27ec17082ef0f26 0x18ec1b289310326 0x28408c817b0026 0x74014864700ae)) (q (w 0x191448c4057873a 0x2843e48c528143 0x15e00e839d00ae 0x1d6c4528c0d1d9d) (w 0x182430583410af6 0x1bcc3a387630db2 0xbc438c82ab13f2 0x79c31d88211296))) (q (q (w 0xe740c9801d0252 0x15c49680cb0a1a 0xe7400e80210052 0x401a800b001a) (w 0x208a000c0010c86 0x36217800b856a 0x9a466c801b0efd 0x22dc0008796803b)) (q (w 0xa61518d248043 0x912010c0210fb5 0x1201ac1050512 0x1b94348802919ee) (w 0x135c26c83cb006a 0xbec17481050962 0xa61cd88ce800b 0x24544a088ef000a))))) (q (q (q (q (w 0x445b87db120a 0x76a002c9a10042 0x277c348872f0046 0x24aa02bc6e10dca) (w 0xd41928e61056a 0x12c402b82b91a62 0xba40828289085e 0x84002839b05f6)) (q (w 0x24544a088ef116e 0x448288cf1292 0xa7a002c9a10fb6 0x16c04a40578002) (w 0x24bc39283590a72 0x180420282c908da 0x73c24b83310bfe 0x2004005832f1292))) (q (q (w 0x448a842f096a 0x12a448289490fb6 0x16e46789a10736 0x5b42368a451821) (w 0xcbc48284970c02 0x10bc02b800b012b 0x44828949122a 0x200417084a90fb6)) (q (w 0x1402d839b05fa 0x1649c89a1119e 0x233c00284ab0735 0x3a0448a40059342) (w 0x13c48a400b8002 0x233c027c64d0002 0xd34001856e80b7 0x25a46838d49006a)))) (q (q (q (w 0x1d14373869314d6 0xbec17481050ea2 0xc54b839a8007 0x25244a088ef00b6) (w 0x22dc0028905119e 0x8400089150fb6 0x2c41140039342 0x325400b400b8fb6)) (q (w 0x2542ff816d0542 0x10bc19781cf092e 0x1e040e48949120a 0x1d243a586c11422) (w 0x10bc27b87510e8e 0x24544a088ef1246 0x1f6c00089051292 0xbf440082e10562))) (q (q (w 0x24e4027864d0016 0x144d088cf0006 0x1608285368007 0x208a00bc4b5011d) (w 0x2454491802184b2 0x24144a487db0002 0xe46780030c9a 0x34e4021804b168d)) (q (w 0x12c42558289006b 0x12e11e84c68087 0x29ac4b98d491a0e 0x13e3c3877d0ef6) (w 0xe842c88d7f0085 0x245445b804f020a 0x34c2021c9410002 0x1b9c53589730096)))))))) (q (q (q (q (q (q (w 0x293423f87310e52 0x22dc08289410086 0x29da021c001122a 0xd4025c40d084a) (w 0x67201ac1050512 0x10c01a8ab7084a 0x250447784ab0962 0x245445b81050742)) (q (w 0x237a021c5910002 0x208c0518c81006a 0x24bc2c880570086 0xe844a4894100ba) (w 0x245445b8105129a 0xc3ed80290002 0x448a893902fa 0xa741a98130806b))) (q (q (w 0x95c3c44043892e 0x12c69c89cf00c6 0x12c441180ff12be 0xe844a088ef0956) (w 0x64c02b85910fb6 0x24bc3f782fb05d2 0xc01a805d0086 0x5f44a68949119e)) (q (w 0x12e00089151272 0x12c5a8874703e9 0x24bc2c880430326 0x253400188cf00ba) (w 0x245401a893902fa 0x233c1cd89490002 0x10e62e8978806b 0x1d5c56a83491731)))) (q (q (q (w 0x370c2c8812f0d16 0x12c441180ff0097 0xe8448a89410956 0x252430a805d125e) (w 0x1f6c00180351342 0xd6467839b0002 0xb449785910085 0x27c4a48001122a)) (q (w 0x15c00089151342 0xe6c00187db006a 0x27c73f4003919e 0xbc400089151b72) (w 0x10e28881e2806b 0x24540be80351299 0x24e43ed80030002 0x1acc1f08744806b))) (q (q (w 0x21f43348d251d5a 0x3e46e6806b1bca 0x10bc4c684b30206 0x2452027c379151a) (w 0x24144a480010042 0x16e1eb812e8043 0x1766928de5043d 0x16b2035c2ef1cfd)) (q (w 0x1ac6e186c912fe 0x1a4c535802280d7 0x115c22c87511ba2 0x237c39384f90be6) (w 0x28c4644402380d6 0x250447780570046 0x8e4a48001122a 0x1ae06184251399))))) (q (q (q (q (w 0x448a809f0045 0x317c258804a8047 0xf64178894100ae 0x12e00089150b22) (w 0x21f441383d10e8d 0x16445af81990096 0xb4497802305e2 0x250447780210742)) (q (w 0xd400089151292 0x8670f80030fb6 0x3c4058859707a1 0x8e26e84df05e2) (w 0x8a01ac0751a01 0x241441188ef1282 0x25240018021129a 0x39fc00089150fb6))) (q (q (w 0xbc400087db122a 0x27c0018021129a 0x12e00087db122a 0x24bc2c883d11c65) (w 0x252448a804b005a 0x253400080030fb6 0x19cc1a040038042 0x12e10680028043)) (q (w 0x15c047c6491245 0x18f400140958006 0x2540054003929a 0xe025800305e2) (w 0x289a005c2750149 0x17742ed81410b6e 0x25a461f861e8097 0x2a5c3a3874512e6)))) (q (q (q (w 0x24144a480030456 0x267c02b8001122a 0xc1421a8b2c812b 0x5bc40087b3096a) (w 0x1eca04fc00302d2 0x36bc04d841f017a 0x1a7c3a6881309f6 0x12d418287a10f3e)) (q (w 0x384093880100a6 0x27c28581391a7e 0x24bc411859109b2 0x448a8003005a) (w 0x252404a8053812e 0x192c001899f119e 0xb40ba409b919e 0x267c4a48095013f))) (q (q (w 0x256467864b0136 0x165204dce031229 0x28621784f70426 0x448a80030456) (w 0x2c408a89388163 0x192c48280031292 0x208c26c810d116e 0x233c0008915133e)) (q (w 0x14c00140b1812a 0xcac0e540538652 0x208c08688b703fe 0x252413e83890402) (w 0x2454058809700a6 0x3cc46780030002 0x34bc23c4053812a 0x2c62f585970cd6)))))) (q (q (w 0x26e000809b0129 0x187c311801f0161 0x7544b989690b86 0x2a5c49c87470e8a) (w 0x41c0858a090142 0x10bc4a088ef09b2 0x8ac41189051292 0x26c45b81ff1402)) (w 0xc0008915133e 0x192c04a80f3119e 0x1f919e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,16644243509),(2,279805582297442755326731804697),(3,2040039),(4,61146779985817524549330004855967055916),(5,869296994543583272),(6,74957570217164664700477465),(7,720662262310944808),(8,14631420108),(9,1121514516997365801),(10,1013416031312617512),(11,614078710388724329625340575773),(12,15101255732),(13,8539149489011801589452036743962649),(14,153825908822542031559765264096823915913241),(15,9150485833816021106741),(16,4169450593402942357552),(17,1393950400152210199017582229155915950406705174),(19,15384854802590412783621),(20,16643784768),(22,16644874441),(23,136354811420724),(24,1253510),(25,4787215711312213236697871264686121),(26,279800745708589962037226102809),(27,3210026233041367851037),(28,139104328802505),(29,127008962437172),(32,89464680079549716725309476),(33,1062976521021718568),(34,1116978473857376309),(35,67707778899177176229191776),(36,1031430429486719028),(37,33618195150983287096980117517615909743680362659888),(39,10323037393357477930195081347768972655279309299737),(41,9150021944912191594536),(42,16711122974),(43,136345952182325),(44,70126220915305778919956615),(45,20771337624602265345131657250776227862),(46,11419163621355655159412665086562149405566517321746),(47,69823804943402543954854023),(50,39555456560633190313606632417254024018531736330265),(53,4169428084752600719439),(54,8560325195776761331845),(55,436896997912944648),(59,4169419059958408093725),(60,178279083316243392578520743945),(61,4612235510913610194973),(62,1080944184649654312),(64,136902620217416),(65,15369576601),(66,110510113611816),(67,1031448024693031127),(69,84122438541352),(70,16175112393),(71,16644972640),(72,84122371432488),(73,37783101282034713646080029),(75,110511187370024),(76,7708202052238864384415947920293948),(78,194069641224217),(79,74960816970236719926779945),(80,2535581006038756245751482861297724),(81,37783101264014817846616089),(82,12483674284),(83,106115557081140),(84,4612122918174146961461),(85,136904567390423),(92,16644841536),(93,3579082729299496067097),(95,12819292332),(96,563003285842878534),(98,136905304703040),(99,15827698255900247826451),(100,125907571359796),(102,8560081975006121230376),(103,14899970263),(105,13577312604388663615561),(107,37782916814576383022219300),(108,13355761716),(109,1204276),(111,53171655395067583412431608611286155295),(113,10268745780),(115,4169401060402500149265),(116,136904499298368),(118,29231426695657081005162058595497782128414097358879),(122,9150670555079096615127),(128,95118829191208),(132,14647106643980540108804),(135,12617996332615961337863),(137,1121514518138265747),(143,8523413684433733386406),(144,15385147569556372815908),(145,1121520016971981000),(146,104465886666804),(169,255041944627720937812699455519),(175,14899929220),(176,487335527000796358574159869920458037362729),(177,11419241678048235381214007557580329948852114415641),(178,16644251676),(185,31243031957005462884253126987209399862195376168985),(188,4612122911576070422557),(191,103372308125991632708026390),(192,968389374981496855),(193,136348435513396),(194,72846230033291969760231464),(195,309519164669266573278274854934),(196,614078711089700586282214195225),(199,309519165776233361033744687133),(202,12101501009351378804744),(205,10773132750418941878276),(207,103366039732276),(208,95118829854760),(209,125905692565544),(210,125905154768936),(211,127008962027560),(212,123159664394264),(213,1080989819751440537),(215,279807395833728110513388732462),(223,1085494516071473192),(225,463918594066161671),(226,10846928735012546469897),(229,100616857894952),(230,100616522227752),(231,127005875298344),(232,127004801294376),(235,8892371100948827127849),(236,1035923583015108649),(238,9150666052579048063017),(239,16107044928),(243,548888),(245,7159945635359025090816309471682569),(247,59152937974807478257833098148273266694),(248,31133049917346786107006998),(249,8597006985051658960936),(250,1585403414786572375),(251,792724804889280552),(252,1044931881714614312),(254,1044926384022028328),(258,1031427681042202664),(259,13208377720165357707305),(260,309078004544822390431487492424822285914509659597193241),(261,2398346975799809400857),(262,16644972608),(263,2213848002167801323525),(264,26296534901072136656592904),(266,8993669172),(267,4612194980714175078429),(268,1031430430359216180),(272,963874786144092212),(273,18112881625602677411431079099828224049),(275,34155954870281758744846361),(276,12819341489),(283,4056858288658010304705499165433880),(284,1017928976788996268),(285,18777495616067495222860172621615841324),(288,20771459319061096181005341308726984712),(289,11806479219254303727645),(291,14429528199),(293,9798992004),(305,1044949476249731124),(307,11806479192864413949969),(311,277330607474187983474303238160),(312,106114751782952),(315,97318390079528),(317,126450682527768),(319,132503030603816),(320,1603336999258169389),(321,9150666052579047833641),(326,16711983144),(328,1396163716931960851),(329,4612172460519565484112),(330,12282388532),(331,124258908332084),(332,623959260669640769709443391543),(336,131956228079773),(339,968384434159108228),(342,12013838388),(343,103366375276596),(345,968374537145172100),(346,29319661219451688064376857),(350,57733181580107307199561768),(351,4103505915361062219786774462631271756716163116),(354,58488567378209362339718681320772435999),(357,153825244208546609238993194914345671344132),(358,33853944789819433645621292),(359,16980386007),(362,16980574320),(364,136904633712742),(365,136904230830144),(366,124258908332187),(367,20871061526),(373,932355636938809479),(383,15089999660526313381934),(384,16710942750),(385,9187487407805278101533),(386,14020088505352818434077),(388,103366039478324),(390,4612140932571649646633),(391,436899197472710678),(392,34155733464316877956636703),(394,13577312604387119865903),(403,1589839394448515101),(406,37783101264007120459997213),(409,11806425149669825126431),(411,74962256325242260932788414),(417,15237447501880391680031),(418,15385147569556373078084),(419,1540298698364862486),(420,32039854985043498058162180),(424,567611759503734255397161606097245829398557),(427,16712081448),(434,4612194975767178158121),(437,1015838),(440,53175367076025051668119190958271594549),(446,1062975412785160229),(449,1711436584387829820),(450,14942322109752514502662),(452,132506789158952),(453,123709689569481),(454,16710942784),(457,136354408931537),(458,16710983744),(459,6752301054681798467624),(461,16644579424),(462,16711753768),(465,563003286044237884),(469,74958012988549934130585622),(470,1585329197751590943),(472,1121518367436030152),(473,1711473419906539573),(475,864776898751209525),(483,72544109497576520995094580),(485,15053020595190753755202),(488,1878069771338522677),(492,563009333559517271),(495,1134975281656963095),(496,1022627332297918447693813170216),(500,13577366650331427348521),(503,14362550358),(510,1008916827986698336),(511,123708011634841),(512,132506789388328),(514,128108608659496),(515,1657386792527716400),(519,1657386791655301168),(521,128108474212392),(526,128108608430120),(534,1139547059596632116),(540,8855486620552901754921),(541,446469076843782571675321946165241941532690),(543,1117016417277452433),(544,11843102459536431374361),(545,1585335794821455903),(547,13614192578987347722262),(549,8560320698773867495464),(550,75264081870698852899004457),(551,1044962122311000199),(559,876646),(561,12987016787981905813535),(563,1000289707807993885983922102322),(568,126035128822244115048996883),(569,76171182117838041390915780),(570,106115154108468),(571,37783101313559910500605981),(573,1540278906820091926),(574,61147023387113680251499777186010087465),(578,122608969900183),(590,126035128804232467466305562),(591,855784546460819496),(592,562985691509088278),(593,900803494196871191),(595,15385147566807593812028),(604,262472305979671133941301526556),(606,8265109729453152141364),(607,9150485859656759230489),(608,100615582834820),(612,15385147569556372758569),(613,136904230961248),(624,262472306053458110236139733022),(627,136354543165644),(630,981896882443313287),(645,100616052613256),(649,15436906723),(651,34155880939179279707873309),(652,1711436586065436741),(657,747687707224186920),(659,110510717607976),(667,34155954870293305093595158),(671,5111761500255745718640966422413385),(672,34155954726160522683949078),(678,8560194574341714796584),(679,792724803009445925),(682,1085494517279801510),(685,623991299749632836744430034969),(686,1657456617690325089),(687,968374534258720808),(688,2292174755704676234238833057022001),(694,8301940157310250983464),(696,8523427204029648134184),(698,3813571723129328827618771260309728409155682308),(702,4169401060404647632904),(705,8486011239493997764656),(708,107599010140683813456879657),(717,13134644785966536564809),(726,1540284404982276118),(728,436896997912944662),(729,1135039063399170220),(736,63144820480369490933441471402446692412),(738,136354408882380),(748,15680241429891399680048),(763,1117025213169082503),(775,1126024165750923316),(777,37783101241484723941187625),(779,1445703312832929799),(784,15385147562958698979373),(788,1139534964633034804),(808,37783101282031964329943069),(814,1751936540138848260),(816,1769950938648330244),(818,9335097462319832473764),(820,1823994134176776196),(821,1842008532686258180),(824,3514653),(828,37783101313557161721536541),(833,3481873),(834,1751958533056086060),(835,1769972931565568044),(838,3449113),(840,3514649),(841,3547417),(842,138546787024920),(843,3318043),(847,3547421),(848,262474118556631218402674139167),(852,3252517),(854,3350821),(856,3252519),(858,940928126220081600452744232982),(861,3449129),(862,3481897),(863,136902620020800),(864,3547433),(866,14499618272979467206722),(867,1783483730447679532),(870,1842030525603495980),(872,14942340130748496445506),(874,1589839394113028149),(884,124826092304153396034289690),(887,1585335794821365789),(893,3547457),(894,3252549),(896,3252551),(902,136903559659584),(904,3481929),(905,1616836251590639624),(907,10920927390935567114248),(908,126035128835757662777286697),(909,14610298737421724516418),(911,15385147558008749203492),(914,16107413638),(919,3514711),(929,1711436584253612092),(934,3514721),(935,34155881087812912630276166),(937,1878056573977665577),(939,3416421),(941,3481957),(944,3383655),(946,15237402456538739040278),(947,3481959),(950,4169459609949992255536),(951,9297978754047796494389),(956,136903559970902),(960,3481969),(964,1771072098453726347272),(977,6247244621162532862840330309050374),(983,563012082338471996),(996,4612194980714980483113),(1008,307042076661112988414421516332),(1009,1116993323170717828),(1026,4612235513113841639501),(1029,1089588),(1043,1010265462141191375150966825026),(1044,4612122919273859915805),(1048,28412966809700322802835487),(1051,563012082002829357),(1052,139104865722574),(1053,1585335794821341257),(1058,1878069770600226845),(1061,1387164214124494853),(1064,1711436585126076507),(1065,1540278906014343187),(1066,12618036865012607426579),(1067,2150175606465101724096830399414301),(1071,37783101282034714921214012),(1073,13208364209366475923529),(1086,15089828501747556081668),(1091,104465886683271),(1093,111225787599526599590420497),(1094,1286196),(1101,37782510954696407897251876),(1105,1491011),(1136,900819985864597567),(1144,136349240836228),(1160,623986464415239727803475075113),(1183,3579091739246523285552),(1185,1657456611449118793),(1187,99143871148963304418385990),(1191,1441187618913443871),(1192,12618036868861838114889),(1193,136901411995702),(1196,8227684756620749119513),(1198,5111474263405697185459760263561257),(1199,423386198426460182),(1201,3579060201952221798408),(1202,12618009843414641926169),(1203,3164432269724704623774054180462616),(1204,3383639),(1205,60450460408816211336028227),(1206,3383607),(1207,1265580220942393389),(1209,3416445),(1213,2398324448454548594696),(1220,3121521),(1222,255041944922882352690147565590),(1223,1612349146651205702),(1227,262472003637517751443241058334),(1228,3579091739247999860806),(1232,1015872),(1233,33249260523596731722121289),(1235,2892097),(1236,34155733495842075348271145),(1239,1040449725517078678),(1244,564558692109422070631152033820),(1246,8855464086055177527368),(1250,3023207),(1251,4169292959169311481881),(1261,76171181775497390843240489),(1263,3416373),(1269,116010759012502),(1272,279804977834438360323194036232),(1275,3121509),(1276,4612235508163488948260),(1281,14899929238),(1283,2629929),(1284,4612122919274396909628),(1285,10537189489),(1286,684582881716527128),(1288,3449161),(1291,3579091732649990471688),(1302,906265804603555089398026919989),(1305,58491711198744486762382038505126961177),(1306,4612172460519632535612),(1307,37782510923156367232720925),(1308,8855464076159572877366),(1309,4868352776762629605346744353718407),(1311,1585329197751697481),(1312,4612235510914550038588),(1314,1117002668414541833),(1319,3514697),(1320,279803768023161519357078847496),(1324,1787965337157812228),(1325,34155733495824480477560849),(1326,14352044306644888551455),(1332,99136086609449551411879961),(1333,3547445),(1340,4169450602750603296816),(1341,12987070839973862776861),(1342,4169401060404648001544),(1345,16711123056),(1350,4169401049959085973529),(1352,436899746758729736),(1353,2287643984011888607240),(1356,21542150166),(1357,292768063860973590),(1358,11437274089914821238809),(1359,100061396803607),(1367,22065294554938933353062422),(1370,64987510945757365258231833),(1373,1927609366165815349),(1375,911234489795985226393683623982),(1377,137454121574547),(1378,1253428),(1380,136899398729752),(1382,11806425149670295044113),(1383,1441187618913329169),(1387,34155954870289455863029782),(1388,1008859098927800343),(1389,292766964349345814),(1390,1441220604597764125),(1392,136343133036567),(1393,328789163828887577),(1396,3800421130838347137049),(1398,2150128559605231334346751075393563),(1401,117657945956485),(1406,8412152194057900466201),(1407,14430027926),(1408,1117010917370028164),(1410,16711983305),(1412,1441220604597739537),(1413,15237474527328594370598),(1422,1135012671898640540),(1429,8855401035659521876039),(1444,309519165702405851792303161392),(1446,9298194926832661831741),(1447,9298059818841827450941),(1448,15385147566807594008612),(1452,123314603042287727034376258),(1453,1139540462862303411),(1455,37783101291044111051563044),(1458,1441214007528095785),(1459,202317723689008),(1466,292768064666279944),(1468,1261038134314082312),(1469,136343804436535),(1470,16644972668),(1471,13208332681418425950249),(1476,1261144238796775432),(1477,1589907011594821640),(1478,89464311009554755215458329),(1479,13208332681420103868489),(1480,123709488251015),(1483,15975303740284385574934),(1485,1603420021110743107),(1491,1711436584052023325),(1495,14020088501504192159789),(1497,1657386790648406055),(1500,11437274089915626545177),(1501,13209454080476299665487),(1504,12396716470724299653136),(1507,12101424440460527869977),(1510,1441220604597854239),(1514,309514328670817699280801996825),(1522,34155733486834874482630678),(1525,16980033590),(1532,1771072099553237975048),(1535,8191322758107861549202),(1536,1585335794821480477),(1539,3800421130838347161625),(1540,623959260669667796805705342998),(1542,1612345298024800335),(1545,13577366650332836921392),(1546,2292152473992968654439164059787272),(1548,31132238211059700178690070),(1550,14020088508101261893661),(1552,37782916652445147639242774),(1553,1765472634030112814),(1555,34156139337734042524713008),(1556,123709756727446),(1563,14698602694),(1565,14020088513050138124341),(1577,16711123040),(1579,1261055726500126728),(1583,37782510954696409709248534),(1584,1585320400987488287),(1593,153937466810393),(1594,14765670469),(1598,1603340847884836900),(1600,563003285842878486),(1602,4612194978516762697788),(1603,125909182669001),(1604,193520556818509),(1612,67798660490777699302040510613112242205),(1616,4501446951832616607794),(1619,16710656064),(1621,16912449632),(1623,122060220809351),(1624,1441187618577842207),(1625,14899929223),(1626,118211594215559),(1633,13208904638571102101542),(1635,137454121795635),(1638,1013430877135978650),(1640,13577312605486161862673),(1649,16711950460),(1659,15090697708023262289945),(1660,247607956756593339174915981316),(1661,1135030266232430748),(1667,15237433991081979469849),(1671,13577312605487772540976),(1674,689119468974743604),(1676,31133418915280303409061913),(1682,119687567288493311217205314),(1684,1400655222267109407),(1686,11363649248705133223965),(1692,262474119257666047147497807878),(1697,14905446623357811671084),(1698,309519165997544756919495245870),(1699,12101528030949210136644),(1700,15237433991081509568537),(1704,1540282755446136851),(1717,279808000370424893023302664236),(1719,10883889788148015767558),(1722,108211478923908318638039113),(1725,869295345343234198),(1728,132506655170758),(1732,1010270297401675909507230244912),(1735,7784962898852659322905),(1736,807160482324201356930176049158),(1737,13577312604387119996969),(1739,144295676237479092629783422816950273032236),(1740,2924897),(1741,436899746288967697),(1744,1441187617906696221),(1749,153937466613785),(1755,436896997979709465),(1756,136345952182359),(1757,3023169),(1758,309519165702405851792303161361),(1759,436899746758729750),(1760,309519165702432890982991708228),(1761,4169428084752130891798),(1763,13208377720165357772847),(1765,53171412006152339592386521244270780445),(1767,1080925489058750487),(1787,27649056790),(1788,9187527987482803634230),(1799,1080925489730412631),(1807,16980574304),(1818,391842307055493139),(1823,16979787800),(1825,1932097572630618143),(1828,14905446628856040898589),(1830,1441187619047596049),(1834,1581180),(1837,4169401060404647632918),(1838,507587455961990950708201242668),(1850,124825391327875843876003871),(1852,10773348923201055662093),(1853,3579060199205053390873),(1855,3468379732013882744854),(1856,3468379732013882794009),(1857,116011228913830),(1862,3800421132487614603289),(1865,8486511133003174191143),(1867,1585329197751574557),(1868,1585320400316342301),(1870,13209454080476500992079),(1871,122113314206249757130063927),(1875,13208377720165559361615),(1877,900773258164101192),(1878,1010265461698437987236542169117),(1882,69516444690103015127105561),(1883,99135717629532080812924953),(1886,1044949476249731207),(1887,1441187619047645213),(1890,475400108504501305866216349721),(1891,71115989949248703876587916558055432221),(1896,940927525705320017646215241781),(1904,132506655170695),(1905,1010196854899879905402200621122),(1907,63140865380791356107833936900438474781),(1908,31133418915284153847300127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c4a4809f1341 0x7e467864b003e 0x7c4d082fd02c9 0x384001401f8006) (w 0x256188882280a7 0x26e25a842f0151 0x39e40a184ad02a9 0x212c01386a90556)) (q (w 0xc6413286690d8e 0x35440878697063a 0x25a474f833b0682 0x1d1437d8a6b0d3e) (w 0x10bc27e87510e8e 0x28b2013c28905de 0x1f843b9818d0082 0x1d346878e990d8a))) (q (q (w 0x844b686bb0f02 0x1bd437b86f902f2 0x2d9428b82690de2 0x10614482ef085e) (w 0x2b342da8317066d 0x8e204fc33519a2 0x7dc2ff87e30342 0x171c16182c91d06)) (q (w 0x1db449c8253039e 0x183431c85b51aea 0xcd432d8905085e 0x1d143b0896909b2) (w 0x1e0404f87b30122 0x31843a886fb0e96 0xdc45b8949085e 0x245448282ef1046)))) (q (q (q (w 0xc279801f0002 0x11640858d6e8153 0x5fc6a383e1142e 0x1364477837912a2) (w 0x25a4482842f122a 0x17c41c8b5a8163 0xa74119822f11e2 0x1f8c16381f70bfe)) (q (w 0x2a405f827701ca 0xbbc04f87b30122 0x1d2c3c087510df6 0x24bc049894d039e) (w 0x284405889390ae2 0x10bc63087450e92 0xc4118037116e 0x448a801f120a))) (q (q (w 0x1db202fc94909e6 0x15240fb85b504a6 0x121408f808b0342 0x17fc14d829d0fc6) (w 0x73c26c82c30592 0x284400180b11272 0x10bc63087450e92 0xdc45b8949120a)) (q (w 0x448a801f1046 0x17e02f863100be 0x24625a88291331 0x6fc49c837916fa) (w 0x1364482800300be 0x7c4118037116e 0x15d202fc001122a 0x41c12f819112d2))))) (q (q (q (q (w 0x317c49f889b0e8a 0x12d44148c01146e 0x25245be84d905de 0x208c26c805f1352) (w 0x7c4a088ef05de 0x17e0008915120a 0x59204ac095116d 0x119a02fc00300be)) (q (w 0x134c17782890da2 0xdc0b2409f89ae 0x448a80031046 0x2d6a054c01f116e) (w 0xe5c1638233045e 0x72c0188277039a 0xbaa058c0e50fc6 0x2c441c803108d6))) (q (q (w 0x2c407081768163 0x1ba2058c0970a16 0x2d64576860908ae 0x13ec19086cd0856) (w 0x1d3475f8bcd08c6 0x1e843ca879f0df6 0x59425a8305106e 0x448a894111de)) (q (w 0x25342c8882300ae 0x7c19a80a90162 0x24bc4a4800309e6 0xe5a02bc05f005a) (w 0x1dc0b240b18316 0xc016892f00ae 0x15e4a4805f003e 0x1b43f1854d0061)))) (q (q (q (w 0x404b81bf0712 0xc02f80570152 0x56c201848080db 0x17ac3d081510b82) (w 0x2aec4fc8a6b0ce2 0x1c7c39486f31a5a 0x1c8c5e082ef0326 0x208c26c8a5d09f6)) (q (w 0x1bcc3a382670676 0xbbc25a830d0e3e 0x24544a088ef1002 0x7c2e683a10002) (w 0xb4497806d0326 0x15c31e894d00be 0xa400fc00301c2 0x137409f849c805b))) (q (q (w 0x22dc022802c80af 0x387a016c00301c2 0x19c67c4045803e 0x284406382a90752) (w 0x1bcc37a86f913be 0xc5c2948acd06b2 0xb2411682870bfe 0xf40e681f7058e)) (q (w 0x72c018821b0346 0x4dc28a843305de 0x23bc2b8893906f2 0x142c0b887b3120a) (w 0x233c41189151292 0xb400f8923002a 0xb2202fc0010006 0xc409b8317039a)))))) (q (q (q (q (q (w 0x222c3c386fb159a 0x1144a6805f125e 0x252428581710f66 0x233c40082ef120a) (w 0x248c0168003002a 0x3540454045803e 0x22a022c003008a 0x5ac007850b0222)) (q (w 0xb400f8923008a 0x31d4253400f8006 0xcf46de86f30952 0x7344f582c9062e) (w 0x4dc2c8826d0062 0xbbc3d9863f129a 0x142c49788cf02e2 0x25c4a481ab002a))) (q (q (w 0x248c007856d1002 0x1924001802d003e 0x1e8a007c01f1246 0x10cc05b80ad015e) (w 0x9a44a088ef00e6 0x1bdc34186f313be 0x56177800f16ca 0x11620f83e902c1)) (q (w 0x1424273836d1da1 0x23bc49c8283008a 0x277c37887611282 0x1bdc3c086f312e6) (w 0x1f2449782ef16ca 0x1ecc0b8863f129a 0x24144008823002a 0xc1ff88cf1292)))) (q (q (q (w 0x3c016801f1246 0xb745618146808b 0x17e22e8611199a 0xdb4019858f07a1) (w 0x17c21f850909ce 0x2d9437980450a22 0x25343e4892f05de 0x543d981710c7e)) (q (w 0x252448288011046 0x248c00183ff119e 0x56007802d003e 0x54019c4a906c9) (w 0x2524007863f129a 0x248c00183ff119e 0xc070802d003e 0x5600f89230c92))) (q (q (w 0xb610b81ab125d 0x6ac4678077125d 0x248c00a800f0ca6 0x20044a48003003e) (w 0x114016894c808b 0x7c491800f1002 0x14c4a480150006 0xe00f89230c92)) (q (w 0x1d4437d869300c9 0x7aa007c04f147e 0xa00aca7d0bd2 0xdc410401f8c76) (w 0x11618887de805b 0x245c21783270ddd 0xe32027c0011226 0x14e003893b0136))))) (q (q (q (q (w 0x35141468761040d 0x182c46284d70e8a 0x217c05084ff0bd2 0x12d403d8a350182) (w 0x10bc32388d105fa 0x14343a7405f86f2 0x10bc4a28931013e 0x2514013828d06f2)) (q (w 0x14c02f80370136 0x135c02040278006 0x9a44d4858309a6 0x14c02f82ef004e) (w 0x13c4518003000e 0xb44664027803e 0x7c02780270c8e 0x5403d40278006))) (q (q (w 0x12d41bc842f0dde 0x1e046b585da802b 0x182c2cc85970446 0x13fc03d8a350e96) (w 0x135c32388a10126 0x10bc25a80a109a6 0x22d445788b90ede 0x228c02780271162)) (q (w 0x9e00f8003000e 0x5646888bb0029 0x10bc4798945001d 0x12d436a86ee801f) (w 0x191c00a82ef001e 0x14ca007c42f0562 0x35ac3b087811766 0x1d143a584d71a8a)))) (q (q (q (w 0x17a430585990b2e 0x30451a84ff0142 0x1f7417e84b500f6 0x14c1bc800f03ce) (w 0x3a6402e400f885e 0x24442280f90e8e 0x23ac32388cd131a 0x24dc0008b2b127a)) (q (w 0x252c3ec8003000e 0x13c0138003001e 0x9dc058400f803e 0x5dc01882870552) (w 0x72c0f982c714d6 0x318407981b50ea2 0x191c4128ad71dd2 0x25740018605085e))) (q (q (w 0x79c029805f05de 0x3c00f804f0252 0x12a00ac003004e 0x165c1118a110f02) (w 0x182c26b87490e96 0x24427f8a350b0a 0x12d442f807b0182 0x79c02f82ef002a)) (q (w 0x14c1bc842f0252 0xc00f804f001e 0x23347078090801f 0x3c49b894b1656) (w 0x1c000804f0c8e 0x1f7a007c01f0006 0x1143f5401589b2 0x9a40e240278c8e))))))) (q (q (q (q (q (q (w 0x1c6c0258bb30d62 0x1d2c5858a110f02 0x285c27e87450e92 0xde421780c100d6) (w 0x9c00a80a10962 0x1fec32387eb076e 0x1ffc3fc88030fda 0x1c000800f0fe6)) (q (w 0xa32007c01f0006 0xc1477389bd040e 0x17a41bf89730ec2 0x290404887470e8a) (w 0x1c47e88d309f2 0x12d417e800111ee 0xc32388bf1206 0x1fc400088f71d56))) (q (q (w 0x3e00f800f120e 0x191c4618ad91319 0x24243fa80071236 0xc00081a911f2) (w 0x184c1ce400f801e 0x431d8917002b 0xbf425a870d0006 0x4489863b122e)) (q (w 0x83a013c00f0006 0x20c498402d8322 0x296464c40318fba 0x3a5c08180f910fa) (w 0xd2c1a78cc2806f 0x4d40f08b67006e 0x1a343c0874d0556 0x1bdc37c876113be)))) (q (q (q (w 0x2b6c37886f30dea 0xbbc016826916ca 0xe7400389a11506 0x18ec018402d8006) (w 0xc403b8a828063 0xc1ce802d1342 0xc12016c027001e 0x3a42c8858913ee)) (q (w 0x77c1c6839d160a 0xbf400a40318006 0x17b406b4015896a 0x303421b880507c6) (w 0x136452e84fb0e46 0x1d8c19d8acf1042 0xc3438c86f30e8e 0x24b4286839d0326))) (q (q (w 0x5449b893d160a 0xe8400180070062 0x12d417e8027001e 0x18ec4014015805a) (w 0x9c4dc839c804f 0x3c0018647160a 0xc0a00ac0150ffe 0x543fa80030742)) (q (w 0x1914001400f801e 0xa007c00f002b 0xfbc3e6402799c6 0x10bc15a881c805b) (w 0xde68c88248063 0x3024020c00705b1 0x314c48380010ef2 0x1de41ef8003003e))))) (q (q (q (q (w 0x11600f80030002 0x3af2008c43d0021 0xd9c3928dbf083e 0xc1ce80448097) (w 0x11640128660808b 0x28444a886af1a8e 0x1d143a4896907c2 0xde450b84fd007e)) (q (w 0x2b5c4188025885e 0x13641ce890706f2 0x79c0d4801f104a 0xc3bc8041008a) (w 0x2a3201fc9a10002 0x16b46c4404186f2 0x1d543ab89690efa 0x1a40f7866b0596))) (q (q (w 0x14340c98e350f12 0x3ac01e844d1262 0x251447982691416 0x24ec6e18041120e) (w 0x15940254045800e 0x1d7472188248097 0x38d43c4806303de 0x12c498850d0326)) (q (w 0x9a400780450952 0x24ec020890711e6 0xc0008779000e 0x116075844c8083) (w 0x1de400f83df0081 0x268401f80010006 0xfc6298002807f 0x106003827a807f)))) (q (q (q (w 0x1f72025c0e10f95 0x3c01f801f01c2 0xfe31d894a803f 0x1f6200fc01f0006) (w 0x9c00f404f81c2 0x43868002803f 0x14e323880e804f 0x9c26c805f8006)) (q (w 0x19e323800280cb 0x1600280250a6d 0x1944b58067117e 0xe740018027071a) (w 0x9600182db0006 0x58a013c001102d 0x243c46b802709aa 0x32140018007121a))) (q (q (w 0x7c178800111ee 0x58c40b4027804a 0x23dc64280270746 0x1c46b890f121a) (w 0x9400f82f10006 0xc0400140278002 0x172032c02709b2 0x157202ec05b01f2)) (q (w 0x172036c3b31312 0xcd4642806d1022 0x205426c801f05e2 0x94013806509b2) (w 0x39fc07f881c80bb 0x1740138003000e 0x19600f802505e2 0x1447f84a300b5)))))) (q (q (q (q (q (w 0x9c02e806512d6 0xe74012801f0252 0x3fc01140278006 0x247400089091032) (w 0x9c00f802511b6 0x3a9c4e280d28047 0x9c01188f880b7 0xbc474088188047)) (q (w 0x8c0008909003e 0xc1ce8027004a 0x470789128047 0x946e78e7e804b) (w 0xc00f80c505e2 0x8c49080011226 0x19c11388c08047 0xc003890d11ee))) (q (q (w 0xcc02240278002 0x2304488890b0067 0xc000802700ce 0x9e00f8615001e) (w 0xc003803111f9 0x250c4088a328063 0x1c4434987850e96 0xad45348715149e)) (q (w 0x3aac02ec379085e 0xf2c3468cf680cb 0x1ac3d783a30dea 0x191c45f82f116ca) (w 0x17447f88d300ca 0x9c00f80030062 0x1d1c51940318046 0xbac3d5405d8d16)))) (q (q (q (w 0x12a4150872501ce 0x191c4628367008a 0xc4653805d0992 0x3c00f8023004e) (w 0xc600183950006 0xecc5198dab1021 0x1be44b9868d0e9a 0xbc45b286f30dea)) (q (w 0x7c0138031066a 0x165c6c940278046 0x1d0c20784e10852 0xd400d879b0efe) (w 0x230c17882690f92 0x246c48e88db0c8e 0x5ca018c8f9000e 0x16dc2cb8a6b12d2))) (q (q (w 0x746c987150e16 0x6c3bf8379178e 0x218a00ec7c904d2 0x1d9c0f68eb706fa) (w 0x1cc439686c10e22 0x30ec4a8858f0b9e 0x9a403a860908ae 0x1da43978950806b)) (q (w 0x12e430f80990bd6 0x742118429006a 0x1f2400d89190f36 0x191c46182f104d2) (w 0x52447c83790062 0x1c48d891d11b6 0x9c000890907fa 0xc007801f0046))))) (q (q (q (q (w 0x9e68c8820803b 0x9c4814031926e 0x244c0018007126e 0x1b5427c40278002) (w 0xf2a01ac0450952 0x1d1c3b18cf71d3a 0x226c25887530d16 0xe8c01a892d0326)) (q (w 0x9c0ef82f1004a 0x23ac49e89131242 0x4011801d126e 0x7c0078003000e) (w 0x1bec5358370803b 0xbc41bc89470e2a 0x9614688fa8047 0x1ebc69286fd0045))) (q (q (w 0x10bc17884d709a6 0x3282011c1e7004a 0x11b4305828b08aa 0x841ac84a90ac2) (w 0xde42178dc110be 0xbc43d785910a1a 0x135c26981e70046 0xc180881500da)) (q (w 0x6a426c805f066a 0x7c00e8001005a 0x960708ac88047 0x1f42013c1490081) (w 0x35aa01ac0e1051a 0x65c52c872908e2 0x2d7c01e89511346 0x1c6c236872508aa)))) (q (q (q (w 0x370402d835906ba 0x1b401a850d0b22 0x2841bc84a90962 0x79c2178a09004e) (w 0x9402582f1066a 0x7c016800f0006 0x8c000801d0352 0x2b22011c003073a)) (q (w 0x3c0708003003a 0x411b802c804b 0x94070801f05e2 0x8c00e80010352) (w 0xcc3e84001801e 0x269c27d40278f92 0x9407080268067 0x3c00180230002))) (q (q (w 0x74027801d003e 0x2032000c015001e 0x190c001400f9a32 0x9c400540018002) (w 0x2e22280108007 0x2b12008c4b11dc5 0x2141df40158002 0xd9c06484130722)) (q (w 0x406d401d8002 0x157c4058214803f 0x444640238002 0x190c55a894a804b) (w 0x314c00a87dd08b6 0x25341468b05120e 0x4e00982b2804f 0xd600a828d0fb5)))))))) (q (q (q (q (q (q (q (w 0x2ee2020c28d05a9 0xafa022c0fd05be 0x12cc256868f0f02 0x4bc147826504b6) (w 0xc7c0228a9b1b7e 0x2004411842f01fa 0x22dc4518515004a 0x10449c88cf0046)) (q (w 0xa344828027006a 0x113c478401d803a 0xa5c332801f014a 0x742888405034e) (w 0xa340d2802708b6 0x7601386410002 0x7401ac2cf1245 0x38fa00ec027051a))) (q (q (w 0x12e0138041802a 0x2fe2027c63d004d 0x6f460a8a510302 0x176217826900ea) (w 0xbc48282271271 0x6dc42b405f8002 0x2a4417282f30816 0x9a44e38a8d15c6)) (q (w 0x22dc2178075182a 0x94400805f0076 0x23bc4a0804f1292 0x740178905119e) (w 0x9c01a80010096 0x7672a80270c76 0x36fc34884b31d8d 0x12013c10518e6)))) (q (q (q (w 0x18f44a488ef1b72 0xd6000802f120a 0xd449c803b0129 0xbc482863d1292) (w 0x7448a80150fb6 0x387c00088cf129a 0x344a44035929a 0x1f6c01789050c7a)) (q (w 0x253400e8915002a 0x253470f8001006a 0xa3401ac94d0c82 0xd458289068097) (w 0x1f7400e8779006e 0x1c49d8c53002a 0xd200ec04b006a 0x11f200ec01d0c76))) (q (q (w 0x365a01ac5dd04ae 0xc9428c84df09ba 0x1d941d3834708fe 0x4344b482b11146) (w 0x12dc5d38034806f 0x6dc6a140358b2e 0x1b32025c2bb056e 0x1b440258323064a)) (q (w 0x12e15888a30796 0x13e22b84af00ad 0xdc1ba80350095 0x2afa01ac10d07d2) (w 0x1dcc10182610b32 0x10a421186c50096 0x228c086804f006a 0x1f6a01ac9730562))))) (q (q (q (q (w 0xd1c1044037802a 0x13e000880a8097 0x200202bcae1006d 0x196000805f911a) (w 0x6d44118d291539 0x19e00e82f7006e 0x184522827f0309 0x1940338b890002)) (q (w 0x401b802f1292 0xc6418e82cc80cf 0x1d44311833b1076 0x1a4c4b789730df2) (w 0xbdc033868b0d22 0x7428a8065096a 0x834000802f120a 0x4ba033c9231292))) (q (q (w 0x1bbc3a8869300ae 0x19c21780251002 0x241401b801d1246 0x60a02bc001005e) (w 0x15c027845b1722 0x208a033c001122a 0x1b6491806b9cf6 0x37da039c64900ad)) (q (w 0x1de1bc81050eca 0x2414033803716f6 0x1ee0008939005e 0x10cc13685b50bb1) (w 0x4cc3d985470d1e 0x334030807d00a2 0x36c11683c703a2 0x112c2c783f70b66)))) (q (q (q (w 0x1ec28884050086 0x24140d2801d0c2a 0x19c01b802f020a 0x2e400080731292) (w 0x11ec6c8404380ae 0x296422c829110a6 0x41415888a30e02 0x280c614808680a3)) (q (w 0x1a1c1bb8c2280af 0x17c410e8b7f0a66 0x1d8435e82b9171a 0x1a3c192832312da) (w 0x2de45498bf90d12 0x1d44a0882301fa 0xbc48281bd006e 0x1d42be80010086))) (q (q (w 0xdc0178043120a 0x4032801d096a 0x1844277863880c3 0x19e07a85bf03ae) (w 0x19c4a48b8b147d 0x7425a80611272 0xbc48280750562 0x245403280370086)) (q (w 0x6449140618002 0x186000891500c2 0x24e477080d91b01 0x10c01b80611d1a) (w 0x19e000802f120a 0x25b44a080351045 0x1c443c0875114f6 0x1a2c344868f0d26)))))) (q (q (q (q (q (w 0x252474680750266 0x2004021801d00ce 0x1844828105004a 0xd60008037005e) (w 0x25cc4b48a110095 0x29ec3a387450e92 0x221a021c379061e 0x7340fc81fd0452)) (q (w 0x46c08e824a8097 0x7da030c057009e 0x864053888704e2 0x40e68205034a) (w 0x127c114839680cf 0x100446789490312 0x23c41bc804b00ce 0x7c405891505c2))) (q (q (w 0x24140d28023040a 0xec49c8295005e 0x401b8035116e 0xc6c3a882c48097) (w 0x2dd4349896f0642 0x200425a82f7026a 0x22dc0308923004a 0xdc0258075006a)) (q (w 0x2504477802f120a 0x24544118001003a 0x35ec4058b0080c3 0x245403088cf0092) (w 0x401a88b7052a 0xde44b188228093 0x12c03a803b1272 0xbc4828049006e)))) (q (q (q (w 0x23c0008035116e 0x1bd4121805e80c3 0x1844a482690036 0x12c477801d0a2a) (w 0x22dc01d8939120a 0xdc0178049006a 0x34641cd405f8002 0x12402f88cf1046)) (q (w 0x24e401789050096 0xdc01a88b70076 0x2b143e5402f8002 0x40178b05006b) (w 0x12650685408077 0x12d4268803316c9 0xce3db815f05ee 0x12e32380150f89))) (q (q (w 0x94019405f805e 0x543e787d9085e 0xec146804f003a 0xce017864300be) (w 0x1f0c3e980490fb1 0x3cc659824b0226 0xcc0918057010e 0x2c14146805f0c86)) (q (w 0xbc003802d009e 0xee321802e8067 0x238440a80fd0a81 0x25ec41040499206) (w 0x1d40de845b00ba 0x24841348ae280af 0x15e0de804900ae 0x23f449b8ab51235))))) (q (q (q (q (w 0x22ac55a88b480bb 0x116c02e8057114e 0x21c0af4057800e 0xec02b805d8246) (w 0xbc582828d009e 0x186146802e80af 0x23da033cb05005d 0x24344898067044e)) (q (w 0x2422039c02f000e 0xec039807b8c8a 0xbc019805700c2 0x33ec4ac83b080af) (w 0x13cc05584a9004a 0xbc58286bf0c2a 0x2c1402e4073803a 0xb6a02ec02f009e))) (q (q (w 0x184019805d00e6 0xba019c02f00ae 0x15c01988c10c8e 0x98c643838a8067) (w 0x401783670aca 0xd6000803480af 0x1eda02ec37903e1 0x54039c7d9065a)) (q (w 0x740338035004a 0xba01ac03b00c2 0x11bc01a81a90c8a 0x12a46df40358066) (w 0x107c23985fd08da 0x18541b3856504c6 0x1f6000802f003a 0x2d9427c82f50011)))) (q (q (q (w 0x352437887450ef6 0xc746a28269037a 0x260828dc30a82 0x13d400882ff0041) (w 0x33ec1b98a3a8043 0x11b4603888d0496 0x36c23985fd1016 0xd9c2b2826300ae)) (q (w 0x4017801d0c2a 0xd4746803b0092 0x82024c0610066 0x2fe460a8619036e) (w 0x2f942178aaf0b62 0x228c03e88fd00ea 0x117c0198035020a 0x12449b806104d2))) (q (q (w 0x7401d802f000e 0x1d4108881c80fb 0x1f448d805711fa 0x1841348033006a) (w 0xbc0038049126e 0x3c45540498076 0xcc04688a70caa 0x1c02488af00c2)) (q (w 0x1fa2007c035005e 0x107c0bc807d911a 0x229c6fc836704c6 0x9a4017801d0a2a) (w 0x184024800f116a 0x22bc03082270002 0x22d401a802f000e 0x1f2041c049001e))))))) (q (q (q (q (q (q (w 0x229c00d86f50486 0x9a404188ab00ae 0x22bc01a800f116a 0x7428a80610092) (w 0xcc451802f000e 0x2c1435f400f8002 0x434029401b805e 0xe34030801b00ba)) (q (w 0x254c007802f0066 0x231a007c02f001e 0x4c47b401b9d8a 0x4a019c001052a) (w 0x1fca009c001052a 0x940098913065a 0xec0338033003a 0x3c017880b00c2))) (q (q (w 0x4c38640338002 0xbc007880b00c2 0x28ca019c0010066 0x1bd437c868d0e9a) (w 0x240c47f8b4f16ca 0xd630a87cb11a6 0x10bc15a81790fbd 0xd4039803104d2)) (q (w 0xcc0308007004a 0xbc00a803b00ce 0x8641104031803a 0x19c23788bf006b) (w 0x6a024c001002a 0x12402f8035000e 0x54019846f0062 0x40078061005e)))) (q (q (q (w 0x184009807b0037 0x4017800f1016 0xce32289208063 0x3fc01281870fe9) (w 0x19140d488f91032 0x19c00d801d0066 0x202c03080130076 0x4018802f001e)) (q (w 0x3c32282da801f 0x92a007c02f0036 0x67a009c07f0112 0x4071401b8002) (w 0xbe000819a803b 0xab2018c0010529 0x415740338002 0xee000842c806b))) (q (q (w 0x492024c00115f9 0x418440538002 0x176000860e80af 0x11d202fc0011a29) (w 0x431440618002 0x1ce000807880cf 0xd4203cc0010d29 0x414b407b8002)) (q (w 0x1fe000810080fb 0x62041c0010979 0x25ec40c40018002 0x21e22083328033) (w 0x92a044cb1d03b1 0x92a02bc01f00ae 0x20ea045c01f009e 0xec2046c59b1b32))))) (q (q (q (q (w 0x24ba047c0cf19f6 0x17c3db4091801e 0x7c5ff405f896a 0x281c6d0409588b6) (w 0x22402b40978e2e 0xc400380530586 0x15e007881a80a7 0x22634286a5005d)) (q (w 0x208a04ccd390ec9 0x180c14388b7008a 0xdc296851308b6 0x3c48a894d0c1a) (w 0x372c21580268137 0x26c31f806c813f 0x1b601b88b7129a 0x1644079831f1841))) (q (q (w 0xe444a48aff1046 0x200417b808b0bee 0xcea04dc915004a 0x3932050c2e70632) (w 0x26c03640a5863a 0x2e3a04dc8b70122 0x4425f83770e26 0x1b346cd89051282)) (q (w 0x2d42188b09014a 0x1c405089051282 0xbdc5ea4011920a 0xa044fb8bae80e3) (w 0x284008831d04de 0x1434451833b15ba 0x26c00b88b71282 0x12d401b809105ee)))) (q (q (q (w 0x4603680251002 0xe0c6008bbb132d 0x1be43b089730e9a 0x4417b86f10de6) (w 0x234012880100e2 0xdc036850d1146 0x26c48288b71282 0x4a404a40118122)) (q (w 0x4449184eb006e 0x16446104011922a 0x208c18f86491292 0x248c012880105ee) (w 0x94400882300e2 0xdc082806d0122 0x1da008c011116e 0xaf401a4017863e))) (q (q (w 0xb0c02680bf00fe 0xc404581cd058e 0x1552008c011006b 0x1c4411406d86e6) (w 0x22dc01280779002 0x248c31e894d006e 0x2e5c3a840958c92 0x245204dc3ad09b6)) (q (w 0x26a050c0950072 0x96c6df88570296 0x253c65882f305ca 0x2a6418f80fd085e) (w 0xb3c491882301fa 0x252445b89411146 0x241404a80251002 0x245401b894d0142)))))) (q (q (q (q (q (w 0x1dc00089228137 0x245401b80250136 0x341c6fb4001916e 0xbcc56d4077820a) (w 0x3ab421286cd0ac2 0xc7418c809d09fa 0x12cc082830f00ee 0x13d426b802680ef)) (q (w 0x9e082830f00ee 0x26203bc09d09f1 0x10ac6e586f10c2e 0x135c082830f0176) (w 0x1ac01b409980ee 0x22da04dc8b70002 0xbdc1d5406b80d6 0xdc08280251002))) (q (q (w 0x431f894d0b22 0x252445b809b1246 0x6007892f012a 0xaf200ec01d0981) (w 0x7c00d824b009a 0x740118af30062 0xb1c16180bf00fe 0x40188939039e)) (q (w 0x4631d80018022 0x1f2c3e7802512cd 0x1f640088079073a 0x543e8800106ae) (w 0x460008645001e 0x241a00dc5610041 0x41ce801d8c76 0x18ac66380448047)))) (q (q (q (w 0x116c027815f104a 0x3c45c80070a26 0xc414c87788063 0x41ab803f1172) (w 0x8c000863b0022 0x2052011c00118a6 0x229c01287f100e2 0x8c000839d0022)) (q (w 0xc6000839d0102 0x943ff80711041 0x3f4609881a808b 0x1e040fb812f04a6) (w 0x1d443a580330d26 0x134431584fd0c06 0x13c0af8cb5048e 0x1c289845b0116))) (q (q (w 0xd5c0118045085e 0x3c01880010022 0xcd4012853e809b 0x41ab80230c2a) (w 0x136007804d0062 0x1644250801b1cb5 0x160422389428037 0x23457481c10036)) (q (w 0x228c2868379000a 0x32042d8800106ae 0x440118031020a 0x1140038057103a) (w 0x13473d800106ae 0x1fa2002c0110046 0x22d4049801b804a 0x41ab8005115a))))) (q (q (q (q (w 0x1600780310046 0x206430182870415 0x1fd404782f70c56 0x4a4289845b008e) (w 0x3c00386450c2a 0x5c3228818808b 0x22ac48d80451212 0x4400380050c8a)) (q (w 0xc41d080230002 0x8340ef4001806a 0xe4c1dd40058002 0x22c29382a7195e) (w 0xd141ac801f08da 0xec4a6804f08b6 0x153a008c00f125e 0x31f40018085196a))) (q (q (w 0x144c49c807d0116 0x164422d8001119e 0x3c497803b129a 0x30dc02c808a8007) (w 0x116c20e89af071e 0x30742318e5c802f 0x17146e38851174e 0x1d1c3b1879d1046)) (q (w 0x1434008875b195e 0x5c49c80030116 0x25344008591096a 0x250422d803b004a) (w 0x2682001c00f125e 0x1cc09640118002 0x29e432e869304ba 0x209c5ac803d0ea2)))) (q (q (q (w 0x22435286ad0116 0x2e9c60e802b005e 0x12d44b9834516a2 0x7d200bc59107b2) (w 0x5c3a3401f896a 0x440128801003e 0x24140018915020a 0x25044978037116e)) (q (w 0xe00788a3000a 0x18843c0831500f5 0x12d453c87470e96 0x20044d0859114f6) (w 0x24bc4a0842f004a 0x3c00180050002 0x22a001c0010052 0xd4001400580c2))) (q (q (w 0x148a00bc39d0007 0x309c0198247196a 0x134431586030116 0x1c289845b011e) (w 0xd5c46688bf085e 0x3c00088c30006 0x5402187c4803f 0xd6c1ae871b0212)) (q (w 0xde402d82931b82 0x1fac25a801f1182 0x4430a8591004a 0x231428688c91176) (w 0x10bc00388c71142 0xd5c4668017117e 0x3c00088c30006 0x60018645006a))))))))) (q (q (q (q (q (q (w 0x600086470005 0xe000831f02a5 0xdc32180150fb1 0x400780488023) (w 0x6d40368938802f 0x8e6398010803f 0xd0c73a801f12c9 0x208c000896909b2)) (q (w 0x4400b80230d12 0x7e32188b70c86 0x77c45a8e7b1041 0x7e0088017003e) (w 0x7c011c4cb1245 0xa63218b7c803f 0xa6014803f1291 0x40088dab0091))) (q (q (w 0x100c076402f801e 0x2f3463084431912 0x25a437c875112ca 0xbc34486910d26) (w 0xa4008804909b2 0x432188ef1282 0xbe3218823001e 0xc607f84d918bd)) (q (w 0x1ffc25a82f71042 0x44024802f004a 0xa600780010052 0x190c002c005119d) (w 0xa4011402f83be 0x205200fc01f005e 0x1fc45a784b50062 0x12431d8907004a)))) (q (q (q (w 0x7c47c89050d7e 0x4600780010022 0x4432289490c92 0x5432187da8023) (w 0x40358048803f 0x39ec75a4023801e 0xa600780010092 0xa44568241115d)) (q (w 0x2a7c01180070ab6 0x228c00880750092 0x3a4a014c001001e 0x22ac4918019000e) (w 0x400880750052 0x37a00cc01f0c7a 0x2f3422182c504aa 0x1af437c87510e2e))) (q (q (w 0x1a3c3488693084e 0x253462b82b500de 0x250449788ef1046 0x3c000804900ea) (w 0x30421d898e8053 0x2154408836b1036 0x2d3412a8d1906f2 0x1d844b48b75067e)) (q (w 0x65434886f90d12 0x12409a868f0e22 0xc5c000800f00ea 0xa4003802500a6) (w 0x248a014c001066a 0x6431e80290c86 0x83200cc011003e 0x10e200cc0190c86))))) (q (q (q (q (w 0x252400fc605000e 0x3c00c80110742 0x191401b40118002 0xa632480108033) (w 0x4401486451291 0x1edc02f86508023 0x5404180790fa2 0x42e680250072)) (q (w 0x7c4824029801e 0x17340148001001e 0x1f4c00187b88053 0x9a400a87db000e) (w 0x1f0a001c001005a 0x440148003002a 0x17546dd8dca8007 0x2740d785b51d2e))) (q (q (w 0xc5c18e83190c72 0xc3c49782690132 0x1dc26b84d1020a 0x400780491282) (w 0x3a5c028871a8053 0x1bc404e896d12d2 0x70c5fc809f00d2 0x1dc26b8029037a)) (q (w 0x944008027061e 0x9a44a0894d0c1a 0x402481051146 0x29e2013c055001e) (w 0x1fdc010830d0476 0x351423b802513b6 0x370c60c8009063a 0x185445182690b9a)))) (q (q (q (w 0x1240828c810942 0x1c40e800f0002 0x12473d80270046 0x3c00080030022) (w 0x12d417b8b488013 0x9402987b7062e 0x543e887cf0fb6 0x9a419a804100f2)) (q (w 0x44001800f0002 0xe449240038032 0x3c02488f91212 0x2445c40198002) (w 0x3fc54d4021924a 0x940298317104a 0x9a419a894d0042 0xc00885cd0032))) (q (q (w 0x245f540218002 0x314c49140238042 0x13b412540238046 0xf041e1836906c6) (w 0x2b0c22e80130016 0x183428981dd00ce 0x2e00780010c76 0x407f82691535)) (q (w 0x2fe435089628027 0x9e00080ff012e 0x257c72484250709 0x9c0318adb1b6e) (w 0x2c29680130642 0x136407f8a5b0f66 0x250449182690b9a 0x18ec0128801125e)))))) (q (q (q (q (q (w 0x18ec411800f0002 0x173400c80210046 0x2412005c0110006 0x6a005c00b003a) (w 0x17340048a3908ee 0x3c00080110016 0x6f404388188013 0x248c45580071236)) (q (w 0x400880030012 0x164423b80648013 0x4008800b125e 0x2e6c5194013801e) (w 0x1be43ab868d0e9a 0xc5c19f86f30dea 0x4c01289db00a6 0x9a419a85cd0092))) (q (q (w 0x4400586150006 0xe00780010012 0x246c012818f0fe9 0x246446d8923000e) (w 0x4008800b0006 0x18fc6554003801e 0x2e001800989e6 0x1e0401584070691)) (q (w 0x1bcc37b84a70242 0x19e412184af096e 0x1644012880105ee 0x2c1348941125e) (w 0x191400780010022 0x12449140038006 0x42005c001001e 0x4001807513e2)))) (q (q (q (w 0xda009c0911246 0xc1d085cd003e 0x4c00780010022 0xe8400885cd003e) (w 0x4e00780010006 0x9440082f7138d 0xc00880370012 0x4a001c0010026)) (q (w 0x2684001c0030c8a 0x6ec1d68d388013 0xd0c73a875112ca 0x31cc344869312d2) (w 0x164426c80a307b2 0x250441180010022 0x3c01b88b7125e 0x2401b800b1246))) (q (q (w 0x248a002c003000a 0x1401b800b001a 0x2e2002c0010022 0x12a002c0050006) (w 0x230a004c0050006 0x1400180170c8a 0x12416d400b8012 0x400480050006)) (q (w 0x140058657001e 0xc01287ea8013 0x25cc4b686b48017 0x12d4097868b0d12) (w 0x2c31d88d10b22 0x6f400a87c5020a 0x1c46388c51142 0x1400880031186))))) (q (q (w 0x2e00780010012 0x18b44078d8f00b9 0x943f58053096a 0x2446180070a26) (w 0x1f14002863b11a2 0x4001800b002a 0x19140024001801e 0x286470002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3958 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),Z1958,(R u121 Z2944 121)⟩,⟨⟨Z175,(R Z4031 u60 60),Z175,Z175⟩,Z1232,(R Z2196 u59 59),Z3388⟩,⟨⟨Z520,Z4109,Z520,Z520⟩,Z1527,(R u128 Z2464 128),Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R u37 (R u21 Z2716 21) 37),Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3977 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1079 21),Z2016,(R Z3183 u58 58)⟩,⟨⟨Z265,Z4050,Z265,Z265⟩,Z1288,(R u101 Z2307 101),Z3460⟩,⟨⟨(R Z560 u79 79),Z4137,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1561,Z2580,Z3670⟩,⟨Z921,Z1818,Z2778,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3994,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),Z2048,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z404,Z4069,Z404,Z404⟩,Z1384,(R u106 Z2362 106),Z3515⟩,⟨⟨(R Z642 u5 5),(R Z4156 u60 60),(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2641 u123 123),Z3755⟩,⟨Z954,(R Z1869 u108 108),Z2838,Z3923⟩⟩,⟨⟨⟨Z141,(R Z4012 u60 60),Z141,Z141⟩,Z1195,(R u121 Z2102 121),Z3319⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4088,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,Z1500,(R Z2406 u63 63),Z3574⟩,⟨(R Z747 u16 16),(R Z1737 u42 42),Z2685,Z3784⟩,⟨Z992,(R u37 Z1907 37),(R u128 Z2899 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3963 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),(R u57 Z3111 57)⟩,⟨⟨Z180,Z4036,Z180,Z180⟩,(R u57 Z1239 57),(R (R Z2219 u108 108) u123 123),Z3432⟩,⟨⟨Z528,Z4124,Z528,Z528⟩,Z1537,(R Z2483 u108 108),Z3649⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3982,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1104 85),Z2023,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z289,Z4055,Z289,Z289⟩,(R (R Z1313 u10 10) u58 58),Z2329,Z3491⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,(R Z1579 u63 63),(R Z2592 u122 122),Z3718⟩,⟨Z927,(R Z1841 u52 52),Z2796,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4000,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),Z2053,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4073,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R Z1392 u92 92) u123 123),(R u106 Z2372 106),Z3522⟩,⟨⟨Z671,(R Z4162 u60 60),Z671,Z671⟩,(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123),Z3760⟩,⟨Z962,(R u37 Z1879 37),(R u127 Z2852 127),Z3927⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,Z1200,(R u106 (R u74 Z2152 74) 106),Z3325⟩,⟨⟨(R u74 Z502 74),Z4093,(R u74 Z502 74),(R u74 Z502 74)⟩,Z1507,Z2413,Z3596⟩,⟨Z815,(R u106 Z1753 106),Z2689,Z3791⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1911 37),(R u57 Z2923 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3967 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u101 Z1985 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z184,Z4041,Z184,Z184⟩,(R u57 Z1251 57),Z2276,Z3437⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,Z1545,(R u121 Z2516 121),Z3656⟩,⟨Z897,Z1800,Z2764,Z3866⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3986,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1108 85),Z2029,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R Z323 u5 5),Z4059,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1341,Z2343,Z3501⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4146,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u127 Z1592 127),(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨Z933,Z1850,Z2802,Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),Z2058,(R u128 Z3302 128)⟩,⟨⟨(R u74 Z486 74),Z4077,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u21 Z1461 21),Z2382,Z3560⟩,⟨(R (R Z694 u10 10) u16 16),(R u101 (R u65 Z1692 65) 101),Z2677,Z3764⟩,⟨Z972,(R u101 Z1891 101),Z2875,Z3932⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,Z1213,Z2181,Z3337⟩,⟨⟨(R u74 Z506 74),(R Z4098 u60 60),(R u74 Z506 74),(R u74 Z506 74)⟩,Z1513,(R u127 Z2425 127),Z3614⟩,⟨Z821,Z1761,Z2693,Z3817⟩,⟨Z1019,(R u101 Z1932 101),(R u57 Z2927 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3972 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z3178⟩,⟨⟨Z188,Z4045,Z188,Z188⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3452⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,Z1554,(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨Z903,Z1811,Z2768,Z3875⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3990,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1131 21),Z2042,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R Z379 u16 16),Z4063,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1365 u28 28) u59 59),(R Z2351 u42 42),Z3509⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4151 u60 60),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R (R Z1628 u28 28) u64 64),Z2623,Z3746⟩,⟨Z943,(R Z1865 u108 108),Z2813,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u57 Z2080 57),(R u128 Z3310 128)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4084,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R u85 Z1478 85),Z2389,Z3568⟩,⟨(R u74 Z715 74),Z1712,Z2681,Z3778⟩,⟨Z985,(R u101 Z1898 101),(R Z2883 u64 64),Z3936⟩⟩,⟨⟨⟨Z164,Z4027,Z164,Z164⟩,Z1221,(R (R Z2191 u44 44) u59 59),Z3352⟩,⟨⟨Z516,Z4105,Z516,Z516⟩,Z1517,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3618⟩,⟨Z830,Z1773,Z2698,Z3825⟩,⟨(R Z1037 u92 92),(R u101 Z1938 101),(R u121 Z2940 121),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1044 21),(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z176,Z4032,Z176,Z176⟩,Z1233,Z2211,Z3395⟩,⟨⟨Z521,Z4110,Z521,Z521⟩,Z1532,(R u128 Z2471 128),Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),Z1787,(R u37 (R u21 Z2719 21) 37),Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u60 60) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),Z2017,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4051,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2310 101),Z3467⟩,⟨⟨(R Z561 u79 79),(R Z4138 u60 60),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1565,(R Z2588 u122 122),Z3689⟩,⟨Z922,Z1819,Z2790,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2049,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,(R (R Z1389 u92 92) u123 123),(R u106 Z2366 106),Z3517⟩,⟨⟨(R Z644 u5 5),(R Z4157 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u128 Z1642 128),(R Z2642 u123 123),Z3756⟩,⟨Z956,(R Z1870 u108 108),Z2839,Z3924⟩⟩,⟨⟨⟨Z149,Z4013,Z149,Z149⟩,Z1196,(R u121 Z2106 121),Z3321⟩,⟨⟨(R u74 Z499 74),Z4089,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1501,(R Z2408 u63 63),Z3577⟩,⟨(R Z748 u16 16),(R u106 Z1749 106),Z2686,Z3786⟩,⟨Z1001,(R u37 Z1908 37),(R u128 Z2900 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3964 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u57 Z3112 57)⟩,⟨⟨Z181,Z4037,Z181,Z181⟩,(R u57 Z1242 57),(R (R Z2220 u108 108) u123 123),Z3433⟩,⟨⟨Z530,Z4125,Z530,Z530⟩,Z1539,Z2488,Z3652⟩,⟨Z883,Z1797,(R u101 (R u85 Z2745 85) 101),Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),Z2025,(R u128 (R u127 Z3240 127) 128)⟩,⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2332,Z3495⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z4143,(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,Z1580,(R Z2593 u122 122),Z3719⟩,⟨Z929,(R (R Z1842 u44 44) u52 52),Z2797,Z3903⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4001,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),Z2054,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4074,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1393 u123 123),(R u106 Z2373 106),Z3524⟩,⟨⟨Z681,Z4163,Z681,Z681⟩,(R u37 (R u1 Z1672 1) 37),Z2674,Z3761⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),Z2855,Z3928⟩⟩,⟨⟨⟨Z156,Z4019,Z156,Z156⟩,Z1201,(R u106 (R u74 Z2161 74) 106),Z3327⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4095,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,Z1510,(R u127 Z2414 127),Z3608⟩,⟨Z816,Z1754,Z2690,Z3792⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1912 37),(R u57 Z2924 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3968 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u101 Z1986 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z185,Z4042,Z185,Z185⟩,Z1256,(R u37 Z2278 37),Z3439⟩,⟨⟨Z542,Z4129,Z542,Z542⟩,Z1546,Z2537,Z3658⟩,⟨Z898,Z1801,Z2765,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2030,(R u127 Z3252 127)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4060,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1358,Z2344,Z3505⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4148,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u127 Z1597 127),(R (R Z2616 u52 52) u59 59),Z3733⟩,⟨Z934,Z1851,Z2803,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2061,(R u128 Z3306 128)⟩,⟨⟨(R u74 Z488 74),Z4079,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u21 Z1467 21),Z2383,Z3563⟩,⟨(R Z695 u16 16),(R u101 (R u65 Z1698 65) 101),Z2678,Z3765⟩,⟨Z980,(R u101 Z1894 101),(R (R Z2880 u52 52) u64 64),Z3933⟩⟩,⟨⟨⟨Z160,Z4024,Z160,Z160⟩,Z1215,Z2183,Z3339⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1514,Z2435,Z3615⟩,⟨Z822,Z1765,Z2694,Z3820⟩,⟨Z1025,(R u101 Z1933 101),(R u57 Z2928 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3973 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u101 Z1997 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z247,Z4046,Z247,Z247⟩,(R u121 Z1274 121),(R u37 Z2296 37),Z3454⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1556,(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨Z904,Z1813,Z2770,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),Z2043,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z399,Z4065,Z399,Z399⟩,(R (R Z1366 u28 28) u59 59),(R Z2354 u42 42),Z3510⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2624,Z3747⟩,⟨Z944,(R Z1866 u108 108),(R Z2830 u63 63),Z3920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u121 (R u106 Z2093 106) 121),(R u128 Z3316 128)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4085,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R u85 Z1488 85),Z2391,Z3569⟩,⟨Z736,Z1724,Z2682,Z3780⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),(R (R Z2884 u52 52) u64 64),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z172,Z4028,Z172,Z172⟩,Z1225,(R (R Z2193 u44 44) u59 59),Z3372⟩,⟨⟨Z517,Z4106,Z517,Z517⟩,Z1518,(R (R Z2459 u16 16) u64 64),Z3619⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,Z2699,Z3826⟩,⟨Z1038,(R u101 Z1939 101),(R u121 Z2941 121),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3961 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),(R u37 Z1960 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z177,Z4034,Z177,Z177⟩,Z1234,Z2214,Z3401⟩,⟨⟨Z522,(R Z4111 u60 60),Z522,Z522⟩,Z1533,(R u128 Z2475 128),Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,(R u37 (R u21 Z2720 21) 37),Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3979 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1086 21),Z2019,(R u128 Z3187 128)⟩,⟨⟨Z284,Z4052,Z284,Z284⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u101 Z2316 101),Z3488⟩,⟨⟨(R Z563 u79 79),Z4139,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1570,(R Z2589 u122 122),Z3690⟩,⟨Z924,Z1822,Z2791,Z3895⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1156 85),Z2050,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1390 u92 92) u123 123),(R u106 Z2367 106),Z3519⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,(R Z1653 u92 92),(R Z2644 u123 123),Z3758⟩,⟨Z957,(R u37 Z1873 37),(R u127 Z2849 127),Z3925⟩⟩,⟨⟨⟨Z150,Z4014,Z150,Z150⟩,Z1197,(R u121 Z2109 121),Z3322⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4090,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1503,Z2409,Z3578⟩,⟨(R Z749 u16 16),Z1750,Z2687,Z3787⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1909 37),(R u128 Z2902 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3965 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z182,Z4038,Z182,Z182⟩,(R u57 Z1245 57),(R (R Z2221 u108 108) u123 123),Z3434⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,Z1543,(R u57 Z2490 57),Z3653⟩,⟨Z894,Z1798,(R u101 (R u85 Z2746 85) 101),Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3984,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1106 85),Z2026,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z305,Z4057,Z305,Z305⟩,(R u74 Z1322 74),Z2333,Z3496⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4144,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,Z1584,Z2594,Z3721⟩,⟨Z930,(R (R Z1843 u44 44) u52 52),Z2798,Z3904⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),Z2055,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4075,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u21 Z1449 21),(R u106 Z2374 106),Z3525⟩,⟨⟨Z691,(R Z4165 u60 60),Z691,Z691⟩,(R u37 (R u1 Z1677 1) 37),Z2675,Z3762⟩,⟨Z970,(R u101 Z1889 101),Z2859,Z3930⟩⟩,⟨⟨⟨Z157,Z4020,Z157,Z157⟩,Z1202,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3328⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4096,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,Z1511,(R u127 Z2416 127),Z3610⟩,⟨Z817,(R u106 Z1755 106),Z2691,Z3810⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1913 37),(R u57 Z2925 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3969 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),Z3158⟩,⟨⟨Z186,Z4043,Z186,Z186⟩,(R u121 Z1265 121),(R u37 Z2285 37),Z3446⟩,⟨⟨Z546,(R Z4130 u60 60),Z546,Z546⟩,Z1550,Z2541,Z3660⟩,⟨Z899,Z1808,Z2766,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,Z2031,(R u127 Z3253 127)⟩,⟨⟨Z353,Z4061,Z353,Z353⟩,(R (R Z1363 u28 28) u59 59),Z2345,Z3506⟩,⟨⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z4149,(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44)⟩,Z1606,(R (R Z2618 u52 52) u59 59),Z3735⟩,⟨Z936,Z1854,Z2806,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,Z2064,(R u128 Z3307 128)⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4080,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,Z1470,Z2386,Z3564⟩,⟨(R (R Z697 u10 10) u16 16),(R u101 (R u65 Z1703 65) 101),Z2679,Z3775⟩,⟨Z982,(R u101 Z1895 101),(R (R Z2881 u52 52) u64 64),Z3934⟩⟩,⟨⟨⟨Z161,Z4025,Z161,Z161⟩,Z1219,Z2185,Z3341⟩,⟨⟨Z513,Z4100,Z513,Z513⟩,Z1515,Z2437,Z3616⟩,⟨(R Z826 u79 79),Z1770,Z2695,Z3821⟩,⟨Z1027,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3974 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z261,(R Z4047 u60 60),Z261,Z261⟩,(R u121 Z1277 121),Z2299,Z3456⟩,⟨⟨Z558,Z4135,Z558,Z558⟩,Z1558,(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨Z906,Z1814,Z2771,Z3877⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R u21 Z1140 21),Z2044,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z401,Z4066,Z401,Z401⟩,Z1379,(R u106 Z2356 106),Z3512⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,(R (R Z1630 u16 16) u64 64),Z2630,Z3749⟩,⟨Z945,Z1867,(R Z2832 u63 63),Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u121 (R u106 Z2096 106) 121),Z3317⟩,⟨⟨(R u74 Z496 74),Z4086,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u85 Z1490 85),Z2395,Z3570⟩,⟨Z740,Z1728,Z2683,Z3782⟩,⟨Z989,Z1905,(R (R Z2885 u52 52) u64 64),Z3938⟩⟩,⟨⟨⟨Z173,Z4029,Z173,Z173⟩,Z1226,(R (R Z2194 u44 44) u59 59),Z3378⟩,⟨⟨Z518,Z4107,Z518,Z518⟩,Z1519,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,Z2700,Z3827⟩,⟨(R Z1039 u92 92),(R u101 Z1940 101),(R u121 Z2942 121),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3962 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1057 21),(R u37 Z1961 37),Z3105⟩,⟨⟨Z179,Z4035,Z179,Z179⟩,Z1235,(R (R Z2217 u108 108) u123 123),Z3408⟩,⟨⟨Z525,Z4112,Z525,Z525⟩,Z1536,(R u128 Z2477 128),Z3645⟩,⟨(R u85 (R u65 Z873 65) 85),Z1791,(R u101 (R u85 Z2736 85) 101),Z3832⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3981,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1103 85),Z2022,(R Z3209 u122 122)⟩,⟨⟨Z288,Z4053,Z288,Z288⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2325,Z3489⟩,⟨⟨(R Z564 u79 79),Z4141,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1577 u63 63),(R Z2591 u122 122),Z3716⟩,⟨Z925,(R (R Z1839 u44 44) u52 52),Z2792,Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3999,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),Z2052,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R Z429 u10 10),Z4072,(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R Z1391 u92 92) u123 123),(R u106 Z2368 106),Z3521⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4159,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1659,(R Z2645 u123 123),Z3759⟩,⟨Z959,(R u37 Z1875 37),(R u127 Z2850 127),Z3926⟩⟩,⟨⟨⟨Z154,Z4017,Z154,Z154⟩,Z1199,(R u106 (R u74 Z2150 74) 106),Z3323⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4092,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,Z1504,(R u127 Z2411 127),Z3579⟩,⟨Z814,(R u106 Z1752 106),Z2688,Z3789⟩,⟨(R Z1012 u52 52),(R u37 Z1910 37),Z2908,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3966 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨⟨Z183,Z4040,Z183,Z183⟩,(R u57 Z1248 57),(R Z2222 u123 123),Z3436⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,Z1544,Z2511,Z3654⟩,⟨Z896,Z1799,Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2028,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z308,Z4058,Z308,Z308⟩,(R (R Z1336 u92 92) u122 122),Z2339,Z3500⟩,⟨⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R Z4145 u60 60),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44)⟩,(R u127 Z1586 127),Z2613,Z3722⟩,⟨Z932,(R (R Z1844 u44 44) u52 52),Z2799,Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2056,(R u128 Z3301 128)⟩,⟨⟨(R u65 Z446 65),(R Z4076 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1456 21),Z2379,Z3545⟩,⟨(R (R Z692 u10 10) u16 16),(R u37 (R u1 Z1678 1) 37),Z2676,Z3763⟩,⟨Z971,(R u101 Z1890 101),Z2862,Z3931⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,Z1205,Z2170,Z3331⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4097 u60 60),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,Z1512,(R u127 Z2420 127),Z3613⟩,⟨Z820,(R u106 Z1758 106),Z2692,Z3816⟩,⟨Z1018,(R u37 Z1915 37),(R u57 Z2926 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3971 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u101 Z1995 101),Z3168⟩,⟨⟨Z187,Z4044,Z187,Z187⟩,(R u121 Z1268 121),(R u37 Z2287 37),Z3447⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,Z1553,Z2560,Z3661⟩,⟨Z901,Z1810,Z2767,Z3874⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3989,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1130 21),Z2034,(R u127 Z3257 127)⟩,⟨⟨(R Z378 u16 16),(R Z4062 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1364 u28 28) u59 59),Z2349,Z3508⟩,⟨⟨(R u74 Z592 74),Z4150,(R u74 Z592 74),(R u74 Z592 74)⟩,Z1608,(R (R Z2619 u52 52) u59 59),Z3742⟩,⟨Z941,Z1863,Z2812,Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,(R u57 Z2076 57),(R u128 Z3309 128)⟩,⟨⟨(R u74 Z491 74),Z4083,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u85 Z1475 85),Z2387,Z3566⟩,⟨(R u74 Z708 74),(R u101 (R u65 Z1704 65) 101),Z2680,Z3776⟩,⟨Z983,(R u101 Z1896 101),(R Z2882 u52 52),Z3935⟩⟩,⟨⟨⟨Z163,Z4026,Z163,Z163⟩,Z1220,Z2188,Z3351⟩,⟨⟨Z515,Z4104,Z515,Z515⟩,Z1516,(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨(R Z827 u79 79),Z1771,Z2696,Z3823⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R u121 Z2939 121),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3976 u79 79),Z35,Z35⟩,(R u21 Z1078 21),Z2011,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z262,Z4048,Z262,Z262⟩,Z1282,(R u101 Z2304 101),Z3458⟩,⟨⟨(R Z559 u79 79),Z4136,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1559,(R (R Z2567 u52 52) u58 58),Z3668⟩,⟨Z920,Z1817,Z2776,Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3993,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),Z2046,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z402,Z4067,Z402,Z402⟩,Z1381,(R u106 Z2361 106),Z3514⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2639,Z3752⟩,⟨Z946,(R Z1868 u108 108),(R u127 Z2837 127),Z3922⟩⟩,⟨⟨⟨Z139,(R Z4011 u60 60),Z139,Z139⟩,Z1193,(R u121 (R u106 Z2100 106) 121),Z3318⟩,⟨⟨(R u74 Z497 74),Z4087,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u85 Z1493 85),Z2400,Z3572⟩,⟨Z743,(R Z1734 u42 42),Z2684,Z3783⟩,⟨Z990,(R u37 Z1906 37),(R u128 Z2887 128),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z174,Z4030,Z174,Z174⟩,Z1227,(R (R Z2195 u44 44) u59 59),Z3380⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1520,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u37 (R u21 Z2710 21) 37),Z3828⟩,⟨(R Z1040 u92 92),Z1957,(R u121 Z2943 121),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
