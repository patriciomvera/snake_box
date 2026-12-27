import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2695699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 1384489) (lf 40136939708425) (lf 1957999)) (node (node (lf 110510650499207) (lf 15301640222) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 8781650092566125265038) (lf 1711436586065559612)) (node (node (lf 1482909) (lf 15772057652) (lf 1482909) (lf 1482909)) (lf 104465887019158) (lf 68725718605853) (lf 3522847)) (node (node (lf 14832345229) (lf 138552827412566) (lf 14832345229) (lf 14832345229)) (lf 105015844192430) (lf 1062977070777794724) (lf 3260747))) (node (node (node (lf 872488965) (lf 10200834072) (lf 872488965) (lf 872488965)) (lf 1044931881915941000) (lf 630851) (lf 1657386792662171728)) (node (node (lf 15944059559941) (lf 1597475) (lf 15944059559941) (lf 15944059559941)) (lf 91880723694654925561987088) (lf 123709085573265) (lf 141304224751841)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311931) (lf 16980386013) (lf 3309867)) (node (node (lf 864779649611399312) (lf 16108011632) (lf 864779649611399312) (lf 864779649611399312)) (lf 1153027620231151792) (lf 136904835915977) (lf 3293533))) (node (node (node (lf 1543577607) (lf 16644243480) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 7315529805) (lf 1007699)) (node (node (lf 113261375783055) (lf 1925283) (lf 113261375783055) (lf 113261375783055)) (lf 8855234388183685070992) (lf 1761491) (lf 3195139)) (node (node (lf 153933305790472) (lf 14362894422) (lf 153933305790472) (lf 153933305790472)) (lf 106115557187741) (lf 193520556802128) (lf 3473719)) (node (lf 29139809902597) (lf 42336097181701) (lf 1925227) (lf 3539301))) (node (node (node (lf 13356032135) (lf 10469859356) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 7449747535) (lf 2040040)) (node (node (lf 1269907) (lf 15436415016) (lf 1269907) (lf 1269907)) (lf 169328347856932) (lf 118211594469526) (lf 3326223)) (node (node (lf 10404369013426501148690) (lf 117661166649416) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362592315) (lf 1859683) (lf 3178821)) (node (lf 8412526040113556504708) (lf 12027664488512300269574) (lf 68726792429645) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 83572547584016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 1477224663142154248) (lf 13503521126143666798638)) (node (node (lf 84122371432581) (lf 16107044894) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622121) (lf 62128917192783) (lf 1153060609606910172)) (node (node (lf 17044108140563) (lf 105565330604086) (lf 17044108140563) (lf 17044108140563)) (lf 4228358203) (lf 68725718491165) (lf 3309863)) (node (node (lf 1288063580369010702) (lf 15772418144) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1441187619047702576) (lf 1071984270166999238) (lf 3178833))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 1657386792527724592)) (node (node (lf 112710479126669) (lf 13423108168) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 132506252353741) (lf 141304224555201)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 35738221977645) (lf 16980353229) (lf 3211569)) (node (node (lf 1335331) (lf 16108052592) (lf 1335331) (lf 1335331)) (lf 1153027620096835744) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 14027432133) (lf 679987)) (node (node (lf 10035389090457605734408) (lf 2031779) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3959857203) (lf 14430134419) (lf 3293443)) (node (node (lf 153933305790472) (lf 15302418532) (lf 153933305790472) (lf 153933305790472)) (lf 106115557138605) (lf 23623114832) (lf 3277117)) (node (lf 55528894341157) (lf 13758963909) (lf 1007723) (lf 3211631))) (node (node (node (lf 40133852209159) (lf 138548935098396) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 7449731087) (lf 8389615707)) (node (node (lf 12147957907) (lf 16644374568) (lf 12147957907) (lf 12147957907)) (lf 12685058213) (lf 6241869907) (lf 3408153)) (node (node (lf 119859250946194) (lf 13422649416) (lf 119859250946194) (lf 119859250946194)) (lf 35738356146207) (lf 1876069) (lf 3227975)) (node (lf 10846892702916925472774) (lf 127008023060679) (lf 110016824868412175078228012) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 128107132035209) (lf 131407143362735)) (node (node (lf 110511187370117) (lf 11275624488) (lf 110511187370117) (lf 110511187370117)) (lf 26941055115281) (lf 62128917192777) (lf 1153060608667254972)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 12685107379) (lf 12839492374438441746460) (lf 3424553)) (node (node (lf 123705863938201) (lf 15436906596) (lf 123705863938201) (lf 123705863938201)) (lf 175926223011888) (lf 1071983720075411622) (lf 3424599))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 1925325) (lf 141303419314385)) (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833321) (lf 123709085524113) (lf 141303419248833)) (node (node (lf 118209782145171) (lf 12885778496) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311917) (lf 9298167940976811278492) (lf 3391797)) (node (node (lf 811043) (lf 16913358972) (lf 811043) (lf 811043)) (lf 680003) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 14832738501) (lf 2056371)) (node (node (lf 7674566190327676371080) (lf 100066832859176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92484965266054652776169490) (lf 188022327492678) (lf 3416479)) (node (node (lf 10805780617) (lf 1925187) (lf 10805780617) (lf 10805780617)) (lf 139101174472861) (lf 141302345490593) (lf 3350935)) (node (lf 95119098552453) (lf 125907571875973) (lf 2056427) (lf 3342703))) (node (node (node (lf 40133852209157) (lf 12080021534) (lf 40133852209157) (lf 40133852209157)) (lf 7449468943) (lf 16040730831) (lf 16980599003)) (node (node (lf 1482899) (lf 12080144436) (lf 1482899) (lf 1482899)) (lf 1396149973036711974) (lf 14967087323) (lf 3522841)) (node (node (lf 51131384569869) (lf 138551887888456) (lf 51131384569869) (lf 51131384569869)) (lf 4228341791) (lf 1603336999258325028) (lf 3408201)) (node (lf 127005338443943) (lf 118211393151111) (lf 139104396091597) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 1044945627757707400) (lf 62129856946257)) (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 101553901283135817486237712) (lf 25636585534)) (node (node (lf 47832447000599) (lf 12214689846) (lf 47832447000599) (lf 47832447000599)) (lf 9224227824150620029082) (lf 16980353243) (lf 3162411)) (node (node (lf 106113677861009) (lf 16644866148) (lf 106113677861009) (lf 106113677861009)) (lf 141300197744801) (lf 128108608659625) (lf 3359067))) (node (node (node (lf 1351813) (lf 15436283928) (lf 1351813) (lf 1351813)) (lf 1532067) (lf 1053962173398220994) (lf 9445818464107209818288)) (node (node (lf 113809185431687) (lf 1884323) (lf 113809185431687) (lf 113809185431687)) (lf 106114751733905) (lf 8855378520966094717072) (lf 1157561459784024256)) (node (node (lf 963870386017198226) (lf 138551351017536) (lf 963870386017198226) (lf 963870386017198226)) (lf 68723570810909) (lf 123160269373646) (lf 3522869)) (node (lf 1859747) (lf 1728707) (lf 136904835670185) (lf 3391845))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 14832738445) (lf 137454121795762)) (node (node (lf 7674638256168252833928) (lf 109962437656616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 1540278906820018198) (lf 3547567)) (node (node (lf 50029859676187) (lf 2031683) (lf 50029859676187) (lf 50029859676187)) (lf 9298023808194401632412) (lf 1153045214564942032) (lf 3473729)) (node (lf 125906229502117) (lf 1630279) (lf 62129722662957) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 1597470) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 13893165199) (lf 2072701)) (node (node (lf 12147957893) (lf 123157382692916) (lf 12147957893) (lf 12147957893)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 3490077)) (node (node (lf 1279072875734867980) (lf 14362173526) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 96111964126363120197550110) (lf 1062977070778040516) (lf 3539273)) (node (lf 127005875364007) (lf 8486430125394151096454) (lf 139104127393965) (lf 3539325))))) (node (node (node (node (node (lf 286727) (lf 3473791) (lf 286727) (lf 286727)) (lf 26940786663461) (lf 44535120453641) (lf 7584211023)) (node (node (lf 92919001325703) (lf 1884190) (lf 92919001325703) (lf 92919001325703)) (lf 16040452239) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 1482885) (lf 131953475846196) (lf 1482885) (lf 1482885)) (lf 100617260679318) (lf 68725987057741) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 125359358771296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1581121) (lf 131407277777095) (lf 3293515))) (node (node (node (lf 2483101701) (lf 10939990040) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 745549) (lf 1657386792662171696)) (node (node (lf 24740957921293) (lf 1335363) (lf 24740957921293) (lf 24740957921293)) (lf 91882494582086001678942224) (lf 132505178595473) (lf 141304224751809)) (node (node (lf 47832446984199) (lf 12885450816) (lf 47832446984199) (lf 47832446984199)) (lf 33539064504349) (lf 15101304989) (lf 3326251)) (node (node (lf 1008894837687255184) (lf 2031846) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1153027620231151776) (lf 136904835915945) (lf 3342685))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 6241755205) (lf 1007667)) (node (node (lf 113261375774854) (lf 16107044899) (lf 113261375774854) (lf 113261375774854)) (lf 8855301943827497320592) (lf 1794259) (lf 3227907)) (node (node (lf 153933305790472) (lf 15033172035) (lf 153933305790472) (lf 153933305790472)) (lf 139101174472891) (lf 193520556802128) (lf 3506487)) (node (lf 55528894308389) (lf 55530236715013) (lf 893035) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 15771861020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 5436465167) (lf 17181909224)) (node (node (lf 1466515) (lf 11275165736) (lf 1466515) (lf 1466515)) (lf 1387141674136125476) (lf 122060220711062) (lf 3457297)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211759) (lf 13060772240729089523746) (lf 3227973)) (node (lf 1368103) (lf 118211393167559) (lf 68726792429613) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 9663922192) (lf 1106053) (lf 1106053)) (lf 1333088032240467976) (lf 1477224663142137864) (lf 132507192058063)) (node (node (lf 92918464454789) (lf 2031646) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688745) (lf 53331750395977) (lf 1153060609606910140)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (lf 4228341787) (lf 12839366271999406604316) (lf 3326247)) (node (node (lf 1288063580368977934) (lf 131956428636256) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 175926223028284) (lf 1071984270166999206) (lf 3293521))) (node (node (node (lf 9592613182895642705925) (lf 105563317338136) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1433773) (lf 1695949) (lf 141303419363565)) (node (node (lf 95118293049477) (lf 14362001443) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607919) (lf 123709085556881) (lf 141303956250849)) (node (node (lf 100615582834823) (lf 123158187999296) (lf 100615582834823) (lf 100615582834823)) (lf 35738221977629) (lf 14832738461) (lf 3326257)) (node (node (lf 303139) (lf 2031723) (lf 303139) (lf 303139)) (lf 1597507) (lf 132506789388457) (lf 3440993))) (node (node (node (lf 2617434119) (lf 92369446043676) (lf 2617434119) (lf 2617434119)) (lf 90673421238059478307602444) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 114909770817673) (lf 16912449571) (lf 114909770817673) (lf 114909770817673)) (lf 3557187603) (lf 1810629) (lf 3326211)) (node (node (lf 18790686728) (lf 1884227) (lf 18790686728) (lf 18790686728)) (lf 139101174472885) (lf 193520556802128) (lf 3211583)) (node (lf 55528894275589) (lf 125907840344261) (lf 1941739) (lf 3244399))) (node (node (node (lf 40134925950983) (lf 286750) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 12322920481182758518798) (lf 8389615675)) (node (node (lf 1253523) (lf 138549740404776) (lf 1253523) (lf 1253523)) (lf 103366241173668) (lf 6241869851) (lf 3424537)) (node (node (lf 1286173) (lf 15772221512) (lf 1286173) (lf 1286173)) (lf 4362592303) (lf 59930162274341) (lf 3293511)) (node (lf 10846928735012479320070) (lf 118210990497927) (lf 139104396091621) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 109960827043856) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 1044949476249747652) (lf 1080995317913600174)) (node (node (lf 110512261111941) (lf 12080021539) (lf 110512261111941) (lf 110512261111941)) (lf 62125695672361) (lf 53331750363153) (lf 8255299647)) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (lf 12685107355) (lf 15101305051) (lf 3457321)) (node (node (lf 106113677893777) (lf 15301697636) (lf 106113677893777) (lf 106113677893777)) (lf 106115691421857) (lf 132506789404901) (lf 3473751))) (node (node (node (lf 1155205) (lf 117657945423896) (lf 1155205) (lf 1155205)) (lf 1433763) (lf 1695939) (lf 9445818464107210014928)) (node (node (lf 43432789811215) (lf 15301640227) (lf 43432789811215) (lf 43432789811215)) (lf 106114751766673) (lf 132505178546321) (lf 1157563659344281824)) (node (node (lf 118209782145159) (lf 15772155968) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311901) (lf 123710025195735) (lf 3424565)) (node (node (lf 1351843) (lf 16644964464) (lf 1351843) (lf 1351843)) (lf 811075) (lf 136905372803273) (lf 3539297))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 15906480325) (lf 1859795)) (node (node (lf 7674638247921714299016) (lf 105564391079976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 188022327492630) (lf 3449251)) (node (node (lf 87971199107208) (lf 1597547) (lf 87971199107208) (lf 87971199107208)) (lf 139100905971885) (lf 141302345474257) (lf 3375425)) (node (lf 125905692598437) (lf 15369609413) (lf 1941613) (lf 3375473))) (node (node (node (lf 40134925950981) (lf 12214255646) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 14027448463) (lf 16980598971)) (node (node (lf 10537345157) (lf 13087703092) (lf 10537345157) (lf 10537345157)) (lf 1396149973036711958) (lf 16846135515) (lf 3195163)) (node (node (lf 1279055281468424204) (lf 123159664394326) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 4228309039) (lf 1603340847750348836) (lf 3424585)) (node (lf 100616656707719) (lf 127007486173319) (lf 139104396091565) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 16644177936) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 1044949476249747592) (lf 62129856946225)) (node (node (lf 110512261243017) (lf 12885426211) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 123709085573321) (lf 25636487230)) (node (node (lf 47830836371475) (lf 15772074038) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 14832853149) (lf 3195179)) (node (node (lf 123705863905425) (lf 138553766936676) (lf 123705863905425) (lf 123705863905425)) (lf 106115557105825) (lf 136905372803303) (lf 3490139))) (node (node (node (lf 1613957) (lf 10201423896) (lf 1613957) (lf 1613957)) (lf 1053944579064430754) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 113811198697607) (lf 876579) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607913) (lf 8855446076609906966672) (lf 9482761497348356702400)) (node (node (lf 963870386017198214) (lf 13422362691) (lf 963870386017198214) (lf 963870386017198214)) (lf 68723570745373) (lf 123160269340878) (lf 3359031)) (node (lf 1351717) (lf 1859779) (lf 8855486620552901755048) (lf 3424613))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 15906480269) (lf 17181909224)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 122609976533143) (lf 3383707)) (node (node (lf 50029725442067) (lf 2031811) (lf 50029725442067) (lf 50029725442067)) (lf 1564735) (lf 1153045214564941984) (lf 3506497)) (node (lf 125906229436549) (lf 47834058006599) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 13422362654) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 16040845519) (lf 68726792364093)) (node (node (lf 1253509) (lf 125356405981236) (lf 1253509) (lf 1253509)) (lf 105015642841255) (lf 1810525) (lf 3522845)) (node (node (lf 10805813403) (lf 15772336214) (lf 10805813403) (lf 10805813403)) (lf 106115691405495) (lf 1062977070778040484) (lf 3162443)) (node (lf 127005875298439) (lf 8486466157489704943750) (lf 8855504637150434525356) (lf 3359103))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (lf 26940786663433) (lf 1477224663142154308) (lf 7584210991)) (node (node (lf 110511187370119) (lf 876574) (lf 110511187370119) (lf 110511187370119)) (lf 8781505959783715618958) (lf 53331750412361) (lf 141304224768221)) (node (node (lf 810733705035399300) (lf 16644472884) (lf 810733705035399300) (lf 810733705035399300)) (lf 104465886920854) (lf 53332555702301) (lf 3211559)) (node (node (lf 34636696870935) (lf 15436873824) (lf 34636696870935) (lf 34636696870935)) (lf 35738356260913) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 745551) (lf 13577312605488510795824)) (node (node (lf 9887797121270329483268) (lf 1597603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783081) (lf 123709085556937) (lf 141304224686305)) (node (node (lf 84022336846697872777953286) (lf 13087801408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570860085) (lf 139103322218701) (lf 3391789)) (node (node (lf 1008911880453062808) (lf 16913318012) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9445602264933595480224) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 4764803079) (lf 10469228572) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 7315497029) (lf 811091)) (node (node (lf 44533509398543) (lf 16107462768) (lf 44533509398543) (lf 44533509398543)) (lf 1466419) (lf 1728659) (lf 3252619)) (node (node (lf 18790686742) (lf 15033983072) (lf 18790686742) (lf 18790686742)) (lf 139100906021045) (lf 23623114844) (lf 3522871)) (node (lf 55528088969221) (lf 11953832472922519257092) (lf 909419) (lf 3309933))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 7449731143) (lf 2056315)) (node (node (lf 1728659) (lf 15771959336) (lf 1728659) (lf 1728659)) (lf 169328817643556) (lf 999917328870719638) (lf 3211543)) (node (node (lf 102265051635858) (lf 125357748158536) (lf 102265051635858) (lf 102265051635858)) (lf 35738356211743) (lf 15504023779) (lf 3342661)) (node (lf 30239724216359) (lf 127007486189767) (lf 110016382146554406048989228) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 1333091880732508168) (lf 128106595147973) (lf 132507192058031)) (node (node (lf 110510650499205) (lf 16912449566) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446959) (lf 62127843418185) (lf 1153060609606779068)) (node (node (lf 47830433718291) (lf 13087719478) (lf 47830433718291) (lf 47830433718291)) (lf 8254873627) (lf 12839492374438441861148) (lf 3375401)) (node (node (lf 88521223381137) (lf 16644833376) (lf 88521223381137) (lf 88521223381137)) (lf 1441187619047702576) (lf 1044962122311188646) (lf 3359063))) (node (node (node (lf 1122437) (lf 10201096216) (lf 1122437) (lf 1122437)) (lf 1417379) (lf 1679555) (lf 141303419347153)) (node (node (lf 918828892453707908) (lf 14362632278) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 132505178579089) (lf 141303956250817)) (node (node (lf 118207768879239) (lf 125357211287616) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311925) (lf 16980353181) (lf 3227955)) (node (node (lf 319523) (lf 2031851) (lf 319523) (lf 319523)) (lf 565315) (lf 136904835899593) (lf 3473761))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 15906513101) (lf 2056419)) (node (node (lf 114910844690577) (lf 16912769148) (lf 114910844690577) (lf 114910844690577)) (lf 3959873587) (lf 14765670596) (lf 3350935)) (node (node (lf 10805780631) (lf 1884355) (lf 10805780631) (lf 10805780631)) (lf 106115557073053) (lf 123710025212113) (lf 3277119)) (node (lf 88255274378863047984037892) (lf 15369576645) (lf 1958123) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 1335326) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 14027448519) (lf 1007707)) (node (node (lf 12147990675) (lf 100067638165556) (lf 12147990675) (lf 12147990675)) (lf 1499191) (lf 8255135771) (lf 3473689)) (node (node (lf 51129237069837) (lf 131954818023496) (lf 51129237069837) (lf 51129237069837)) (lf 4362592287) (lf 1603340847750594628) (lf 3342663)) (node (lf 100617059377319) (lf 127007083520135) (lf 132507057823949) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 936859236700815496) (lf 1076488969238724782)) (node (node (lf 92919001391241) (lf 12080930868) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 62127843385361) (lf 25636585582)) (node (node (lf 30238247673863) (lf 125356540198966) (lf 30238247673863) (lf 30238247673863)) (lf 16845873339) (lf 139103322218715) (lf 3506473)) (node (node (lf 123705863938193) (lf 15772450916) (lf 123705863938193) (lf 123705863938193)) (lf 106115691323553) (lf 136904835916005) (lf 3490135))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 1794255) (lf 9445818464107210014896)) (node (node (lf 9961593105863934074886) (lf 15302156388) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132504104607917) (lf 132506252353681) (lf 1157563659344281792)) (node (node (lf 819738705199775878) (lf 131954281152576) (lf 819738705199775878) (lf 819738705199775878)) (lf 33538661785629) (lf 123710025162959) (lf 3473717)) (node (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (lf 1614019) (lf 136905372803241) (lf 3228003))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 13758931085) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 11274838056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 1540278906820018198) (lf 3457285)) (node (node (lf 17044376608787) (lf 16107044931) (lf 17044376608787) (lf 17044376608787)) (lf 139100905971869) (lf 141302345474209) (lf 3408193)) (node (lf 125906229469349) (lf 15369543813) (lf 68727060930661) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 12885426206) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 14966972615) (lf 16846119099)) (node (node (lf 12147990681) (lf 109963242962996) (lf 12147990681) (lf 12147990681)) (lf 1396146124410372118) (lf 16846151899) (lf 3277083)) (node (node (lf 1279072873654468620) (lf 125358687682646) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 4228309023) (lf 130307766132933) (lf 3457353)) (node (lf 127005875314855) (lf 127008023044231) (lf 139104127590605) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 1044949476249731208) (lf 62129856716849)) (node (node (lf 6198790635083801870468) (lf 12886237248) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 132505178595529) (lf 210014909087806)) (node (node (lf 47832446984211) (lf 131953610063926) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026805) (lf 139103053766813) (lf 3244331)) (node (node (lf 123708011454617) (lf 1884267) (lf 123708011454617) (lf 123708011454617)) (lf 141300197630113) (lf 132506789404873) (lf 3178845))) (node (node (node (lf 13221798021) (lf 15771828248) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 5436448837) (lf 9445818463007429755056)) (node (node (lf 113259362508934) (lf 1925155) (lf 113259362508934) (lf 113259362508934)) (lf 132503030800529) (lf 6107619411) (lf 3162371)) (node (node (lf 963870385950048390) (lf 13423370312) (lf 963870385950048390) (lf 963870385950048390)) (lf 95509714830349899919622172) (lf 122610177982670) (lf 3408183)) (node (lf 29140078370853) (lf 1613893) (lf 9150634525732254580904) (lf 3457381))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 1695823) (lf 17181909224)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125476) (lf 122060220809414) (lf 3293453)) (node (node (lf 10404224882845128286226) (lf 16912449603) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738356244535) (lf 1153045214564843680) (lf 3522881)) (node (lf 6641602578041397330052) (lf 47833655336967) (lf 68727060930605) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 14362001438) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 14966972559) (lf 1711436586065690716)) (node (node (lf 1482905) (lf 15436513332) (lf 1482905) (lf 1482905)) (lf 105015642742935) (lf 68725987057755) (lf 3359007)) (node (node (lf 12684894365) (lf 131955757547606) (lf 12684894365) (lf 12684894365)) (lf 106115691372719) (lf 1044961022799544484) (lf 3195211)) (node (lf 6715398561535624495238) (lf 1646665) (lf 9298240007368015970476) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 1333091880732508196) (lf 1477220814650114056) (lf 7449731119)) (node (node (lf 110512261111943) (lf 1925150) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 62127843434569) (lf 141304224522429)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 68725987057693) (lf 3227943)) (node (node (lf 1288063580369010710) (lf 15033262176) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 1441187619047702576) (lf 131407143297191) (lf 3359055))) (node (node (node (lf 4630618117) (lf 98966247473176) (lf 4630618117) (lf 4630618117)) (lf 483363) (lf 745539) (lf 1657386792661942320)) (node (node (lf 95118293082253) (lf 13422362659) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 132505178579145) (lf 141304224686273)) (node (node (lf 100615582834835) (lf 109964048269376) (lf 100615582834835) (lf 100615582834835)) (lf 68723570860061) (lf 139103322218653) (lf 3178801)) (node (node (lf 1008911880453062800) (lf 16107044971) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1153027620231053472) (lf 136905372803301) (lf 3375457))) (node (node (node (lf 1543626759) (lf 10469269532) (lf 1543626759) (lf 1543626759)) (lf 3020201997) (lf 7315628109) (lf 811059)) (node (node (lf 44533509398537) (lf 2031651) (lf 44533509398537) (lf 44533509398537)) (lf 3691421747) (lf 14698602707) (lf 3260675)) (node (node (lf 153933305790472) (lf 15301640259) (lf 153933305790472) (lf 153933305790472)) (lf 139100906021021) (lf 193520556802128) (lf 3178813)) (node (lf 29140078338053) (lf 11953940561512599404548) (lf 876643) (lf 3342701))) (node (node (node (lf 22541666164743) (lf 16644276252) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 5302181903) (lf 1024123)) (node (node (lf 10537345171) (lf 131952670539816) (lf 10537345171) (lf 10537345171)) (lf 103915996995749) (lf 1794139) (lf 3375385)) (node (node (lf 119857237680274) (lf 15436677192) (lf 119857237680274) (lf 119857237680274)) (lf 4362592311) (lf 8634112179769926238370) (lf 3211591)) (node (lf 30239321546759) (lf 113812943986823) (lf 110016824881924623630434348) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 98965710602256) (lf 1335429) (lf 1335429)) (lf 1333091880732491784) (lf 114912455614601) (lf 132507191861423)) (node (node (lf 92919001325701) (lf 11274616867) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605737) (lf 62128917192781) (lf 1139548160517701820)) (node (node (lf 17044108140551) (lf 109963377180726) (lf 17044108140551) (lf 17044108140551)) (lf 12819341499) (lf 12839492372788972978204) (lf 3408169)) (node (node (lf 106113677893785) (lf 138553498501216) (lf 106113677893785) (lf 106113677893785)) (lf 175926223028272) (lf 1071984270166769830) (lf 3408215))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1794253) (lf 141303419347121)) (node (node (lf 17043571204103) (lf 15033172003) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766697) (lf 132506252353737) (lf 141303956119745)) (node (node (lf 118209782161559) (lf 15436611648) (lf 118209782161559) (lf 118209782161559)) (lf 35738221912093) (lf 139103053652125) (lf 3375413)) (node (node (lf 417827) (lf 16912449643) (lf 417827) (lf 417827)) (lf 581699) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 14027432077) (lf 2056403)) (node (node (lf 6493974569610265067656) (lf 98967321215016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 1761367) (lf 3375365)) (node (node (lf 88520954929289) (lf 876611) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472877) (lf 141302345490653) (lf 3309887)) (node (lf 99517413531813) (lf 13490495621) (lf 1925347) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 11274616862) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 14966989007) (lf 1007675)) (node (node (lf 1286291) (lf 105565196386356) (lf 1286291) (lf 1286291)) (lf 34638307581975) (lf 12765696388745191374874) (lf 3490073)) (node (node (lf 51131384569883) (lf 16644636744) (lf 51131384569883) (lf 51131384569883)) (lf 4228341815) (lf 1603340847750594596) (lf 3375433)) (node (lf 96218610196615) (lf 127008023109831) (lf 132507057823917) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 1974385)) (node (node (lf 110511187435657) (lf 12214255651) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 62128917192721) (lf 210014909087806)) (node (node (lf 47830433718279) (lf 15436529718) (lf 47830433718279) (lf 47830433718279)) (lf 16845889723) (lf 123709890977949) (lf 3522857)) (node (node (lf 123708011454621) (lf 131956697071716) (lf 123708011454621) (lf 123708011454621)) (lf 141300197744817) (lf 128108608659657) (lf 3539287))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 96216999387271) (lf 1884195) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 8855446076609906966728) (lf 1157563658807279808)) (node (node (lf 963853893275631750) (lf 16644571200) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570810925) (lf 123160269373654) (lf 3506485)) (node (node (lf 1466531) (lf 16913465468) (lf 1466531) (lf 1466531)) (lf 1630403) (lf 132506789159081) (lf 3375461))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 15906611405) (lf 1728691)) (node (node (lf 7674638256168252850312) (lf 13087604776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 188022327394326) (lf 3514795)) (node (node (lf 32437673631771) (lf 16107724912) (lf 32437673631771) (lf 32437673631771)) (lf 139100905906333) (lf 141302345375905) (lf 3440961)) (node (lf 125905424130181) (lf 8412634141899923931268) (lf 62129722662989) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 548894) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 16040714439) (lf 1135045110511911098)) (node (node (lf 1286297) (lf 117659824472116) (lf 1286297) (lf 1286297)) (lf 1396149973036613654) (lf 14967070875) (lf 3391773)) (node (node (lf 1279072875734867994) (lf 15436791894) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 4228243487) (lf 130307497435301) (lf 3490121)) (node (lf 127004935774343) (lf 7896134315035445444742) (lf 139104127590573) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 10200793112) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 647245) (lf 62129722499121)) (node (node (lf 7379454313395251101828) (lf 548899) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446929) (lf 132506252353743) (lf 141304224751857)) (node (node (lf 47830836371463) (lf 16644489270) (lf 47830836371463) (lf 47830836371463)) (lf 35738222026781) (lf 15101305037) (lf 3260715)) (node (node (lf 123708011454609) (lf 1925350) (lf 123708011454609) (lf 123708011454609)) (lf 869299194305052832) (lf 132506789404841) (lf 3277149))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 6241787981) (lf 1007715)) (node (node (lf 927837190414786694) (lf 1335403) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607889) (lf 5839151123) (lf 3187075)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 106115557187765) (lf 1843297) (lf 3424567)) (node (lf 55528357437477) (lf 55530505183301) (lf 9150666052578913616040) (lf 3506533))) (node (node (node (lf 13355901063) (lf 15436316700) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 5436465223) (lf 2097401)) (node (node (lf 1237139) (lf 125355600674856) (lf 1237139) (lf 1237139)) (lf 169328817643570) (lf 122060220809366) (lf 3293455)) (node (node (lf 10404369013426366930962) (lf 16913031292) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738356244511) (lf 1153045214430625952) (lf 3547567)) (node (lf 8412490009117514285188) (lf 12027628456416746422278) (lf 62129722466349) (lf 3539313))) (node (node (node (lf 92918464454791) (lf 15033171998) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 16040714383) (lf 1711436586065690684)) (node (node (lf 1286277) (lf 12080472116) (lf 1286277) (lf 1286277)) (lf 104465887019174) (lf 53332555816989) (lf 3490079)) (node (node (lf 14832378013) (lf 16644751446) (lf 14832378013) (lf 14832378013)) (lf 105565935583406) (lf 1062975421309026468) (lf 3244363)) (node (lf 8486285992611741450374) (lf 44535120453701) (lf 9298226494919463764140) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219a4dcc3650715 0xc6c195868f0a5a 0x1bac3f387aa9377 0xc024dfc545137b) (w 0x199c34c49c185a6 0x1a624e2c3751387 0x1fc43dc49c78c82 0x1b6c3c684d68f73)) (q (w 0x272e0a489c98dce 0x1dbc4e6c7fd0f19 0x27463fe873a939f 0x51417989d38dce) (w 0x1fc43f749d5858e 0x19f44ecc7a913af 0x140c4eec54513b7 0x1bc00449df8bc2))) (q (q (w 0x79417849e180ce 0x1c740e6822906e6 0x1b0c35f86c50e06 0x162a0e6c0090d7a) (w 0x2e406947038caa 0xf5a4f1c439015a 0x1a2426685eb0076 0x5924f2c4c30ce2)) (q (w 0x1b9a0b2c17b01c2 0x279e269817b939a 0x27a634c864305e5 0x1b4c36b88010e86) (w 0x134a369c7910f2a 0xb1c17949eb8c92 0x1fea4f7c12113db 0x27ce3f689f18ffa)))) (q (q (q (w 0x27d633386810d32 0x19f44fbc9d70fa9 0xcac16f49f98c42 0x44c26b49fb8c92) (w 0x1a8c350892a93fb 0x263c357893893ff 0x1fc437b49ff93fe 0x1fc43aa46f78f52)) (q (w 0x1df63f5877c9403 0x1fec501c7fd0f4d 0x192a503c549140b 0x19823f0c6db0fc2) (w 0x249c49b8a098b42 0x1f9c3994a0b925e 0x28364e8872e8e67 0x15c2507c5b90cc5))) (q (q (w 0x16c42bc4a118c8a 0x280e501878c9427 0x1b6c3974a1589a2 0x28661f4858c942f) (w 0x1d6c3d7c7b10f5d 0x1cc250ec5491437 0xc340b04a1f9402 0x1cc4170416189da)) (q (w 0xfa4270430d8da2 0x2886320869489db 0xf242664a2389a2 0x289e1f584e2944b) (w 0x1d4a514c3670d31 0x1fac3794a2b8ffa 0x49637281248de7 0x198a372c9d10ea5))))) (q (q (q (q (w 0x3f44264a2d8b66 0x28c6157823a945f 0x157a519c2bb0751 0x1bdc2a54a35895e) (w 0x174c347417582ea 0x190c34a46f789f6 0x28e63fe87d2946f 0x198251dc0fd11d9)) (q (w 0x17ac3484a3d8b72 0x2906372838e947f 0x241a36bc6d70df1 0x1e9c2a446f981fa) (w 0x1c843d287829487 0xc0a522c2290852 0x3c400e4a4783e6 0x119c2348a229493))) (q (q (w 0x292e1f5801c9447 0x1a32526c35b0601 0x1b343914a4f8696 0x271c26847238452) (w 0x294e323857094a3 0xe3a52ac6730475 0x3dc5174a5786b6 0x152450d838e945f)) (q (w 0x1064224841a94b3 0x29763f8873094b7 0x256e464895b0039 0x297e29785f10d21) (w 0xc12530c7b10e6d 0x28ac3fd4a6383da 0xe42532c38f1457 0xedc5254a67943e)))) (q (q (q (w 0x6cc0da821c9497 0x29ae2e9869094d3 0xc0a536c66d0d31 0x1c841144a6f8cae) (w 0x28e651c87fa8e43 0x10e2538c69b0c4e 0x157c23a84f108a2 0x271c2694a738aba)) (q (w 0x1b6c3c687fb14eb 0x21b443c801c8f1b 0x21f4096812910f3 0x29e6283817894ef) (w 0x6d40db83031131 0x63c1a883a894f7 0x29fe372838a94fb 0x1cbc36d873b05e9))) (q (q (w 0x1ccc3f94a8185be 0xce434082df0e67 0x1f9c3f94a838a0e 0x2a1e3998680950b) (w 0xb92524c1031491 0x2a260e1829b14ce 0x54a545c5070d01 0x130426f4097812e)) (q (w 0x8d427a8676951b 0x27cc33f4235846e 0x1a163428658846f 0xbc2547c36705e1) (w 0x1fba53fc36714fe 0x2a461c58a019402 0x2a4e39887f10e1d 0x2a5638887e70ead)))))) (q (q (q (q (q (w 0x196254bc3cd0af9 0x2a1c16e4a998cea 0x7254dc3390a0e 0x133426f803b01be) (w 0x2a7626084f309ea 0x1824214877d0f91 0x133254fc36b0efb 0x1f9c3c84aa189f6)) (q (w 0x2a8e1b6838e8f23 0x1eac3b9c7e70ee5 0x2a9e2a48409154b 0x200439fc7e70e7d) (w 0x2aae090881e9553 0x1b0a404c0791011 0x2ab6004871d0fca 0x15e42be82590bf9))) (q (q (w 0x2ac61a9823a955f 0x1f5c388c7e70e21 0xd161a28ab08faf 0x1502558c7af0a91) (w 0x276434049db93b6 0x2ad616382dc9567 0x15e255bc63f0add 0xd9c1c74ab98bea)) (q (w 0x2af616382f09577 0xd1e1a383570475 0x1a621abc1c30ae1 0xdb42a48abf940a) (w 0x1b2e36686ca9583 0x1e52366c2d70cb1 0x2b0e3a187958f62 0x8ea562c1c3040d)))) (q (q (q (w 0xd9c55e4ac785ae 0x2b2e33886589593 0x1522566c6670d01 0x27642a54acf8922) (w 0x2b4e1bd83a295a3 0x2b562a28a1b0715 0x1a0250aca150a89 0x287c1c54a919522)) (q (w 0x152a56cc2df15af 0x2acc2a24adb8922 0x2b76500867e9567 0xbd256fc32d0722) (w 0x44c4e54ac39586 0x2b8e4eb86e895c3 0x1c543bbc7b10eed 0xa6c248820d0812))) (q (q (w 0x1bc636c86f08e2b 0x175456f4ae58296 0x41c0a44ae78536 0x2bae24b854895d3) (w 0x2bb636286c30011 0xe82577c6e90295 0x52a578c27904e6 0x17544b64af3937e)) (q (w 0x1d40a44af592ca 0x2a662638a9895ef 0x1f4257cc07b080d 0x41c0a24afb8e46) (w 0x2bfe241863695fb 0x6d40fc8ac70601 0x2c0616982ea958f 0x1d1238bc6d90e2d))))) (q (q (q (q (w 0x175447347458db2 0x2c0e46988df0d5a 0x1ec582c4910811 0x1b6636c8738960f) (w 0x2c02556caad0451 0x2a942a54b0983b2 0x1c7638e82289617 0x15b2586c6410cf9)) (q (w 0x1dfc2144b0f8c7e 0x2c4619f823a8eff 0x2c4e248807b11cd 0x1eb43ecc7db0fb1) (w 0x2c5e2a58629162b 0x2c662488b0b1609 0x1ba258dcaa50809 0x2b1258ec7310fe2))) (q (q (w 0x1ee43874b1f8536 0x2c8e5208a8e9643 0x1f6c3ba4b2586ce 0x52c593c6ed0eeb) (w 0x2cae3218a289653 0x1b6c39d87fb151e 0x1cee3ab838e8db7 0x2cb603d80771019)) (q (w 0x2c1603d8b291609 0x2782597c9bd0a95 0x15ea361c6c50d86 0x44417b46c58bee) (w 0x2786321869885ef 0x274c0a44b31951e 0x1afc35e80089667 0xbde1ba82f68d7b)))) (q (q (q (w 0x1cba35fc7550721 0x1f6c3894b35939a 0x135a59bc6ed0e27 0x1f9c3754b39820e) (w 0x51459dc7570dd7 0x2cfe16b8318967b 0x2bea5a0c11310e5 0x1a64137860906c2)) (q (w 0x2c741704afb8d2a 0x52a5a2c14b1687 0x2c6c2a44b4780e2 0x18742a44b498922) (w 0x2d362c286609697 0x13525a7c3d50af9 0x2cec0a44b518c92 0x2d5603d814896a7))) (q (q (w 0x2d5e33383671521 0x1a025acc1c30415 0x1fbc5adc2df0c86 0xb7a368c6d10e62) (w 0x1522398c6ef14c2 0x5223f7c4d71406 0x1ea42a44a61964e 0x2d7603d884a964f)) (q (w 0x2d7e43d807b10dd 0x19625b0c07b16b1 0x1eca5b1c4c505b2 0x1cdc5ad4ae595ca) (w 0x2b5c16e4b5b8fee 0x2d9619c8ab295af 0x19f25b3c5d50cf9 0xcdc33f4b6989f6))))))) (q (q (q (q (q (q (w 0x9ec05f4b6b8bba 0x9ee19c8850817f 0x276a588c3491621 0x28e43114b6d8a0e) (w 0x2dbe302828b0d2a 0x81a5b8ca0d05bd 0x2cf41c84b738e2e 0x2dde199839096eb)) (q (w 0x1a625bcc7fd0f6d 0x191c2b74b7b86da 0x1eec5bec2e10c8f 0x1fcc3af87e70e72) (w 0x2cdc0a547398ff2 0x2e0603d820d16ff 0xbaa5c1c07b0419 0x94c3458651049a))) (q (q (w 0x2e1e24a8408970b 0x2e260ab81591489 0x197a5bccb790ff5 0x1aac32e4b8b8d5e) (w 0x8bc1bf4b8d8b36 0x15942c64b8f8456 0x2c09b4b918b2a 0x2a143dd4b93801a)) (q (w 0x2e561878358950b 0x2c025cbc53509b9 0x14cc26e4b998072 0x13242704b9b898e) (w 0x13042704b9d8262 0x2e86098895a973f 0x204e03d80751025 0xd061a0834d0475)))) (q (q (q (w 0x19821a6c6f10285 0x77c1754ba38b5a 0xc0a5d2c22f05aa 0x256a5d3c05f00c2) (w 0x2ea658080df0072 0x29225d5c4770c25 0x15942c54a49876e 0x2ebe13c81fe975b)) (q (w 0x2eba5d8c7d30c4d 0x13841818301174e 0xdf41a04baf825e 0x2b4a5d9c3a70752) (w 0xad4155823b0682 0x12942af4ad39766 0x1f9c3dd4bb58a4a 0x1efe3d887be8f77))) (q (q (w 0x1fea3f3c5210abd 0x4bc53d47fb942e 0x157253dcbaf142f 0x156a5d7c49f0a6a) (w 0x2e2228bc5330a2e 0x2c45564bb78162 0x62c0ab8155015e 0x175433f40af830e)) (q (w 0x2eee1ec85909773 0x16141814bbd8c02 0x2f060978bbf89c2 0x2f0e0f181070605) (w 0x54a3dec7db0f79 0x16543304bc5805a 0x2f262cd8662978f 0xdec1be82b50475))))) (q (q (q (q (w 0xbfa5e5c3a30752 0xdec11d4bcd83f2 0x2f462908690979f 0x16325e9c5eb0d15) (w 0x27dc3144bd580aa 0xc42be49f78cfa 0x2f5e32a82ea8063 0x157a5ecc4950815)) (q (w 0x116c0564bdb889a 0x1b2e365800897bb 0x102a4fbc66713ed 0xaac5884bdf80f2) (w 0x2f8e0fd830297c3 0xea41d3837d1621 0x2f9e1b689f497cb 0xc0a5f4c27d05fd))) (q (q (w 0x2fae16989c104f2 0x4f25f6ca2b0d35 0xc125f7c00d0016 0xa6440c4bf186b6) (w 0x175456e48198536 0x1d763af875c97e7 0x2fde4038bf5871a 0xc125fcc35b05fd)) (q (w 0x964348427384e6 0x1efe3df86ee97f7 0x4e2072c0e50cb1 0xbfa09cc13b0026) (w 0xd0c11d413b80ba 0x15942c44bfd869e 0xdf413983a697ff 0x300614e893484e7)))) (q (q (q (w 0xdb43338bf716f5 0x1c063af870097ef 0x1a5a11bc2371385 0x199c5bd4c038cce) (w 0x2484199884e980b 0x2694199885e980f 0x302e3ae838e9813 0x3036602836d14c9)) (q (w 0x2f865f28be11795 0x15fe344864d0afd 0x19da02cc059017d 0x173430a40bf8ba2) (w 0xfee1db83fa8c2b 0x159a1fcc3b707f1 0xedc1fb45678776 0xf5e1da83d687ef))) (q (q (w 0x7fa0fec1b503f9 0x173430941ff836a 0x17ee2e585fa8c27 0x17fa2fec5cb0bf9) (w 0x6cc0ef45cb8b96 0x7760d981dc83bf 0x2eaa0f0c1b303c1 0x1aac51645ff8b9a)) (q (w 0x17a62e185e88cef 0x17922f3c5c30bcd 0x6b40f545e58b86 0x7a60d681e883d7) (w 0xf1a168c1af05a1 0xebc1f043c7875a 0xf7e1d783de87c3 0x18221e2c3ad0789)))))) (q (q (q (q (q (w 0x171c2b146098b8a 0x2e161a98b848ac7 0x2e92539c3b514e5 0x10dc4f24ba58472) (w 0x2a7621b8a9c93cb 0x29ea5b2c50716c9 0x5c4f14a7b85da 0x7360d581cc93c7)) (q (w 0x22364c6c90011 0x1b1c00446c18d82 0x1b1e36a802a8013 0x8a2015c6cf0055) (w 0x1c6c11446cf8e32 0x8a638f82288dab 0xb42125c7250495 0x1dec21442d18e5a))) (q (q (w 0x1c6e3c084288e33 0x10a238fc7830851 0x1e1c23544298f0a 0x1c963cc84ee88d7) (w 0x158a277c79b09dd 0x1f8c32545638f6a 0x1bf63fe86fc8c97 0x1c92235c7fd08d5)) (q (w 0x1fc412547258ffa 0x192e3f8864a8497 0x1b1a371c7db0dc5 0x1ec437746c78fb6) (w 0x1bfe3d886fe8ddf 0x1bea277c7b109dd 0x1fa436746fb8ebe 0x1c663f487188d9f)))) (q (q (q (w 0x1b52360c7eb0d81 0x1f9438346d58fd6 0x1cb63f287628e0f 0xb423afc7e50ed1) (w 0x1f942b142d18fca 0x263e680088ac7 0x1c6a114c7cd0451 0x1e9436e471b8f9a)) (q (w 0x1b7e3d286de8dbb 0x1e2a3b1c7a50ed5 0x1e943d047698f4a 0x1b263d286c88ed7) (w 0x1b8238fc7a50e3d 0x1d4438546e18ea2 0x1cae3a8872a8e17 0x72219c4330039))) (q (q (w 0xed400e43b98772 0x1d46450801c876b 0x723bdc9530039 0xedc00e43ab8756) (w 0xeee1dd801c876f 0x72216c42d0039 0x235c00e4437886e 0x1e0e4a4801c8f03)) (q (w 0x723c2c93d0039 0x257c00e4787924a 0x1e664ab801c8f17 0x723cdc9410039) (w 0x253400e47a1921a 0x1ec6417801c8f4b 0x723dac9450039 0x215400e47cd91e6))))) (q (q (q (q (w 0x6e00d8438803b 0x10e23edc8a50871 0x5c21c40118022 0x10e646087da802f) (w 0x1d422b3c1b90acd 0x22fc3bd47518352 0xeae45183aa8ef7 0x158a1ddc1b90775)) (q (w 0x22443c045638362 0x1e0e45a87828f03 0x1e1a3c2c8a90f09 0x23343c54787913a) (w 0x1e6646287988f17 0x1e823cdc8ad0f35 0x22e43d247a19132 0x1ec641187b08f4b))) (q (q (w 0x1f323dac8b10f69 0x212400e47cd912a 0x1f6e5638304803b 0x278a3f1c42f13c9) (w 0x70c5be47e58016 0x27bc37283868fd3 0x70c2b9438786ca 0x70c52982dc8dcb)) (q (w 0xcac19688688fd7 0xb2c1648aac8fe3 0xb9416f81c10ffb 0x16a41e6841c905f) (w 0x1ee43f54855895e 0x6c4ad47eb94ba 0x22464d68011002e 0x18fc3aa87b90add)))) (q (q (q (w 0x70c2ea8ae70722 0x4ac093895a9133 0x229632382dc9143 0x1fe43f986d90f76) (w 0x70c2ea867f1183 0xd9409082f291af 0x24360fa858c91e7 0x2496403874505e5)) (q (w 0x4841638375138a 0x17ec12e868c927b 0xb0e13a82c29283 0x61c5dc816f0cf9) (w 0x201c3ff870113ae 0x17543338375138a 0x3ac07d8780928b 0x12bc2db841a9293))) (q (q (w 0x90c2228a44929b 0x254e2b785710b86 0x135c25f83dd15d9 0x2504344495789a6) (w 0x257e24f85589283 0x278e43d8365121d 0x279626684531281 0x2cc0c38bb70315)) (q (w 0xcac1c34aad8316 0xb1c5b889ee870f 0x83c3eb8628958f 0x1f5e14e8075092e) (w 0x2b9e39a87bd0add 0x70c46b82dd0c7e 0x4444454b7d8baa 0xaa41598bce9757)))))))) (q (q (q (q (q (q (q (w 0xe9a5dbc3a90746 0x2ff41548bcf86fa 0x14b43464be5976e 0xa6c1968898981f) (w 0x235c3218b7c9133 0x2df616282f291af 0x25ba608c10709c1 0x304e1ec83e9160e)) (q (w 0x305613a827f019d 0xb5460bc03905d5 0x18fc33e4ba5974a 0x30663dc89d70ade) (w 0x102a60dc4910815 0x94c52a4b0b9616 0x77a129c6910d1a 0x1944175803904b2))) (q (q (w 0x8ea52ac6910d1a 0x2bb2159c2b30552 0x6fc3904c1d8216 0xdcc177836f040e) (w 0x12242478428983f 0x29b4611c5491843 0x42c36586c9183e 0x52c0a2806f00ce)) (q (w 0x30963368694983f 0x1382613c6510d1d 0x187434d4c298c9e 0x18746128c209857) (w 0x1a5c3378722985b 0x30be536861d1842 0x1bde2a586f70c51 0x30c60a482ef0419)))) (q (q (q (w 0x30ce1ba811113d1 0x188a61ac29b0721 0x81a61bc5c30b8a 0x30c261cc1ad0356) (w 0x1522618c7170de2 0x4cc5d44c3b8f66 0x1c7c3e285e8987b 0x1bc03386ca8bd3)) (q (w 0x30fe50285448f8b 0x1b2c166810b05e5 0x6fc0f381e50e46 0x3106107820d038a) (w 0x42c167c2cf05e5 0x310c3e28c409887 0x81c5e181448f8b 0x2f0e22b85fa840f))) (q (q (w 0x52a620c6730d19 0x13fc2a24c458dd6 0x2b2624cc21188f 0x6ec1034c4b88aa) (w 0x21d2103c2d31602 0x313e1b38c4d86ea 0x1c72628c10b0289 0x1a6a361cc310d86)) (q (w 0xf9c20a4c3186ea 0x1d1438b87c498a7 0x1d0c3778c1e98ab 0x308462a88070f8a) (w 0x41c4f447c5988e 0x268c1f48c1f89c2 0x201c3e2870d13a2 0x12444b788c718aa))))) (q (q (q (q (w 0x25644d58c471842 0x315e1ba888a8f8b 0x307a3e2c4c10f8a 0x27c44d183e918ae) (w 0x13043d987a70e8a 0x1f16248896f0f8a 0x10a2361c36f0d85 0x31443618a6d18aa)) (q (w 0x1ecc3d386f113e2 0x175c30286030a92 0x231c31486270bb2 0x1b0e4cc89591356) (w 0x1b0c628cab10fb9 0x219a361c9990f8a 0x1b0e3618c558202 0x52262cc5291449))) (q (q (w 0x222a5d5c6f11756 0x31761c78c5b86da 0x81e3788717040d 0x138409981030775) (w 0x26b42b38c13173a 0x4cc4ad4c138982 0x22441f18b9d09c2 0x304c32c86710206)) (q (w 0x25bc62c82070ef2 0x247c16984c10922 0x81c3d94c138d86 0x1b0c48f8c130a92) (w 0xfa44d1420792fe 0x5c00d87868d87 0x15ac3144c138022 0x1ec248840b041e)))) (q (q (q (w 0x1f163e2854898bf 0x1384099810312b5 0x1b0c3e2891f173a 0x266462f896f0982) (w 0x1c443b987d90f5e 0xe443ab87590eb6 0xd544bf893710ce 0x81e103831b0696)) (q (w 0x22ca1aac3710d31 0x6c60d581b10ade 0x217a3e2c1151839 0x1c8a60ec85707d2) (w 0x30b66168c2f06de 0x1382617c11105e5 0x40c4ad8133174e 0x317e26082d301e2))) (q (q (w 0xdbc17882050295 0x1c8c3a286f1059a 0xa2c6168c21100e 0x231c62385490526) (w 0x522616c9591356 0x222c08882f7040a 0x30b43d987450de2 0x30c42348b88985b)) (q (w 0x1bfc400818b030e 0x11a61ba87430e7e 0x1a6439fc9f10dcd 0x8143218c618282) (w 0x141423482f705e6 0x61a234c3750222 0x27a2631c8070e02 0x1ecc3d3874513e2)))))) (q (q (q (q (q (w 0x317c616891e93d3 0x81c4bf810110ce 0x25742ea856c840f 0x30b61d683b3128e) (w 0x170c2e4867f135d 0x31963338bb898bf 0x19f2633c35b0749 0x19ac3404c698b92)) (q (w 0x31b6333867c98d7 0x17542a287a913ae 0x81c4db8c6f9332 0x31ce2838c5498e3) (w 0x81e10389b718e2 0x2e82636c5d518d9 0x9a434b4ba18266 0x1c643c44c7184ce))) (q (q (w 0xfa426e47898932 0x179e12185e698eb 0x22322e3c5c70add 0x1cac2144c778222) (w 0x31a62e18c688e57 0x31e60d681ab0415 0x31aa63dc2410d05 0x10f41e24c7d8642)) (q (w 0x320622085e698ff 0x1dfa641c07b0415 0xd2c5804c85890a 0x10942118498990f) (w 0x179c39187c69913 0x171434a45e78b86 0x19bc34c4c8b8b92 0x1ec2044c8d86c2)))) (q (q (q (w 0x15242308694991f 0x171e2e185c69923 0x1522649cb0f0cfd 0xf41da4c9588c6) (w 0x326603d814a992f 0x4400d80170f05 0x31ee1218c7a9937 0x32760e2806f041d)) (q (w 0x1e2a64fc4c109d9 0x2cdc1074ca18206 0xd6c34c4ca38296 0x325e0d98c96994b) (w 0x1822609c9331825 0x19bc34b4ca78f96 0x32ae00d83b69953 0x1822656c36d1101))) (q (q (w 0x26f40a447d18fa2 0x1c82658c545195f 0x162a659c289051e 0x1e6a65ac60d03f2) (w 0x25ec00d8011002e 0x32e61be83a0996f 0x2a962a48aa50815 0x32ee3a989f10d31)) (q (w 0x83265ec07b15d1 0x270a65fc38f152a 0x1d744f88c5d070a 0x151455987b30f4e) (w 0x317649b8c730cce 0x1382660cba109bd 0x256a661c3eb0266 0x13040818cc301e2))))) (q (q (q (q (w 0x331e3ae838a998b 0xc7c664ccbb0715 0xd84337850f1997 0x333638c8a450f3a) (w 0x121466684ff18a9 0x2b942a44c55887e 0x26ac4638c55199b 0x1ec144828f12b2)) (q (w 0x1d5a62ac93712de 0xdb439d4ccf988a 0x1ec4458c45988a 0x315649b896f18aa) (w 0x2bca646cc8d1489 0x25bc03d8c5d18aa 0x1bac3ab838a98ab 0x33464f8869a98bb))) (q (q (w 0x1a3a5f6cbed071d 0x331448f4cd38ce6 0x335662a897f198b 0x1d5c0c3816f0715) (w 0x51437386eb0dfa 0x307a66bc88b0222 0x1ecc3d3874513e2 0x219c1f58cd70a8a)) (q (w 0x3c4081810112b6 0x315466a83670982 0x11a262ac93712fe 0xbca234c289051e) (w 0x2cae4e889f11656 0x133266ac3ef0b21 0x31cc5794cd78c9e 0x2242639c96f00f6)))) (q (q (q (w 0x30f41814cd98a52 0x1bb4389820b03c6 0xb4c64381bb0296 0x4446304c3d8696) (w 0x1a34332888b06ea 0x336e353807b09f6 0x1ec2a18bab0f65 0x1b7c3e786089757)) (q (w 0x79432180b50d3a 0x62c17b82f30092 0x1b9c37e89d113e2 0x1261ba81110292) (w 0x2eac24984851116 0xd2c61e891f19b6 0x25bc03d8c73136e 0x315410389b312fe))) (q (q (w 0x27c44e2888a8dbf 0x2eae2608c748f9f 0xbda61ec6010d29 0x22424e9c14913a6) (w 0x4444e94c558c16 0x16741f4841a93a7 0x12cc4bf8c739346 0x26cc03a881b00ca)) (q (w 0x1a7263ac6df040e 0x163c3218cdb8c02 0x27444f881e305e6 0x222c373837513a6) (w 0x130427081070292 0x129c44849d387d2 0x16744e94cdd893a 0x1b7c6628c751346))))))) (q (q (q (q (q (q (w 0x81e4bf82071366 0xbdc36fcaa91389 0x31d62cd866093a7 0xedc05f83151731) (w 0x19640998131153a 0x130434f84df09ba 0x159c54ec2d30cbe 0x25ac4548c75198b)) (q (w 0xc545d24cdf80f6 0x196427a8315817e 0x198434f859b0ace 0x337c670c65f0982) (w 0x1ec4b5820105a6 0x338e339868a99bf 0x137402f80f10269 0xbda672c4c109be))) (q (q (w 0x1d743a2838f040a 0xbde61f89c2840b 0x201a61fc13f19c9 0x259a672c9c5040a) (w 0x25c434f865b0b36 0x2d7c4f1807b19ca 0x337c03d890f0402 0x337e03d8927040e)) (q (w 0x1984670859b1989 0xdfc17f4cc585a6 0x33960da82330472 0x339466285cf1539) (w 0x77a54ec20105a6 0x4d2662cb011732 0x339e26f84dd00be 0x2a761038a9d187d)))) (q (q (q (w 0x2aca61fc3bd080d 0x173c32c4ce98cce 0xb4c2608ce10ba2 0x13ec5794ce18402) (w 0x5c64b4ceb899a 0x301c2838ab299db 0x441eb4cef909e 0x404677892099e3)) (q (w 0x197a677c9210cce 0x24246778cf38d3e 0x2a761038a9d19c2 0x2a4628383331521) (w 0x62a56ecadd0715 0x1bac37e87ab192a 0x325608881490dce 0x12437582990e75))) (q (q (w 0x32560888c950292 0x33aa668ccd10f4d 0x27c45984ce18982 0x1b9c0a54b3193a2) (w 0x2cc61b38b3119d7 0x524608c3d91821 0x201c34d4cef95f2 0x524378860919eb)) (q (w 0x13843af81070f96 0x2be267bc3d907c2 0x2a942428cf71652 0x1304670887b077a) (w 0x7940f38c950c2e 0x2be630b8b3106ce 0x124c242804910e9 0x249c67083bd154a))))) (q (q (q (q (w 0x2a7466f861715f2 0x2a7650d85448093 0x83457ccb370291 0xbfc4e081e3020e) (w 0x2ba41814b2985a6 0x32fc3ab81e30dd6 0x2ca41ad8b31871e 0x25b4487829b05a6)) (q (w 0x4cc08187849653 0x198407885bb177e 0x243c59bc2d30982 0x249a66fc20100f6) (w 0xef45524b299652 0x33e62488cf799c2 0x2efc09981030f31 0x247416986610b76))) (q (q (w 0x80426080f119f2 0x1241038cdf1652 0x2d7e1008b5e9653 0xe3a66fc6eb0289) (w 0x2d7c1b28111167a 0x1ec493896d0536 0xe3c0888b52967b 0xa6c17689e310f6)) (q (w 0x278e59e892712da 0x2d7e1b38c951111 0x24d264ac4fb0a89 0x1245948b3d16be) (w 0x2ca459e89e319f2 0x11b425b40498092 0x278e2838544896f 0x2ca615a82ab0475)))) (q (q (q (w 0x2cf60db81b305d5 0x1245afc6ad0cbd 0x26f42a44cf9840e 0x124403d8cf699f7) (w 0x141c080885699fb 0x27c44e2887a99ff 0x2bd467f867d0fda 0x2cdc4b8890f0cce)) (q (w 0x219259bc2010d46 0x34062838cff8202 0x1eac378877319dd 0x26d468085450f66) (w 0x33dc6708491077a 0x1a8c2608b3700f6 0x81c0248cf90cbe 0x404081801c8093))) (q (q (w 0xf8c1f58caa966f 0x338629c84dc9957 0x118c24c87690e41 0x151c16685e10bc6) (w 0xbcc0c58c690cfa 0x1d1438089d70f5e 0x79440387ff100a 0x199c4e989c5035a)) (q (w 0x1e62166c3750222 0x12664d4801b002e 0x27444f88c1d183d 0xd9414d838f0ea6) (w 0x404428884f10ca 0xbca2f0c3fd0982 0x190c4e9c75313a2 0x141c1664c1d8716)))))) (q (q (q (q (q (w 0x4441028140859b 0x10f42b6420586ea 0x28a4230863f191a 0x8143e088071862) (w 0x1da43e38c891902 0xb3418f8cb30e46 0x11a42a3828f0512 0x1b9c3d389b9071e)) (q (w 0x269c4618b2b0ea6 0xd94088899712aa 0xb36334867c840b 0x2cda21ec0810835) (w 0x2b2c21c446981e2 0x1da61dd83b7036e 0x7f23e3c3671655 0x2b2e2c6858904fa))) (q (q (w 0x211239dc6eb0e75 0x173c2b345e18bc2 0x1f1c3a9838e8acf 0xa646004b2b86ce) (w 0xedc2198ce0966f 0x330c67280f1086e 0x300608184c105a6 0x245a60fc36d17d9)) (q (w 0x19842d0853f1802 0x2222600c049040e 0xa6c5954205840a 0x13840838a0b040a) (w 0x3c43b442058982 0x8143b4c3e307d6 0x1adc0808c590bc2 0x19842d983fd0a7e)))) (q (q (q (w 0x81617681030982 0x13840838b2b1415 0x2cdc35b8c590ed2 0x13040818c01040a) (w 0x19842d983fd0a7e 0xeda102c049040e 0x178608183eb01e2 0x17c2f080190269)) (q (w 0x1da62608a8d09ba 0x81610382050cbd 0x133411c84f3017d 0x1036260840d0bc2) (w 0x14e405f82390865 0x10345ce84dd09ea 0x13041698cc30cb2 0x159c29f89170206))) (q (q (w 0x178626483b8881b 0x282e2a28a050d29 0x13d45888ba5017d 0x103211ac5d1046a) (w 0x19842d0865f0d46 0x10360248207040a 0x201c32c874516f9 0x4444e28375046a)) (q (w 0x159c44189a51172 0x17463338694846b 0x80409f82350ed1 0x197c35184c105da) (w 0x81420686610b42 0x2162024c2070092 0xdb454882058202 0x124333892910fa))))) (q (q (q (q (w 0x103634f865c846b 0x12410382351302 0x1da62cd8976846b 0x8d60248207046a) (w 0x8d44be84911999 0x8d6024896100f6 0x25da59bc6b70cbd 0x81c11a8b7d8b42)) (q (w 0x8d610386610092 0xbda600c65d040d 0x44443e4c8186b6 0x1ab43b48c009913) (w 0x1da61038049046a 0x2582102c5070409 0x1fdc3d78adb16fa 0x175433386610cfa))) (q (q (w 0x8144ba876912fa 0x197a102c2070092 0x8144c087698d46 0x1260248207046a) (w 0x7a2102c4710c25 0xbca103c71d0e0e 0xf5a11ac11106ca 0x101449d4b7d88a6)) (q (w 0x162a600c3af075a 0x19fa672c589169a 0x11dc1fc4cef865a 0x441db45838b06) (w 0x133428f851301be 0x136c1fb4cf780be 0x277226dc05f08ea 0x1ab43314cf98a0e)))) (q (q (q (w 0x124c2a44d018b66 0x341624d855c9a07 0x2512683c6a10cbd 0x60405649458242) (w 0x35c128803308b2 0x11d41fd403381a2 0x116626584148303 0x1a22684c6a50d11)) (q (w 0x2ca45e74d0b8bd6 0x34365e5834317fa 0x2f52687c7d90c4d 0x19042694bd580a6) (w 0x151450184d29a23 0x34c31884b69a27 0xdfc21780ad04ea 0xc1429c8b8f034e))) (q (q (w 0xfc4030805b05ae 0x138426f8cc3174e 0x199c5b241a78982 0x141c19c89f487e3) (w 0x18c63538d0c896f 0x27d60978a6f09c1 0xfe2537c0850771 0x138426f8d0d88ea)) (q (w 0x344a68bc4c91a2b 0x346e5598d198c82 0x1a3a68ecad10d05 0x7642bd4d1f8bee) (w 0x15942bd45ef8bde 0x348e4e684d29a43 0x15e2692c5a70cb9 0x174c693c5950aca))))))))) (q (q (q (q (q (q (q (q (w 0x2fa61408be89a53 0x34ae08180f10f01 0x4ee169813b1381 0x348a696c69f1a49) (w 0x152456087a70c82 0x34be55f85449a47 0x34c634584fb0cca 0x34ce2ca856519c9)) (q (w 0x1b2a69ac5950cb9 0x10a44ab810d022e 0x288c2354d378efe 0x27c44e6860307b6) (w 0x288e51c862088d7 0x133251cc4c10999 0x1dc5ec4d39879a 0x34f63b784089a77))) (q (q (w 0x61a69fc4af0c79 0x67c5f24d4182de 0x350e0998b9e97cb 0x13f46a2c4bd1a25) (w 0xcc463d83909a8f 0x6b40d782f098f7 0x352e2b286589a93 0x1b4a6a6c03b0999)) (q (w 0x166c4a54d4f86ce 0x18046994d5192aa 0x355625785589aa7 0x59a6abc3e50b11) (w 0xeb41ab4167831e 0x9640ee43578766 0x356e1a886909ab3 0x1a2a6aec3510d19)))) (q (q (q (w 0x1b6416f4d5f869e 0x358e2d0894a9ac3 0x15725b9cb730f81 0x1b643e04d658942) (w 0x5ee0bd81449acf 0x35a626f847509c1 0xd9408889e90a89 0x30be1638c2e9ad7)) (q (w 0x83a6b6c5a10cb5 0x1ef42b84d6f8e1e 0x274c1c54d718e6a 0x35ce3338a2893a7) (w 0x302e6168c0b0f81 0x13726bac375185d 0x17c26f4d778982 0x13dc0b44d7989ba))) (q (q (w 0x35ee1b2838e89ef 0x1d0a6bec4c11af1 0x131c00b4d7f8dfe 0x296c27084e308de) (w 0x296e029805d0836 0x302a6c0c05d09c1 0x2f1c2d188d50536 0x17c41eb4c0b8cc2)) (q (w 0xb1c16f4d838bd6 0x361e2608c589b0b 0x10626c4c49d0839 0x193c6bc4d8b87da) (w 0x61c6bf82f29b1b 0x2f6e5ed86909aff 0x338a6c7c3330715 0x1aa45274ce38bd6))))) (q (q (q (q (w 0x364e32786889b23 0x3656224844d099a 0x81a6cbc19d0ab9 0x253c44f82970536) (w 0xd9c1794005800a 0x253e08c8207858e 0x252a6ccc65f12b1 0x255449183671816)) (q (w 0x366435086ab0d5e 0xeaa605c9591216 0x16d44aa4d9981d6 0x36762d186609b37) (w 0x1d5a6cac44b1b29 0x273c6004d9f8ee6 0x30b42ca894a939f 0x198460087710f72))) (q (q (w 0x358c3304da18cf2 0x24ea6d0cda11ac7 0x250c6d084911ac6 0x1d1467a4da19816) (w 0x2b2c52d858c99eb 0x2a3a52dc5a107d2 0x189c321828d000a 0x242c1b386971952)) (q (w 0xeb430d856c800b 0x1d7455d43ad8766 0x18046998947075a 0x27c43bb87dd000a) (w 0x1ee43bc87450ede 0x12444a58c010ee2 0x358c60589431276 0x257435189231216)))) (q (q (q (w 0x1a6a002c65f1b42 0x3ec6cc43ad940e 0x296e2b28a5a9217 0x3542600c69f1459) (w 0x362002c661000a 0x11c431a40a98152 0x144ac4c0b8c7a 0x16a41e68412800b)) (q (w 0x1052654c3e3093a 0x4b4271808508de 0x358e1fc84dc9aa3 0xc1a6ccc3cd1471) (w 0x131c26f4da186b6 0x36960978a8c9b47 0x15e26d3c2d90605 0x194c6acc57d1ab2))) (q (q (w 0x36ae257841c9b53 0x36b6095808502a5 0x69a6d7c29b0719 0x153c0a983050732) (w 0x350c6be805500c2 0x2f1c4a54db18256 0x295c1834db392b2 0x36d63528a3e94af)) (q (w 0x24ec24889cf09a1 0xebc330894b0b42 0x252a4e7c9590762 0x273c4aa895918ea) (w 0x3dc6d8890a939f 0x198426084cd01f6 0x24fc4ac80050cbe 0x301443b49cf939e)))))) (q (q (q (q (q (w 0x248c61687b713e2 0x197c35586af12aa 0x250c683895d1b66 0x366c46a4877939e) (w 0xd5e4a38357185a 0xc0a4e7c5210999 0x21dc4ac4d9b83ea 0x14c02a89f490ef)) (q (w 0x36de21785389b63 0x144a581fb1215 0xec41d784d09b73 0xb1433387e09b77) (w 0x30b43db8db90606 0x19e400283b30762 0x1b6417247e19b66 0x256433083570f82))) (q (q (w 0xd5e2b486790386 0x23544ac85b50cc1 0xd5e3f0895506ae 0xd5e1ab80fd11e1) (w 0x28ba616cb5f12b1 0x248a6d9c32d0666 0x25541ab8db3185a 0x169c33043578fc2)) (q (w 0xd5c4a38959185b 0x54a1abc7e112aa 0x15220d3cdb1034e 0x1e9c402838d1856) (w 0x1e5c4e687950eba 0xcac0d3893f09a2 0xb6442988f10756 0xc0c07b835b05a6)))) (q (q (q (w 0x248c4aa8db9060a 0x197c679803b1286 0x25643308d070ed2 0x21dc00283b1075e) (w 0x242a01dc35712ba 0xee002803b0256 0x7aa0d3c59b0819 0xcb41c543578e0e)) (q (w 0x1f864f582f48757 0x138c26f83f50bc1 0x214e13b86128bc3 0x21de0ea82d505d5) (w 0x87a485c2a51461 0xfea49fc1f1054e 0x104c20e847700aa 0xdbc1b98a4492bb))) (q (q (w 0xf601e81dc9463 0x2432615c57904aa 0x1a9c3484db38aca 0x6c3d84db986a2) (w 0x36f641e8011002e 0x36fe24d84a5002d 0x274408c89eb05e5 0x4424c4dc1939a)) (q (w 0x15c05e44999352 0x126202cc059060a 0x85a05ec52b0a36 0xb7a6e1c039005a) (w 0xce454547fd8ffa 0xcdc3404a8b8cce 0x36ce2cc8db29b8b 0xf7a512c51f1449))))) (q (q (q (q (w 0xd9c53a4dc788be 0x372e2ca88b69b93 0x30e26e6c5a3116d 0x2a5614d838f152a) (w 0x19846e7c5a1116d 0x374e377814a9ba3 0x223c03d8b7f0415 0x2dfe0d581ad1b9a)) (q (w 0x52c376871318f1 0x5ec2694c7980f6 0x141c1998ab282f7 0x199c08088471567) (w 0x7d417f4dd59196 0x27c434c835b116e 0x230c24885490f4e 0x2dfc63c840d111e))) (q (q (w 0x366c45b4dd785a6 0x1e9c4e684d3020e 0x190446184910a92 0x31e46eb840d111e) (w 0x229a5bfc2d316fe 0x211a5bfcb7f1ba2 0x2dfc6ea4c798202 0x19045bd886a96ff)) (q (w 0x37464e689f109a6 0x37565cc80df0ea1 0x4ec17f81ed068a 0xb4c45e81a91382) (w 0x5bc062838c9baf 0x61c05ac0b502be 0x1b84380886b0316 0x1c6c21487970dea)))) (q (q (q (w 0x271c536846109a6 0x89400380030d36 0xd6c45d889f044e 0x152421f87531bae) (w 0x3166e887a70a8a 0x10a437a86e10169 0x10fc23184eb0e36 0x1c00185490a8a)) (q (w 0x22ec44f8227044a 0x1c043d7818b030e 0xe40388050eba 0x1e0288dcd043d) (w 0x1a8445780030189 0x22ac001cdcd0cba 0x370c00387510262 0x2a544614007820e))) (q (q (w 0x2dfc02440b59a5a 0x49c07c8750818b 0x22bc06288210256 0x1c44780b51a0e) (w 0x9e413a889b10d6 0x1e1ad837d17d6 0xe0c1bf80031749 0x22ac435810706b6)) (q (w 0x2e6406f87510266 0x6a445e8007068a 0xc3b4889a8007 0x159c18b80e48007) (w 0x7cc0fa823b0ea2 0xb4c45e81a9039e 0x31468388ae816b 0x226c44780fd1042))))))) (q (q (q (q (q (q (w 0xc18180b50ed2 0x1c1a28b9905d6 0xe16981a9117a 0x223c1bd8a951135) (w 0x7640ea88c30476 0xd1417580031a5a 0x22f40d4835b000e 0x40c3a8400385a6)) (q (w 0x270409d80df000f 0x7e445b40038006 0x41c62e8144816b 0x232c08088470666) (w 0x1c09d835b0006 0x2d4588400781be 0x6a4003889b117a 0x278a05ac05d1baa))) (q (q (w 0x40440288470f5e 0x2e2c45740c59386 0xbfc1ad80c501cb 0xc46582d3016a) (w 0x22da003c0071136 0x3c4081875103f6 0x1e00382d30606 0x175461c8b210361)) (q (w 0x165444788b30536 0x230c45b80b58b46 0x2e2c32f889b0d56 0x31600188cb0cc2) (w 0x1fd442385070cf9 0x17540d887bd01ea 0x166c2ca88c31166 0x31445788b70cc2)))) (q (q (q (w 0x232c00388210cce 0x2a1433e40038006 0x1e45985d50362 0x29ea062c12f09c1) (w 0x6b4641415f9782 0x4cc52341a98356 0xe00188c6844b 0x2eb2113c9f1138d)) (q (w 0x2884269438d83f2 0x1b8603a814a88c7 0x1d4629285fb0d15 0x231a435cdcf114d) (w 0x6a4447489f8cbe 0x6b467a8a8e8353 0x1a8c44d8367035e 0x229e0018897113e))) (q (q (w 0xd9c0d781ad1645 0x6c430d8003112e 0x1a7c46186a31136 0x229c3008d33113e) (w 0x1f043a28d48835b 0x1a8c44d8367035a 0x231c44f8003112e 0x2d44614003916e)) (q (w 0x2aa434b40b58b36 0x198405a88b6835b 0x31e205ac0031196 0x225e00188cb0a0e) (w 0x199c44b8dcb000d 0x230c33080031196 0x2d444d865f0d5a 0x231c05a889b01ca))))) (q (q (q (q (w 0x1e2498aa68007 0x2d645985d50361 0x211a072c33f10ed 0x6bc07b82e30672) (w 0x6c600188930356 0x162c19fc47707ed 0x21de3008620908f 0xb8244bc8471219)) (q (w 0xc44981ab035e 0x1b640d8489f94ba 0x22dc2ca80b50f82 0x22da05ac8c70cc2) (w 0x231c05a88c318ea 0x6c633088c6816b 0x21ac45b85a30351 0x1c3c05a88210362))) (q (q (w 0xbfa05ac8c7113e 0xae410f41a985ae 0x208636c82dc8363 0x17ea435c31b14d5) (w 0x1a3244fc45b04be 0x1a8c33148a78a4e 0xc36186870e9157 0x30e2457cdcd0cc1)) (q (w 0x22bc447829b061a 0x33cc3b488c31136 0xc44981ab035e 0xe9a001c0b51196) (w 0x11bc2af40b58332 0x6be1b6838a8357 0x1342186c43f0a1d 0x223e648845f0c82)))) (q (q (q (w 0x118a001c003118d 0xea2449c4d7177a 0xdf4182489b8332 0x18f42388614915f) (w 0x12a431e46158c6a 0x14945ed48b38be2 0x22ee1a88a5e916f 0x20b245ec60115fd)) (q (w 0xecc2b1403b8076 0x158e35388ba8767 0x1f8a416c59f127d 0x4c68b47e38a32) (w 0x17a62e185e89177 0x14ea461c6a917c9 0x11aa29bc537086a 0x26440d446b890e))) (q (q (w 0x21c4ad453b91d2 0x73c64348c791d2 0x24fe00d8cec9197 0x202640988091061) (w 0x18f2510c1cb05c1 0x103215bc5f3056e 0x114c3484a478b6a 0x29ae2cd892e94bf)) (q (w 0x1f864e889cd0fc1 0x29ae34f8a6b0cc5 0x347253dcd7105c1 0x51a542c4910baa) (w 0x9dc1024a958232 0x2aa64ca8c9a840b 0x2bfe2f983530d21 0x157a590c10d09a5)))))) (q (q (q (q (q (w 0x1ac42578523032e 0xefc2eb856c9647 0x2fcc1c84b7f8c8a 0x280e50184d6975b) (w 0x2ef6090837514e9 0x156a55bcab71771 0x1ee43f441ab8356 0x189c12185e89783)) (q (w 0x15427145e98c42 0x17645224bdb80a2 0xc2b8856f088a 0x15c61f48b9a888b) (w 0xf7a5f2c11309a5 0x2fd43fc4beb8eda 0x12ac250801097e7 0x25042fb868897eb))) (q (q (w 0x317608981489873 0x31e62a4843f0a89 0x2ba57dc00315f5 0xc5c440af8006) (w 0x20be001882e9713 0x1af24a9c00312a5 0xc00446bd8006 0x1b0600186c08013)) (q (w 0x2bb2365c0030d95 0xc3644aed8006 0x1c8600187208d93 0x1c8a556c0031559) (w 0xc38e47238006 0x1b3e00186ce8e3b 0x8a236ac0030da9 0xc4ab42298006)))) (q (q (q (w 0x320e0018c8c92af 0x32ca522c0031489 0xc2f34c8d8006 0x1f1600187c48bcf) (w 0x28c264dc0031a6d 0xc3fe4a318006 0x1ff62428a448007 0x32ce52283bf0ad9)) (q (w 0x3ce07380f312b5 0x33b61b689e115b1 0x33d6364870903d1 0xc343cfc71b0f3d) (w 0x61c0238188861b 0x6262788538808f 0x1f2a68bc6c90e41 0x11941ee860915da))) (q (q (w 0x16642c547cb89a2 0x236a69bc56503ea 0x201a6a4c9750386 0xdb46768cc7998e) (w 0x964126863699db 0x370e2488a709ae3 0x1ed26e5c4910c4d 0x262400d8011002e)) (q (w 0x6b60d68abc9b9b 0x1326264813109bd 0xb82228c45114bd 0xbc10c4a5f8386) (w 0x6742af4dcf843e 0x1c643ce850a9ba3 0x17841fc84e28a17 0x496360812487f3))))) (q (q (q (q (w 0x105238cc2690c11 0x37561e7879d805a 0xbca6ebc1e31775 0xfda6ecc2c70232) (w 0x70c1074ddb80aa 0x1dfc3af83de9bbb 0x377e09783028ebf 0x358a6f0c0df02a5)) (q (w 0x29126b1cd7d0982 0x2dcc2b74de38bba 0x37960cf855e96e7 0x2faa6f3c11909ad) (w 0xf6459c4beb8d96 0x78c5c14de9860e 0x37b62ea86229bd7 0x276c28380f710c5))) (q (q (w 0x15e26f7c5d50cce 0x192a6f8c57b007a 0x4742694df38766 0x37de1b688869beb) (w 0x2caa6fcc1211655 0x13044e74b2b8232 0x14842608d4c9bf7 0x27344f88a509bfb)) (q (w 0x221e1b2888694a3 0x24ca57ecafd060d 0x9242b74df79bee 0x9bc5224dff848a) (w 0xc7419487229c03 0x381650f83889c07 0xd6617580f506b1 0x83a65fc07b197d)))) (q (q (q (w 0x1846c04e0780f6 0x1734672899e9b03 0x249434d45cd8b9e 0x4641b38d4f13d6) (w 0x38262488a428b9f 0x102a705c1bb05c9 0x11ac3b98c9b0786 0x17043f687f3139a)) (q (w 0x12446f74e0d92a2 0x37be3b489b112d6 0x11ac1ed876f160d 0x240419b8325148a) (w 0x218c7068bb90202 0x276c27e85070a06 0x17544a885c116de 0x170603d86670922))) (q (q (w 0x218e24885d513b5 0x35344a8c3d70999 0x25ec260886309f6 0x199c6f7883d0b82) (w 0x166c472896b1352 0x173421885a30b42 0x267c2b487691362 0x10c45c589888863)) (q (w 0x17062ca899e8863 0x10c62e68431132a 0x173447285a3133d 0x26a42cd899e907b) (w 0x2a741c848e58b9a 0x17342d0899e92f7 0x29642188df6933f 0xa6c4cf896b0922)))))))) (q (q (q (q (q (q (q (w 0x10c449988e5107a 0x17642eb8a4492d7 0x221c5328a28933f 0x2eb418d8cc51236) (w 0x26c444c89010cce 0x24cc14d82311a0e 0x26544b589890862 0x170441e820111ca)) (q (w 0x333c1c842318b9a 0x17064f589248863 0x4646b985cd8da6 0x70c16e483d86ce) (w 0x23965728ada910f 0xb72480cbf31771 0x1b3c3e1491b8592 0x24963648c8c8f87))) (q (q (w 0x24ce0df828f041d 0x122c20584430a95 0x1a4360872892d7 0x102a394c2a300e2) (w 0x79c576498980f6 0x27ac17049958e3a 0x152427e8c209353 0x45c36549b18a8a)) (q (w 0xc9433f4a59821a 0x2a76522866b8cd6 0xfda572c6050e39 0xa5c1c44bad80be) (w 0x111c3104bf38662 0x37be36a8704999f 0xd8439041e983d2 0x8c44d64df786d6)))) (q (q (q (w 0x26b625a86388463 0xe2455e820305b9 0x80e3ae87450db2 0x1c82124c2490c51) (w 0x51a55ec71f037e 0x1b2a706c067022e 0x9940f54e0f8246 0x83a708c20b041e)) (q (w 0x1341054e1380ea 0xd2c3548a549c2b 0x386631089a69c2f 0x8a619e82290e91) (w 0x1d2619481c905c9 0x386e2ce84af0825 0x38761a586a90751 0x163270fc3570e39))) (q (q (w 0x32941804e2183f6 0x6d411d4ca58cca 0xc04181837b06fa 0x1c147084e238462) (w 0x6f419482e49c4b 0xd5633783549c4f 0x1a64232866d0851 0x18342c84e298d36)) (q (w 0xb1c0de81cc9c57 0xc2434c41cd8386 0x9b43124e2d8cde 0x28d2312c28b041a) (w 0xa2c38e4e2f8322 0x16a42c04e318526 0xc9448d4e338bd6 0xd7c1b4871c9237))))) (q (q (q (q (w 0x10a438581ea86bf 0x190c33e470b87b6 0xc6c705857e9c6b 0x38ba705c5eb147e) (w 0x11470a4e2f8a4e 0x12c020820a9c6f 0xbfa71bce3709aa 0xb9271cc1b7036a)) (q (w 0x101a71dc1bd066a 0x5ca203c3dd00d6 0x164c2bc40a5814a 0xb3e08e82ce9c7b) (w 0x38f271fc5f703b9 0x8c411d4e3d8aca 0x1f9611887e48477 0x1f6a539c23114e5))) (q (q (w 0x8c41a347db8462 0x2abe1188aae868f 0xd02588c2311621 0x8c45d943418462) (w 0x2f861188be09767 0x2ff25e5c2311795 0x8c41a24bfd8462 0x461188010868b)) (q (w 0x94a5dbc231176d 0x8c415942538462 0x5e11880168567 0x33c200dc2310035) (w 0x8c45944cf18462 0x33de1188cf69653 0x2b4a318c2310c61 0x8c46554ad38462)))) (q (q (q (w 0x230e11888c29957 0x296a485c2311215 0x8c46df4a5b8462 0x2fd61188bf49b7f) (w 0x1f32118c231127d 0xa6c314493f8022 0x390e1b187209c83 0x1e92722c01b0f15)) (q (w 0x391e008801b002e 0x36ae04d85b71b55 0x24fe00d8017127d 0x94c07286730ea1) (w 0x28cc1528b851216 0x242a072c34b1c3a 0x1d461d483a306f6 0xd0c5fe890b179d))) (q (q (w 0xcb43414a338ea2 0x135602284d4970b 0x2f3e00880171c89 0x387618e83290e41) (w 0x2532722c3331095 0x16dc69f494d8136 0x39262ea85729a7f 0x392e15382b10475)) (q (w 0x2142726c1130289 0x2c02727c19d0322 0x5c00e4e5183aa 0x1a42729c0110036) (w 0x113420b4e5584aa 0x12bc2db863a9caf 0xca40e482dc9cb3 0x396e16c8d9a8393)))))) (q (q (q (q (q (w 0x243272ec37b0475 0x39272fcd9b0caa 0x257472c40e58d52 0x23324aec2bb0b6e) (w 0x3972730c1b3190e 0x2cf40724e5d86fa 0x87c2d581e081cb 0x181434b4e63842e)) (q (w 0x2b4e3588ad29ccb 0x397a311c6050c45 0x78410c4e5f8b3e 0xa941a04e679b9e) (w 0x16323a8c7511766 0x39a62d18847908e 0x229a735c5ff0b15 0x376c10f48a78d42))) (q (q (w 0x39b62d1865a9bb7 0x354e34a8d5311f9 0x2242737c60d0b15 0x512738c4a10956) (w 0x183c31c4e738232 0x39de06b881a9ceb 0x34f273cc53b12dd 0x25ba69ec46b07b6)) (q (w 0x1a946854e7b95b6 0x39fe2fb823a9cfb 0xe7a740c42f0a79 0x2c3c5b34e838326) (w 0x15ec22985fc961f 0x1562743c57d1d0b 0x10bc2268e898a7a 0x3a2e4a086890856)))) (q (q (q (w 0x188a746c75d0fbd 0x176c6f14c7198e2 0x3a36746838e9bc7 0x268a747c63f0889) (w 0x1cec0a44e918b1e 0x3a4e146838e8e77 0x22223a8c1970ea1 0xf2c2c04e958226)) (q (w 0x392c6ed4e978bda 0x397c16b870308ee 0x188a6edc1f51b36 0x11b41fd4623851a) (w 0x163a72fc419083a 0x286c1c84e998c02 0x2c740a24a1b8a96 0x3a765d383b69d37))) (q (q (w 0x256a74fc5af0cc1 0x1f0c2f24ea185b2 0x18841de8d288bcb 0x34a624b854a8f87) (w 0x6a648583970351 0x12bc4a68a731b55 0x29ce576835e929b 0x36ae03b829f0861)) (q (w 0x157a751c27f074d 0x49c1814ea58952 0x49c09587849d4f 0x6cc0da82189d53) (w 0x3a661ec8e989d57 0x3ab630085610b15 0x1ba43c784d5028d 0x1b246fb44d5822e))))) (q (q (q (q (w 0x145429288909d5f 0xd761ae8e428a4b 0xe82721c2450451 0x3ac615d85f31cba) (w 0x1882759c5ff1a65 0x261275ac46b0fa6 0x1b9c0a24eb79a0e 0x3aee62886209d73)) (q (w 0x73261ecc3d19c9 0x2b0c26941cd8382 0x3af613a82529587 0x390e16f8e4305c1) (w 0x3afe4188d6d1071 0x2f7a760c07917b1 0xcfc5654bdf8926 0x2bac4de86e0867f))) (q (q (w 0xf640f18b909d87 0x83c3838e309d8b 0xc6c1724ec79c22 0x1b6471d882e9d93) (w 0xb9443587e89d97 0x3b362d6865a90d7 0x8ea767c1cd05c1 0x2fe44f04ed18c22)) (q (w 0x2c740a34bf9858a 0x3b56305863a9da7 0x19cc4488cdd1652 0xf46af88c90ce2) (w 0x17ac2bc857b0796 0x2b0a01ec5970aca 0x2912561c12303ce 0x180c7474ed78c0a)))) (q (q (q (w 0xd5434d86990c0a 0x15e471f857c9d1f 0x3b66090888a9c7f 0x15f276dc08512b5) (w 0x16321e8c3d103b6 0x127431e4edd80ba 0x19c459483cb0462 0x376a118c57b0af2)) (q (w 0x7d410f809b029e 0x242c10f4eab9d56 0x19341184edf94d2 0x8c62f58bd319c6) (w 0x1f6a534c09b14d1 0xe325e9ce5d024e 0x39ac2c6427784ee 0x3b8e089888a9dc3))) (q (q (w 0x3972118c5a90461 0x5c3c248cb9196 0x2d02772c01b0022 0x7b47334ee78232) (w 0x3ba658e82e49ccf 0xbfa671cce31651 0xc467258311061e 0x3b5255cc3cb1571)) (q (w 0x14743464e4b893a 0x3bae2f9823a9dab 0x19343398cb50d22 0x16744b74eed8d1a) (w 0x24476d4eef8b36 0x355e3058d569db7 0x2782778c9e105c1 0x3bd61c58ef39456))))))) (q (q (q (q (q (q (w 0x3bde6f8824d0af5 0x1476338851d0d1d 0x348277cc1e31d31 0x199461e4d218b26) (w 0x2de42e34c3d8c9a 0x19cc73f4b799916 0x17d429786889cff 0x3bee38f8df68a5f)) (q (w 0x3bf63008d331071 0x37c6344864d1be1 0x308a77fc36b105d 0x29045644c238e46) (w 0xa6c3648e1d03ca 0x1ec6664a4186ce 0x3c0e22689409e03 0xd1c3468e7f0d21))) (q (q (w 0x3c0e78186889cff 0x10c2782c4911e01 0x3954362443180f6 0x180c5d845f78bee) (w 0x38725d8c48708d6 0x28745514e55851a 0xda41ab835e9e0f 0x2c7c10783290086)) (q (w 0x1d7438b8391071e 0xe421abc1c30536 0x6f416e435f943a 0x3bce7798ad886d3) (w 0xb7a784c7d91c81 0x1d544f88a5d13c2 0xb7a785c3890ea6 0x3c3616383671c0a)))) (q (q (q (w 0x312a787c07d12b5 0x16a474b4037806e 0x22ce35288b29897 0x355a717c6a51c5d) (w 0x90c2f34d578b3a 0x3a5e25e8be48bcf 0x2faa092c03b0249 0x65c5694beb875e)) (q (w 0x2f4e00c8bd295a7 0x378a3afc3af0ebd 0x170c4cf4de38b86 0x3ac63538eb0933f) (w 0x34f2652c6511949 0x167c6ed4d3d890e 0x1c2e1ee870a9bb7 0x2bea714c3af1c51))) (q (q (w 0x171c2224afb9916 0x3961a580e4888b 0x1c2a788c1131a25 0x322c714470b875e) (w 0x3c4e3508d6c9c53 0x3baa54ac07b1529 0x3bae34686910ce6 0x69c4814347868e)) (q (w 0x14547454f1591fa 0x229c4254f178ce2 0xc1a453c31b0656 0x11dc5d64f198ca2) (w 0x2eb669b8db31bb6 0x2faa69bcc9911d1 0x78c52b4db38c06 0x376e52e8ef094af))))) (q (q (q (q (w 0x376a778c1c105c1 0x1d4c3aa8ddb93e2 0x1c3c6ed870c9e37 0x3bcc1c54ddb8386) (w 0x3c763f5870e9de7 0x1b2c3b68dc71429 0x3c7e3028bec8edb 0x3482790c6550601)) (q (w 0xeda615c5651856 0x117c3af4f2387da 0x1d7e1ad869a88bf 0x163c32a8601060e) (w 0x134c1ec81070b1a 0x3c964e689f109a2 0x31061a28c410475 0x5c00d80110775))) (q (q (w 0x3ca6326868c9e4f 0x1522795c40d1319 0x32443708c790f12 0x1cdc4f886ef0f5e) (w 0x70c3c4c2e10e5e 0x26ac48288e91332 0x167420688c89e5b 0x3cc620688409e5f)) (q (w 0x279e726811313cd 0x3cc44f3865b1115 0x196c7964f338b3a 0x192432083b1097a) (w 0x16741fe8f311e66 0x316c7794f338c2e 0x1484776831b1e6b 0x3ccc7958f13120a)))) (q (q (q (w 0x222a799c59d1e5e 0x3cc434f8f3793ce 0x3cb279cc59d1e66 0x3ce43248641097a) (w 0x1a7c35289591e56 0xff42ce8f311e66 0xc742f34f2b8c2e 0x1ecc17287e912d6)) (q (w 0xa2452e87b90eea 0x328c37486ed0de2 0x3cb603d81c30296 0x7e41728f250e5d) (w 0x14b477683470636 0x1524623845e9e63 0x1ebc26a84d118f2 0x1cbc39b8a5d139a))) (q (q (w 0x3cc442b832b05ca 0x12f43c4445f92d2 0x70c22f86490c82 0x24ec46c896512d2) (w 0x2bf222fc61711ea 0x1954792835b0dce 0xc6c65a81f91de6 0x13562968eed068e)) (q (w 0xc1c1ec89cd1671 0x19542c7835b0e5e 0x18340fc8ef305be 0x3bb41a3831b196a) (w 0x27ec5ae47898a5a 0x27ee37886d90296 0x271c34a8c91153d 0x1ecc4038c791916)))))) (q (q (q (q (q (w 0x1ec7928cea953f 0x13541a388cf03f2 0x100c2a444d58a5a 0x1cdc4e687af09a2) (w 0x3bcc6fb87490e5e 0x237c42586c90656 0x1ec03888d511c6 0x5140a5810d022e)) (q (w 0x190c11f8afa95fb 0xc6c16f82e50722 0x15141ed84fb1dda 0x27c43ad87b309a2) (w 0x1bbc3788a5d139a 0x185c57e86e90dce 0x311c1448c8295fb 0x1ecc0f18933041a))) (q (q (w 0x1bc44f88f250e26 0x121424586e70dda 0x213403d8f010296 0x233c47f88fb11e2) (w 0x203a26ac4d515fa 0x120c249863b055a 0xd1c467860d1e02 0x2a7a3c4c52d0f12)) (q (w 0x233a407c3b10c82 0x1bc44fd814b00f6 0x192425e8789101e 0x117e30b845f09aa) (w 0x27c4170864315f5 0x1ba4373828f14ba 0x70c0a584851946 0x26644b7807b1e02)))) (q (q (q (w 0x117c34f890511d2 0x196c4b7445f8c2e 0x38dc1648e1e89ab 0x273438982e116b2) (w 0x1bb4144828f14ba 0x52c65186e90dce 0x260c4c3807b0386 0x2974764478991ba)) (q (w 0x26643748eed0386 0x196c69b852111d2 0x24123c4c78913f7 0x2d123c4c7890cb6) (w 0x2bf603d8a9f8386 0x2ce646e898311f2 0x2ce432d89fb1209 0x1e2626a87890c92))) (q (q (w 0x1e2434f86a51319 0x1ee4435445f88be 0x222a3c4c1c314ba 0x1e24374886b9c9a) (w 0x3cb44c686a50a42 0x3bbc48288e91332 0x185c33c845f0b36 0x69c464445f9e56)) (q (w 0x69c420445f88be 0x69c48f445f88be 0x1ffc61e445f88be 0xe3a4fdc7890d1a) (w 0x3a6c1704b459e36 0x2bea5aec2cb021a 0x389c17086431922 0x1bc452e89f10f66))))) (q (q (q (q (w 0x32460e186e90dce 0xca46468df71689 0x1afa675c1c3063a 0xb941b08a5d191a) (w 0x1bc3648ceb1de6 0x269c648814b1c1a 0x32460e18b5d12aa 0x109c50a832b0a1d)) (q (w 0x1b241d783b10842 0x33ac033806f0ed6 0xa6c5448b791946 0x19e40e18b5d1922) (w 0x38745338e26875f 0x2d14364836b1bee 0xec6037806716ba 0x10866fb8f1f0e41))) (q (q (w 0x5ee25f810d02f5 0x37dc210831d1e15 0x1bc1d881bd0d92 0xec60bd829b00ce) (w 0x1bbc3ad8aa31101 0x299e4cb829b084f 0x324618e83290841 0x265c53383b10295)) (q (w 0x251e1d789471326 0x2d14533c36d10dd 0x27240a240238046 0x1b224e4c117008a) (w 0x238c46a8c910046 0x1fec510402391ce 0x21ba3fdc649138e 0x387436487fb13ce)))) (q (q (q (w 0x2354011828d070a 0x27240bd88e711c6 0xb940e580028047 0x309452240038e92) (w 0x122430e82970ff7 0x1d5463c85490722 0x1cdc52e89f10f5e 0xd841b580030e5e)) (q (w 0x23544e480231de6 0x1342011c8e711c6 0x1c7c6e389c989d2 0x39546484ceb8ec6) (w 0x13a408b84d29923 0x3bca675c71f19d6 0x12246758c911bee 0x1d242a28c790a92))) (q (q (w 0x1bc452e89cd0f66 0x8c0a586e90dce 0x235447188df11ce 0x2f02011c3fd128e) (w 0x36cc528494794ba 0x2f061c78bed0ea6 0x2f046d9c36d10e1 0x240c14d806700de)) (q (w 0x10842448cea9783 0x38b437b854518f2 0x27c43ec87b3187a 0x1bb437881bf139a) (w 0x2f040a58ca30dce 0xa6c47888ff0636 0x272237bc90302f6 0x29642448c2117d6)))))))))) (q (q (q (q (q (q (w 0x1c443d78c9d0a92 0x1d5c3ad8117139a 0xe445ba897b0ea6 0x23c414d817b0dee) (w 0x240c46788ff11f6 0x117c1fe8023120a 0x1ec0e18ca28047 0x272678289648def)) (q (w 0x21ba5e0c3af132e 0x15243d986f11c9a 0x23644738dc78922 0x18046874e9b9782) (w 0x52c0f1858f0dda 0x1ec2488b8107b2 0x233c47a829b160a 0x117c0118e9b1206))) (q (q (w 0x26cc789898a8047 0x3a6e3648c909a1f 0x250e54489871286 0x3c4c4d589591d35) (w 0x328c033806f1286 0xa6c0e18a8916ba 0x266478989829287 0x3bce3218e649d93)) (q (w 0x343e68789431d91 0x262c764c6a10cb5 0x1a8426a4f139366 0x1ec65144d592c6) (w 0xa6c0e184d51e37 0x3c7c78d896e9e3f 0x260a78dc29b0386 0x3c6a78fc9991d92)))) (q (q (q (w 0x343e78f8f131a1e 0x3c6e4748ec911b9 0x343c4828ec911f1 0x8e22f80231e36) (w 0x26625e0c5a11781 0x23621d7cbc1075e 0x239c2d08bc19b8e 0x23d21d7c3af11d2)) (q (w 0x240c46785a11e0a 0x22221d7c3af120a 0x14843c486e91c9a 0x343e4cb898b0d42) (w 0x1bc49d89691d35 0x2d74651807b00ce 0x70c687829b1512 0x1ec213814a9b8f))) (q (q (w 0x343c14d8dc712ca 0x250c4d944278b42 0xebc21389990b7e 0x133445b83d6884f) (w 0x212c327819501fe 0x1a8418d832b114e 0x37dc77948a78a42 0x1b243a4800305be)) (q (w 0x1d5408689f114ba 0x229c1c88b750ea6 0x1dc0388069101a 0x236446f88e311aa) (w 0x1d6c533838e9287 0x250e4a1814b0dde 0x5141c5810d1d5d 0x1cdc52e86ef0eaa))))) (q (q (q (q (w 0x299e03880690006 0xb7c1ee811716a1 0x1b9c52e89cd0006 0x229c533814b0dd2) (w 0xa5c146829f101a 0x237c47188d51286 0x237447385a111b2 0xebe1d7842711d2)) (q (w 0x1bbc3ad8db3071d 0x23d403d829b0296 0x241448188cf0b42 0x8e22f8023075e) (w 0x28da021c04303d5 0x27c461d82e10c32 0x1c3438b8a5d128e 0x83a1d7c1c30e1e))) (q (q (w 0x1c141d78b1f0086 0xca45a2836b0daa 0xa6c0e18a89063a 0x1b543828042875f) (w 0xebe41d83ae884f 0xc74194826b084d 0x109e14d8a89071e 0x83a406c6711281)) (q (w 0x1d543878b1f084e 0x1a842908789084f 0x70c14d83af106a 0x209441b883f1076) (w 0x117c0118841104e 0x2a5c01c8e3e8047 0x309461143af879a 0x29744f887b31c4e)))) (q (q (q (w 0xdac37486e70de2 0xec45f6814b06c2 0x16542b283ae8763 0x31e42428efa88bf) (w 0x27c46128f010d36 0x52c37887b30dce 0x297471388a780f6 0x269c03d814b0dd2)) (q (w 0x34cc300896d12aa 0x2c147628b809287 0xa6c1d84a678536 0x299c49d89690763) (w 0x180422f81a71286 0xf6461f49439a66 0x6ec3ba8b910afa 0x2e0465186ed03c6))) (q (q (w 0x1ec2ca85650296 0x13540d38f130536 0x8c2ca894308be 0x1b34261889088bf) (w 0x162411d83e50ce6 0x96455c88c9071a 0x15941e68579152e 0x18041d844d58b2e)) (q (w 0x15e42f589b309aa 0x26ac2b28597079a 0x22f478043b192b2 0x164c2f58ef7114e) (w 0x1b364ac89ab0aca 0x1b34453cf051365 0x52c3748a5d1c4e 0x247c1d8896f00f6)))))) (q (q (q (q (w 0x15942cb83ae8763 0x17ac6158db48d9b 0x41c4ab48bd8b26 0xd6c13583050e3a) (w 0x1d6c1c8838f063a 0x78c0de81c1139a 0x2e0465186e70dde 0x1ec4ac89ab1a6e)) (q (w 0x25bc45e89b30536 0xec44c685210d9a 0x6f6011845f123e 0xdac3648e1d05bd) (w 0x1a6c08b80710c86 0x27c40a2814b0d2a 0x1ecc3d386f10db2 0x238c46a854902f6))) (q (q (w 0x69c30088e70922 0x3c6c1d78ce511b2 0x15940de88e90b2a 0x299c48141bd8046) (w 0x3b2447a81a711f2 0x24144678595075e 0x6f60118565037a 0x1804135cc510c4d)) (q (w 0x20fc699829b0922 0x3b2441881a7106a 0x21044128595075e 0x8e0118565037a) (w 0x139c1f283c91825 0x120c610841b083a 0x19c03786cb04d6 0x24c44918ca300ca)))) (q (w 0x27c451b82e0837b 0xec63d987a70db2 0x33ac34a866f0e41 0x187c4a3878f0ffe) (w 0x15242a28c790912 0x6f414582930762 0x2d74498892307fa 0x1bd8386)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6247244631740855199448113017634822),(2,1491011),(3,436889300727111688),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,626467481986069718775355678774),(21,15200423381303346397189),(24,8560320698771720708229),(25,8154397717272777048200),(27,108313439338637),(29,548888),(30,42540427928838137595146679223640817832),(33,1324087980348203017),(35,1288063580369010695),(36,8412530502476195242009),(44,927845989125062799),(75,905311496300576913),(82,5760867886269935744369493029289988),(84,62871706577752443885592712),(87,47522050948155554692703369871835144196),(90,9445602264932789985425),(94,1080985420429500528),(95,138555311210682),(98,968389381894627481),(114,9335065917328211648672),(121,136349979189382),(146,16321605477540953080250372),(156,117659959230615),(157,104465887043719),(175,70427862038360383542329497),(176,1270082716897075218),(178,12483567771),(179,8043649699386536173714),(186,3579082725447782580236),(189,5838675987),(192,1035950524204638342),(196,123160269398222),(211,139104932995303),(212,77680605177708426292412578),(213,1153045214430617760),(214,4501500984032693231654),(215,175926223011871),(216,8560158537849188262024),(222,21194349750987449369444302605587017449912360312857),(228,11363649248705133297709),(230,51509734935509093791522631834990166022),(238,810742502202318980),(239,1026915284316102788),(240,1026919682631049348),(244,32038674249289998237229062),(245,1324087980348203014),(254,819750800968704134),(255,1035923583082487942),(257,1072075721353374567144484126761),(258,131957436063921),(259,1396151622304178198),(274,968374537145360519),(275,27716640830),(276,307041168638452088749129302044),(280,633901773564567404400195633314),(282,11437274089915626545177),(283,563017030878871612),(285,102266259734690),(292,13577312588992682000429),(293,126034501461787381667758092),(297,77380587498732848208527522),(309,508967237542608944),(313,9445602261084432236694),(315,8560329707621518287023),(317,7084252354570109820981),(345,869296994543485073),(347,77380587593332631719485585),(353,8855301951524280041616),(358,1711436585126035547),(359,1396163717401862163),(360,14646976032994075500562),(379,68725987049534),(390,2515281262251981717995589676318748),(392,72844754325297319917174946),(394,9298289542015040790696),(415,4848070369274782622717381442863238),(416,869298643609600157),(418,1139514621721690274),(419,77380587593326032367927453),(422,238045945315336),(426,25636069407),(427,8782563164870312544365515618197535),(428,623979815102177205570130706585),(430,14905446628856175190060),(431,436893148682616880),(436,11363464594523139973161),(451,26296534901074886576562205),(454,8781695141208258961583),(469,1441220604597878837),(470,60479649742910),(471,76473118411324069504254120),(472,194071184711716),(473,26643038307),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(482,1459208065542299652),(483,1459221259950268420),(488,8560320698774204096645),(491,1026932878649892996),(495,1468216364308684806),(496,1468220762757849094),(504,68725986730013),(507,963883583378350214),(508,549710364806472495737670254724),(509,1035945575865442438),(515,12101455965657785245703),(518,139104932995304),(528,122105677222655503525871660),(531,69122147955574654133521713941648318500),(532,15053020595190753755202),(534,923326993851793540),(536,2693517401725944012825),(537,932334193106534532),(539,986377388634980484),(540,119860593524899),(542,8560226109437932347527),(546,59152937974807478921969944492704645156),(552,1153060606586691772),(556,995409880348672136),(561,1720563081526566934),(564,12147802140),(565,1860048774350102601),(588,1080983771162443888),(603,563003283896442909),(612,122060220588179),(618,76473708747669575514529975),(621,122608969900183),(630,1040449725517078678),(631,15827855904980976943130),(635,122608030015634),(645,262472305979671133941301526556),(651,9445746396066401747101),(654,1139540462795194525),(658,1139547060267884750),(663,9445872513899338244253),(667,15034212566),(669,1117003217700716560),(689,1139543210634780829),(691,15436906723),(696,1040455223679312073),(703,77380587570812985120686244),(705,1076488417469587590),(736,14131746239366994255894),(739,195720251220004),(741,1135037413527748780),(742,1724926490199908374),(743,495443792129089561),(744,25636610158),(752,8523395679379461947524),(754,277331515939669825596911108140),(755,37480832969660160073408558),(756,61147003104704680988997221355635703874),(759,8892375604550803300525),(763,77380587552798587014054061),(765,1080994217999302828),(766,1135039063399170220),(767,131957435981998),(772,1648379043718479918),(777,131957436039342),(778,77380144848956866029813934),(785,1657386792527601711),(786,911213333594141958286417928200),(792,9335137974922383736992),(803,1603340847750209572),(805,1878068121400131634),(821,1711436585125765173),(827,136905372737737),(834,9482765988852080984242),(862,1751936540138848260),(863,228702781145136),(864,1769950938648330244),(865,136353871896775),(866,9335097462319832473764),(867,15680038727219794739205),(868,1823994134176776196),(869,1842008532686258180),(870,9335092958718527439016),(871,1751958533056086060),(872,1878069770264739893),(873,188570405363734),(874,1769972931565568044),(875,3514653),(876,3547445),(877,227053513662502),(878,3318029),(879,170982447177759),(880,153934379556881),(881,3481873),(882,13134568224770857803817),(885,3449113),(887,3514649),(888,3547417),(889,3219739),(891,3726571094802407170073),(892,138548733771828),(893,3547421),(894,3383583),(895,3514655),(896,3547423),(897,1071984270166614182),(899,3252519),(901,2150158273491089243907087965470759),(904,3449129),(905,3481897),(906,279803768023161519357078847496),(907,3547433),(908,1648379043718479921),(909,14794766178158820032578),(910,1783483730447679532),(911,14942340130748496445506),(912,1819512527466643500),(913,1842030525603495980),(914,15237560094622271291418),(916,152458630924802334858062705820768063848457),(917,11252991316006586122306),(918,3252549),(920,154485410668594),(921,3121461),(924,1715930838434488356),(925,2398355979149095649288),(927,3137817),(930,3547447),(932,1387164214929825837),(936,77379554359464781218594973),(942,3547457),(943,25637150830),(945,3318087),(948,16980582593),(949,3318109),(950,16118755646001993716292766882756345860),(953,3449161),(954,3481929),(955,3514697),(957,80273342496875),(958,277332120402534598015944507438),(959,14610298737421724516418),(960,756685010740740136),(961,1026900988382969956),(962,900800198816596040),(963,864771401797632064),(964,126039962567322489535766569),(965,1134987379439861884),(966,227054990114838),(968,3449175),(970,3514711),(972,1080944183911415920),(973,963850593599782998),(974,936859236700815493),(975,12876304794493026664514),(976,819735405523927094),(978,126453636186244),(983,3514721),(984,684627416702812184),(986,1008886589873487968),(988,3416421),(989,3449189),(990,3481957),(991,2924825),(993,911199133069738041490151178309),(994,14647012062339038109700),(995,227053513662486),(997,56826768724529748437251100279419584516),(998,810728206269186100),(999,227065795158071),(1000,1837530228068040750),(1003,34156139337704901708029969),(1004,3481969),(1005,1040435979809554582),(1008,1860034478551121942),(1009,1153060609002791112),(1010,4422080338314117699579800034803847),(1011,1153060607928959136),(1012,13135468948546837192745),(1013,15385039458423552778281),(1015,436896997980028950),(1016,1134992872366907445),(1021,7748152847442993139781359074918444),(1022,17614238560735380151456110419145769004),(1028,900803498021822473),(1030,77380587588826833874542796),(1031,15938491336175672516673),(1033,900799093062967305),(1036,1080943079768596521),(1040,1950091627557437476),(1046,1085494515534733448),(1047,6247244621162532862840330510475270),(1054,562997786539647001),(1059,70126220951341722898841734),(1065,131957436039345),(1066,1085493419378811016),(1073,37783433377473436580544585),(1077,153948271599641),(1083,1657456062096048208),(1084,80273342496798),(1091,11363649245956354228265),(1095,115465403821309382422569039),(1096,136354073264332),(1097,115465034386599273395052566),(1099,4706091024657542299553403883536518),(1100,4612194980714980483113),(1101,9445602263833278357649),(1103,131957302001805),(1104,1116993323170717828),(1106,107605761626495690752827428),(1107,9150665977801719750681),(1109,139104932921537),(1111,869295345141858454),(1113,9335137996365679403184),(1115,9445872500153832145056),(1117,1035946125218201747),(1118,626470506182461410585037144232),(1120,14056905428455798513700),(1121,9335065917328345809041),(1123,9150490364358582894632),(1125,76471679394125893476884642),(1131,4612194980714644938793),(1138,4169401060404647632904),(1145,11437373174605322534943),(1152,309521886228262374873621823536),(1157,869296994543542434),(1158,8560329705973257527465),(1165,1387177408666705956),(1170,2150098845719447346883892655210500),(1177,10920927390935567114248),(1182,562997785868541983),(1183,981897982156111924),(1184,77380587633869427754893516),(1186,37783101282029214879703069),(1187,1878060425019826217),(1188,92369245487144),(1190,77380144799400223604736153),(1191,11437373174605322559513),(1192,8412706204991989809284),(1193,59152694578462176571797440854736879652),(1195,119998505561551667107905540),(1197,136349240836228),(1198,42540184495352216030265569345459986601),(1199,9445818456959444811983),(1205,12987985061900783788040),(1213,436899745752383536),(1220,12101424440460393652249),(1226,17613609726801645310645872814238875652),(1231,279807395833728110513388732462),(1236,12618960102934876291094),(1238,77380144857966263972266129),(1240,123323420671532150286983234),(1244,1441187618913443871),(1245,76473782579684604398510133),(1246,2892057),(1247,18858385500),(1248,104465887043734),(1249,25636610110),(1250,210015109963807),(1251,25636266046),(1252,68916150924625086763048985),(1253,391851652166107144),(1254,3383639),(1255,139103322128580),(1256,3383607),(1257,2398355985748178911254),(1258,279253417023709206),(1259,3416445),(1260,3121505),(1261,4612235516962065317968),(1262,563017030879158364),(1263,563017030409396301),(1264,25636094003),(1265,193522435891229),(1266,633901773896658357116427010258),(1267,47834258989081),(1268,194067963502614),(1269,188022327238678),(1270,1396149973036736534),(1271,11437373172956055117855),(1272,3383679),(1273,3137917),(1274,968382783818088601),(1275,4612194984565083340848),(1276,37783433377478385121067088),(1277,42540427931311297590582767308149006377),(1278,1540278906014392345),(1279,1157562001754161216),(1280,3121473),(1281,194069641347094),(1282,3137889),(1283,25703489616),(1284,16711999689),(1285,67077592064092),(1286,2548021),(1287,140754200109225),(1288,1603336998251692068),(1289,8707894651363880632489),(1290,436899747228958790),(1291,968374536138596406),(1292,8560329705974398525606),(1293,3579082725450198777904),(1294,21542740048),(1295,2629941),(1296,1387164214124494853),(1297,1724940787072729168),(1298,123709152665801),(1299,999917328266346631),(1300,210014908719159),(1301,3137857),(1302,140754200436937),(1303,10268082204),(1304,262470492037476332793527459884),(1305,77380587377132908953485472),(1306,9445818456959310438560),(1308,14765711556),(1309,100065826226228),(1310,16711753897),(1311,9445872508951536042172),(1312,153825243458008320105026775103487829131268),(1313,27649646672),(1314,262470492037476332793191841836),(1315,139104932995241),(1316,109413554995334),(1317,7933005284632488460420),(1318,100617260548159),(1319,9445872513898734166197),(1320,227054990180414),(1321,1603336997244919844),(1322,77380587534779238151790760),(1323,96720817879224513078886439),(1324,15089828501747556081668),(1325,75264155698215245596508328),(1326,3416373),(1327,1387164214124494889),(1328,180871340670984),(1329,855784546259771542),(1330,210560839303216),(1332,1044945625811280025),(1333,1139547611097202752),(1334,25636331582),(1335,63778253305456582278062212),(1336,508967236401610800),(1337,2150098845719631791801134055735300),(1338,1720563079982858262),(1339,689133764974657566),(1340,10478313637150787346444),(1341,3726683693039764258852),(1342,9445872482559699689625),(1343,292766964819312678),(1344,2213857015965065461782),(1345,4612235510911798231069),(1346,37783101282034714921214012),(1347,1391681012522254396),(1348,4169419059958877954089),(1349,1711436584387518493),(1350,14899929238),(1351,1396151622304153638),(1352,4612235510912603635741),(1353,2531625),(1354,10330568534580795875353),(1355,1044961022799585444),(1356,1017933926738911410),(1357,37783433305389451108974621),(1358,517249969098023311461261407400700556984364),(1359,3726481021160122425352),(1360,14094467165),(1361,175926222913567),(1362,436893149219553288),(1363,436893149219569672),(1364,1026940575633997924),(1365,684594975807307799),(1366,47522050972915565068371924547673440273),(1367,76171182117838041390874820),(1368,28790497360),(1369,563017030140698653),(1370,1387141674270367780),(1371,940942028867029695485570416676),(1372,9335097462319832735945),(1373,175926222970928),(1374,17614319690372888063741565640026431525),(1375,23690428478),(1376,549492486222389279),(1377,3210102794234831904775),(1378,10920927384338698674214),(1379,3210012724991399206943),(1380,1396151622304178214),(1381,70126220951332925597876358),(1382,208915598639164),(1383,193521630584905),(1384,209463475404880),(1385,8892344059559316570269),(1386,436899745752399932),(1387,2398355985748044693540),(1388,292768064666509362),(1389,1585329197751697481),(1390,4612235516959917588540),(1391,4612235516959917514800),(1392,391851652568784904),(1393,3121433),(1394,14610330274165867102252),(1395,1391671665264181284),(1396,153941761531912),(1397,193521630584849),(1398,1787965337157812228),(1399,27917492232),(1400,1153027620096827559),(1401,53332488167432),(1402,8855464086055177527368),(1403,1261030437330010129),(1404,163279154626568),(1405,14093861973046522814508),(1406,3726571094802541387801),(1407,9445872508950931742893),(1408,103366375415972),(1409,636376444237428443040021217320),(1411,99136086609449551411879961),(1412,1031427681043259565),(1413,3579082725450735714312),(1414,1711436585126035539),(1415,940942028867029695485570678852),(1416,869298644079460514),(1417,72541747719780215866728457),(1418,3023201),(1419,4169450602750603296816),(1420,4169401060404648001544),(1421,1589814653826416708),(1422,2531609),(1423,89464680070542517336350758),(1424,1540278906819649555),(1425,1085491218744877213),(1426,292764215704682534),(1427,27918082128),(1428,1085473625552068770),(1429,391848905400516633),(1430,756683907134595081),(1431,154487894016080),(1432,453139853975778010761523306504),(1433,170975736021000),(1434,2810165),(1435,1135044011402985664),(1436,564568364401616348642078507033),(1437,2629913),(1438,12617949347),(1439,9224227824150620070042),(1440,819702964561322007),(1441,154484940881956),(1443,153936527040517),(1444,508960089106333764),(1445,1585329198691262513),(1446,136904701436071),(1447,1044961022799282309),(1449,176473294159880),(1450,1261048030589820950),(1451,563000535318757431),(1452,10920927384338228887560),(1453,1927609366165815349),(1454,391842307055493139),(1455,16712081601),(1456,89464237222577360865640473),(1457,137454121574547),(1458,563017030140600349),(1459,14020088513050473963612),(1460,1711489362825265260),(1461,14020088513050473570349),(1462,4612235516962065219613),(1463,549501284194312233),(1464,170978085085234),(1465,32644723813277031559643172),(1466,292766964349345814),(1467,1441220604597764125),(1468,7181475876),(1469,210014908719135),(1470,1067478469435760772),(1471,13134590742770001485897),(1473,10920801280799883444249),(1474,14020088505352482988085),(1475,12101573059248230899720),(1476,2150128559605231334346751075393563),(1477,16711950529),(1478,136905372786913),(1479,12886466733),(1480,1121523316177813670),(1481,117657945956485),(1482,9298023809294114586780),(1483,1013428127752904902),(1484,103366375415941),(1485,123709756727494),(1486,118210789040275),(1487,14430027926),(1488,1117010917370028164),(1489,16711983305),(1490,1026924081684324520),(1491,109413689344135),(1492,9150431837907345137798),(1493,127008492937417),(1494,596756922851208703378894168226),(1495,9445818456958974943392),(1496,508954591950872624),(1497,77378373722804218773110941),(1498,9445872500153832251552),(1499,77378373745326065200660625),(1500,14020088513050473963580),(1501,1071983720075149383),(1502,1720563079982800927),(1503,70428452356703584127434902),(1504,60452489595700315190263833),(1505,1080994217999442092),(1506,87971199107205),(1507,16711999717),(1508,140754200436967),(1509,77380144655277889642840224),(1510,1040435979809603759),(1511,1135026966690889852),(1512,1153060608667295932),(1513,8523265057398753271955),(1514,1044962122310688903),(1515,124807187701924),(1516,12101573059248096681992),(1517,122060220211335),(1518,1067447680156934276),(1519,12101501001654058950673),(1520,77380144655275140729553056),(1521,1040432131183132807),(1522,1540278906819698713),(1523,563000535318757407),(1524,131403921899695),(1525,2878016373705731522564),(1526,60477502111792),(1527,117659959222405),(1528,100616455241791),(1529,11806479219254303899693),(1530,1013429776952729733),(1531,562985691576139807),(1532,210019003187251),(1533,9445872497403912102053),(1534,1139516821281816738),(1535,1071984270167023814),(1536,139104932995273),(1537,210015110414398),(1538,210015110045727),(1539,9297978754048064987190),(1540,1135033560404074557),(1541,9445818463007429746864),(1542,68723839205407),(1543,1153060609606516893),(1544,118211593429015),(1545,981897982156210240),(1546,7047444454062500708488),(1547,103366241173637),(1548,15385147566807594008612),(1549,12101573072442572177416),(1550,4538191810197216223254),(1551,60477501997087),(1552,123314603042287727034376258),(1554,25636487259),(1555,1139540462862303411),(1556,138003139313814),(1558,16712081637),(1559,11437260579116945760281),(1560,210014103330847),(1561,1720545485649076249),(1562,1441214007528095785),(1563,202317723689008),(1564,77380587633869427217891501),(1565,28991823952),(1566,1720513063076823271),(1568,77380587498728999716487330),(1569,1396149973036507155),(1570,292760366138728456),(1571,193520556793885),(1572,1010265461698437987235669753885),(1573,1085493418036633764),(1574,105557411749943),(1575,12885418039),(1577,7674777890300112208007),(1578,9150670559477277343948),(1579,16643514423),(1580,139102315454665),(1581,16643530815),(1582,1261055726500126728),(1583,208924121587772),(1584,549473241077563400),(1585,1724912744223948822),(1586,1711436585461653564),(1587,9445602263833278414911),(1588,208915598762076),(1589,1711436584052031547),(1590,1711436585461653596),(1591,9150611950002038906972),(1592,14094969864054763257903),(1593,9150670546281594167432),(1594,16712081639),(1595,1134975279509479447),(1596,23623114829),(1597,14020966716625669070893),(1598,1711436584052072507),(1599,1459210814321369092),(1600,105011749855324),(1601,7748142939086975578280643652861996),(1602,980480551227314684194674253890),(1603,1139516820879220900),(1604,963817602948472855),(1605,3129451),(1606,14905446628855839596585),(1607,12101424440460527869977),(1608,14905478176593689419829),(1609,114861087508179586625601596),(1610,23624130657),(1611,108312969494662),(1612,153936527171609),(1613,56826646978078644729682147108987281412),(1614,10920927381589449711621),(1615,127008023060630),(1616,1135006621698670716),(1617,216195324518277128),(1618,210023566729366),(1619,1783487032539594798),(1620,1085493418707771593),(1621,65894390187793823386845316),(1622,125351036985407),(1623,194065480204296),(1624,436899743067717640),(1625,3969679664935280474793129573946818688950059052),(1626,8892375605650314944687),(1627,981902380337037398),(1628,9445602263833748308143),(1629,21542944830),(1630,1261090913690918937),(1631,22065294563946132607909913),(1632,9150584977888808198276),(1633,968389382095954055),(1634,8412562074958963245224),(1635,210560839303228),(1636,67074571878460),(1637,549474892828336157),(1638,53331682861064),(1639,13577312605487504162893),(1640,23690330174),(1641,1139540462862303419),(1642,8781690634858913194150),(1643,16846127300),(1644,1139547059999424718),(1645,210022760923198),(1646,1117025213370474697),(1647,28253036566),(1648,8265123247952240427206),(1649,633901773564567400001813487778),(1650,1121527164670107874),(1651,8191322758107861549202),(1652,68725987049532),(1653,551314261058905817095742947941514067066905),(1654,35738154868767),(1655,14020088513050138124341),(1656,8412697195593711812805),(1657,16980582641),(1658,19948973304261589440970756),(1659,68009825913684786888851607),(1660,563017030879158301),(1661,18858385488),(1662,7932608911784213291033),(1663,131953542955036),(1664,136905372541121),(1665,193520556646417),(1666,9445746397715132653728),(1667,16980582625),(1668,9335178533710866424028),(1669,9445872513900143747292),(1670,1035950523265114246),(1672,188024743452694),(1673,436899747228958742),(1674,8486470663288422318214),(1675,262463237744553761983627837444),(1676,553996086655246358),(1677,4612122918174616682518),(1678,4612172460519632535612),(1679,9335178527112722612397),(1680,1085497268072390820),(1681,3579060207452061687830),(1682,140754200436965),(1683,1121526065091354820),(1684,1585329197751697425),(1685,99517077700648),(1686,139104932995301),(1687,67076719607870),(1688,77380587570808584925880382),(1689,136905171460325),(1690,140754200355045),(1691,1261144246380470297),(1692,125908847050953),(1693,12101573059248096747537),(1694,508954591950872584),(1695,77380144848953015792959657),(1696,86441627476100410050322454),(1697,118210789040263),(1698,436899747497435158),(1699,563003285842878486),(1700,8412679160296561352741),(1701,1126026915805282482),(1702,14765670533),(1703,188570606690326),(1704,64987400661665223802036359),(1705,14094433994527474663476),(1706,9445818456959444811977),(1707,1085494518957596873),(1708,70126147164355531113824388),(1709,9445872506202152771741),(1710,9445872513898734166173),(1711,9445872513899807908013),(1712,238048294379570),(1713,1035949974515990728),(1714,9445746397715132317841),(1715,2924853),(1716,118211594543254),(1717,3579082717203190243353),(1718,140754200355017),(1719,1873523836016951304),(1720,8892402627796626940069),(1721,210015110045751),(1722,1396146124611641369),(1723,14899929286),(1724,122060220809351),(1725,1441187618577842207),(1726,14899929223),(1727,2287643990609361059862),(1728,118211594215559),(1729,9335137999112780685444),(1730,169328817659957),(1731,139102650998985),(1732,8892375592454497796232),(1733,8560329692229227577479),(1734,138003609215111),(1735,1441220604597878813),(1736,9335178524913699397813),(1737,1153060608667254995),(1738,140754468610253),(1739,9445746397715199697049),(1740,125908847091913),(1741,1040432131183288470),(1742,16711999657),(1743,2695489),(1744,824256599484973119),(1745,122060489285782),(1746,122060220588185),(1747,100616455241875),(1748,70126147096801536703266948),(1749,4169292959169311350801),(1750,905324141154082951),(1751,11806425149670295044137),(1752,968374535467376775),(1754,9335137994716412084412),(1755,123160269275341),(1756,9335137998564367016093),(1757,22951944259),(1758,981897982155882520),(1759,1013429776953188487),(1760,1860034479021023257),(1761,4169459609948582821936),(1762,14020088513049064284205),(1764,14094852751219776479254),(1765,13577312605487772540976),(1766,1008926177124515936),(1767,1044931881915957381),(1768,9445746396615688069273),(1769,28789907464),(1770,114362699792517),(1771,1071983720074371111),(1772,11437373172956055117849),(1773,1337624618827423785),(1774,10920927384338698674184),(1775,968374537145335961),(1776,87971199082632),(1777,309519165997544756919495245870),(1778,9445746396615688069265),(1779,1540278906014588953),(1780,103370500236976677299994711),(1781,10921224632909221404697),(1782,13577366650333441073200),(1783,1328620168083259436),(1784,5192923327529889708908190853595304),(1785,15386372553602752987186),(1786,1540278906819895315),(1787,1819512527936544812),(1788,391848905400516639),(1789,139103322169540),(1790,139103322169477),(1791,1603336999258267693),(1792,2251609936497372893390938420232236),(1793,15089914069593136472110),(1794,1391648023146627120),(1795,10920801280799883427865),(1796,226506979418185),(1797,762648444787387580321118060597),(1798,1261055727171215367),(1799,123615875086332472095555588),(1800,89471357580214822426968070),(1801,10920688686960572833809),(1802,10920792269752002215943),(1803,76472970819353782246613160),(1804,13577884562641187070032),(1805,8892371098750475092164),(1806,14905446628856040955950),(1807,32038674285319895036256262),(1808,8560329705973257527431),(1809,869295345343234198),(1810,118485651037942217458122758),(1811,1387144422915153961),(1812,1837678659788922942),(1813,8892371099300029391014),(1814,25636085819),(1815,9335137992515777699993),(1816,14610330271413866733609),(1817,9335137994714801275044),(1818,1711436585126035507),(1819,103374078441400680801665031),(1820,12752183459),(1821,1387137825308483613),(1822,1085497268072390852),(1823,626467786025566774630070681732),(1824,13577312604387119996969),(1825,6247289199093352929150955132665884),(1826,6198808639032118452264),(1827,126458468614348),(1828,13134644792563807584292),(1829,77380144830941916221218992),(1830,153937466613785),(1831,1013398437112578076),(1832,1031427681043259561),(1833,981897982155915292),(1834,122105677222655503727239217),(1835,71637415024765417651994760),(1836,77380144857960215047700649),(1837,1040432130579153043),(1838,869299743725289634),(1839,70126184003803232857030790),(1840,869295345544487036),(1841,596741507091464576815783280772),(1842,1720442135448633391),(1843,574473093752453557095543177385),(1844,616563963369094323334083297414),(1845,72544109506583723806933158),(1846,140754200354985),(1847,8892375605650314879142),(1848,1117016417277452433),(1849,153937466810393),(1850,77380144848943670346776751),(1851,74961075454363176883257360),(1852,1116968028966551568),(1853,12987624830557859094620),(1854,9335178533710396661980),(1855,77380587539282836839481501),(1856,122609909481677),(1857,7121298999746992775313),(1858,623994323909329235073576566948),(1859,76171182117838041390612644),(1860,77379554481081215631360206),(1861,633901773896658352168423358678),(1862,202864257908784),(1863,63477857616355122065191105294013595679),(1864,1117023565042466982),(1865,1441214007528112175),(1866,1080925489058750487),(1867,1540281106178498585),(1868,1044962118283944007),(1870,7342628397935618048132),(1871,16711983273),(1872,1116993324915409028),(1873,9445602257236141539471),(1874,9445818456959310471328),(1875,824256599484997779),(1876,7379521872338403491912),(1877,4888635188481643102082723455705241),(1878,1044962118283944035),(1880,626470506403660189539518193826),(1881,9187559539626888192174),(1882,34156213174246084167983177),(1883,139104932905056),(1884,27649056790),(1885,508967238280945744),(1886,77380587498734498214191266),(1887,1153058404005642264),(1888,12101573059248096878609),(1889,508960086958481425),(1891,6003873049168447226747659302797318),(1892,139104932921569),(1893,8782545821618991665833736719802374),(1894,140754200338633),(1895,422001312409900257559407809900410573045766),(1896,8818584112559025389730),(1897,169876224393224),(1898,9445872513898667016349),(1899,2292187139941215097370564656316460),(1900,136345280765975),(1901,1117003218775326857),(1902,8560329705973257265287),(1903,8560158547195238596744),(1904,8855482117502895767718),(1905,136345280520215),(1906,981897982156275784),(1907,100061396803607),(1908,154485410668580),(1909,77380587593326033307549858),(1910,5192923329041046992433677113680034),(1911,132506789404744),(1912,1387137825644027909),(1914,35738289143859),(1915,71335183677961894102442152),(1916,1044962114592628775),(1918,1121522211498090520),(1919,51177427936564980738660442645259952134),(1920,436893149219332121),(1921,77380587633869427754893521),(1922,508960089106096153),(1923,436893148682518559),(1924,15680241428790008881193),(1925,292768064666509360),(1926,292766964819337264),(1927,9150274191577006022788),(1928,3579082729299630088217),(1930,1139547607002906676),(1931,77380587588826834210087126),(1932,1130507972356915350),(1934,10957820880733260390441),(1936,124807321936022),(1937,8523301094991194112132),(1938,124830151204892793897672786),(1939,124809201172684),(1940,1153060608063275196),(1943,1139543212379676835),(1946,136343804411957),(1947,136345280987161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695699,get4 s2695699 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695699 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dcc38b86191875 0x1b2438481eb158a 0x70c651806700de 0x251c59341eb8c0a) (w 0x7ac30d861d08bf 0x6f43008ce50ac2 0x70c49185a116ba 0x196c351869f126a)) (q (w 0x1a8c49688ef0b42 0x6f601185a10cb6 0x1bc43c487b31929 0x1ec34f814b0dd2) (w 0x22ac4938935125a 0x1866782892683d7 0x1e243d984fb15b5 0x1ec0a586e90de2))) (q (q (w 0x7ac45586188e13 0x7ac45588ee83d7 0xb2413285e683d7 0x1ecc1708b5912d6) (w 0x29744a387130eea 0x328c37486ed0de2 0x179e0e1807b0296 0x250e33c896d132e)) (q (w 0x1bc451bce4d10f5 0x299e27d85450f66 0x299c3c486e9146d 0x186435189c90e12) (w 0x3c1448146199286 0x7ac2cd861911ea 0x196a0dec023037a 0x262a0f5c67913fe)))) (q (q (q (w 0x1e2457746199a0e 0x38dc763470980f6 0x1b9c37689cd0e26 0x2ce40a586490592) (w 0x261c4b181c300f6 0x186630c8d071306 0x18644a1cd0711f1 0x27fc6b681eb0b36)) (q (w 0x6f60118679037a 0x152430cc9bd0289 0x237251bc1131393 0x341c47385a11782) (w 0x234c35181a70cb6 0x124451b887494cf 0x16540f58935124e 0x22ac2ca8565075e))) (q (q (w 0x299c0de8595034e 0x41c65241bd8046 0x174c18d89eb0d16 0x27344f882e505c2) (w 0x1ea43d386d9128e 0x7ae0e185490f66 0x20da1d7c52d1ab5 0x20d4248859503d6)) (q (w 0x341c75f865d107e 0x20a441586a3034e 0x8c0de8827104a 0x7ae306863a837b) (w 0x151418d84fb1dd9 0x1bc452e87b305ca 0x2324777886b0dd2 0x26cc33c85e70386))))) (q (q (q (q (w 0x1f8c1e98c548bcf 0x17ac2bc8ef70c6a 0xf62b2803d0b26 0x26cc01e85e71331) (w 0x179e4748841120a 0x1b9c52e89cd1351 0x44c0a289a98dd2 0x299e4cc81c31116)) (q (w 0x105c06882830bfd 0xd41d885490906 0x38fc30081bb005e 0x165c1e684d5152e) (w 0x1f6a01ac565120a 0x9645c984d59cba 0xf3454b8e3f0af2 0x1594782896f0b2e))) (q (q (w 0x241446484cf14ce 0x179e2f3884111d2 0x181438280431589 0x1b0438b89470c36) (w 0x1bc3d987a90762 0x70c666854900ce 0x1764716833c8763 0x1e544a387eb100a)) (q (w 0x1db426884ff0f1e 0x1d846108c7f097a 0x1af43658beb0e8e 0x3c1433c806700de) (w 0x251a19ec48902f6 0x52c65186e90c3e 0x26640e183b1067a 0xcf60bd89591356)))) (q (q (q (w 0x15e412c8b930fb5 0xf3454b83991c7e 0xcf42b280350b2e 0x24142678f0512de) (w 0x26cc4748ec31036 0x24dc48f85e70d4e 0xd60de88410046 0x7aa19ec039169d)) (q (w 0x16747768bfd0736 0x1aa429084af146a 0x1e243748d3683d7 0x22f44cc81eb12de) (w 0x148447489051192 0x1e244cc43b18d52 0xe9415482528913 0x6ec2e9857e874b))) (q (q (w 0x3b046518629077a 0x15fe03d829d092a 0xb7c1ad831b0749 0x44c4f584d3138e) (w 0x15fc40d888b033e 0x27c44e68a5d1192 0x1bb43ec87750dce 0x24dc35486e90912)) (q (w 0x1b344b7898d0a42 0x26cc43586e90912 0x148447489050762 0xd449b898d0d52) (w 0x8c0de8841123e 0x6dc0da83028047 0x6f64478548806b 0x38021d2cc0f1039)))))) (q (q (q (q (q (w 0x39541c743b188ca 0x179e6fb857f8716 0x2a5a30fc1c11c21 0xea235ec5650b2e) (w 0x2dea366c3a31d7a 0x367444547479a22 0x26fc0a247618226 0x366a3b0c4fb0ec2)) (q (w 0x224a3b6c651020e 0x51437389cd13e2 0x7d4794868d0eda 0x223e12c81e08edb) (w 0x203a449c2191b9e 0x1ae42698617097a 0x1b9c37889cd126e 0x1db46ce8ee3028a))) (q (q (w 0x33623b0c0230ec2 0x192479b476d8a32 0x9d411d48bd85be 0xc6c6ce88bc94cf) (w 0x21aa3b0c0230ec2 0x1d8439b86ef1b3a 0x36744c647618046 0x24123b0c0230ec2)) (q (w 0x1d8601187611b3a 0x27344f8860108c5 0x15241ec87a70b1e 0x1244407486b8fde) (w 0x1ecc2698549097a 0xc241228420917b 0xb8430e8ceb05be 0x15242a28465138e)))) (q (q (q (w 0x134c4f584d718f2 0x27c43d988bd08c6 0x1b9c3788a5d139a 0x24745a081450dd2) (w 0x244c4848e6d0d3e 0x1448f88ed1232 0x39b2210c0230ec2 0x3164448461d8d42)) (q (w 0x225a3b0c64f0ce2 0xc6c0d7489783ea 0x1a343328b7a95df 0x27c43ad8aef0a42) (w 0x1882577c6e70dde 0x89c3734b05891a 0x222c1b68e4d13ce 0x108430e8937044f))) (q (q (w 0x1a8c73644218046 0xaec758863c8c3b 0x206c29d81b093cf 0x26cc248849712de) (w 0x804435848313ce 0x6c630e88c903ea 0x26403f8565112d 0xe6c0d18edf1cce)) (q (w 0xd441a7834317fa 0x23240fa8a330362 0x6c6267861d131a 0x87c24884971cf1) (w 0x1a9c0d489b310d6 0x23240fa82010362 0x326a0d4c61d131a 0x6ec2b985d71d2e))))) (q (q (q (q (w 0x100440d82b9042e 0x50c032807700e2 0xf6c37887b9139a 0x1fbc3d987a90f4e) (w 0x25bc4cc84910a92 0x167c2d285991366 0x263444581130352 0x18744ac89ab03ea)) (q (w 0xd3c7338bfc8353 0x7ac77682bb175a 0x17fa0d8c6a90a42 0x19442c5890d17d2) (w 0x7ae0fa868d1e52 0xbfc6e780511d41 0xe4c1cd8edf14c6 0x6c40f5834317fa))) (q (q (w 0x1aa4519852103ea 0x326a0d8c61d1192 0x134c5ec8b7f0786 0x1ee44e687751d2e) (w 0x34f437486e70dda 0x25bc4cc80770286 0x167c2d285991366 0x222c40d81130362)) (q (w 0x256446481a91186 0x6a6267861d1356 0x10840d4861d123d 0xa5c6fb41a98046) (w 0x15940eb8b4e8363 0x163c3818de883d7 0x271c34a835b0c02 0x27c44e68f250c82)))) (q (q (q (w 0xeec1db890c8803 0xc7c19787208843 0xe2c0d883908ae7 0x10a42eb8b048363) (w 0xcd43904703984a 0xf0c529486b8646 0x1dfa44bc1cb1442 0x134c4ab84bd16fe)) (q (w 0x294e4e6846b121b 0x3422531c44907ad 0x2c162f88c590c9e 0x179c0d882231c39) (w 0x88e16482de8363 0xd6c2c8865505fd 0x118c4e383d90c02 0x27344f884d309ae))) (q (q (w 0x18045dd84d08bcf 0x2102593c69b138e 0x8e01181a91b3a 0x118a0d4c4bf19e9) (w 0x2ce66f387e11df2 0x6a25a0c0ef12b5 0x37043f084d306e6 0x4641768005139a)) (q (w 0x379c74c84628353 0x81c0f189370b46 0x27444e689f105ea 0xb1c08c8e730dce) (w 0x8fc1c84b458046 0x8a11fc32905ca 0x27444a74b519ce6 0x253e0118b510dce))))))) (q (q (q (q (q (q (w 0x4644e689f11671 0x1a625a8ceb91673 0x222a5b9c745100e 0x27344f88b81977a) (w 0x266451081a89727 0x1f846f38599009a 0x1b9c52e89cd1672 0x80408c8e730dd2)) (q (w 0x8c5a2861d058e 0x24142d18b50968b 0x2d160118119168a 0x51437389d1040d) (w 0x258a5a8c119126e 0x297c4964bad9412 0x2c1c0f183d91722 0x29744e8877505ea))) (q (q (w 0x2a5437486e70dda 0x249a5ddc2c70232 0x24d45dd8bbd9412 0x341c4a788d31256) (w 0x2d140118b51034e 0x134c25f8ece929f 0x79c176800506de 0x37645a8c2c705ea)) (q (w 0x1b9c52e89d1139a 0x26ac08c8bbb8dd2 0x2d1408c88e9028a 0x225c0d44bc18046) (w 0x379c2ca804d11be 0x1ee44e68b390fc2 0x39cc37486e714ba 0x322c5a84bd98232)))) (q (q (q (w 0x27444e689f11bb2 0x2d4637486e714ba 0x2d1408c8bd9152a 0x23625eccbc10046) (w 0x2d447394c0f9ada 0x2d145ec8c0f0232 0x253c5e086a30046 0x3c5414d8b2a929f)) (q (w 0x253c467890511de 0x24143b48023168a 0x23cc40f494f929e 0x28a25a2c2c711e7) (w 0x1d144794b518cca 0xca414b8f0c91e7 0x2f664a788409783 0xf645108b3509a1))) (q (q (w 0x78c136858f19ea 0x81c56482cf0246 0xd9c16382ed000a 0xcac1d24b358c02) (w 0x1cf452e82df0636 0x18046998837166a 0xb1c5a889c70d36 0xe962d1820106ce)) (q (w 0xe9440387451689 0xb3c52043a59056 0x1cbc0f3807313a2 0x297c7868b1f041e) (w 0xa6c41b8ddb0386 0x69c32e883f0b2a 0x35b441883a5104a 0xb1c41d82ed000a))))) (q (q (q (q (w 0x20ac1b3882717b2 0x1b220f3c023129e 0x28846e48123023a 0x1cf43a18a5d0f2a) (w 0x2f043908837166a 0x1a6c33786051dfa 0xbb40028a29138e 0x8041b382c71076)) (q (w 0x23cc40343a58b46 0x20fc41582c7074a 0xa6c6fc881e874b 0x1a7c41f83a5104a) (w 0x2f64413882b03ce 0x38a20f3c94f0046 0xefc1e184d10d96 0x20dc3978a7b139a))) (q (q (w 0x18040e68d3305c2 0xb3c31f866f1586 0x1434c89c70d36 0x736163883b05da) (w 0xb3e52f8d35106d 0x294c32283c314f5 0x1ef439789cd09a6 0x1cc57642e18e6a)) (q (w 0xbbc5628b591c62 0x141708123023a 0x1cd438982c705da 0x339208ec1c306de) (w 0x174c306856f0ac2 0x1a8c4fd868917fa 0x30f464a859b0386 0x208c08e883f0b36)))) (q (q (q (w 0x1ef46b688311076 0xb3c39b87af0e6a 0xb1c351861d104a 0x2b6c66785e8823b) (w 0x20fc612849108d6 0x20dc69981a70c02 0x20c417680050cf2 0x1cd43ec872f1ada)) (q (w 0x209416787370f5e 0x20d40f386a30c3a 0x209c1638bd91a0e 0x732091c023129e) (w 0x1cbc09189d1023a 0x341c41a82c7059e 0x209c011861d104a 0x79c3518d6d1062))) (q (q (w 0x37c208ec94f17b2 0x188427d85d30bee 0x180441f849115b6 0x15942ca8d33034e) (w 0x1f643d78a5f106e 0x201c40188050db2 0x20946b68831023a 0xb1c0f3861d0d46)) (q (w 0x2f646838835104e 0x1642011c94f0046 0x10ac740411d8c22 0x7360e188a48247) (w 0x10e400b801b0769 0x1b9a0f3c3d507a6 0x7e41a342cf8bce 0x119465342e1836a)))))) (q (q (q (q (q (w 0xe9626b846312ae 0x119603483dd1395 0x17a64e689f10e8d 0x3094536836b0f95) (w 0x17de2428c9b097a 0x38923e5c1970d99 0x45c23248038d82 0x134c13789c688cb)) (q (w 0x222a1d2c3a508c6 0x1346f347478e8e 0x4644e687e10352 0x1d144038a748353) (w 0xd4435487ca8fc3 0x25ac2fb85488f97 0x17de64587770f5e 0xd9c1038d4f0fc1))) (q (q (w 0x27344f883a48fc3 0xe2c1b08c8c874b 0xb1c11a48a58722 0x23ce67d8148846b) (w 0x24fa4a7c07b0922 0x134a49fc5190a52 0x177c572496b897a 0x38c424686290c4e)) (q (w 0x47c4ab45df8efe 0x12fc6fa49fb95da 0x15246238c849483 0x12c38a4a7b98f2) (w 0x1ae1ee806b09ae 0xd7a38aca091061 0x3c2a1afc4910536 0x2b62561ce271dfe)))) (q (q (q (w 0x366c18282c506b6 0x2b0a572c1f51142 0xa6c1c8875514ba 0x26ac4ad88e9007e) (w 0xcac572813f0076 0x219c4d980eb01f6 0x396a561c02301ee 0x11fc0314ae5824e)) (q (w 0x9cc5fe86cc963f 0x2c7c2c842738d52 0x67413946cd87e6 0x228429088c9126e) (w 0x26340118ac301f6 0x2e3c1614273920a 0x2b0e1638d608587 0x2b0c3cb88071701))) (q (q (w 0x247c433832b1587 0x2c7e011827301ee 0x2b1a59ac0b7019d 0xdd43468ac78636) (w 0x3654448888b0ce2 0x674354855f0356 0x14841398937123e 0x9ce4828b1f0046)) (q (w 0x2c7e2248471002d 0x2632563c375158d 0x44210427384e6 0x1f8c2548439002e) (w 0x14844a6855f0356 0x2536572859f0d4a 0x253477683111d55 0x1a94290859f03ea))))) (q (q (q (q (w 0xee41da89ce8623 0x2536008801b0872 0x1f8c2548ae5802e 0x148451a855f0356) (w 0x221c4cc4a358d4a 0x19941888e7d11d2 0x27bc5bd89e1123e 0x1d544e889f114ba)) (q (w 0xdb4195838b0ea6 0x232449b888b10ce 0x6440ce8521099e 0x9ce0118273146a) (w 0x3aaa188c7230fa1 0x26323e8c59f0576 0x273a139c90504e6 0x3dc42d4b4587ae))) (q (q (w 0x83c54982e496a3 0x2a225c0c15300ca 0x260c5a88a898656 0x367446e86610b2a) (w 0x69c4c587691256 0x8c1398d0711f2 0x2f6601f882e84e7 0x221a607ce05110d)) (q (w 0x297452f4c23858e 0x2ff43464c258e7a 0x392c416876d0ec2 0x210447482bb0136) (w 0x2ff2416c9371192 0x30ae1d383a904f2 0x30f628c84c30999 0x393261fc0eb0f31)))) (q (q (q (w 0x3612628cdc10dce 0x398a62ac145163a 0x3ac0a8895b03de 0xaec1d04c7f9a9a) (w 0x1cc63988144990b 0x329e4e689eb05bd 0x51437486e714ba 0x210466cc113199f)) (q (w 0xf9c66e848099d7 0xed45be860f0176 0x19c42668d4d1122 0xd1c3468a3f0c9e) (w 0x14b42b18db901de 0x11e42c840bb9192 0xa140cc865500b2 0x39740fc863105fe))) (q (q (w 0x222c6758ac7123e 0xd0c594834f0636 0x1664648bfd0c1a 0x87a23cc37518a1) (w 0x28cc4f381a30196 0x210423c891f03ea 0xaec44588c90a7e 0x78c44940cb8b3e)) (q (w 0x18d43a285eb05f2 0x1db42a1860b0f66 0xe0223cc59f09f6 0x193c33985f318fe) (w 0x124c23c868d0d22 0x247c40d82c70242 0xea44b787d10332 0x4fc642882d06b6)))))))) (q (q (q (q (q (q (q (w 0x80415d859f0196 0x14dc05d838305b6 0x222c02c853f099e 0x39340e189a88197) (w 0x210401e81131332 0x1b5201ec8e905b6 0x9c430487c91c76 0x134c23386410d3a)) (q (w 0x1e54403818b09ae 0x1d140ab8a5d0dfe 0x27bc6bf873d0e86 0x9c616383750242) (w 0x1f24057811b0d81 0x102438c83c307ba 0x1dcc104869d17be 0x70c38b870113e2))) (q (q (w 0x1ecc3d387ab03c6 0x1e42a185911332 0x25bc241846d0b26 0x182c6ab86390c6a) (w 0x1db4326866508ba 0x17cc348868b09f6 0xe841ad8e5d047a 0x26ac138891f1192)) (q (w 0xc62057c61712b2 0x19cc16b851902ce 0x2ca41ca8bd304a6 0x206c05782b50556) (w 0x9c448f86310332 0x219c06588e9007a 0x133c29b888b0176 0x23244d586170a7e)))) (q (q (q (w 0x38ac620403d80b2 0x1661a58aff1e52 0x25ba057c1cf05d5 0x310205dc81b00ee) (w 0x18ec15b876d0c1a 0x25bc77784b31c96 0x52440d807b057e 0xdd46e086e715ee)) (q (w 0x18e2065c1131192 0x1db42f984a30c16 0x2e9c1d080591cba 0x68c4ad82bf03f6) (w 0xb4c5f080f10206 0x21044d180cb123e 0x232429f88e901fa 0x1661a581011116))) (q (q (w 0x32e115822f0701 0x4120b3c72f14bd 0x8262fa801b0022 0x514117cb1d14bd) (w 0x8be117814884e3 0xcac15acee90295 0xc662968d5c856f 0x2a52233ca610811)) (q (w 0x28d223cc1191776 0x14843c44537833a 0x1a7623d86388a87 0xd0c5fe8b291ce9) (w 0x25bc03d8c5c8dff 0x20405b80d28e33 0x2ff477547d1855a 0x6dc1a582ea905b))))) (q (q (q (q (w 0x35345a249a98366 0xed426649e78a42 0x1f603e8b3493df 0x6740d54a61886e) (w 0x2cd624d8558958f 0x2f425a2c0df0209 0x19441a580af0bf6 0x3762057c5211282)) (q (w 0x1f41da4b7196e2 0x2ff401b80eb0552 0x1a3461c83191a9a 0x224433884c3187a) (w 0x2b1c2af8d950972 0xde4648521033a 0x1f66e086e718b9 0xbca5a1cb431529))) (q (q (w 0x70c15b4bbb9462 0x2f4e32789e6856f 0xe1a5efc64f139d 0x36545e94c398532) (w 0x2f7a628c5211e06 0x14845e8868d0aea 0x8246c989ce8aeb 0xee2104c52103ce)) (q (w 0x14bc00b8bdf8872 0x273c07780ff0c9e 0x3b22104c1e70412 0xd9c03e452f8aea) (w 0x33ee57f8c4098ff 0x18c2684c2ab17f9 0x14142a54d0f8332 0xa241c74d118916)))) (q (q (q (w 0x356e1a58a549a6f 0x48436985c114e9 0x167472545c186ea 0x29d61b58d368b3b) (w 0x2afe2a2835b157d 0x2d672e82a90169 0x1a3269bc1fb05fd 0xa1c6334cd799ae)) (q (w 0x2cf659e889498cf 0x1fea6aec36d10fd 0x221c2eb861b0592 0x736149828b039a) (w 0xe441c5829706b9 0x255c08d89fa852f 0x1e7e3cf850e86bb 0x306a3fdc1c305c9))) (q (q (w 0x29624fdc0730786 0x29047074d9380de 0x13fc2148a531b76 0x2b6c23589fb0a0a) (w 0x27c464589cd1b76 0x366e037814a9483 0x6f64f889cd0379 0x36ce197828f0721)) (q (w 0x36e61aa835d0bbd 0x30fa624cc490a91 0x1d2457d4c3f81f6 0xd8c74947498cda) (w 0x24321b1c2970ae6 0x16c420e4dc187b6 0x38626e3c3cd0136 0xa5a6e4c5c30b8a)))))) (q (q (q (q (q (w 0x194c55c42978ae6 0x232c3538c849b9f 0x16c454b4c858696 0x379e0ea8c869bb7) (w 0x3ac1e68f230831 0x15e20f5c1eb0136 0x7aa224c44d0892 0x31620f5c6bd0366)) (q (w 0x11b41fd80171b9e 0x26c6e38c3d0832 0x441dc4dcf879a 0x37c636485729bd3) (w 0x273a582c5211609 0x3ec6d44df58ca6 0x107402a84129c03 0xd2c1e48cd69c0b))) (q (q (w 0x383e3548521015e 0x4270cc1030f61 0x2c82712c49d094e 0xa747094b21897e) (w 0x2cfe1bd8b3e9c27 0x31026e0cdc109ad 0x1b225fdc34517f6 0x1a9c49b4b47968e)) (q (w 0xcac56b4e278d3e 0x38ae1958f349c53 0x16ea718c6611345 0x16f671885bd19e6) (w 0x1f82718c5c11105 0x1b3c3934e378232 0xa6403c8d6e8d9f 0x266440d81c30a86)))) (q (q (q (w 0x341c42045438d4a 0x279c215853c8e4f 0x3c5c74585590c9e 0x268a628c52118a2) (w 0x12146414d6f9a0e 0x1ec570888a9c97 0xf601e890495c3 0x1ea2726c5c11115)) (q (w 0x3c747084e558f12 0x396e0e183dd07fe 0x203a731c7890f1d 0x396a324c6491042) (w 0x398c32484d10806 0x311c2a48a7b0e0e 0x100e19581c31caa 0x27c41df87491905))) (q (q (w 0x1ea43d386d90fd6 0x1174144828f0f66 0x13ec3b6897b0a8a 0x26ac4ac832b0806) (w 0x1d2607b88668807 0x241472686170806 0x24dc4b789990046 0xf647485bd007a)) (q (w 0x1b9c37889cd1179 0x89c42044038292 0xf402c893701fa 0x56c27f8724807b) (w 0x2bb4349899f097e 0xe3c03589fb1c82 0x27343b987d90e3a 0x1814197831f0eba))))) (q (q (q (q (w 0x1ecc3d387ab0f5a 0x12442a4826b06be 0x1ea202cc29b1762 0x14b424885490912) (w 0x1644338101120a 0x26cc4ac89ab1332 0x2b3c52887a680d7 0x2b140f1858f07b2)) (q (w 0x89e6e186010e2e 0x29b431f866f0889 0x89c3e088070d32 0x70c5d88dc30c0a) (w 0x9ae2488c3a844f 0x1ee448f82ef14a5 0x1cc3d487a70802 0x2b141078acf03c6))) (q (q (w 0x70c113826b0e2e 0x89e4d58959120a 0x2102135cb39123d 0x26cc24880fd1e02) (w 0xc6c44d42ef91d2 0x1ee44f8846b039a 0x1ecc3d487a70db2 0x206c14389ab12b2)) (q (w 0x24141138549053a 0x12444cc82ef0046 0x23a403589371366 0x26342de803d0b7e) (w 0x393448f403d92de 0x247c1ad89c080d7 0x326c083811914da 0x1ee44e689f114a6)))) (q (q (q (w 0xefc1e187a90f4e 0x1ec5528d3d0a92 0x26ac4ac80fd1082 0x26cc24888e91332) (w 0xf7409241cd931a 0x1c9450a815902b6 0x49625e866d09fe 0x25640928db91115)) (q (w 0x27c44e6813f1356 0x1f644fd8a5308d6 0x1eac3d687b90ee6 0x26ac4ac87a90f4e) (w 0x496248854905da 0x1dd43de87af1481 0x297c39787350e6e 0x49448f8159858e))) (q (q (w 0x26cc4c680f710ce 0x7344cc89050046 0x4964b788e90b7a 0x190c0adc6d914bd) (w 0x7362a48ac10f66 0xd8402183291bdd 0xe3c1078ac50722 0x1d7453a87170386)) (q (w 0x89e4f08a5e8087 0x27c43d986d9070a 0x1b640e182e50f4e 0x15243d980430f66) (w 0x2bec3368c8285df 0x27c453a828f063f 0x1ecc3d3875d0086 0xb6c07b8022870b))))))) (q (q (q (q (q (q (w 0x37dc1648ad68913 0x134225fc28f191a 0x1d543cb87eb07fe 0x1c7c25f83910086) (w 0x219c1958c470c92 0x121424583850912 0x26ac4ac82ed05de 0x25bc4cc81c30c2e)) (q (w 0xbbe47485bd00d6 0x1d744f88a75063d 0x1e9c1df83db063f 0x15245528aa70f66) (w 0x1ecc18f87a6870b 0xffe2b9838a863f 0xa24725448994ea 0x24cc6888549188e))) (q (q (w 0x27c438887af041e 0x12fe3a987570eb6 0x311c38f8df70911 0xe14242848b063e) (w 0x17da1c2cdb3063f 0x12fc4e689f1038a 0x122603d87530eb6 0x100c0868385870a)) (q (w 0x219c07e884100f6 0x25bc4d589590202 0xbbc48288e91332 0xf409286171c4e) (w 0x27a464a403d931a 0x24641c2884e824b 0x1ec0868119122a 0x2f242de42ef800a)))) (q (q (q (w 0x83a1c2c03d0d3e 0xa6c60d8e410ad6 0x1f643ba87130922 0xe4450f8886897f) (w 0x16442644d18656 0x2174195835e8ad7 0x20c4595890e8ae7 0x1ec17784028bef)) (q (w 0x20ec02c881c85df 0x1926418883f106e 0x245448c8059109d 0x1414d85f71656) (w 0x1a4e03d84028bef 0x19242fb82ef12d9 0x46439d42ef800a 0x29b474745f786ce))) (q (q (w 0x1ef63e088070e77 0x203e2de80fd04e5 0x1ec4c5829b0bed 0x3574598482191ba) (w 0x1ec410891305a6 0xa6c4078023106a 0x16f44b188dd1316 0x1a4c3d8480f870a)) (q (w 0x2e640788d2b0f0a 0xbfc08381f9068a 0xb4c180813b1c72 0xd9c46846938046) (w 0xd6c34982ef1043 0x46420146938b7a 0x209244dc2ef11a2 0x290a45ec0050c92))))) (q (q (q (q (w 0x1c458988d10352 0x6a645e889b00f6 0x6a60d482ef11b1 0x1ebc59086cb1891) (w 0x19c3a9875b139a 0xa6c598838f00de 0x236442b883112da 0x1922177c9691276)) (q (w 0x122418f46498076 0x25544d3899710ca 0x100c14d828f021a 0xc7e324807b1662) (w 0xe2c590828d1be1 0x1e9c3ae89cd071e 0x152403480710f66 0x212c4128491199a))) (q (q (w 0xc7c47188d511ce 0x1a4c0d482d305de 0x6a62de80230202 0x1afa177cced1111) (w 0x211218fc32b0fd6 0x70c5bc8059039a 0x15cc248813f0076 0x73619582ee80b3)) (q (w 0x16602c82ef90ca 0x23ec47f856b1205 0x4fc01d80f700b2 0xcac676886e80b3) (w 0x122607b884a8807 0x3f402c88cf0806 0x1661c2880f0352 0xdb46fc83570f79)))) (q (q (q (w 0x25a409f803b10f6 0x25b414d89650386 0x3f402c88d911ea 0x1661c2880f0352) (w 0x41c18082c514bd 0x27342358897121a 0x1ea43d386d90f72 0x248c24885490f66)) (q (w 0x89a0d4c9091262 0x1ecc3d386d913e2 0x12440d4835b0a92 0x3dc428415982b2) (w 0x24d449681590353 0x249c46980fd11de 0x56602c803d0d46 0x4641ad89c11211))) (q (q (w 0x326c5298a6d020e 0xf0c3dc89cd13e2 0x2a943d487a7077e 0x20ac03d85491a7a) (w 0x24d424881590046 0x249c491892d1262 0xf42de86a311a6 0x56601e865f00b2)) (q (w 0x69c0ac87691255 0xf62de803d00b2 0x133c62840599a0e 0x150c4824159807a) (w 0x28d449b819b01fa 0x1c62113c8e90a6e 0x23a449b888b15de 0x1644b782271082)))))) (q (q (q (q (q (w 0x8c70b8159007a 0x14842de8159044e 0x56602c896f007a 0x210449b85f7123d) (w 0x7e41a28ba8844f 0xd6c4e082ff1a6e 0xd5e16988c91662 0x1b9c4e689f10e8d)) (q (w 0x210449b81070292 0x1d6c52b8b82870b 0xa6c37686ef0e26 0xb4c1c2888b0e32) (w 0x25bc420807b044e 0x1a944d989370536 0x1640ac86a911d2 0x3f42de8023007a))) (q (q (w 0x16f401e853f04e6 0x19bc1b78698807b 0x269c2488dc882b3 0xdbe1968adc844f) (w 0x1dea1c2cbc71325 0x150e18082d901f6 0x15ae28380f710c1 0x54c0738db10ef5)) (q (w 0xce44308e4f178a 0x4bc2e485c319de 0x25a42dc88e28ae7 0x269c61b82270536) (w 0x17de3af83048b7b 0x2212324c5c50d35 0x1f4c4f8864906da 0x261c33089310b7a)))) (q (q (q (w 0x16f6683876919e6 0xc0432b8d810a85 0x13045df4543825e 0xbec0978661133a) (w 0x15ac4c342fb8a86 0x275c62f867d0ae6 0xb4c47f85f70ffe 0x16f44d782fb0606)) (q (w 0x4bc2e285c90b86 0x2ffa17dc9191356 0xcb447f45438c16 0x26aa2b5c31b1732) (w 0xdb41b745739a0e 0x3b4112877a86df 0x15ac47f886105a6 0x275c0d78cef0666))) (q (q (w 0x201c3ff88e30eba 0xdb45f6869b0536 0x1aac35789a71262 0x197c2e285c90b86) (w 0x22144d58573135e 0x32c2076c91912f2 0x1dec0838d4d09f6 0x13045ce8d4309c2)) (q (w 0x2672112c8e300f6 0x26ac11286610b46 0xed41fa899c844b 0x13046a684cd01de) (w 0x277428384fb10c2 0x15ae2e488bf0b86 0x12442a48b15044d 0x26bc4ce81a7134e))))) (q (q (q (q (w 0x25a411289690ad6 0xfa44ce42259356 0x275c5b48d4c8ad7 0x330c3bd8c8b0ffe) (w 0x15ac5ce85c90b86 0x11bc3ce45738982 0x361c1e78c3d0022 0x130466184dd0ef6)) (q (w 0x15ac5ce8573135e 0x20ec0768987044a 0x3b648c897905f6 0x2652112c5a10b11) (w 0x1aac4da42fb83ca 0x186c677456b931e 0x1b644f887f90d2e 0xb1c16f8f0d0e5e))) (q (q (w 0x380426645738cce 0x172614d84d08b7b 0x7f22fbc5071509 0x7f62c5858900c2) (w 0x10bc21a87e30971 0x12bc69c8f028c37 0x130c28a86710c36 0x13e418981648c37)) (q (w 0x1a3428a86710986 0x59628a855b0ce2 0x5ce172824702e5 0x91e0db81b90cb1) (w 0x17cc189c34f0d21 0x596299816489f3 0x341c4bf46498d52 0x222a324c6490d27)))) (q (q (q (w 0x250c48246bf9a0e 0xc6c35f872719b2 0x1454527853f0d1a 0x19240ce86a90ce2) (w 0x2414675888a8d7f 0x1a3418d8a4f0cbe 0x19c428a86a90c92 0x2d45fe4649827e)) (q (w 0x157c46488410c36 0x1a341a786bf0cbe 0x192433885150d52 0x210429b8036816b) (w 0x341c46440378d52 0x2f442bb8cd68a2b 0x14843548c870696 0x15de23a8dd48a6f))) (q (q (w 0x14dc30dc0231345 0x341c30d45379a0e 0x19cc48583a08c37 0x364470b834b1196) (w 0x1aa429085370c36 0x2bc417f45158a2a 0x39741d08ce30582 0xb4c1a586a903b2)) (q (w 0x19e473088c3190e 0x7642908e1683b3 0x2f4464f8b7c83b3 0x8ac1a781ff1bf6) (w 0x1aa40988e230606 0xb0616c8013001a 0x25f40f188af1059 0x504709820b020e))))))))) (q (q (q (q (q (q (q (q (w 0x1d43c486e90e1e 0x25d46a485210417 0x23dc41988db102a 0x76428a86a90582) (w 0x37f408242c19186 0x25d46a4820a8a6f 0x23dc41988db102a 0xb0429087cb0a6e)) (q (w 0x76428a86a91186 0x11440d584388417 0x14dc2908351032e 0x1aa400c88ad1bf6) (w 0x14540ec820b0583 0x14d4104420b816a 0x25fc2608dfd1982 0x1aa405a8d070c37))) (q (q (w 0x76628a81d90416 0x2d43548de70c35 0x82e68381d90a2a 0x2ba30dc5150d25) (w 0x39841a58c8508a2 0x6a057c6a90cf2 0xc0429a839308a2 0x14dc16c81310992)) (q (w 0x2bc16087511466 0x1aa4105861b1bf6 0x2be0ec8515016a 0x297a0ecc4770c71) (w 0x3840b4420b95ce 0x14d468240e18306 0xed46558e1a82d3 0x6c00884991c8e)))) (q (q (q (w 0x6ac4a642c1802e 0x1aa46d68bb50a42 0x2d6057819d016a 0x2bc683813f006d) (w 0xed46fd4037816a 0x2fd400b801b0872 0x365425c40af8956 0x6ac29980af146a)) (q (w 0x1aa42908dd10ab6 0x14d46b240b5833a 0x5945da8ae48933 0x1aa40ce80b502d2) (w 0x5a66148688816b 0x1602264c07b195d 0xed228ac3cd0b62 0x361229bc1330262))) (q (q (w 0x67c06b461b8672 0x1afe28f84cc8c93 0xcdc1b4474783ce 0x126405787e686d3) (w 0xd9c3338900815f 0x1d7e1958cec8ea3 0x33b23bdc5950af9 0x37c09b479d865a)) (q (w 0x270c39f8c5c8f7b 0x1f8e1638b708f97 0x16323f3c04911b5 0x35623f5c1b50372) (w 0x6d42c8480f8b4e 0x8b41ac483b8372 0x6de11c81b3036e 0x226445a85951d0d))))) (q (q (q (q (w 0x6e40d9822d0cf2 0x3584403422d918a 0x199c1b382c719b6 0x285c3d04359865a) (w 0x225e00a800f0032 0x166c2d1822d0f01 0x5400780191172 0x226c0db88949137)) (q (w 0x643c386790cc2 0x1e920dbc015001e 0x540078019178e 0x134407b88489137) (w 0x22e42d187810536 0x1984462889b0f06 0x3f43e682c719e6 0x225c00c800f002a))) (q (q (w 0x21267598b9089a3 0x2332457c233036a 0x643c381b709a2 0x38e20dbc015001e) (w 0x3c00c87a106fe 0x134611c8233002a 0x162c79783591199 0x6d40dc88c90b36)) (q (w 0x162c30583f71172 0x22e42cd84d10b1a 0x6dc3c381b9036a 0x5446480fd0f9a) (w 0xe221acc019001e 0x168c53444d1865a 0x6e40da80151cd2 0x6d42d08ee0917b)))) (q (q (q (w 0x2e42461c2330372 0x164465c5951cd6 0x1e0411688cd1186 0x1f341ac88b9117a) (w 0x23240db88ad01fa 0x208c11981b9036a 0x5400780190f0e 0x8b62f58d20836f)) (q (w 0x6e40da8015108d 0x211e1b6886c86b3 0x15ea436c29b0ea1 0x1382461c1b90366) (w 0x13040978da51a1a 0x24ce1b28ad8921b 0x6e40d985a9152d 0x264e3998a8a929b))) (q (q (w 0x265644a834b1679 0xe3a50bce8d1b95 0x287e14d8b071b3e 0x5400c800f12b5) (w 0xf6450f87809467 0x642c585910b46 0x6e40da8015001e 0x1a6a50fc383036e)) (q (w 0x27c43d28a1f0c02 0x3c00c85490f4e 0x287e4648491002a 0x6e467285ff0fd5) (w 0x10c61d47eb8466 0xa6c02487cd06ce 0x168c2ca87810f06 0x3c00c86170fd6)))))) (q (q (q (q (q (w 0xe0c0db88bf002a 0x28cc24884cf1172 0x1bb40a54043943e 0x287e03d87eb897e) (w 0x39a42ca87810f06 0x6445c804306b2 0x6e40da8015001e 0x28cc1c181b707fa)) (q (w 0xf6458387808087 0x22e42c5883b0b46 0x27c43b9869b0c02 0x1ec42a487a70f56) (w 0x12440dc81b5112e 0x1e844648e3906b6 0x20ee00c8015001e 0x22b445c85e71485))) (q (q (w 0x1e8401a81071076 0x6d400a800f0032 0x21dc2c8483b8922 0x21de24881b9036a) (w 0x1f543bf88b90bae 0x1ee425e83d907b6 0x370426984d712ae 0x38222ebc8bf1146)) (q (w 0x39a44644897939a 0x6e40da8015007a 0x1f5443b48a3899e 0x23342ea856d0f72) (w 0xf641e188b91146 0x134c26b85d70c8a 0x135e1fe8569112e 0x6430b88af0f49)))) (q (q (q (w 0x135c45a8015001e 0x54007801912b6 0x1874457805889af 0xce446b40599192) (w 0x3dc3e6801d0adb 0x54007878101fa 0x22bc45e87830032 0x133c00a800f0032)) (q (w 0x22e402c88cd1046 0x227441d84d70232 0x256c30b83fd0086 0x16600a800f0032) (w 0x1e92150c6cf0541 0x226c46444d78b2a 0x10bc27989508baf 0x1da42608247017e))) (q (q (w 0x1643cd88c90bae 0x8e400a800f0032 0x10e021889d07fa 0xeaa02cc4fd0599) (w 0x191c51040bf86b6 0x72e0e58a5d0f72 0x1e92123c6611465 0x28cc02188a90b42)) (q (w 0x91c00a800f0032 0x91e4ca889c8087 0x22c2166c29b1945 0x3b82279c0431716) (w 0x8cc0dc81b50c2e 0x1e1c19984688baf 0x240400a800f0032 0x226444a88470cce))))) (q (q (q (q (w 0x6427987870536 0x2332279c015001e 0x168c3c084f31a0e 0x22c446587830bae) (w 0x6d40dc82330086 0x5400780190c2e 0x8ce29a8d768087 0x3c00c80430f49)) (q (w 0x144c2ad4043802a 0xa7c1c844f38a66 0x3c021895a8baf 0x1e92021c0150032) (w 0x137230ec1e30b22 0x191e02183b9076e 0x8942c88deb0f09 0x1d5c3d286010e22))) (q (q (w 0xeec14d838f17da 0x1082112c043076e 0x8943c087a50b46 0x896021887906da) (w 0x2fb436d86010c39 0x1d4c02183b70776 0x1e8414d8367071e 0x168c2c44421844a)) (q (w 0xeec34d86010f4a 0x337a30ec043076e 0x187440084e1020e 0x1e841b384210f02) (w 0x10c1dc83b7044a 0x3d4729422592b6 0x1e2c19683330f9a 0x1f1c3a9838b1a0e)))) (q (q (q (w 0x10c2168433086e 0x4bc29c87a11122 0xee41db84e1020e 0x10cc21682251b7a) (w 0x3d63238043086e 0x3d41b68a7709c1 0xedc21b82251b7a 0x10c1dc842d0866)) (q (w 0x9f430940f5899e 0x3382112c58d0b12 0x304c1dc865f0d5e 0xedc216843701ea) (w 0x3d64ad80430866 0x2aba210c5a11595 0x148c266461d8b5a 0x38d431f820a8c8f))) (q (q (w 0x17540e1873916ce 0x19e430e87830417 0x13ec21683bb0c2e 0x10c1da83b9099a) (w 0x1a16342865e8d9f 0x304a36dc3bb058a 0x10cc21685c90ed2 0x38fa3c2c043086e)) (q (w 0x1b6c3c28aa90b5a 0x1b3c3c5852d003a 0xee41da83bb099a 0x10b4219820105b6) (w 0x3b944ad8043086e 0x10c2168433086e 0x10c1dc89ee8d9f 0x106404c84ba8db7))))))) (q (q (q (q (q (q (w 0x16e44ad47858826 0xed430b87850f0f 0x10cc21b8ee5076e 0x1b3c3c08043085a) (w 0x26c3c384189077 0xed441d8523020a 0x1e0416d8ee5076e 0x10b421986db0d9e)) (q (w 0x1332367c043086e 0x283c20987850aa6 0xee41db83b50c2e 0x10cc21b8ee50b72) (w 0x11a236dc043085a 0x1b6c4ad44698a0e 0xbb421087a48db7 0x3b9444886db076e))) (q (q (w 0x10c2168433086e 0x187418a44218776 0x196436d8617076a 0x3b9436787cd05a6) (w 0xee42168433086e 0x10843d083bb0086 0x10b421984371122 0x1a12210c6790086)) (q (w 0x26fc739461d85a6 0x1ec46e6861d0f42 0x133407e89cf09f6 0xeec210878b1122) (w 0x3d465b83b9076a 0x10c2168433086e 0x1e92210c6cf0f9a 0xc5432c461d9b3a)))) (q (q (q (w 0x31b218ac2d3178e 0x1654374878313ae 0xc543d08acb152a 0x273c27d878b0f4a) (w 0x1e041db83bb099a 0xee407e87b10c3a 0x3d465b8421076a 0x10c21b842d0866)) (q (w 0x11a623488e4862b 0x1a1601e85950449 0x185c34284690f15 0x1ec1fe83b70776) (w 0x3f43d8861d0f02 0x373407a8cb70842 0x10dc2168433062a 0x2aa218ac7a50086))) (q (q (w 0x11a62e985d51a4e 0x235c55484d7155d 0x273c00e878b0672 0xed41dd86170c8e) (w 0x10dc21684330772 0x1e0418a87cd0086 0x2a844ed401d8c3a 0xf43c5866708d2)) (q (w 0x185c3d282250b2a 0xee41db83b50776 0x3d465b861d07fa 0x10cc00e8dcd0922) (w 0x10840218437085a 0x3d66388a44803b 0x16fa00ec01d12b5 0x8962c8858903ea))))) (q (q (q (q (w 0x35e218ac5351af1 0xbc20b44218a66 0x15e412c844d03ba 0x180c2e84417955e) (w 0x1ac425a8de488d3 0x49c095879a89af 0x1a165008c348c3b 0x2d72367c3330d06)) (q (w 0x2d1c14b46db8386 0x2be410742978216 0x1e0e1ed89ca841f 0x150a3c2c07b11e5) (w 0x96430a478787de 0x2d0a30ac22b049a 0x1ab4692479b858e 0x4647698ab48f63))) (q (q (w 0x211e2f685789077 0x285a43bc2a90681 0xa6c26848798536 0x1fbe24287ee89a3) (w 0x225671182d70475 0x225e23b847b09c5 0x12e034804b0291 0x2d6244dcedd1595)) (q (w 0x4244ec07b15f2 0x2e5a451c52b0a36 0x147c75248a987de 0x22be19c82e4915b) (w 0x368a458c32505f5 0x15943bd48b58a66 0xe407183b68ef7 0x22fe1638ad8917b)))) (q (q (q (w 0xe2c3a989f11ae5 0x3c2a465c33306ce 0xa6c37c80f70fe2 0x341c1b68d9d11d6) (w 0x341c32f856b134a 0x14fc32f89ff111a 0x28244d246f99a0e 0x24065e389a491e7)) (q (w 0x22fa4f7c9ff0cbd 0x2f244d24a0f86ce 0x2692519c9b50ad6 0x2d1445a4a419b3a) (w 0x294626385131a9a 0x294e21584350a61 0x4252bcd191415 0x28ba534ccab07c6))) (q (q (w 0x2f1c47e4a778a0e 0x30e14180c2950b 0x2d9a1c0c30f0701 0x2a8633389c513e6) (w 0x2b7255ac2991819 0x4a43e64ac1983a 0x27a42a34ad7825a 0x282447e4ae586ea)) (q (w 0x367447e4ae791ea 0x2bbc542803c95df 0x2a164838ae707fa 0x2a9a578c4910759) (w 0x124457cc7851822 0x1304573807b1206 0x2a1447b8aef119e 0x2c4e005810495f7)))))) (q (q (q (q (q (w 0x2bee4838cf315f5 0x3534476836d0249 0x41c56b812f10e2 0x1304483876911de) (w 0x2a1447b8afb104e 0x1f341fa88fc824b 0x35a449f8d4d01d6 0x209c260812509c2)) (q (w 0x2a1447b890715f6 0x23ea092c9071286 0x275c4f88b671aa6 0x2b6c3e6c7a90f4e) (w 0x102a476c1250cce 0x326c47d83c300e2 0x27c423587731aa6 0x23c43d387ab139a))) (q (q (w 0x140c248866711fe 0x23c609288ed09fa 0x1f3247dc3f51a85 0x2f223e6c1250cce) (w 0x2b9c48248ff8d5a 0x29dc3e68546920f 0x124467e8827024a 0x21323e6c905120e)) (q (w 0x23c42a4484d81ee 0x23b4283884d104e 0x23f42d088f50922 0x4943e688f70cc2) (w 0x2d7c48147cd920a 0x24123e6c9050f9a 0x1f363e688cf15de 0x18a22e6c5cd1385)))) (q (q (q (w 0x21dc5db42938526 0x2e2c47c48279766 0x338a3e6c9050f9a 0x1962426c2ab17fa) (w 0x37c07184df09ea 0x13d62b284df8982 0x21de0f385ed1c79 0x30a30cc6190a95)) (q (w 0x1a457640c388fe 0xd9c34b48ed80e2 0x10d42998d6291e3 0x23de092890491eb) (w 0x213247cc36d0d35 0x29a4209484d8d4e 0x327a483cd87079a 0x244537493f820e))) (q (q (w 0x29be2158db69287 0xf823c3c5930f0d 0x116202840b008a 0x2b21f0c4850a81) (w 0xdd41d6440584b6 0x2a161fa84e094ef 0x2b5e16c81310605 0x26b2416c6a71059)) (q (w 0xf5a4d6c2bf0d62 0x35342668ae794de 0x2a3406f83b695f7 0xde258acd771afa) (w 0x9bc7168a450662 0x1d3c33386990ba2 0x1ac4456474f8e3e 0x2c4e0098b129663))))) (q (q (q (q (w 0x2cf62608d4d1629 0x2b6a5a1c4850a91 0x6340564b5993b2 0x324a0c6c0d301ae) (w 0x184a5b4c7b913ae 0x14dc64f4b718502 0x93c5334b79879e 0x941e2424f861e)) (q (w 0x4240878a72804b 0x4240878aec861f 0x1444211850c878b 0x14361f68e208847) (w 0x7e41c68281060d 0x23144a68358871b 0x211c00b45118086 0xc5c32c84c303ce))) (q (q (w 0x161c1fb805f060e 0x32d42f7823b05a6 0xc1e30585110aca 0xc5e0fd81db12b5) (w 0x161e2be8b4f0769 0x161c315865d062d 0x3c4183858d03f6 0x325c2bc85110aca)) (q (w 0xc1c2c681fb0b0e 0xc1e28880f10aca 0x7ec1db81db0b0d 0x3c42b2858b0b12) (w 0x743cc43178a22 0x1e662c381db0cb3 0x163402f838d0bfd 0xb4c2b2879903f6)))) (q (q (q (w 0xe3618b851101e2 0x1446315865d12b5 0x14341e883cd0af2 0x159418b838d060e) (w 0x14442c4430781e2 0x76c64b83b70af2 0x159407885870f32 0x18ac32e88c883b7)) (q (w 0x10c46288c30b16 0x76e2b281db036a 0x76c18bc3f51c41 0x23120edc565060e) (w 0x3a9c74e43078086 0x25ba1c6c2d301f2 0x165c42088e915c2 0xe341ec85990b2a))) (q (q (w 0x76c2c983070b0a 0xe360ed859512fe 0xc1c1c683f51491 0x2dc21c6c1db0b26) (w 0x2c4458443d188f6 0x1ec1ab450d9cba 0x26cc14d859712de 0x16542cc88e90b26)) (q (w 0x299434b435783b6 0xa6c1ab89b70cce 0x143449b88e91366 0xc1c2cc835b0502) (w 0x7ec2c886010b26 0x76c2ca838d0aca 0x21040fd82d305fe 0x2f8a140c1db0b2a)))))))) (q (q (q (q (q (q (w 0xb4c14083578256 0xe3608186588503 0x3c40ed85930502 0x4bc64c883e83b7) (w 0x14460998be28503 0x15e22c2cb531545 0x146c589458783ce 0x10ca2ffc4c3099a)) (q (w 0x3862423c0eb01f6 0xa645bb4a6581e2 0x99c2208a4494cf 0x31f41c8838b0d06) (w 0x67c24c444198f6 0xc4e2fc831294e7 0x17e66cd8e0d15d9 0x15ea570c6ab1a69))) (q (q (w 0x6e40d985eb0b52 0x1ff2021c043118a 0x31e42a2854909fa 0xe24121867e8373) (w 0x9bc2e843318662 0x147c448457b9386 0x253418347fd8a26 0x1876097861c918b)) (q (w 0x299245ec1b31179 0x1a84297494d81fa 0x26a64d48c848a5f 0x2fea0f5c5b103d5) (w 0x164c2a141b38366 0x108626384208a87 0x8c2263c37d0a19 0x6d461542318d4e)))) (q (q (q (w 0xc462e28310836b 0x373a286c6a70dfd 0x10e416041eb83d6 0x10e61ed87ee8583) (w 0xd7237fcdbb12ad 0x10fc186435d9b76 0x1fbe52e87fa861b 0x1d3a3fdcdbb1b81)) (q (w 0x171c39d474f9916 0x110663484408b8f 0x19d41a08163167d 0xd06008865882c7) (w 0xedc1dc80c50f41 0x301451581ae818b 0x1cee72e82fe8ceb 0x28623d0c33905bd))) (q (q (w 0x2f424abc5650b2e 0x331c4784a198d4a 0x23b438e4a6586ce 0x290652088ea91db) (w 0x2232584c29f1575 0x210c520807b18fe 0x31dc4214b3f8df2 0x23d45e74b4f8df2)) (q (w 0x2f244568baf0cee 0x2d4e29f856b136a 0x1f1c3a98aa31119 0x26045a98b4f0536) (w 0x29044798971167e 0x15442aa8b3c969f 0x2cfc4c0865f0aab 0x25c259fcb4f119a))))) (q (q (q (q (w 0x2f3a59fcb3f11e6 0x27ba35fc1e70d7e 0x223259fc53f167e 0x1bdc4214b4f8b0a) (w 0x1bde520829b0df2 0x1e2c5f18107169d 0x3c433081030b76 0xa6c37b812505a6)) (q (w 0x25c403d82010c2e 0x266c37c88431482 0x14fc59f892113de 0x269237bc53f1466) (w 0x2cfc49086f703b6 0x223408985849467 0x25c437c884300f6 0x290429f89ef0536))) (q (q (w 0x14d42998bce8b0b 0x148c3238b3d07a6 0x1afa466c4c1119a 0x29440a081071ad2) (w 0x2a8c3ab86eb119a 0x16144c084c1111a 0x210c4b8807b1466 0x1bdc4f7829b0df2)) (q (w 0x34922c2ca410a7e 0x1bdc2c289b50ad6 0x44c446456b8a7e 0x15ae479856a8b0b) (w 0x1afe26185131a71 0x1b9c37887b30379 0x1be62e0888c8def 0x23361e58e570af1)))) (q (q (q (w 0x23ce4c7856b136d 0x215a4f7c2d30605 0x27c42e34a33993e 0x29063d487a70f72) (w 0x52a528c07b15e5 0x172a579c1451b26 0x21c222dc25f08b6 0x66404b4871981a)) (q (w 0x23dc14d8870812f 0x10f61f6843c90e3 0x52c57987650049 0x21c43e688ee804b) (w 0x175402c8c208ecb 0x2bbc3b288ce80b3 0x1d945c689028ecb 0x1aac32f476591fa))) (q (q (w 0x21c6049841c8d57 0x6f2467c45501a1 0x6f63a9875b0f5e 0x286a477c3330bed) (w 0x2cda47bc3330a0e 0x19e447e890398ea 0x4963b287cd024a 0x2a9a3b2ca030a89)) (q (w 0x2aba3e6c48507b6 0x152a47ec57908ae 0x110628383330882 0x2f72149c5dd0525) (w 0x28c47324a0384be 0x90c1504a1b948a 0x2412121c6210c4e 0x113c0564125824a)))))) (q (q (q (q (q (w 0x8ac1548c1501ae 0x21345d28b288553 0x2952227c2bb0696 0x199c54d4627947e) (w 0x29565888124920b 0x92a4aec4af12b9 0x37fc0df82910146 0x492051c7b90bc6)) (q (w 0x3c465041bf8696 0x92c0fd89a48497 0x1ec16781428523 0xa444d28a0912e2) (w 0x210c47589b70b0a 0x92a148c92101fa 0x92a167c9810266 0x130416783031b02))) (q (q (w 0x248416982911302 0x108418a80168497 0x15942c985ee8523 0xc5637c8980859f) (w 0x1222c2c6f90495 0x2cfc4c785851202 0x23ac421824b136e 0x27ac4e9424b81fa)) (q (w 0x2a1432c45859a9e 0x17be07586588bc7 0x4b454246f99bfa 0x25b447f89669203) (w 0x340450489a09537 0x3a432c4a9b9536 0x141c55f813a95df 0x40408188650cb2)))) (q (q (q (w 0x113c1d44abf8cce 0x17044444b298696 0x1abc6b64b3f92fa 0x2d4e0778658969f) (w 0xfc44324b9781fe 0x8de3338236973b 0x35d25d2c7390cf9 0x2ea643d86df8dbe)) (q (w 0x20243d081111da5 0x65c0cf885710f6 0x19046974809858e 0x2e2c4c54bb19a26) (w 0x264e4c988ae9767 0x104a5e7ca9b1365 0x40c0924bdd87ce 0x4cc098865897eb))) (q (q (w 0x115e22b85ca97f7 0x492119c3e30465 0x1441824be197c2 0xafc3244bff80a6) (w 0x304608081248c93 0x1a9c4d4834b0c4d 0x189e07e88428697 0x26a636a874b06f1)) (q (w 0x1dea309c6ad0c25 0x7742ca85651d0a 0xfd444d8a848ef7 0x12443e18c1a982b) (w 0x16542b28ce50c02 0x29d470e88a48f87 0x30763ce881e914b 0x30862ca85650679))))) (q (q (q (q (w 0x1f0e3ba87d90f85 0x30ae01186a112e5 0x263a61dcc0d103d 0x1dc460d4c518ad6) (w 0x72e03883c30396 0x2b7257dcafb1679 0x21cc603836d0cce 0x24542ea86790202)) (q (w 0x301e5b78a4490e7 0x317e07f80ef0039 0x157a634cb210bf1 0x19a44ee44ab8956) (w 0x31de3af81248cd3 0x4b409480fb0189 0x3ac0624c7b860e 0x3162608a8501f6))) (q (q (w 0x150263dc30718f6 0x141c63ecc190f52 0x28ec07b81c3109e 0x244401e89210baa) (w 0x23445e3891518f6 0x247448984911b3a 0x2a9251dca09121e 0x251c0924c7b80f6)) (q (w 0xf0c64d81010f1e 0x13f4281884f18f6 0x199c69e89db0a0e 0x1401e89210baa) (w 0x1ec24889151232 0x218a427c90f11a2 0x13ec57d48638cce 0x243c48a830710c6)))) (q (q (q (w 0x20a442789110982 0x247450489131476 0x2422427cbc71b3a 0x213c49086a30fd6) (w 0x24745e389150cbe 0x20a46ce88d100f6 0x244c504890f1476 0xc9c1458a448fd7)) (q (w 0x2c5c1df83db0676 0x2c2c58c8d1d0cd2 0x175403d84910a0e 0x1e9c4e68c9a8cd3) (w 0x1244553854907b6 0x288c2e8484f80f6 0x226443981249227 0x247432f86af1212))) (q (w 0x341c4908d9d11a2 0x1fae5e389150fd6 0x209414d80fd1875 0x2e2c07e882b01fa) (w 0xce40d448739b3a 0x234c41588d711a3 0x484c65f0d5e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6247244631740855199448113017634822),(2,1491011),(3,436889300727111688),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496881),(17,1139537711398584407),(18,693272718940618968442662625305),(21,15200423381303346397189),(24,8560320698771720708229),(25,8154397717272777048200),(26,12282257558),(27,139103321989303),(29,548888),(30,1139536063473451095),(33,139103590490275),(34,99143944872889204607623236),(35,1288063580369010695),(36,8412530502476195242009),(37,1261048030455603207),(44,8276163990502839726534314276036674),(53,16644489303),(62,3210012722241009295368),(75,905329638242435217),(81,1032479775422553786822154231825),(82,5760867886269935744369493029289988),(84,62871706577752443885592712),(87,77380587521267341569818769),(90,1139534415212847257),(93,1117002668414541833),(94,1080985420429500528),(95,1441256892508151861),(97,16040190086),(98,8523364125044408238134),(101,12819284141),(112,66498963705999737239085196),(114,9335065917328211648672),(118,7181353014),(121,136349979189382),(122,4259943248836475756883808318666123194986348588),(142,8523413689382341042342),(145,14967029965),(146,1474612),(156,117659959230615),(157,104465887043719),(172,25636069431),(173,1950114167545806889),(175,70427862038360383542329497),(176,1270082716897075218),(177,66195809909387146512580765),(178,1153060607929049303),(179,1855538575371026473),(180,77380587570808036982833302),(185,93097766131205431198195738),(186,3579082725447782580236),(189,5838675987),(192,1035950524204638342),(196,123160269398222),(198,4219246330294658315468693994274948),(211,139104932995303),(212,105563384447004),(213,1153045214430617760),(214,4501500984032693231654),(215,175926223011871),(216,14906410425567597305909),(217,9445872497403442348197),(218,9445872482559699771552),(219,12886237208),(220,7139717697535322551235190590914604),(222,176478126530639),(223,139101174472756),(228,11363649248705133297709),(229,279807093602304729303834894341),(230,1080925487582584861),(236,77380144848943670346965168),(237,127008962437301),(238,810742502202318980),(239,1026915284316102788),(240,1026919682631049348),(243,125908712800453),(244,32038674249289998237229062),(245,76473118411317472434397337),(254,71939646596776408078729384),(255,1035923583082487942),(257,1072075721353374567144484126761),(258,131957436063921),(259,1396151622304178198),(260,633901773121827541579378098328),(261,4612194980716792422441),(263,1771072098453726347272),(273,169328817692725),(274,5030631864864080937448332884230327),(275,1657456611449118793),(276,307041168638452088749129302044),(278,1139543212379906212),(279,30527332525343722908598280),(280,76473450452703651844030626),(281,123709488226505),(282,11437274089915827871769),(283,68726725001276),(285,102266259734690),(287,1441321209911746605),(289,61146779990770190921103793021832724496),(291,139099160182836),(292,13577312588992682000429),(293,138550613180540),(295,105016045478050),(297,77380587498732848208527522),(309,124830741505233141583503385),(312,3726481021160122425366),(313,1139537711398125655),(315,8560329707621518287023),(317,7084252354570109820981),(320,693318965481914025141552619561),(328,1013428127752880263),(329,13577366650331427348521),(331,29233155004771096251301176074476658078233057746950),(336,262462633281657466569179332624),(340,3914977999496187675971710406951044),(345,869296994543485073),(346,270245117116489736),(347,30527775260712291088408584),(352,68010121102126211715899504),(353,1080969476504428688),(358,4169256917176542240776),(359,1085494519158710445),(360,14646976032994075500562),(368,633901773564576422044139577501),(375,1080949679992610869),(379,68725987049534),(381,2150098843603716459575852614696964),(387,1966243),(390,307041169708493862060008423452),(391,2150098845719631791801134525636612),(392,4132570614954423861292),(393,9445872497405053116589),(394,138552827412535),(395,8560329705974398378119),(396,1153060609606557853),(399,30527885995226527219130397),(408,114859759342613973703311405),(414,127558718603397),(415,4848070369274782622717381442863238),(416,8855419053362740609158),(418,1139514621721690274),(419,77380587593326032367927453),(421,9335137989766461972661),(422,238045945315336),(426,25636069407),(427,1040432131183157383),(428,1044962121505898659),(430,14648255073431599702020),(431,4169401049958750584873),(433,122113314206249757130022941),(436,11363757328498919055401),(439,4612235516959917514783),(448,105016045519022),(450,136904700682340),(451,26296534901074886576562205),(454,131953543233670),(466,124825723337736277412986884),(469,1441220604597878837),(470,60479649742910),(471,1153060608667033757),(472,2251609936497299083896645445173292),(473,26643038307),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(482,14647012049144898576388),(483,1459221259950268420),(488,131957436178623),(491,1026932878649892996),(495,1468216364308684806),(496,1585320401323024457),(504,68725986730013),(507,963883583378350214),(508,549710364806472495737670254724),(509,1035945575865442438),(511,122113314174702019548659741),(512,15238055567003514880087),(513,756640475083243549),(514,918838238302544004),(515,12101455965657785245703),(518,139104932995304),(523,343044507402265591544174252189366915236005),(528,123709756727431),(529,1567320846489067548),(531,69122147955574654133521713941648318500),(532,15053020595190753755202),(534,923326993851793540),(536,2693517401725944012825),(537,932334193106534532),(539,986377388634980484),(540,436896997912944662),(542,8560329696077853892743),(544,63145470000283397004500115044417675293),(546,59152937974807478921969944492704645156),(548,1044961022799651021),(551,9335137974922249642146),(552,1153060606586691772),(555,1135037413527888044),(556,995409880348672136),(557,138554371768461),(559,3984951636815310659625),(561,1720563081526566934),(562,47833654960135),(563,2951807853050911178760),(564,210015110438991),(565,1860048774350102601),(572,32039744282049511516610585),(580,92369244717084),(588,9445746393866841620625),(597,9445746396615486472337),(603,563003283896442909),(607,1052283189273656539128162230280),(611,8449478085502700003490),(612,1589810803387867158),(616,96718677764131257546350633),(618,8523265057398753345686),(619,1085491220019945617),(621,122608969900183),(623,124259512541331),(630,1040449725517078678),(631,15827855904980976943130),(633,1153045214363574432),(634,1040457422702567571),(635,122608030015634),(636,9445872508950931841197),(645,262472305979671133941301526556),(646,626470506366834265832541364386),(648,1040449723704950919),(650,1062975419631083684),(651,9445746396066401747101),(654,1139540462795194525),(658,1139547060267884750),(663,1139547610292166844),(667,7932987261437885997188),(669,1117003217700716560),(673,1085494519158923462),(682,1157548813722075297),(689,1139543210634780829),(691,15436906723),(693,138555177050236),(694,4612194980714175078429),(696,1040455223679312073),(697,37783101119885884734758965),(698,9445872504553489572028),(699,1004417080006090885),(701,25636610095),(703,122113314206249757130080309),(705,1076488417469587590),(706,3210026236890128506902),(707,8707908163813708087502),(718,9445818460256972906672),(734,70126147137333933349601433),(736,5838921759),(739,945893788581395292528247603231),(740,34155880939179279707873309),(741,1135037413527748780),(742,562997786338320406),(743,495443792129089561),(744,25636610158),(747,1441214007528095761),(751,65804249997893968256935446047940362281),(752,8523395679379461947524),(753,72544072541029182968316036),(754,277331515939669825596911108140),(755,15238051037014466945046),(756,1860034479222153238),(759,131951664087172),(763,37783101282034713646039069),(764,119996218165282677155110930),(765,1080994217999302828),(766,1135039063399170220),(767,986396082614501511),(772,1648379043718479918),(777,9482747981599390310574),(778,9445818460808271995045),(780,436899746758729750),(781,1387177408398270493),(782,824242854582845526),(783,732949361297173871266029944837),(785,1657386792527601711),(786,911213333594141958286417928200),(787,138550612819992),(792,9335137974922383736992),(803,123709152592029),(804,72846082603469412171366536),(805,1878068121400131634),(812,131951194325124),(820,170159960956095204863065969667191207075865),(821,1711436585125765173),(826,68723839303711),(827,136905372737737),(834,1715933584797696041),(841,139103322161238),(846,77380144848951916751347888),(853,16712081633),(862,127008962584740),(863,125909182669001),(864,1769950938648330244),(865,136353871896775),(866,9335097462319832473764),(867,15680038727219794739205),(868,1823994134176776196),(869,1842008532686258180),(870,69823804943402543954854023),(871,37783101313557161721536541),(872,1878069770264739893),(873,188570405363734),(874,1769972931565568044),(875,3514653),(876,3547445),(877,3726634145196720463891),(878,3318029),(879,562980193548099609),(880,153934379556881),(881,3481873),(882,13134568224770857803817),(885,3449113),(887,3514649),(888,3547417),(889,3219739),(891,154487893975119),(892,9335133488917089820806),(893,3547421),(894,3383583),(895,14648255073431599628292),(896,3547423),(897,67798376576657329583401236831404630082),(899,3252519),(900,633901772789227622173950418969),(901,2150158273491089243907087965470759),(904,3449129),(905,3481897),(906,1121523311009398808),(907,3547433),(908,84633957858852359148658713),(909,14794766178158820032578),(910,1783483730447679532),(911,14942340130748496445506),(912,1819512527466643500),(913,1842030525603495980),(914,15237560094622271291418),(915,139103321653272),(916,152458630924802334858062705820768063848457),(917,11252991316006586122306),(918,3252549),(920,270245118056013846),(921,3121461),(924,1715930838434488356),(925,7121267469051774681250),(927,3137817),(930,3547447),(931,8449622215535994978509),(932,16644251676),(935,7748189980808468422731089551212574),(936,37783101282017120587538480),(942,3547457),(943,35737684926493),(944,1139548711078707401),(945,3318087),(946,436899747228860438),(948,16980582593),(949,3318109),(950,139104865722574),(953,3449161),(954,3481929),(955,3514697),(957,5111783786803857670274693641601156),(958,277332120402534598015944507438),(959,14610298737421724516418),(960,756685010740740136),(961,3210089293329876566024),(962,3579028678404768735254),(963,1085494519158989007),(964,126039962567322489535766569),(965,1134987379439861884),(966,227054990114838),(968,3449175),(970,3514711),(972,594281345004146879235148103814),(973,26296830048980065459666969),(974,68723839246367),(975,307041169708493860410606764060),(976,1387177408264028189),(978,126453636186244),(983,3514721),(984,136905372770497),(986,1008886589873487968),(988,3416421),(989,3449189),(990,117657945956486),(991,2924825),(993,1052324297548271392827778867208),(994,14647012062339038109700),(995,227053513662486),(997,4612077865681910177800),(998,436896997912944648),(999,227065795158071),(1000,72845455382635813050351751),(1003,34156139337704901708029969),(1004,3481969),(1005,1040435979809554582),(1008,391848905400557590),(1009,3210012724991399206937),(1010,4422080338314117699579800034803847),(1011,68916667739741308687400985),(1012,13135468948546837192745),(1013,1121528264114225206),(1015,1878056573977665577),(1016,1134992872366907445),(1021,7221384604042931439801549088538628),(1022,136354543149262),(1025,6003756667088091475635693833732100),(1028,306287364843642956155075181799184739409945),(1030,77380587588826833874542796),(1031,616566985794377865346520776836),(1033,900799093062967305),(1036,1080943079768596521),(1040,819747495520755752),(1043,77378373722796522057474193),(1046,9335137989766461898914),(1047,6247244621162532862840330510475270),(1053,26296350433634148675690504),(1054,562997786539647001),(1059,113810326364294),(1060,9187559539626887987366),(1062,9335137994714264248482),(1063,153825244086824922678985508091520998383620),(1065,131957436039345),(1066,1085493419378811016),(1073,4612194980717128286281),(1077,14905446626656480772125),(1078,37783101282017120587538473),(1080,8560226109437798326405),(1081,75264155680182150288515096),(1083,8892371100950639263949),(1084,34156213124698790678741033),(1091,11363649245956354228265),(1095,1067478468093321348),(1096,136354073264332),(1097,71637415128336662732808358),(1098,7121267466852751392918),(1099,131406069620886),(1100,4612194980714980483113),(1101,70126220951332925597876375),(1102,30528070408617471045214230),(1103,131957302001805),(1104,1116993323170717828),(1105,121509860581509),(1106,14906410421716555046953),(1107,9150665977801719750681),(1108,1040455223410835663),(1109,139104932921537),(1110,1153054010859167904),(1111,1387177408263913501),(1112,170158797070203461017491916287379673071620),(1113,9335137996365679403184),(1114,123709756727446),(1115,9445872500153832145056),(1117,1035946125218201747),(1118,109413420802182),(1119,292768064666525749),(1120,14056905428455798513700),(1121,129757943210147),(1122,15369576611),(1123,9150490364358582894632),(1125,68723839262749),(1126,70126147164360480325681288),(1127,62871706672328035255042184),(1128,7084238843771227709493),(1131,4612194980714644938793),(1138,4169401060404647632904),(1142,2150116177182228783602249391816713),(1143,37783101282034713646080029),(1144,1720442135247331383),(1145,16912449632),(1146,1035951624051941576),(1147,4612122911576070422557),(1148,210014103412767),(1149,127008022913159),(1150,76171182117838041391014084),(1151,136905372786881),(1152,1040449725516685447),(1153,1135044010799005888),(1154,4612122896731656716317),(1155,626467786025530756280291500194),(1156,5050877115106440975481710427152408),(1157,869296994543542434),(1158,8486470657789723353222),(1161,563012083211141200),(1165,1387177408666705956),(1170,2150098845719447346883892655210500),(1177,2398346975800010883103),(1182,562997785868541983),(1183,127008023060503),(1184,77380587633869427754893516),(1185,7785431311701242953865),(1186,37783101282029214879703069),(1187,1878060425019826217),(1188,92369245487144),(1190,12147802136),(1191,4169401049957139685398),(1192,8412706204991989809284),(1193,59152694578462176571797440854736879652),(1195,1040457422434017446),(1197,136349240836228),(1198,5192893615155299808378178881724585),(1199,9445818456959444811983),(1205,188022595969046),(1213,436899745752383536),(1220,12101424440460393652249),(1225,563003283292323869),(1226,139101174259764),(1231,279807395833728110513388732462),(1236,262462633466165444101101944862),(1238,8892402629996791210129),(1240,123323420671532150286983234),(1244,1441187618913443871),(1245,76473782579684604398510133),(1246,2892057),(1247,18858385500),(1248,104465887043734),(1249,25636610110),(1250,210015109963807),(1251,25636266046),(1252,53331682861078),(1253,391851652166107144),(1254,3383639),(1255,139103322128580),(1256,3383607),(1257,2398355985748178911254),(1258,279253417023709206),(1259,3416445),(1260,3121505),(1261,4612235516962065317968),(1262,563017030879158364),(1263,563017030409396301),(1264,25636094003),(1265,193522435891229),(1266,633901773896658357116427010258),(1267,9335079445721226248392),(1268,194067963502614),(1269,188022327238678),(1270,1396149973036736534),(1271,100617462005910),(1272,3383679),(1273,3137917),(1274,968382783818088601),(1275,4612194984565083340848),(1276,37783433377478385121067088),(1277,99136086627477144262221829),(1278,1540278906014392345),(1279,1157562001754161216),(1280,3121473),(1281,130302598029444),(1282,3137889),(1283,25703489616),(1284,16711999689),(1285,67077592064092),(1286,2548021),(1287,35738154885173),(1288,1603336998251692068),(1289,8707894651363880632489),(1290,436899747228958790),(1291,34156213124698790678741040),(1292,1139543212715417788),(1293,519971729674304447843774417452243689594924),(1294,21542740048),(1295,34155881083305463906639897),(1296,1387164214124494853),(1298,123709152665801),(1299,999917328266346631),(1300,210014908719159),(1301,3137857),(1302,140754200436937),(1303,10268082204),(1304,262470492037476332793527459884),(1305,8523364121745671389212),(1306,139104395993248),(1307,436896997979709465),(1308,14765711556),(1310,16711753897),(1311,9445872508951536042172),(1312,106691873000051533435666463),(1313,27649646672),(1314,262470492037476332793191841836),(1315,139104932995241),(1316,109413554995334),(1317,7933005284632488460420),(1318,100617260548159),(1319,9445872513898734166197),(1320,436899746289098777),(1321,1135030266232430748),(1322,869298643609600052),(1323,495449291499429910),(1324,15089828501747556081668),(1325,75264155698215245596508328),(1326,3416373),(1327,1387164214124494889),(1328,36391186522030295863961056291794813060),(1329,1026935627428962436),(1330,549499632041295927),(1331,11806479192864413949969),(1332,8043748802220925706402),(1333,1139547611097202752),(1334,25636331582),(1335,15034212557),(1336,508967236401610800),(1337,9445746393866841890961),(1338,175926222905385),(1339,495449290693861407),(1340,10478313637150787346444),(1341,119696643127111071534956573),(1342,9445872482559699689625),(1343,292766964819312678),(1344,2213857015965065461782),(1345,4612235510911798231069),(1346,1040449725516660871),(1347,1391681012522254396),(1348,4169419059958408093725),(1349,1711436584387518493),(1350,14899929238),(1351,1396151622304153638),(1352,4612235510912603635741),(1353,2531625),(1354,10330568534580795875353),(1355,1044961022799585444),(1356,1017933926738911410),(1357,136902150586440),(1358,517249969098023311461261407400700556984364),(1359,3726481021160122425352),(1360,4612194980716792438815),(1361,175926222913567),(1362,436893149219553288),(1364,1026940575633997924),(1365,684594975807307799),(1366,47522050972915565068371924547673440273),(1367,76171182117838041390874820),(1368,28790497360),(1369,563017030140698653),(1370,562985690300932113),(1371,940942028867029695485570416676),(1372,9335097462319832735945),(1373,175926222970928),(1374,17614319690372888063741565640026431525),(1375,72542301500440533470675041),(1376,37782916652445147639242774),(1377,1116940540370673717),(1378,10920927384338698674214),(1379,9445746396615620960409),(1380,1396151622304178214),(1381,70126220951332925597876358),(1382,208915598639164),(1383,193521630584905),(1384,209463475404880),(1385,8892344059559316570269),(1386,436899745752399932),(1387,118209782268051),(1388,292768064666509362),(1389,1585329197751697481),(1390,4612235516959917588540),(1391,4612235516959917514800),(1392,1121528813870424289),(1393,3121433),(1394,3579082725449527451670),(1395,8412724226537056411780),(1396,153941761531912),(1397,193521630584849),(1398,1787965337157812228),(1399,1080963426639986820),(1400,508967237542551614),(1401,15090697708023262289945),(1402,8855464086055177527368),(1403,1261030437330010129),(1404,532377689077271964643064225800),(1405,68917036850289014453371042),(1406,3726571094802541387801),(1407,9445872508950931742893),(1408,103366375415972),(1409,636376444237428443040021217320),(1410,1139543211977056457),(1411,99136086609449551411879961),(1412,1441214007528054801),(1413,3579082725450735714312),(1414,1711436585126035539),(1415,940942028867029695485570678852),(1416,869298644079460514),(1417,98966516727943),(1418,122060220416132),(1421,1589814653826416708),(1422,2531609),(1423,1076480171736342663),(1424,188022327025683),(1425,1085491218744877213),(1426,292764215704682534),(1427,115465034386599273395052606),(1428,77380587593311189430714528),(1429,391848905400516633),(1430,756683907134595081),(1431,154487894016080),(1432,1085491219013312672),(1433,170975736021000),(1434,9445746397716005118153),(1435,1135044011402985664),(1436,15238055566997071519769),(1437,2629913),(1438,122060556394658),(1439,131955757547575),(1440,136349979033732),(1441,193520556695625),(1442,810733705035440260),(1443,122414069741461539647537158),(1444,508960089106333764),(1445,1585329198691262513),(1446,136904701436071),(1447,1121523315909402817),(1448,123155570753564),(1449,131951932522628),(1450,1261048030589820950),(1451,563000535318757431),(1452,1715933586945441865),(1453,1927609366165815349),(1454,391842307055493139),(1455,16712081601),(1456,89464237222577360865640473),(1457,137454121574547),(1458,563017030140600349),(1459,14020088513050473963612),(1460,15385147566807593812028),(1461,14020088513050473570349),(1462,4612235516962065219613),(1463,549501284194312233),(1464,131957436039359),(1465,20871856190),(1466,292766964349345814),(1467,1441220604597764125),(1468,8523364146487838040226),(1469,210014908719135),(1470,1067478469435760772),(1471,13134590742770001485897),(1472,396187059518215414764439674916),(1473,10920801280799883444249),(1474,14020088505352482988085),(1475,12101573059248230899720),(1476,2150128559605231334346751075393563),(1477,16711950529),(1478,136905372786913),(1479,12886466733),(1480,1121523316177813670),(1481,227065794846775),(1482,9298023809294114586780),(1483,16107413638),(1484,103366375415941),(1485,123709756727494),(1486,8855139785649448296501),(1487,14430027926),(1488,1117010917370028164),(1489,16711983305),(1490,37783433354955438107828260),(1491,109413689344135),(1492,7379260619023351980057),(1493,127008492937417),(1494,1121523315841433672),(1495,9445818456958974943392),(1496,436899747228794902),(1497,1121528261563514976),(1498,9445872500153832251552),(1499,77378373745326065200660625),(1500,14020088513050473963580),(1501,51509734994936261081140763764432666646),(1502,1121523313693753408),(1503,70428452356703584127434902),(1504,508942495712190509),(1505,1080994217999442092),(1506,87971199107205),(1507,16711999717),(1508,140754200436967),(1509,77380144655277889642840224),(1510,1040435979809603759),(1511,131954348261448),(1512,1153060608667295932),(1513,9335183030162929844424),(1514,1044962122310688903),(1515,124807187701924),(1516,6247316433774291003500496737894441),(1517,122060220211335),(1518,8560226112736668975239),(1519,65894242622850078675615876),(1520,77380144655275139454468148),(1521,1040432131183132807),(1522,1540278906819698713),(1523,563000535318757407),(1524,131403921899695),(1525,2878016373705731522564),(1526,60477502111792),(1527,117659959222405),(1528,100616455241791),(1529,11806479219254303899693),(1530,1089588),(1531,562985691576139807),(1532,210019003187251),(1533,1080982120351064196),(1534,1139516821281816738),(1535,104465886683271),(1536,139104932995273),(1537,210015110414398),(1538,210015110045727),(1539,166076572593621139793249456820525677772841),(1540,1135033560404074557),(1541,9445818463007429746864),(1542,68723839205407),(1543,250083535267882063511752671273),(1544,1286196),(1545,981897982156210240),(1546,574474002033395903085571014791),(1547,103366241173637),(1548,15385147566807594008612),(1549,12101573072442572177416),(1550,684615867199561752),(1551,60477501997087),(1552,136904701681797),(1553,11363649245956488470569),(1554,1400675013006606377),(1555,1139540462862303411),(1556,138003139313814),(1557,636377653938295084474554318944),(1558,16712081637),(1559,11437260579116945760281),(1560,210014103330847),(1561,1720545485649076249),(1562,1441214007528095785),(1563,202317723689008),(1564,215421213909605466986906886161),(1566,16980336836),(1567,131951664087152),(1568,77380587498728999716487330),(1569,1396149973036507155),(1570,292760366138728456),(1571,193520556793885),(1572,123323420617485105863606301),(1573,1085493418036633764),(1574,105557411749943),(1575,12885418039),(1576,138555176222816),(1577,7674777890300112208007),(1578,270246217768968214),(1579,16643514423),(1580,139102315454665),(1581,16643530815),(1582,1261055726500126728),(1583,10537189489),(1584,549473241077563400),(1585,1724912744223948822),(1586,1711436585461653564),(1587,9445602263832203878449),(1588,119998506430754091771961369),(1589,1711436584052031547),(1590,1711436585461653596),(1591,9150611950002038906972),(1592,14094969864054763257903),(1593,9150670546281594167432),(1594,16712081639),(1595,98960408829981),(1596,23623114829),(1598,37782916814593977825755172),(1600,105011749855324),(1601,7748142939086975578280643652861996),(1603,1139516820879220900),(1604,963817602948472855),(1605,3129451),(1606,14905446628855839596585),(1607,12101424440460527869977),(1608,14905478176593689419829),(1613,56826646978078644729682147108987281412),(1614,10920927381589449711621),(1615,127008023060630),(1618,210023566729366),(1619,15238397761402102521878),(1620,1085493418707771593),(1622,125351036985407),(1625,3969679664935280474793129573946818688950059052),(1628,9445602263833748308143),(1629,21542944830),(1630,1261090913690918937),(1631,22065294563946132607909913),(1632,9150584977888808198276),(1633,968389382095954055),(1634,8412562074958963245224),(1636,67074571878460),(1637,549474892828336157),(1638,53331682861064),(1639,391846156487041046),(1640,23690330174),(1641,1139540462862303419),(1642,8781690634858913194150),(1643,1153060607593316540),(1646,1117025213370474697),(1647,28253036566),(1651,8191322758107861549202),(1652,68725987049532),(1654,35738154868767),(1656,8412697195593711812805),(1657,16980582641),(1658,19948973304261589440970756),(1659,68009825913684786888851607),(1660,563017030879158301),(1661,77380587593326032837787810),(1662,7932608911784213291033),(1663,131953542955036),(1665,193520556646417),(1667,16980582625),(1668,9335137974922786513058),(1669,9445872513900143747292),(1671,76473450290564167573381265),(1672,1585320400316342301),(1674,8486470663288422318214),(1675,262463237744553761983627837444),(1677,4612122918174616682518),(1679,9335178527112722612397),(1680,1085497268072390820),(1681,3579060207452061687830),(1684,1585329197751697425),(1685,99517077700648),(1686,139104932995301),(1687,67076719607870),(1688,77380587570808584925880382),(1689,136905171460325),(1690,140754200355045),(1691,1040435979809603719),(1692,125908847050953),(1693,12101573059248096747537),(1694,508954591950872584),(1695,77380144848953015792959657),(1696,86441627476100410050322454),(1697,118210789040263),(1698,436899747497435158),(1699,563003285842878486),(1701,1126026915805282482),(1702,14765670533),(1704,64987400661665223802036359),(1706,9445818456959444811977),(1707,1085494518957596873),(1709,77380587534779238487335080),(1711,9445872513899807908013),(1713,1035949974515990728),(1715,2924853),(1716,118211594543254),(1717,3579082717203190243353),(1718,140754200355017),(1719,16980426977),(1720,8892402627796626940069),(1721,210015110045751),(1722,1396146124611641369),(1723,14899929286),(1724,122060220809351),(1725,1441187618577842207),(1726,14899929223),(1727,2287643990609361059862),(1728,118211594215559),(1729,9335137999112780685444),(1730,169328817659957),(1731,139102650998985),(1732,8892375592454497796232),(1733,8560329692229227577479),(1734,138003609215111),(1735,1441220604597878813),(1738,140754468610253),(1739,9445746397715199697049),(1740,125908847091913),(1741,153934379556869),(1742,16711999657),(1744,824256599484973119),(1745,122060489285782),(1746,122060220588185),(1747,100616455241875),(1748,70126147096801536703266948),(1749,4169292959169311350801),(1751,11806425149670295044137),(1753,1441187617906696221),(1754,9335137994716412084412),(1757,22951944259),(1758,981897982155882520),(1759,1013429776953188487),(1762,14020088513049064284205),(1763,1031438677367398553),(1765,13577312605487772540976),(1769,28789907464),(1770,114362699792517),(1771,1071983720074371111),(1772,11437373172956055117849),(1773,1031448572972048548),(1774,10920927384338698674184),(1775,968374537145335961),(1776,87971199082632),(1777,309519165997544756919495245870),(1780,65894242622850079749456006),(1782,13577366650333441073200),(1785,15386372553602752987186),(1786,139103456469188),(1787,1819512527936544812),(1788,391848905400516639),(1789,139103322169540),(1790,139103322169477),(1791,1603336999258267693),(1793,15089914069593136472110),(1794,1044949476249731207),(1795,10920801280799883427865),(1797,762648444787387580321118060597),(1798,1261055727171215367),(1799,626470203840308014891025211561),(1800,89471357580214822426968070),(1801,10920981420936351916049),(1802,10920792269752002215943),(1807,32038674285319895036256262),(1810,1085487370991116421),(1811,141304224686144),(1812,2398355981899552555037),(1813,136343804354589),(1814,25636085819),(1815,9335137992515777699993),(1816,15435751479),(1817,9335137994714801275044),(1819,391848905400557593),(1821,1387137825308483613),(1825,6247289199093352929150955132665884),(1826,6198808639032118452264),(1827,126458468614348),(1828,13134644792563807584292),(1830,16643711031),(1832,1031427681043259561),(1836,77380144857960215047700649),(1838,869299743725289634),(1839,70126184003803232857030790),(1844,616563963369094323334083297414),(1846,140754200354985),(1847,8892375605650314879142),(1848,1117016417277452433),(1849,153937466810393),(1851,74961075454363176883257360),(1853,12987624830557859094620),(1855,77380587539282836839481501),(1857,7121298999746992775313),(1860,77379554481081215631360206),(1864,1117023565042466982),(1866,1080925489058750487),(1867,1540281106178498585),(1868,1044962118283944007),(1870,7342628397935618048132),(1871,16711983273),(1873,9445602257236141539471),(1876,7379521872338403491912),(1878,1044962118283944035),(1882,34156213174246084167983177),(1883,139104932905056),(1884,27649056790),(1885,508967238280945744),(1891,6003873049168447226747659302797318),(1892,139104932921569),(1893,8782545821618991665833736719802374),(1894,140754200338633),(1896,8818584112559025389730),(1897,169876224393224),(1898,9445872513898667016349),(1899,2292187139941215097370564656316460),(1900,136345280765975),(1901,1117003218775326857),(1904,8855482117502895767718),(1907,100061396803607),(1911,132506789404744),(1912,1387137825644027909),(1914,35738289143859),(1920,436893149219332121),(1922,508960089106096153),(1923,436893148682518559),(1924,15680241428790008881193),(1927,9150274191577006022788),(1928,3579082729299630088217),(1932,1130507972356915350),(1936,124807321936022),(1939,124809201172684),(1940,1153060608063275196),(1946,136343804411957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695699 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c4a4803f0005 0x1fe43fa86d90fb2 0xcb4471882518ca 0x21cc09289091132) (w 0xe2ea803b1b3a 0x3a430e8be30039 0x2202074c2d301f2 0x24b414d8bc7181a)) (q (w 0x2f1c00188df1716 0x6bc43740039b3a 0x226419687f90eba 0x10f230ec32d18ca) (w 0xdbc43744b18962 0x19d444046238cce 0x24b230ec61d065a 0x242630e88739716))) (q (q (w 0x1ec49385a10961 0x3fc00e803f1d8e 0x251c3878e131022 0x70c2ea88d7064a) (w 0x187407789311212 0x2e2c5e38d9d0006 0x12c45c588d28963 0x30446ce8bc70c3a)) (q (w 0x24a43e588748963 0x4ec5f1813306b6 0x249c03d8103003a 0xb4c00180f11716) (w 0x331230ec7eb1412 0x1f2e09d8b8f172a 0x3c43e581030039 0x2f1c30e83830cf2)))) (q (q (q (w 0x18763f584b11b3a 0x18745c587cb1a55 0x19e46ce87eb178e 0x188c469461d8962) (w 0x237c2ea865f0d5e 0x27c465689c28c47 0x24b414d8b770ea6 0xce446b8965169e)) (q (w 0x2d3c4284909824a 0x242442e88571132 0x22644284909824a 0xa6c218491590ba) (w 0x235c49644318672 0x2e2c48a83390862 0x36745e386231212 0x187409284b10006))) (q (q (w 0x10c6683856a8007 0x301444440038006 0x1fbc3ff8b8b126a 0x239c5c58935065a) (w 0x18760d788888963 0x49468384b10ad5 0x1f2c1c644b1932e 0x341c5c5810101e2)) (q (w 0x36745e380030962 0x3e457740038fd6 0x3e641f82d306ae 0x275c3ad87b30881) (w 0xdf61be8bcc8883 0x3e447380491315 0x3c455f89b481f3 0x262c5e783fd007a))))) (q (q (q (q (w 0x2acc67f44b181f2 0x188e49a898b0cce 0x26d23e5ca090079 0x3e425887cb0c46) (w 0x1d6c05f82fe81f3 0x2d5444e86ef03c6 0x265c504896d1d2a 0x99438540bf936a)) (q (w 0x83c4e58d4713be 0x3a5403d8667113a 0x262c05f8935179e 0x3e409281c3134e) (w 0x239c4cb87eb0006 0x2f1c6ce87cb136a 0x20fc1ab8c3e817f 0x6e205fc7eb017e))) (q (q (w 0x29743d9891b06d2 0x83c37486f104ca 0x22240898b55113a 0x1ec0e189a712aa) (w 0x3dc5ce41b991ce 0x28244b681b9107e 0xb143e589b5132e 0x3e4092898b017e)) (q (w 0x2f1c6ce87eb0006 0x314528883e817f 0x2fc4be83070502 0x239c3f587370dde) (w 0x6e6001898b1b3a 0x312140cbfb0bc5 0x13ec0dc40c5825e 0xb6444382811a9a)))) (q (q (q (w 0x2fc4be82c50cae 0xc07c8125065a 0x265c6ce88e70fd6 0x32f441f41b9978e) (w 0x1fbc0af8bbf0dd2 0x26d419686610982 0x265c0dc88e7126a 0x4944da80bf12fa)) (q (w 0x36743f5800301f2 0x25b20afc935178e 0x3120afc15f1412 0xa02062c7eb060e) (w 0x6e629680ef1a9a 0x20fc03d82b710ca 0x28244b684c1018a 0x239c4cb893502be))) (q (q (w 0x1fac00180f9024a 0x2fc4be8bc71b3a 0xa0416c8bbe82bf 0x2d9443244b197f6) (w 0x2f62608d69017a 0x2f408384c90a89 0x199c2588d4d09f6 0x1da406289b5107e)) (q (w 0x239c4c586610982 0x1fac00180f9024a 0x2fc4be8bc71b3a 0x109a05ec15f179e) (w 0x6e205fc29b0386 0x23bc42540f98982 0x6e650488d882bf 0x109e4b2889912e1)))))) (q (q (q (q (q (w 0x1244264c07b15f1 0x353427d89da8bc7 0x236425884910cce 0x175450484c10cc2) (w 0x492311c8df11d6 0x35343438b010806 0x234c42584b10072 0x130407c865f0cc2)) (q (w 0x36745e386230ed2 0x3532201c0bd0fd6 0x2a346b484b10312 0xc3f584c10cc2) (w 0x4940e18c7c8c47 0x20c427d8491129a 0x175450484c11a9a 0x31dc40e470b906e))) (q (q (w 0x1da407c894d1056 0x4cc5fd870b1086 0x1fac5e38623025e 0x31440f8403017a) (w 0x242602481248e17 0x109c07c875f10ad 0x49467e892710f6 0x2fec38580bd0206)) (q (w 0x2f1c50487eb0c46 0xdf458849158806 0x25c248cc2d31732 0x253c4b2492196aa) (w 0x253667e89709293 0x83c132804d1c3d 0x124403d8467113a 0x3fc42b404d8386)))) (q (q (q (w 0x41c26780ed009a 0x235c19c8325066e 0x1c2c5048769129a 0x246409280bd0806) (w 0x1fac3118bfb122a 0x41c5048949060e 0x2f1c201870b0c46 0x44c3c2404d817a)) (q (w 0x2594248888101db 0x2f1c05e804d12ea 0x119e78280bc8807 0x1ce43d480590a91) (w 0x2dbc39181c3128e 0xcdc19285d50cce 0x2584011897111ae 0x100c23389691276))) (q (q (w 0xb6c02680bd027e 0x12dc0fd8bf080b3 0x3ac7548857003a 0x1da44b880fb01ee) (w 0xf421344039062 0x100e4b08403124e 0x2162213cced10f9 0x109c195846781ee)) (q (w 0x109e01e88331252 0x210c07b87f106bd 0x17dc0d446239132 0x188c415893911a2) (w 0x36740268403084e 0x1fac02c80bd178e 0x109e07b885c8353 0xa6c01e899b11ee))))) (q (q (q (q (w 0x6a441b892d12ea 0x13402c84030922 0x2f45e38d9d0fd6 0x235c19c84668353) (w 0x119e41987691302 0x13f414586031489 0x89c31486210a06 0x251c3d487d50a82)) (q (w 0xc9419b85d50922 0x180c75a422791ae 0x1c8428184fd0e3e 0x12443338b6f13b6) (w 0x89e01d82268bef 0x1c7222fc49108bd 0x171c4fd837706ba 0x27344f8877306aa))) (q (q (w 0x1ea43d387ab0f72 0x26bc22f85d90a92 0x119c0e1803b044e 0xc942fb42278922) (w 0x22142ea88d7066e 0xf4113803b111a 0x13402c840308ce 0x2f45e38d9d0fd6)) (q (w 0xfc4213403b8352 0x25d401e899b106e 0x36745e380590076 0x236a01dca09009a) (w 0x141c24440598f96 0x12442ea866713b6 0x27342358c9a8353 0x1e9c4ed89df09fa)))) (q (q (q (w 0x235447185490cce 0x72c46d84910baa 0x282446c81a9104a 0x13402c88eb0baa) (w 0x2f1c01d88df017a 0x2464481403b9b3a 0xd5c577803d00b3 0x6a616983071412)) (q (w 0x21bc51b84910371 0x6a646d81a9104a 0x215c43089fb0ff5 0x1dbc3db879110ba) (w 0x34bc2f388010a0e 0x2f8c1ad81071386 0x7433381fb0276 0x2464080824b01e2))) (q (q (w 0x6e6504803d05a6 0x277c1e184fd109d 0x17543338aa513ba 0x24c449c849100f6) (w 0x89e4918927125a 0x3c144b88c0d10f5 0xc1c0dc82270536 0x20aa113ca09007a)) (q (w 0x15240dc87ad1e12 0x20dc31384910baa 0xf418382271062 0x16457741b99412) (w 0x6e4169830706ae 0x16650481a9007a 0x16402480e91065 0x23da02cc1250352))))))) (q (q (q (q (q (q (w 0x259442e829b0922 0x141c36740e9925a 0x6a450f88568353 0x23bc40e41a98baa) (w 0x21420dcc1a91062 0x248c49389310cd2 0x3a607481b91056 0x2f1c026803b00b1)) (q (w 0x2f400187eb1b3a 0x1ee44eb8ab68077 0xe0c481404d8baa 0x3c400e40598cf2) (w 0x39241e187fa803b 0x1ffc40087b90f22 0x2f8c1ad81071386 0x261c4c1801d0276))) (q (q (w 0x2c4458081bb1232 0x2eb418382d306fa 0x764b980591256 0x25cc00e87cb131d) (w 0x198408184b0803b 0x319200ec01d0982 0x17545a883391182 0x3144b9803d18a2)) (q (w 0x7409288dd0386 0x1fac05e8a091306 0xec0018bc71b3a 0xe7c1ad89c280b3) (w 0x384c14388170326 0x251c38787ff1c0e 0x175450489630386 0x216c18d88991256)))) (q (q (q (w 0x16441a88d70672 0x1fac00e812511ba 0xec4c180bd1b3a 0x216a062c003178e) (w 0x197c07c89ff1512 0x3144c7802312e6 0x1fac00e812500b2 0x23745e38983017a)) (q (w 0x31d46ce80030076 0x764518d4c8007 0xee30583ef0b1d 0x1661d58a2b1385) (w 0x172a05ecc1d1085 0xb1c2e440c584ba 0x359c72440f9824a 0x6e616381c314be))) (q (q (w 0x17543dc89d7161d 0x163c58f841a844f 0xfb404381f70832 0x6ec22243ab98be) (w 0x2dac54e440394da 0x119e1b3857288bf 0x60a244c9f11389 0xce45a844b189ee)) (q (w 0x4922b9c8dd11ae 0x260c2b985c981fa 0x16545d98b8b106a 0x15ce6ce86610b36) (w 0x15ce2b9876918a1 0x1d4419981011039 0x2264092829b0006 0x20945c6883f106e))))) (q (q (q (q (w 0x341c4218bc71b3a 0x17662b988351056 0x17de2b98c4f0005 0x19e42b98617166d) (w 0x80e16382028c47 0x188e3118c751315 0x19a63ae829b071d 0x32ca367c8dd100e)) (q (w 0x19a43e0470b9bfe 0x1814301899f0e16 0x1a6434d863f0cda 0x16544b1898302b2) (w 0x261c17680050b42 0x262c36786610006 0x19a646e892b034e 0x2f1c4c18c230b91))) (q (q (w 0x19a41c4875514ba 0x69c4c5829b0006 0x188c62888dd1256 0x17dc2ec85731b3a) (w 0x80c4038d728c47 0x3144001832d0407 0x19a62fb86231a0e 0x188c3348b8d11cd)) (q (w 0x19a62ec85c91b3a 0x2b72367c0fd0bb1 0xcb4333870b8baa 0x1ce410188de8e73) (w 0x2f1c3678125065a 0x341c62880030cd2 0x80e6ce85f70c46 0x1754334c9470ffd)))) (q (q (q (w 0x80c46985f71386 0x24d2367c5731b3a 0x188c10186cf171a 0x18040d646cf8ae6) (w 0x8ac42481fd03c6 0x16545708c210ef6 0xbb4367892d0aca 0xb6c33c85f70006)) (q (w 0x15cc3118d9d0406 0x6b62ec85c90cce 0x80c0d68d071271 0x21d20d6c5730c46) (w 0x7f66b4810715ca 0x13ec28c85291826 0x80e26081ad0006 0x353407589010769))) (q (q (w 0x24a22b9c4c11472 0x36740db85730f96 0x13040fe45d99272 0x14a401e8c131252) (w 0x13ec6ce80030a32 0x6b450489270922 0x7f649c85d9126a 0xc49485c110e9)) (q (w 0x124410185728bb3 0x7f42ec8a5b124e 0x367400182ed1272 0x7f649a81b7035a) (w 0x14fc101c679166d 0x22c20fec1ad03fa 0xb741768005066e 0x7f663a81fc85bb)))))) (q (q (q (q (q (w 0x15ca2ecc4f10ae5 0xb1c0ad45f789f6 0x3f463681250ff2 0x2224437857309f6) (w 0xc47f83071b3a 0x23fc18385f682b7 0x12dc07b88648bef 0xdd447f80fd024a)) (q (w 0xc0d685f71542 0x12dc213415b82b6 0x3f4092888106ea 0xc5e381ad02b6) (w 0x109e1ba8d2e82b7 0x22341ba8a410a8d 0x124409281c30bee 0x23ac07e899b136a))) (q (q (w 0x23fc5e3815b12e2 0xbb400287691412 0x56e0d68d9d0006 0x56c00187690629) (w 0x3dc42b431583fa 0x259443d8aa10a0e 0x2a6c5e381ad0006 0x2ac43fb44b79412)) (q (w 0x180c302866708be 0xbb400289130b8a 0x13f42818a2f08bf 0x199c00189db0a0e) (w 0x12dc2ea81ad0922 0x220218ac1fd062a 0x56c18a89750b82 0x2cfc00181fd178e)))) (q (q (q (w 0xc0fe815b11fe 0x207422f8c1082b7 0x276c28384fd0a06 0x210c41b85d50cce) (w 0x6b40018769178e 0x56c41588ff107e 0x6b447f883f0922 0x35a20fec15b1056)) (q (w 0x151c6de89e9020e 0x130427d85190a52 0x14fc001837515f6 0x207c2608823035a) (w 0x117e3518d5a862b 0x1c5225bc22b0ef5 0xa0adc15b03fa 0x17de0ad81fd86ce))) (q (q (w 0x6b4311c53f166d 0x31d433c815b0706 0x352c173868e8d9f 0xb9e33885190986) (w 0x20fc14d8c1f103d 0x34cc3008d350d3e 0x367441288371086 0x220238ac15b0d9e)) (q (w 0x190c17881e31722 0x1f4c3a289f10d2e 0x11dc1b38dcb0fbe 0x56c0d6829b183e) (w 0x307c43d86010006 0xbc6300815b0536 0x23642488a7710dd 0x6b40018d9d05e2))))) (q (q (q (q (w 0x95c36242f18c02 0xa1c40c80d3031a 0x63460f8888831b 0x2e4456580530016) (w 0x239c4cb85650b2a 0x11dc23882f1136a 0xbb4300860b08fe 0x56c00186cf1b3a)) (q (w 0x35a2029c42b0e2a 0x1d4c3e381070982 0xf44ba88811546 0x237c0d389970536) (w 0x36740298d331336 0x14e0ad86cf0006 0xf44ba85290ae5 0x6dc6ce899b1552))) (q (q (w 0x1c54367815b0706 0x2202029cbc700a6 0x2824029418d9bf2 0x41c2ec8da280a7) (w 0x220455187530f8e 0x14c0018383036e 0x266c0d389970536 0x237c0ad87150d9e)) (q (w 0x6344ba40539b3a 0x69c4cb829b00a6 0x1b3c6ce899b11be 0x14e5e3815b0006) (w 0x17dc71480f710d1 0x3f409281c3058e 0x56c367805311d6 0x2af20c6c0031b3a)))) (q (q (q (w 0x18fc314856f091e 0x29b45148159133e 0x180c4f887b90fb2 0x1d543ac85c50c0a) (w 0x141c78bed0ea6 0x6de1b3829b05da 0x3ec07589010cb1 0xbc60c681a70982)) (q (w 0x236c4be80f910b1 0x15a401e80f701fa 0x14c0ad8d9d0006 0x3e6178818d034e) (w 0x20ca07ec1351ad1 0x69c41f8491062a 0x36740298569007a 0x20c40d686cf1086))) (q (q (w 0x2d2a029ca0901f2 0x327417d40f993d2 0x56e08c8c88826b 0x237c42e83331b5d) (w 0x1ffc3ae89d718da 0xccc532418d900e 0xd9c478818d10ca 0x2a84496418d8cce)) (q (w 0x6340d6c875126a 0x63630084fb0a46 0x129424d8dbf1bd1 0xc560088bde85e3) (w 0x12223fce4511d5 0x162c267862b1186 0x2d342cd8bc906b2 0x1e041dd8659076e)))))))) (q (q (q (q (q (q (q (w 0x40c6ce80530f6a 0x166c565435981e2 0xd6408183bb0cb2 0x3c46ce800305da) (w 0x24d4074893886b3 0x1102247c8d31252 0x1bbc378807b0f06 0x5144b688650dd2)) (q (w 0x1402480e91a8e 0x239a074c13f05da 0x3a446c88df02be 0x1bb403d84be81d3) (w 0x5144cd89b512e2 0x3a6024811901d2 0x239c42588ef11d5 0x123c07488d911be))) (q (q (w 0xf43f340e9827e 0x2b9c51c40e981d2 0x11060058d7702bf 0x239c425849116d9) (w 0x282a247cb0311b2 0x351c4ef84390efa 0x269c4cb88650a0e 0x215a25fc667129e)) (q (w 0x12fa2b9caf519f2 0x123c2b985cd06e6 0x199c3f38119091f 0x3a41c1845f0496) (w 0x14c00182ed000a 0x3a62ca859b1b3a 0x1424193833b1435 0x27c433e8bb90a02)))) (q (q (q (w 0x51c37486e713ae 0x31442ea8d3d0cce 0x216c03d803d0232 0x258c4b989831316) (w 0x14074898711ba 0x166c029800305da 0x404074cd9d0b2a 0x16541ac865f0882)) (q (w 0x3a432f445f8cc2 0x4041ac845f07ea 0xc8409a40e98cc2 0x2fcc632829b1706) (w 0x2184432884b10ba 0xd9c176800510ae 0x1c5c4eb8c431b1e 0x201c3ff875d0e8a))) (q (q (w 0x27343fd413586ce 0xc8637486e70f72 0x24a41e18119152a 0x24c44968927126a) (w 0x21b44be435991a6 0x2b8c54a445f92ea 0x24b4493893518ca 0x1c2c47344bf907a)) (q (w 0x15ce46988df1042 0x12fc22fc45f1251 0x12fe33382ed0ae6 0xd6454a87bf1c91) (w 0x20f44968927126a 0x11fe23f88d28bb3 0x17de494833310b1 0x6ec23f862b8bb2))))) (q (q (q (q (w 0x130425f831b05d6 0x176422f44bf8cae 0x1ba454a45d98c56 0x249c49a85d516d2) (w 0x18ae22f883d125a 0x89c4e885011775 0x2a5469e86e90dce 0x249c49a885100f6)) (q (w 0xbb40028931125a 0xbac162883d0232 0x18ac18d85f7048a 0x9161de85d90376) (w 0x27c43e389c510e9 0x34440981410dce 0x1554083805100ae 0x12fc1838245150a))) (q (q (w 0x314432f86af0202 0x36745c68d070a7e 0x1154531800300a6 0x15ca122c3d70876) (w 0x1334122843b88fe 0x40c32c8101097e 0x197c62886af0cce 0x14fc5c68bc71a0e)) (q (w 0xc17680f101d2 0x28240928d9d00a6 0xccc4e2884481d3 0x1ba223fc135048b) (w 0x24d41ac8a95044e 0x17dc23f892d124e 0x14c0018103162a 0x13ec29f8c51060e)))) (q (q (q (w 0x3144333843b0a9e 0x2e3429085230a7e 0x11fe00182ed1b3a 0x24b449a8359044d) (w 0x204c0a08b570dd2 0x4640c684810172 0x5c6be83f308be 0x154c28f851309f6)) (q (w 0x3144333843b0a9e 0x367429085230a7e 0x2e3400182ed00a6 0x2e34078838d08fe) (w 0x16542658aae831b 0x147c5c6818d0aca 0x944056418d8a42 0x2d5a068c0d701a2))) (q (q (w 0xc0d68135048a 0x31445c68d9d00a6 0x148c27d8d350a7e 0xd0209ac18d0a42) (w 0x2e2c09a418d802e 0x6b63f38972826b 0x262c4c18aa110fd 0xbb4002848e844f)) (q (w 0xc02981190cce 0x92c1c18003044e 0x197c5e387691b3a 0x502113c10111fe) (w 0x1fe4378887f0222 0x262c4c1807b18da 0x92c27d88dd12c6 0x4d447f8769178e)))))) (q (q (q (q (q (w 0x91600180531b3a 0x236446f886311cd 0x2f1c11382450092 0x14c47f87690496) (w 0x89e09a84fb1b3a 0x234c49a8e131021 0x1b9c37687c70e26 0x2f5c59681bb0282)) (q (w 0x1440d285910066 0x11bc23e847b1b02 0x40c58a81070cb2 0x6b40c683ef1ad2) (w 0xf428c85290d0e 0x89c09a813f0d6e 0x3c40018d9d00a6 0x166c183865f178e))) (q (q (w 0x13040d641038cc2 0x14c35b8103007a 0x3a411381351b3a 0x166c32f8bc71412) (w 0x25c2081c1250cc2 0x25b402481a9007a 0x258c493896511b2 0x2f1c330859b0206)) (q (w 0x89c09a8d9d00a6 0x4040928a0901d2 0x6c0c64049824a 0x3a60ca84aa8037) (w 0x3a428b84990035 0x180c1d640e9832a 0x225a081c77f0203 0xc5209ac3ef1136)))) (q (q (q (w 0x13fc6a2418d802e 0x199c1b38a90832b 0x6b63018de28353 0x22fa113ccd10a89) (w 0x9b450b42458656 0x2ac43a1424b84ca 0x7a2128c4911592 0x12c1c581e9863a)) (q (w 0x297437787530392 0x12e39e874313a2 0x1c40a58b1d1441 0xc5630383ac8393) (w 0x81c621811519e9 0xf5a025c24b0096 0x1804537858f0b42 0xed434d8d8107ea))) (q (q (w 0x130459e8a391a9a 0x1472103c1a7060e 0xeac0fb821b111e 0x26607f8c5f0132) (w 0x168c04c825112c1 0xa6c14f88db102a 0xa1c403820712fa 0x2a3c592831b0e8a)) (q (w 0xc1638a7f06ce 0x4fc02482db0046 0x14fc2b481a700a6 0x81a04cc52d01de) (w 0x35d41ba8745100e 0xc04c892910ea 0x4fc02482db0046 0x3bc29f856900a6))))) (q (q (q (q (w 0x3fc5be40998a5a 0xd446b683af19ae 0x7a21a0c52d0d46 0xd9c57e8ad90496) (w 0x25f449489611782 0xfd422041e992f2 0xb1c32c803f03d2 0x4fc16d80230006)) (q (w 0x14fc02481a700a6 0xd0404c852d01de 0x2bf446d41e98ad2 0x1304734824b92c2) (w 0xb1c0058d4d0ca6 0x12416d80230006 0x14b40f48053027e 0x15a41a0809903c6))) (q (q (w 0x14a400d40999412 0x44413841e98a32 0x14c44488e70683 0xd660018049058e) (w 0xdd41c6c9e90a91 0x132443783ab8222 0xd0446c43f38922 0x13041ac83f310f6)) (q (w 0x14c0018049058e 0x1a8c6b68d9d034e 0x36743518d6d0496 0xb6c0118003058e) (w 0x92e029813f0092 0x21641acc3670489 0x132402543f39252 0x1424881c904a2)))) (q (q (q (w 0x12e1b382c705da 0x21940258a0910ad 0x13041b3824510c2 0x69c04c824b07e6) (w 0x12409f82db0046 0x2c6a025c00300a6 0xf6451c8c49077a 0x35a45cf86cb03d2)) (q (w 0x2754083810b022a 0x145de84910392 0x130400182c705da 0x14c49881a7126a) (w 0x12c4288c4d0092 0x8c001824b07e6 0x124029813f05b6 0x67c057404b8132))) (q (q (w 0x2be6ba887e8133 0x92e40387451ae9 0x3bc296820710fe 0x30ac1b3824510b6) (w 0x12c32f86a113fe 0x14c09f80030ad2 0x12e33c804905b6 0x197c3508bc71305)) (q (w 0x265c67e88de840f 0x34d46b6897512ca 0xb6c0118d9d0d46 0x69c029813f0092) (w 0x9140244207840e 0x2752122c00306ce 0x217462f8a85020e 0x13040d38997048a))))))) (q (q (q (q (q (q (w 0x12416d802312ea 0x24b41b38053027e 0x12c5e382070006 0x69e252801a8097) (w 0xbd2103c06f045d 0xb1c3a286d905ba 0x1bd40b08a82848b 0x42c08a80210012)) (q (w 0x51453c81770222 0x1cdc37786d70296 0x143d083390a0e 0x12400182c705da) (w 0x79c678400980a6 0x2cf467b85130a3e 0xc1c5048d77151a 0x8626088a9171a))) (q (q (w 0x22241e98c651101 0x6c28f8d75099a 0x130445480210a66 0x2e3402480530006) (w 0x1abc46589288043 0x25f463289751a6a 0x274436c87f90042 0xc16387a10e5e)) (q (w 0x865c680490672 0x2be39789d1015d 0xb1c0258c510f42 0x8402980490006) (w 0x2602010c04b18a2 0x42e010804b0012 0x23aa0b0cd9d11d5 0x14c2488d9d0992)))) (q (q (q (w 0x2450489710982 0xd6449c42518096 0x2412889b511fe 0xc02480210216) (w 0x3f400e40098096 0xc176800d0016 0x362608053027e 0x7637389d11ae9)) (q (w 0x22340838021828a 0x124077878b150a 0x1304029804b0006 0x3f60258869001a) (w 0xc02486df10e9 0x2b62085c0fd00a6 0xb1c085832d03fa 0x12400480fd0006))) (q (q (w 0x19640838a848217 0x3403d80ef045e 0x21945e7899711ce 0x14c0018049058e) (w 0x7f66ce88ff0982 0x2722117c07b045d 0x12dc30942518922 0x34cc69a8c21026a)) (q (w 0xc17685650b2a 0x23fc025804905b6 0x94443d41359b3a 0x1dc216ecb9f020e) (w 0x212c58385d5128e 0x136c0778a3310ba 0xfce1ec83f5076e 0x2c541f986df05b9))))) (q (q (q (q (w 0x282402980030092 0x7f447f83071b3a 0x212a07ec0fd026a 0x3f400688570bc6) (w 0x13046ce813503fa 0x34a207eca0900a6 0x42a09ac6e1137a 0x34d207ec00901fa)) (q (w 0x3bc3da410b8d5e 0x13040068d9d182a 0x15942ca810b10b6 0x297a085c00305da) (w 0x260c6ce88dd015e 0x14c0018049058e 0x298c2af40af8216 0x13042918647001a))) (q (q (w 0x3635781971412 0x2bc00686df1089 0x12402980030216 0x119a006c04b18a2) (w 0x1b7c43a8889065a 0x14c0018049171a 0x2be006804b18a2 0x24ac196893310fd)) (q (w 0x314400182c7015e 0x3f400680490096 0x1b7c43e40098012 0x12c4c080030092) (w 0x3612004c00900a6 0x2212006c67f0e66 0x2be00480030b82 0xb1c0e481190641)))) (q (q (q (w 0x2408c80af028a 0x2be024800300a6 0x306437785030049 0x1f0439e87430dca) (w 0x1b6c17d824505ea 0xb1c1768005040e 0x3762012c1c30232 0x1cf43ea862918ce)) (q (w 0x1abc2af89470906 0x944b188090a46 0xce419b832510ae 0x226446b89270636) (w 0x2bc4b48d9d11b2 0xc024813f0baa 0x960048a0900a6 0x2c3bd822b1dc1))) (q (q (w 0xcfc02482db0096 0x242678a090b2a 0x2be00182ed0aca 0x945048bc712c9) (w 0x1d0c377814481fb 0x2bc085c1e305ea 0xb1c6ce88df1a66 0x185c00181190092)) (q (w 0x7260298009004a 0x1c743cd81c10dfd 0x274417a81e5139a 0x31520f2c2c70232) (w 0xda41c281e5064a 0x52437486e714ba 0x9407e81c900f6 0x14c0048119058e)))))) (q (q (q (q (q (w 0x1e82012c0490006 0xce400640fd9da6 0x464163822e801b 0xbd43e187408393) (w 0x80403d80af03c6 0xc08c8049058e 0x28244b880530c2e 0x946288d330012)) (q (w 0x12c01281610096 0x367411788ea815f 0x944b880af1336 0x28240258049058e) (w 0xc02980090232 0x223400e8920804b 0x24e43568e6d11d6 0x12c02489b50fc2))) (q (q (w 0x14c00481191412 0x792004c0250006 0x222200ec2c706d2 0x19842cd804b8dbe) (w 0x9400180530092 0x264b380038012 0x2b7a012c003125d 0x131417840498cce)) (q (w 0xf3435f8d39083a 0x2be1e78e5e80a7 0x20320b0ca630999 0xc47041e5885e) (w 0x81e28c81e483fb 0x28e2117c24b1861 0x46452b424583ce 0x7f60fe88e88497)))) (q (q (q (w 0x2a60c982bf0151 0x51a16ecc170249 0x34241d142fb80e2 0x28c43a74321874e) (w 0x283430d433f9386 0xf8c6a84369985e 0xfce1e685bc870b 0x49221dc5b30d6d)) (q (w 0x1a9c27c44419382 0x73e0e7812488bf 0x492175c2eb0249 0xb6c08243498692) (w 0x3c60788124820b 0x492169c2d30249 0x75409242d585aa 0x77616d81dc83ab))) (q (q (w 0x4920f0c2db03c1 0xd4c09242e985d2 0x119e580812486a7 0x4921a2c3450249) (w 0x321c092447f97ae 0x4ee09d81248903 0x36a2247ca4f0249 0x2bfc092449985b6)) (q (w 0x12ae5248124894b 0x49225bce510249 0xb6c01140e581ca 0x12fe62081248047) (w 0x224a139c2db04e5 0xb6c10444c985b6 0x6ce0d981248413 0x49226dccfb0249))))) (q (q (q (q (w 0xb6c40744f99c1e 0x153e16d8b448a2f 0x49220bc2db082d 0x131c09241db83b6) (w 0x154e3cc8124898f 0x2c4a2aac2db0bfd 0x27bc092457385b6 0x166e31381248b2b)) (q (w 0x4922d0cb290249 0xd2c092444f889e 0xb3e16781248697 0xfca092c2e70249) (w 0x375c20442db85b6 0x14ac00d420d841a 0x1ec47242e78a36 0x1026001897687e7))) (q (q (w 0x1aa445b81ab0035 0x30d436887548b47 0x69e24d81a68b7b 0x10ac34084fb0489) (w 0x31944cc8667085e 0x10be4e187ff13ae 0x165c20983ed0aa5 0x39da24dc0f10aca)) (q (w 0x10522a9c483092e 0x4440a080650d86 0x1e8439b86ef1116 0x17664bf896f058e) (w 0x17de0288c9f1345 0x2fd44ad83eb082a 0x112c4db85d901e2 0x132c4bf896f1b0e)))) (q (q (q (w 0x23242fb84328bb3 0x17fe5998d748bef 0x19401685f701e2 0x222c23784150222) (w 0x132c2ec889114d2 0x13c44bf896f1192 0x14d43fe44cb90ce 0x13c422588908bb3)) (q (w 0x181e5688a8a8bef 0x3fc5a046138a0e 0x27343758c688c4f 0x37da314c7530eae) (w 0x1dfc314838b1b66 0x18ae28284ff0e3e 0x1c74706817b15d9 0x36cc53a8d9b06c2))) (q (q (w 0x18ac0de86f70716 0x311c63c8c828c57 0x1bc437b89f10f66 0x17e453a8db30dce) (w 0x5ec4ac89ab0c52 0x15cc01683b68c53 0x14c26282f10826 0x14e35f8d39079a)) (q (w 0x6a1e7c3cf10e1 0x2cf2160c2c10c2e 0xb042b885331172 0xb062608a250466) (w 0x27442b8cd751115 0xdd41b4463f8e5e 0x34fa1b4c88b136e 0x24d2323c6b10576))))))))) (q (q (q (q (q (q (q (q (w 0x8cc00d4657979e 0x19fe160851f0a26 0x19fc33b82330ff9 0x360c6fd42338582) (w 0xb061198a191bfa 0x37ec6b488b503cd 0xc49b467f8982 0x17b42d485788d0f)) (q (w 0x1a9c19043cb8796 0x17b6204897e8643 0x1a5e2d48e250839 0x342350cbef1789) (w 0x222a068c42b0942 0x1a8e19684a197ce 0x268a361ce2b10cd 0x1b3e2cb86c58b5a))) (q (q (w 0x3ac4628943083a 0x112c29846db879a 0x141c19c85bc8deb 0x184e30988668b7b) (w 0x16b437fc9b7131a 0xbc437a848305b6 0x231407584c30db6 0x337422685fc85b7)) (q (w 0x376c51e8a1303a6 0x1b6c2618653079a 0x17f407b82da8bfb 0x46236801085b7) (w 0x17f619c85070da1 0x1064226846d0319 0x194c1e685b11426 0x3ac46289430986)))) (q (q (q (w 0x2ae4008444d8db6 0x4632984190932 0x42385c5971345 0x250c1e682db0d9e) (w 0x3ac26188c50db6 0x1c2c20c4011889a 0x4600885c885b7 0x147c6df8c530035)) (q (w 0x21469c83cd0d7e 0x4407d80eb0cb2 0x105402d8032889b 0x1b3e2cb8d8a8067) (w 0x10540f484f10de9 0x4b41f5838509c6 0x33410f4385810a 0x17c03084bb02a6))) (q (q (w 0x371c20c8a530896 0xe1404285b103d6 0x3ec0758659089a 0xf3400880f71a72) (w 0x33676686fe80c3 0x26344338607136d 0x25c35d80cc83d7 0x17c0f484bb1746)) (q (w 0x196422685c908da 0x120c07b80fb01d6 0x3360088d390896 0x1b3c06686c50831) (w 0x3ec0758659010a 0x66401940cd879a 0x24dc0f584971036 0x23a40f489b70b7a))))) (q (q (q (q (w 0xf9c4c689b310ce 0x33420e84150b5a 0x1964042844d00c2 0x3dc1e685c901d6) (w 0x4469c84fb01f6 0x104c04283b68067 0x26c28b4061883a 0xedc4ad83bb0832)) (q (w 0xf342e480eb118a 0x33601985a901f6 0xcc1c2c5a90cc1 0x33400b851903d6) (w 0x120c27d80f70b92 0x12742578d390896 0x4407d85a900c2 0xcc46283cd01d6))) (q (q (w 0x3c9c2f585868023 0xfc443340338a62 0x18b451689b700c3 0x247c19c883a819b) (w 0xc0c42089b710ce 0x14540dd82111746 0x3360328011019a 0x26320f5c66112fd)) (q (w 0x16a40f580cd147a 0x153c07184e3095e 0x14640168105013a 0x12cc24e803309e2) (w 0x1064209844b095e 0x3362d48011079a 0xf346c38c3d0065 0x2572071cca90b52)))) (q (q (q (w 0xb404e42118d62 0x604108855d033e 0x21542578011079a 0x84c0ee409d8d62) (w 0x18b432d86fe8303 0xe420e85810906 0x8cc2d483cd005a 0x264a108c8c5162a)) (q (w 0x13c42988c4b0376 0x219c4c6823301c6 0x38c1088385136e 0x174c5c240e38466) (w 0x84c36c86370ff2 0x35c449b81dd115e 0xb45298477013a 0xf3472f83fb081e))) (q (q (w 0x38c06684fb0b52 0x8464db81bb10ce 0xf943fe8ce91319 0x13ec4db83390422) (w 0x18da108c867019a 0x11dc72f8d710302 0x1db40118cdd0072 0xf341088c3d0bd6)) (q (w 0x25fc00880cd0b52 0x2dec445418181c6 0x13ec36886670ffe 0x294c04e89370672) (w 0x1af471983fb136e 0x3341e688670302 0x1a7c319409d81c6 0x11dc33b8a530bd6)))))) (q (q (q (q (q (w 0xc72f83fb081e 0xf3406680e3013a 0x27600885730b52 0x194c262833d0209) (w 0x441e6809d099a 0x362400b409d8b52 0x12641dc83cb010e 0x3fc07786530986)) (q (w 0x16a41e688c5099a 0x12745ee40cd813a 0x28b44ad40e3802e 0xeec20985790c5a) (w 0x38c46280ef076e 0x274066852b0a36 0x1a5a0c0c3cd0b52 0x33428d8181005a))) (q (q (w 0x304404ec3cd013a 0x13342578032819b 0x10b421983b90826 0x3c42d488c5076e) (w 0xce06683cd013a 0xcc07184a71c09 0x16a404e8bf5079a 0x152c4de8e728067)) (q (w 0x7ac420898d123e 0x56c48840cd8022 0x3a7406640e39dce 0x381424184fb0d7e) (w 0x2fd421b8d790caa 0x13c407888c50b52 0x130c1e6809d099a 0x3362d486610066)))) (q (q (q (w 0x206c0c0cb2f0dc1 0x10644638841131a 0x1afc0088661019a 0x120c26184cd09f6) (w 0xcc21b8e050966 0x27407888c517ea 0x2102066c3cd0b52 0x2f6c20c41818302)) (q (w 0x60447441eb87d6 0x18b4516898d1036 0x33454b857903aa 0x13ec70284830966) (w 0x1afc2618437099a 0x2740788bf50066 0x16a400883cd118a 0x1314261818c8067))) (q (q (w 0x3360ad8aaa813b 0x3a420adc0f112b5 0x27c4231418183c6 0x2045a9418d939a) (w 0x28da108c033011a 0x1c2c7024213892e 0x3bc1e680ff12b6 0x7ac109897e867b)) (q (w 0x263407780ff12b6 0xcf40d3846f0822 0xcc4d983cd1116 0x84440d80111082) (w 0x105c54b41eb886a 0x1c2c01983cd1572 0x3fc4ad808700aa 0x6a108cc1101de))))) (q (q (q (q (w 0x441e682110aaa 0x3bc07f895b1822 0x34e2108c03303d6 0x7ac17382110ca6) (w 0x8c4d141eb8066 0x17f4109c9b70423 0x219c032814b0dd2 0xb9e008884103d6)) (q (w 0x23a404980f1118d 0x1d5c37586e0867b 0x5c437180c8870b 0x175c0a581350dda) (w 0x32614d8497070a 0x206c046808102b5 0x19449b833d0192 0x4442081eb10ce))) (q (q (w 0x20617380331366 0x247c046c1db1345 0x268c2cb8b388193 0x1940a586e7123e) (w 0x56a09ac0111082 0x4d42638bf517fe 0x20604082e7118a 0x37c09ac4ed1345)) (q (w 0x37e040897f0982 0x330c5ed84cb123d 0x130401680df0cb2 0xff4040897f1b32) (w 0x7ac00888410066 0x41424d89a28103 0x441e688c5005a 0xcc35f81a703d6)))) (q (q (q (w 0x2d6a016c081131a 0x4442080651ba6 0x26dc19c84cd09f6 0x7ac43384c5139e) (w 0x26341e6802d01e2 0x2fec220402d8102 0x37e3738e728103 0x4404684cf0271)) (q (w 0x25fc4ab89a28273 0x196209cc05d0272 0x56e0198bf501e2 0x268c2b2859711f9) (w 0x4e609c815a82e3 0x21042cb8b3901bd 0x268c008808d123e 0x30442658a2681bf))) (q (q (w 0x37c4bf8d9902b6 0x4442083fd0272 0x1072046c08d123e 0x263435f81a70e16) (w 0x37e0168033079a 0x4e601983cd02e1 0x26dc4ee86411429 0x2bcc4d8417187b2)) (q (w 0x141c5cb886683d7 0x23342e983ed02e2 0x15942cb8aaf0af2 0x26dc019802d079a) (w 0x37c09c8d9912fe 0x176c5868f1081bf 0x37c4d141398a06 0x31e44ec813881bf))))))) (q (q (q (q (q (q (w 0x1db41f182da8273 0x37c01683cd1b32 0x37c108808c805b 0xb6016897f0022) (w 0x23d20b8c26d0621 0x81c00d42db8006 0x14840088ac7146a 0xb9e354819d176a)) (q (w 0x210419ec0031071 0xe82173c2e7070b 0x1d41a643b78196 0x67c34c881b100e) (w 0x222c08c81ab06ea 0x8cc173897f1122 0x335c1e486710cca 0x1aa4247865f037e))) (q (q (w 0x5a1dcc1fd0a42 0xed46aa8e5908f6 0xee412384f90576 0x19c45fa83c9079a) (w 0x6fc078848f19ae 0x5e29086a90706 0x17ea123c2bb1cb1 0x242c1768bd1076e)) (q (w 0x91c4a083070ce6 0x1aa42158b3508f6 0x78c54043b98a42 0xc6c1c98bfd050a) (w 0x2504339890b0772 0x6ac2158017058e 0x8cc17680e308fa 0x11ec123830705ce)))) (q (q (q (w 0xee63548521166a 0xc1c1dc85b100a5 0x6ac23d8197048e 0xb9c09f86a9166a) (w 0x822029c0170a42 0x69c74442098d7e 0x69e29086a9040e 0x645fe827d0991)) (q (w 0xf3c33881050d1a 0x191c15d82470a7a 0x35542578b230b6e 0x1aa40298209034e) (w 0x148411982e7027e 0x8442f64053802e 0xff430b8a9b040f 0x5c11982e7027e))) (q (q (w 0x35d4709880a848f 0x70c3c4873d0e1e 0x25d4011899084fb 0x69c0d5819f04fa) (w 0x1aa41c182470cae 0x8cc173813f07fa 0x14c0fe80170a42 0xc642bb810480a7)) (q (w 0x193c26282f1166a 0x231469c86bf0412 0x4fc290801700a6 0x315200bc6a905ce) (w 0x14e17680e30636 0x1b9c4e8818105e9 0x6062ba852f028a 0x11ec23a80e300a6))))) (q (q (q (q (w 0x1aa416382ed0a6a 0xb1c3548180834f 0x2ff408582848303 0x38c0c083930736) (w 0x38e18382c705da 0x38c6fe854f09c5 0x127c239847108da 0x65c56381a70ab2)) (q (w 0x38e35485210356 0x193c26080530d19 0x10ac00b80e313ce 0x25fa029c6a90a42) (w 0x14c39340e39c9a 0x14e3548521158e 0x42e44880031c8d 0x6062f68d071c99))) (q (q (w 0x5a20d3c5331121 0x17c445986390b06 0x22442b9854f1b2a 0x20b40b283510556) (w 0x23242928dfd0582 0x2d402980170d52 0x1a4a0b4cd070302 0x17fa104cd070422)) (q (w 0x222c42080bb0222 0x8240b280991a0e 0x168a04cc0170d52 0x674354868d0ce2) (w 0x82604c852102d2 0x6c15980eb14c1 0x3ec6ca84b9080a 0xd0c1a88bfd0abe)))) (q (q (q (w 0x2640ce85210412 0x1aa40298169060e 0x14e2e4801b802e 0x5c2f88db513cd) (w 0x123c32781bf17a2 0x266354801b0a42 0x33442080bb18c1 0x341c1d0835b12fe)) (q (w 0x5c072890b033e 0x19cc33281bf00a6 0x1aa400d8521091e 0x3932029c099060e) (w 0x14c349803d0a5e 0x5e00d81bf002e 0x114407882910769 0xc1c00b8dfb1bfa))) (q (q (w 0x1484247864f0132 0x5e00d81bf0d52 0x335c346845117a5 0x2f0c346401b8a42) (w 0x444010403d8d16 0x31944f98c048043 0x2662378dd480a7 0xad2066c4b703f9)) (q (w 0x1f1453d40e580de 0x1ebc0a5814500e2 0x291c0fe41698dde 0x4ec3de84408413) (w 0x84663186988277 0x7f2123c055173d 0x131c04042218442 0x164414180c08103)))))) (q (q (q (q (q (w 0x7f2060c0630d9a 0x1a9c2d041d583aa 0x4a4096895a84fb 0x124450e8d7a8507) (w 0x7f2159c9b30536 0xc4c242e79d3e 0x109a17ac98d05e3 0x247c44588670a0e)) (q (w 0xb44cc43078cce 0x20e04181fc8687 0x4a600181291175 0xc1c9c7691349) (w 0xee600189a4876b 0x1a221ddc0031c61 0xc48b43cb93ca 0x2a2c2838b58879f))) (q (q (w 0x172407b885f07c7 0x259c5c58985076a 0x230454543e58006 0x70c07b885f0672) (w 0x16e44c881fd0baa 0x2e2c4c283e50022 0xed42e480030cc2 0xf9e001888287cb)) (q (w 0x26121fdc7470215 0x2d7c4d044059716 0x1a0a1f2c3e50006 0x7f2207c3390a0e) (w 0xf944d1421d843a 0x1d8434644119202 0x17cc6af44138eda 0x107657889b2882f)))) (q (q (q (w 0x222a21acb7313d9 0xc3d243e787ce 0x10dc08544419192 0x10b6220842d0866) (w 0x17da219c5b703f9 0xc6b1443788de 0x112e0018eb68883 0x58a021c0430461)) (q (w 0x12d432441638472 0x8e64ca844e8463 0x2a2227c42b10ed 0x64c41340a9895a) (w 0x118e169873a88a3 0x179201ac0351129 0xc11244718b86 0x11ce4628906844b))) (q (q (w 0x161223bc5c50ef9 0x9fc154449786ce 0x6b630281ac8553 0x7f21b7c66706dd) (w 0xabc0fe44998b6a 0xac615881fc855f 0x7f20e8c1d103f9 0xa940fe41cf839e)) (q (w 0xae615c81fc854b 0x7f215dc2bb03f9 0x16e40fe449b8b5e 0x12de2d581fc894f) (w 0x7f225cc59903f9 0x167c0fe44bb8b62 0x13162d281fc8987 0x7f215ec2bd03f9))))) (q (q (q (q (w 0x8540fe42a7854e 0x25604a81fc842b 0x7f204dc09b03f9 0x22c0fe408f811e) (w 0x1fe03f81fc8117 0x7f2043c08703f9 0x7bc0fe41ed83da 0x7c60f881fc83df)) (q (w 0x7f20fbc1f703f9 0x74c0fe41f583ea 0x75e0eb81fc83a7 0x7f2049c09303f9) (w 0x8640fe41f383e6 0x85e10b81fc8433 0x7f210fc21f03f9 0x8040ff41fd8436))) (q (q (w 0x77e10081de83ff 0x16fa0eec20103b9 0x8042dd421b8402 0x27e100809e8993) (w 0x15f2100cc8b067d 0x9640ee433f83aa 0x87a12cc5790afa 0x7d42c644cb8576)) (q (w 0x13c624c866289c7 0x2d5a19fc4b7067d 0x126433044f9865a 0x14560fa83048933) (w 0x145e1438ddd0575 0x397228dc6ad09e1 0x149610e82ff03a2 0x10b205cc0b900c5)))) (q (q (q (w 0x3c841828b6303e6 0x19c41a88ed48a57 0x20e41f2892e8a5f 0xa9c11d43e58006) (w 0x389c51f42b18562 0x2be00580ae8a63 0x189a0d3c535034d 0x152e260853d9986)) (q (w 0x1d146ba8555923e 0x15663af8867100e 0x39741fb805f0fb5 0x2ec5c343f789c6) (w 0x352271c96f1036 0x25fa027c0d9009e 0x4ac216455d80d6 0x10b22bacde102a6))) (q (q (w 0x2c9a2bbc57517fe 0xc14181835b0caa 0x27340fa85e7020e 0x20c216457993e2) (w 0x1cc30f457d8aea 0x6383835d0002 0x251a2c0c1d1042d 0x4cc18245838baa)) (q (w 0x2540a9458583e6 0x165e075842c8b1b 0x1a622ccc687125d 0xb7c0bb8643030a) (w 0x4ac093842c8b3f 0x24c043842c8257 0x168e07f8b148b43 0x163a253c4a70cc1)))))))) (q (q (q (q (q (q (w 0x153a2d2c3ed03ee 0x9c0bc45a99a9a 0x1046260841082f3 0x78411d82d70a49) (w 0x87c10e82af054a 0xac2292c4c503ea 0xac66ef821f05ae 0x10b22bac0fb0ae9)) (q (w 0x9622d5ce9d1a86 0x3fc21642598ca6 0x130468a45af81de 0x91e02882468b63) (w 0x2b5c180827903fd 0x8ea098c2d90262 0x130c10f41ff83da 0x8722dbc1f50b6b))) (q (q (w 0x9b456245b98376 0x88a136c28b1bda 0x3c42164223864a 0xbfc12782188b77) (w 0xb9676982e48b7b 0x16b41e682590999 0x1e1c092858684b3 0x17ac11685650b26)) (q (w 0x76623681d8824b 0x764251869d09c9 0x161e15d8a7c88db 0xd2452a81ed08c5) (w 0x10cc0f984ca8b7f 0xd3c1db44cb810e 0x171623784e48b87 0x39ba2f2c1070e61)))) (q (q (q (w 0x257a0f8c4c303e2 0x22b408545f78a6a 0x127c289810a8bfb 0x6746cb88ad0ab6) (w 0x3ac07d857c893f 0x13cc2fe4513833a 0x73c72e455b975e 0xaec2df83a108ce)) (q (w 0x20c047842c8afb 0x23e0e784668107 0xc3e18786c90afd 0x15fe0f981330b29) (w 0x922047c353011d 0xae474142498482 0xb5616a8a9886a7 0x15da2cac1fb0cb1))) (q (q (w 0xc946354577978a 0x17fe03b87288bfb 0x181e03f808b0cb1 0x42a187c109061d) (w 0x54216461f8a32 0x10b2007c019001e 0x13941fa801581de 0x51200cc4c117f6)) (q (w 0x3ec2164297852e 0x18ce56b82808c4f 0x20a13dc32d04f5 0x130c0fa82b115ae) (w 0x161e35385868563 0x2ff2320c4b703c1 0x36844f0464783da 0x9bc4d44649858a))))) (q (q (q (q (w 0x18141458dca8c9f 0xd542348a448517 0x8f416b81fe8cb3 0x2bc20ffc301060a) (w 0x40476b46638c06 0x1b6411f4677875a 0x3c15846878eba 0x183c224810a8563)) (q (w 0x112631e86350c9a 0x2104010c0211115 0xc52326c0f70c6b 0x3cd41948e031bee) (w 0x143c24287a30ed6 0xc564ac89ab0f3e 0x206c05d84931999 0xdfc78c468992de))) (q (q (w 0x18dc5d086730c1a 0x17c425680ff1376 0x130c0fa803b1122 0xaf44458ced1346) (w 0x21041c184e70d12 0x9a4188403b81ee 0xeb4194831d06ff 0x222c1b68ced1e0e)) (q (w 0xec18a841f0916 0x19e44b7864d123e 0x104a01dc61702d6 0x337424e851d0c5a) (w 0x247c507841b0636 0x152c07788c71496 0xc5600780ff0866 0xea1c6c1110719)))) (q (q (q (w 0x8d4445403b862a 0xd9c1c6888a846b 0x1d8c3b98044862b 0x33b42a48c910f56) (w 0x1e7c221888b0922 0x26ac0b584cf0cc6 0x19e44d9896f12b2 0x14e2022c03b18b6)) (q (w 0x1fc00c806308fa 0x2e5c07f813307ea 0x27c4514891f03ea 0x152434487a71346) (w 0x124402284e70cda 0x3dc420853f12de 0x10d2022c03b1366 0x19946148367020e))) (q (q (w 0x3bc1e58a4b123e 0x130401680ff0a96 0x1ae40228063801e 0x14fc1c184fb0076) (w 0x11629f8a6e8077 0x11602282e707ad 0x2cf451c8d4d094e 0x3c27d803b0982)) (q (w 0x1b7406e80a48077 0x1a1c0d88145168e 0x1c43ae86f10df6 0x152466687b300d2) (w 0x296248832b1b56 0x130407589010859 0xee01d86c2871b 0xeb6085856709bd)))))) (q (q (q (q (w 0x16c46b48d871b32 0x13042a78573020a 0xb9c2538ae68797 0x2cf451c8d4d08fb) (w 0x14fc27d803b0982 0x1e74445403b801e 0xec26fc9b7093b 0x159e1c186228a3b)) (q (w 0x159a2f8c49b0cb9 0x147424c851d0076 0xd6c0ff8df68077 0x113c44841ff801e) (w 0x1e74441444f8f0e 0x12742b3c0030a3b 0x217c07b88388c47 0x1dac6468f068c5b))) (q (q (w 0x12163cf850f090a 0x143e221848b1549 0x1ae410d8f290b11 0x307c0b88cbe8b13) (w 0x11c708417186da 0x1c1440387170e02 0x1b5447c822f008f 0x185c0b8828906fe)) (q (w 0x14fc4cc81c30b12 0x1ec1c189a31356 0xca418d836d12de 0x247a2c4cced063a) (w 0xacc2c88e7f03f2 0x162422785650d72 0x25bc4d1853f0706 0x14e423d83ef001e)))) (q (q (q (w 0x121421284e709d6 0x14fc676831d0a1e 0x268c43389591356 0x1ec27d8623136e) (w 0xace445803b12de 0x41c16387c702cd 0x152c64f8999123e 0x219c01d82b3005a)) (q (w 0x124478341679346 0x70c02342b38536 0x266436a88f9045e 0x5c4227828906fe) (w 0x139c27582b31366 0xc742878485084a 0x188c676836d0652 0x25bc03d89591356))) (q (q (w 0xec4d181671756 0x30d44d940479116 0x2664377822d0eb6 0xad415b814b0376) (w 0x59e195896f00f6 0x4fc0b385a9193d 0x11c4d1816b0982 0x188c4db803b09f6)) (q (w 0x210407b86c2808f 0x1d7c4414047808e 0x3c040b8c62d02cf 0xec4b384910006) (w 0x8b602380031342 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052963453100305072158937320857631),(1,2040039),(2,1491011),(3,436889300727111688),(4,16711745608),(6,4612235516959246426141),(7,163),(8,15369576601),(10,10537189508),(11,139103321989175),(12,72544072572557131353661572),(13,9445872501804441862332),(14,562197647966791730944219014152751562432537),(16,136343133265945),(17,1139537709519003701),(18,16711680064),(21,15200423381303346397189),(22,16644874441),(24,8560320698771720708229),(25,16175112393),(26,869295345074798742),(27,139103321989303),(29,7932536851990615334952),(30,77380587633869427754631340),(33,9335137994714801250492),(34,75263860419695776814080040),(35,9150553387812377862197),(36,563009331411722288),(37,8855000166910348664857),(38,15385147569556372815908),(39,7674638256168252833927),(41,4612194980714980540447),(44,68723839320117),(48,1116978477884252213),(49,42540427928837834957800355547536957493),(53,16644489303),(62,3210012722241009295368),(63,79723788034088),(64,594280437793124716511207915572),(65,84122438541352),(67,110510113611816),(69,79723788017704),(70,136354811420724),(71,1139511322648936488),(73,110510113595432),(74,84122371432488),(75,905329638242435217),(76,1004416529847599237),(77,110511187370024),(78,14161658060),(79,7379346223155702169641),(81,1032479775422553786822154231825),(82,18777495616063263687289572494531600409),(84,8892253987565024190600),(87,8560325195776761331845),(90,1139534415212847257),(92,62569216823390260020969607),(93,1117002668414541833),(94,1134990673343586328),(95,1030000268751005144916798382121),(96,571996609764312246751929106567),(97,16040190086),(98,1135037413527748797),(100,136354810216500),(101,12819284141),(102,1031427681042202664),(104,557135585493246925617446846596),(111,138555109974217),(112,66498963705999737239085196),(113,16644751415),(114,2213848002167801323525),(116,77380107905922524633079953),(118,29319661219451688064376857),(120,1204276),(121,136349979189382),(122,4259943248836475756883808318666123194986348588),(124,34156250018180890112696342),(126,37780887443024900887068680),(128,508960089576169534),(129,8032114009535053277331163523334206),(130,702645114552483893),(133,14631420108),(142,8523413689382341042342),(145,14967029965),(146,9335137995816192106548),(148,1121514518138265747),(149,100615582834820),(152,8486470648441458442281),(154,1117010919182377110),(156,37783101264014817846616089),(157,963874786144092212),(172,25636069431),(173,125907571359796),(175,68917036863802562450096260),(176,8412706204992325353604),(177,8080543201829485658269),(178,1153060607929049303),(179,126448199704605),(180,1062184593820073212896604299289),(184,126448199704600),(185,93097766131205431198195738),(186,3579082725447782580236),(188,10478165002969921331205),(189,5838675987),(192,139103322161207),(196,123160269398222),(198,227056533823510),(202,436899197472710678),(211,1117016417613045964),(212,563003284097785885),(213,1153045214430617760),(214,37783101327077308130410554),(215,175926223011871),(216,14906410425567597305909),(217,9445872497402972512308),(218,9445872482559699771552),(219,4169419077551399559209),(220,37783101282018769519419433),(222,176478126530639),(223,139101174472756),(228,30528587007531225048227865),(229,279807093602304729303834894341),(230,1080925487582584861),(231,95118829191208),(232,95118829854760),(233,125905692565544),(234,125905154768936),(235,125905155432488),(236,9445818463005751959728),(237,127008962437172),(238,774709854475821097),(239,1026915284114505769),(240,1026915284114505781),(242,9445872508401713119451),(243,125908712800453),(244,139104328851662),(245,58491711198744486762382038505126961177),(246,100617059360808),(247,96218475716648),(248,1085494518957334568),(249,100616522227752),(250,127005875298344),(251,127004801294376),(254,8560081975006121230376),(255,122108259965006746925654056),(256,7748189980808468422731089551130654),(257,1121528263644545149),(258,131957436063921),(259,1139547059529121845),(260,139104932995112),(261,4612194980716792422441),(262,54504352009753514187713982967000145928),(263,1771072098453726347272),(264,549473241480249366),(265,1116976278793805877),(266,128104984256552),(267,792724804889280552),(268,1044931881714614312),(269,9150666052578913615913),(270,1044926384022028328),(271,1044931881714384936),(272,1044931881580167208),(273,169333179768885),(274,594283158466672309414565298359),(275,60479649841214),(276,307041168638452088749129302044),(278,72543482177602703619268661),(279,495426199137542169),(280,8892344059556766269576),(281,15101255881),(282,11438098254145329209369),(283,68726725001276),(284,1139543209829343284),(285,102266259734690),(287,1441321209911746605),(289,61146779990770190921103793021832724496),(290,1031445275578392782),(291,14429528199),(292,1657386790648520749),(293,4058720595963330093081),(295,105016045478050),(296,508960089105965078),(297,77380587498732848208527522),(300,75264081870698852899004457),(309,124830741505233141583503385),(310,911213334036886345598858813481),(312,3726481021160122425366),(313,1139537705760907317),(315,8560329707621518287023),(317,864776898751209525),(318,9335137974920974434356),(320,72544072541029185182908548),(321,1117010915356762244),(325,13577312598339336134697),(328,1013428127752880263),(329,13577366650331427348521),(331,3568500366793346710363913095028888925565558790),(336,262462633281657466569179332624),(338,106114751782952),(339,132503030849576),(340,477902587829124472164515381380),(343,106114751766568),(344,8892371093251708624936),(348,106114751537192),(349,132504104607784),(350,132503030603816),(352,1139543211977138364),(353,1080969476504428688),(358,4169256917176542240776),(359,1085494519158644788),(360,14646976032994075500562),(361,12282388532),(362,1017933926738911284),(365,1121520016971981000),(366,103366039478324),(368,633901773564576422044139577501),(370,2213847999418284032008),(371,16711983144),(372,12684927028),(373,103366039732276),(375,1080949679992610869),(376,16711942240),(378,1835104),(379,68725987049534),(381,1261048029516054533),(387,1116992773616017505),(390,307041169708493862060008423452),(391,3568273057008357710963401692832154461266821124),(392,4132570614954423861292),(393,9445872497405053116589),(394,9150021953708620177433),(395,8560329705974398378119),(396,1153060609606557853),(399,30527885995226527219130397),(400,9335137974922853499040),(408,114859759342613973703311405),(414,16711352344),(415,8892362092100639424552),(416,30527406325835765505056793),(417,16644644964),(418,1139514621251829812),(419,77380587593326032367927453),(420,106115557072948),(421,9335137989766461972532),(422,238045945315336),(425,7121298999745717608488),(426,25636069407),(427,1040432131183157383),(428,35737819324445),(430,14648255073431599702020),(431,4169401049958750584873),(433,122113314206249757130022941),(436,9298275936097328668697),(439,563009331411722271),(446,1040437629077045423),(448,105016045519022),(450,1245208),(451,26296534901074886576562205),(454,127008022667396),(457,136904634278012),(466,124825723337736277412986884),(469,436893148011290649),(470,8486529212832760299667),(471,1153060608667033757),(472,2251609936497299083896645445173292),(473,26643038307),(474,16711688316),(475,9445602263833681199277),(476,16913473660),(477,16710819895),(482,14647012049144898576388),(483,1459221259950268420),(485,626467181230566012400698425397),(487,16711598134),(488,131957436178623),(491,1026932878649892996),(495,1468216364308684806),(496,1585320401323024457),(497,4612194978516494098461),(498,16710631448),(499,30),(504,68725986730013),(505,4169401060404647763993),(507,315820422545363654568992668773513369501736),(508,549710364806472495737670254724),(509,1031448024357421262),(511,122113314174702019548659741),(512,15238055567003514880087),(513,520010610647883790508777593888240679993390),(514,136904634277984),(515,12101455965657785245703),(516,16711860310),(518,139104932995304),(519,14020088505352818434077),(520,118210453250183),(521,9445872512798283079868),(523,9445872513900143452333),(526,9150665984950156206142),(528,123709756727431),(529,1567320846489067548),(531,549492487027613727),(532,15053020595190753755202),(534,9798992004),(535,74961333839365354610475068),(536,16711950460),(537,132506789158952),(538,549473243091083286),(539,136354408931537),(540,436896997912944662),(541,77682782190777489442808000),(542,8560329696077853892743),(544,1121518367436030152),(546,59152937974807478921969944492704645156),(548,5192918377281037429373716636500143),(549,16980582496),(550,1080989819751440537),(551,9150670555079096615127),(552,9445602261083559796881),(555,1135037413527888044),(556,995409880348672136),(557,138554371768461),(559,1139543211641413805),(561,7121267465752837111860),(562,47833654960135),(563,103366375276596),(564,210015110438991),(565,1860048774350102601),(566,5192893616968319584907547135623313),(568,33853944789819433645621292),(569,76473118411319672397496521),(571,33854018531760832929873966),(572,32039744282049511516610585),(574,9187487477632655720488),(575,124807187562548),(576,1139516820879081524),(580,227057540194335),(583,9445872513898734166068),(587,391848905736118294),(588,16712081448),(589,136904835899432),(590,136347830984757),(591,9445818456959444590745),(592,1116961433239167036),(594,9445872508950931677236),(595,16711753768),(597,109412279697460),(600,552187755378171936426568073356),(603,132506789388328),(604,128108608659496),(605,128108474212392),(607,77380587498725151291490356),(609,132506789404712),(610,128108608430120),(611,8449478085502699847732),(612,8855486620552901754921),(613,8892235973168259457064),(616,96718677764131257546350633),(618,8523265057398753345686),(619,1085491220019945617),(621,77380587593326032367927348),(623,138555108630581),(625,99141067694259250158682137),(630,1040449725517078678),(631,15827855904980976943130),(632,140754200436776),(633,1153045214363574432),(634,1040457422702567571),(635,122608030015634),(636,563000535318716469),(645,262472305979671133941301526556),(646,626470506366834265832541364386),(648,1040449723704950919),(649,1013416031312617512),(650,1040435979809374248),(651,89469402851418128572129288),(653,136905372475432),(654,126452226334773),(658,4685801179857093704432538341515304),(661,9224227821399357554728),(663,1153060607526183069),(664,9335137994716076277824),(667,7932987261437885997188),(669,1117003217700716560),(670,9150553449942033555613),(673,1085494519158923462),(677,1117010918578249885),(679,702645114888028213),(681,614071458125209349542170599505),(682,1117010918578036790),(684,948337031426422608539454529561),(685,1153054010859249824),(686,16644751542),(689,1139543210634780829),(691,136897586798645),(693,138555177050236),(694,4612194980714175078429),(696,1396252227618119705),(697,85772108619829),(698,100616052613256),(699,7010586994712637522066),(700,1860113651978657832),(701,25636610095),(702,77380144655275139453583400),(703,968374534258720808),(704,6494033127949890265128),(705,15385147569556372758569),(706,968378385771323432),(707,9335137974920638832680),(710,720660063086321704),(714,8855477587511029678212),(715,10268754052),(716,1572928),(717,138546787024920),(718,9445818460256972906672),(719,7748643125496265559990538594394135),(720,110510717607976),(721,122060220416157),(722,8781695141206379520040),(724,8117513234126059266101),(725,7932924208294323699844),(727,1286278),(728,1035946125218201734),(730,8892371071810090893352),(731,8892371075659052679208),(732,1044926382142193701),(733,8993669172),(734,574461306725703301763538632744),(735,7121294493397645951016),(736,5838921759),(737,9445872482560102498477),(738,7933045822529713258646),(739,945893788581395292528247603231),(740,1253428),(741,1135037413527748780),(742,562997786338320406),(743,495443792129089561),(744,25636610158),(747,1441214007528095761),(748,1117016417613095127),(751,65804249997893968256935446047940362281),(752,8523395679379461947524),(753,64987510945757365258231833),(754,680076532638957593),(755,15238051037014466945046),(756,1860034479222153238),(758,1753174),(759,131951664087172),(760,140754200338472),(763,9445818456959310553295),(764,119996218165282677155110930),(765,1080994217999302828),(766,1711436584052023349),(767,18610672720312785016853357644136726537),(771,1080944184649654312),(772,1648379043718479918),(777,9150287690827794350133),(778,9445818460808271995045),(780,436899746758729750),(781,1387177408398270493),(782,1441283829670617148),(783,139103053660364),(785,8389140533),(786,911213333594141958286417928200),(787,10268852358),(788,982999348172468244482850267161),(789,17614238568164833406926900441416704025),(790,15435268120),(792,9335137974922383736992),(793,72544072541029185183072388),(794,136349642842165),(799,1391748627990749209),(800,72846377589229610902921256),(803,76471679385118693282562088),(804,1720475674110771251),(805,1878068121400131634),(807,274854727617041208801543684126),(811,131948912115776),(812,63473172379736678123431753461499527199),(820,1724938037689229353),(821,1711436585125765173),(826,68723839303711),(827,18777495616067495185957677275210530860),(831,1139536614907371670),(834,1715933584797696041),(835,238048629923885),(836,1117002668415131673),(848,963870386554085509),(849,1116961433239167029),(853,16712081633),(864,1769950938648330244),(865,136349911359541),(867,15680038727219794739205),(868,1823994134176776196),(869,1842008532686258180),(872,1878069770264739893),(873,188570405363734),(874,1769972931565568044),(875,3514653),(876,3547445),(879,562980193548099609),(882,13134568224770857803817),(885,3449113),(887,3514649),(888,3547417),(889,3219739),(891,154487893975119),(892,9335133488917089820806),(893,3547421),(894,3383583),(896,3547423),(897,67798376576657329583401236831404630082),(899,3252519),(900,633901772789227622173950418969),(904,3449129),(905,3481897),(907,3547433),(908,84633957858852359148658713),(909,14794766178158820032578),(910,1783483730447679532),(911,14942340130748496445506),(912,1819512527466643500),(913,1842030525603495980),(914,15237560094622271291418),(917,11252991316006586122306),(918,3252549),(921,3121461),(927,3137817),(930,3547447),(932,16644251676),(942,3547457),(944,1139548711078707401),(946,436899747228860438),(948,16980582593),(949,3318109),(950,139104865722574),(953,3449161),(954,3481929),(955,3514697),(959,14610298737421724516418),(962,3579028678404768735254),(963,1085494519158989007),(966,227054990114838),(968,3449175),(970,3514711),(976,1387177408264028189),(983,3514721),(984,136905372770497),(988,3416421),(989,3449189),(990,117657945956486),(995,227053513662486),(998,436896997912944648),(999,227065795158071),(1000,72845455382635813050351751),(1003,34156139337704901708029969),(1004,3481969),(1008,391848905400557590),(1009,3210012724991399206937),(1010,4422080338314117699579800034803847),(1012,13135468948546837192745),(1015,1878056573977665577),(1021,7221384604042931439801549088538628),(1022,136354543149262),(1025,6003756667088091475635693833732100),(1046,9335137989766461898914),(1047,6247244621162532862840330510475270),(1059,113810326364294),(1062,9335137994714264248482),(1065,131957436039345),(1073,4612194980717128286281),(1077,14905446626656480772125),(1081,1121521666641133632),(1084,34156213124698790678741033),(1091,11363649245956354228265),(1096,136354073264332),(1100,4612194980714980483113),(1102,30528070408617471045214230),(1103,131957302001805),(1104,1116993323170717828),(1106,14906410421716555046953),(1107,9150665977801719750681),(1108,1040455223410835663),(1109,139104932921537),(1111,1387177408263913501),(1118,109413420802182),(1123,9150490364358582894632),(1125,68723839262749),(1127,62871706672328035255042184),(1131,4612194980714644938793),(1142,2150116177182228783602249391816713),(1145,16912449632),(1149,127008022913159),(1152,1040449725516685447),(1154,4612122896731656716317),(1156,8412152194057900466201),(1158,8486470657789723353222),(1165,1387177408666705956),(1170,2150098845719447346883892655210500),(1182,562997785868541983),(1183,127008023060503),(1186,37783101282029214879703069),(1192,8412706204991989809284),(1193,59152694578462176571797440854736879652),(1197,136349240836228),(1205,188022595969046),(1213,436899745752383536),(1220,12101424440460393652249),(1225,563003283292323869),(1236,262462633466165444101101944862),(1238,8892402629996791210129),(1244,1441187618913443871),(1245,76473782579684604398510133),(1246,2892057),(1247,18858385500),(1249,25636610110),(1250,210015109963807),(1251,25636266046),(1254,3383639),(1255,139103322128580),(1256,3383607),(1257,2398355985748178911254),(1259,3416445),(1261,4612235516962065317968),(1262,563017030879158364),(1263,563017030409396301),(1264,25636094003),(1265,193522435891229),(1267,9335079445721226248392),(1268,194067963502614),(1269,188022327238678),(1272,3383679),(1274,968382783818088601),(1275,4612194984565083340848),(1276,37783433377478385121067088),(1277,99136086627477144262221829),(1278,1540278906014392345),(1280,3121473),(1281,130302598029444),(1282,3137889),(1283,25703489616),(1285,67077592064092),(1287,35738154885173),(1288,1603336998251692068),(1304,262470492037476332793527459884),(1306,139104395993248),(1308,14765711556),(1313,27649646672),(1314,262470492037476332793191841836),(1317,7933005284632488460420),(1318,100617260548159),(1320,436899746289098777),(1321,1135030266232430748),(1322,869298643609600052),(1324,15089828501747556081668),(1326,3416373),(1327,1387164214124494889),(1329,1026935627428962436),(1331,11806479192864413949969),(1332,8043748802220925706402),(1333,1139547611097202752),(1334,25636331582),(1335,15034212557),(1336,508967236401610800),(1337,9445746393866841890961),(1338,175926222905385),(1346,1040449725516660871),(1347,1391681012522254396),(1348,4169419059958408093725),(1349,1711436584387518493),(1352,4612235510912603635741),(1353,2531625),(1357,136902150586440),(1359,3726481021160122425352),(1360,4612194980716792438815),(1361,175926222913567),(1366,47522050972915565068371924547673440273),(1369,563017030140698653),(1370,562985690300932113),(1373,175926222970928),(1376,37782916652445147639242774),(1377,1116940540370673717),(1382,208915598639164),(1383,193521630584905),(1385,8892344059559316570269),(1386,436899745752399932),(1387,118209782268051),(1389,1585329197751697481),(1390,4612235516959917588540),(1395,8412724226537056411780),(1396,153941761531912),(1397,193521630584849),(1398,1787965337157812228),(1401,15090697708023262289945),(1403,1261030437330010129),(1410,1139543211977056457),(1412,1441214007528054801),(1413,3579082725450735714312),(1418,122060220416132),(1424,188022327025683),(1425,1085491218744877213),(1429,391848905400516633),(1432,1085491219013312672),(1435,1135044011402985664),(1437,2629913),(1438,122060556394658),(1441,193520556695625),(1443,122414069741461539647537158),(1444,508960089106333764),(1450,1261048030589820950),(1451,563000535318757431),(1453,1927609366165815349),(1454,391842307055493139),(1455,16712081601),(1456,89464237222577360865640473),(1459,14020088513050473963612),(1460,15385147566807593812028),(1461,14020088513050473570349),(1463,549501284194312233),(1464,131957436039359),(1466,292766964349345814),(1468,8523364146487838040226),(1470,1067478469435760772),(1471,13134590742770001485897),(1472,396187059518215414764439674916),(1474,14020088505352482988085),(1476,2150128559605231334346751075393563),(1477,16711950529),(1479,12886466733),(1481,227065794846775),(1483,16107413638),(1485,123709756727494),(1487,14430027926),(1488,1117010917370028164),(1489,16711983305),(1490,37783433354955438107828260),(1491,109413689344135),(1492,7379260619023351980057),(1496,436899747228794902),(1499,77378373745326065200660625),(1500,14020088513050473963580),(1506,87971199107205),(1509,77380144655277889642840224),(1514,1044962122310688903),(1516,6247316433774291003500496737894441),(1520,77380144655275139454468148),(1521,1040432131183132807),(1522,1540278906819698713),(1523,563000535318757407),(1524,131403921899695),(1525,2878016373705731522564),(1530,1089588),(1531,562985691576139807),(1532,210019003187251),(1533,1080982120351064196),(1534,1139516821281816738),(1536,139104932995273),(1537,210015110414398),(1538,210015110045727),(1539,166076572593621139793249456820525677772841),(1540,1135033560404074557),(1541,9445818463007429746864),(1542,68723839205407),(1543,250083535267882063511752671273),(1544,1286196),(1548,15385147566807594008612),(1549,12101573072442572177416),(1551,60477501997087),(1553,11363649245956488470569),(1554,1400675013006606377),(1555,1139540462862303411),(1558,16712081637),(1561,1720545485649076249),(1562,1441214007528095785),(1563,202317723689008),(1564,215421213909605466986906886161),(1566,16980336836),(1570,292760366138728456),(1571,193520556793885),(1572,123323420617485105863606301),(1576,138555176222816),(1579,16643514423),(1580,139102315454665),(1582,1261055726500126728),(1583,10537189489),(1586,1711436585461653564),(1590,1711436585461653596),(1591,9150611950002038906972),(1592,14094969864054763257903),(1593,9150670546281594167432),(1596,23623114829),(1600,105011749855324),(1607,12101424440460527869977),(1608,14905478176593689419829),(1613,56826646978078644729682147108987281412),(1614,10920927381589449711621),(1615,127008023060630),(1618,210023566729366),(1619,15238397761402102521878),(1628,9445602263833748308143),(1629,21542944830),(1632,9150584977888808198276),(1633,968389382095954055),(1636,67074571878460),(1637,549474892828336157),(1638,53331682861064),(1639,391846156487041046),(1641,1139540462862303419),(1642,8781690634858913194150),(1647,28253036566),(1651,8191322758107861549202),(1652,68725987049532),(1654,35738154868767),(1657,16980582641),(1660,563017030879158301),(1665,193520556646417),(1667,16980582625),(1669,9445872513900143747292),(1671,76473450290564167573381265),(1672,1585320400316342301),(1675,262463237744553761983627837444),(1677,4612122918174616682518),(1679,9335178527112722612397),(1680,1085497268072390820),(1681,3579060207452061687830),(1684,1585329197751697425),(1686,139104932995301),(1687,67076719607870),(1688,77380587570808584925880382),(1691,1040435979809603719),(1693,12101573059248096747537),(1694,508954591950872584),(1696,86441627476100410050322454),(1699,563003285842878486),(1702,14765670533),(1706,9445818456959444811977),(1707,1085494518957596873),(1716,118211594543254),(1717,3579082717203190243353),(1719,16980426977),(1722,1396146124611641369),(1723,14899929286),(1724,122060220809351),(1725,1441187618577842207),(1726,14899929223),(1727,2287643990609361059862),(1730,169328817659957),(1731,139102650998985),(1734,138003609215111),(1740,125908847091913),(1746,122060220588185),(1747,100616455241875),(1757,22951944259),(1762,14020088513049064284205),(1776,87971199082632),(1785,15386372553602752987186),(1786,139103456469188),(1789,139103322169540),(1790,139103322169477),(1794,1044949476249731207),(1797,762648444787387580321118060597),(1800,89471357580214822426968070),(1802,10920792269752002215943),(1807,32038674285319895036256262),(1811,141304224686144),(1813,136343804354589),(1814,25636085819),(1815,9335137992515777699993),(1819,391848905400557593),(1821,1387137825308483613),(1825,6247289199093352929150955132665884),(1830,16643711031),(1838,869299743725289634),(1848,1117016417277452433),(1853,12987624830557859094620),(1855,77380587539282836839481501),(1867,1540281106178498585),(1868,1044962118283944007),(1873,9445602257236141539471),(1878,1044962118283944035),(1884,27649056790),(1885,508967238280945744),(1892,139104932921569),(1893,8782545821618991665833736719802374),(1894,140754200338633),(1896,8818584112559025389730),(1900,136345280765975),(1901,1117003218775326857),(1904,8855482117502895767718),(1911,132506789404744),(1912,1387137825644027909),(1914,35738289143859),(1922,508960089106096153),(1927,9150274191577006022788),(1936,124807321936022),(1940,1153060608063275196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695699 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x317c66181b7122d 0x217a159c4c10006 0xef44c882b3063e 0x268414d8a391b32) (w 0x13ec11682b38006 0x2b9a01dc0470076 0x28e46a6865b0b4e 0x300434f84c1167a)) (q (w 0x13ec4d2803b001e 0x11c00186230a7e 0x11e6b789848077 0x3142116c03b0895) (w 0x8b601d822d0ace 0x4c600180130261 0x35a46cc83c90759 0x15cc2a781050b62))) (q (q (w 0xc2608a391a9a 0x1a940be855a820b 0x32444e9417d8582 0x247c08382c706ce) (w 0x26cc140876b150a 0x3bc0be8423085a 0x5ac4d586791bfa 0xec116898d0982)) (q (w 0x8b426f822d1346 0x75c01881fc8077 0xc5c770842d04ee 0xc60fa84b90aca) (w 0x1b0a0ebc9f11805 0x163201dc22d0076 0xdb421741fd8336 0x26cc19581a71116)))) (q (q (q (w 0xc5af892e845b 0x17ac22442778076 0x1da401242b59a16 0x227c07042b78076) (w 0x12c48e40e18d22 0x2ea4487404b936a 0x36640258f0512e2 0x3c144b3404b89f6)) (q (w 0x2e5c0018cc31342 0x6e448b431d8982 0x12c4d089a51322 0x28e41de8003063a) (w 0xc41c84fb020a 0xc4c28277056e 0x2cf451c8d4d08fa 0x12e00784fb0982))) (q (q (w 0x47203bc0770485 0x22444d183ef03f2 0xebc2978e7f0bea 0x13ec49b83511e52) (w 0xb8466a4105801e 0x158c448860f1346 0xd44794852f105a 0x64c070411d801e)) (q (w 0x4744d987d71036 0x19cc08289990386 0x14bc1d783190ba6 0x24dc4c684fb06a2) (w 0x171428640e18076 0xf540f3853703b2 0x21346858e0b0ce2 0xec27d85310bd6))))) (q (q (q (q (w 0x2974453800f0982 0x25bc03d814b0dd2 0x41601d8937005a 0xf2a08ec70912dd) (w 0x6e62668d4d16f2 0x3840828999023a 0x1304420898d09f6 0x10d2070c00f0096)) (q (w 0x1994445811106ea 0x8448f41058632 0x386025884101c2 0x152c08ec8a712dd) (w 0x476016811c83b3 0x297a0fcc7450ae1 0x4744cc82438c7e 0x26340ec891f058e))) (q (q (w 0xec0708e271082 0x3c144b7411d8096 0x6e213bc02d03b3 0x7640dcc00f0982) (w 0x24fc4b741d99082 0x26644d18f0504e2 0x76448f82c704ee 0x38471389b3023a)) (q (w 0x21044c6803b09f6 0xa9465c40e18096 0x7661d5888a823b 0x3c2a584510d11) (w 0x9c4082891e84e3 0x2b5a082c03b126e 0x13da018c03103ea 0x7d400c818315ae)))) (q (q (q (w 0x39741bd89a3014e 0x1d146ba891f06a6 0x1a243d980ff0326 0xd444b784910a92) (w 0x60e007888b1366 0x181452e866f1c85 0xdd4117873d086a 0x247c1638d750222)) (q (w 0x13ec44581830a96 0x5ac33c89ab126e 0x26340828e271366 0x12c400c41058076) (w 0xe6461389a304be 0x16141818e5d06f6 0x4c00581f30266 0xad2009c00f06a2))) (q (q (w 0xaec68584b70ce2 0x660078e27105a 0x1c72099c029078d 0xdc40c2886b02e6) (w 0xf145a3810306ee 0x51403880690212 0x1bec36c86f1199a 0x1a624885490f66)) (q (w 0x35fc52e816f05bd 0x35d408883750e7a 0x1a44b74103858e 0x222c081891f0372) (w 0x14144ac89ab09f6 0x384082886709fe 0x12c4c689b31082 0x22440fa8cd480d3)))))) (q (q (q (q (q (w 0x188418989a30c02 0x47433985d30476 0x79434686911e52 0x15243d687d91366) (w 0x7d44d14173801e 0x616081888a8307 0xbfc18282c50bc9 0x397408e81ed0636)) (q (w 0x4144338185123e 0x117c713884101c2 0x24dc27d8069105a 0x1a6007803b0096) (w 0x149456b8093118d 0x222a070c00f03ea 0xc5c5cb41058dbe 0x1a220c2c4b90aca))) (q (q (w 0x11444d1818501c2 0xec49b8105123e 0x26dc007850710ce 0x7960828840830b) (w 0x3aec1e286030efd 0x25bc24881cb0f0a 0x268c07f8bfb193e 0x222c13b89990baa)) (q (w 0x25644d581e5123e 0x141c43384fd0a06 0x1acc0c289b3136e 0x12c4c6884100d2) (w 0x8640e98e5c830b 0x5400781f30b0a 0x72e15d84b701fe 0x25bc40d80bb000d)))) (q (q (q (w 0x16dc0178218800f 0xaec4d184c303ea 0x1c0c980ce805f 0x15410b8e5d04ae) (w 0x7cc2c283d900b6 0xbc5d0842d09ca 0xaec082891f0982 0x292c26e4007801e)) (q (w 0x3c260800701fe 0x13040178950800f 0x10b2017c105123e 0x29bc01780ff0996) (w 0x2634082891f000e 0x1c0c18ad6800f 0x26dc082891f0396 0x219c01d893709f6))) (q (q (w 0x1e4c689b70a0e 0x268c2c98565062d 0x3fc00a86df123e 0x1cfc324402f936e) (w 0x268c0fd8a9f0296 0x5403d86df123e 0x222c36f891f1742 0x14f44b740559082)) (q (w 0xbc4cc80ff00aa 0x219c44586df123e 0x61400384c10a0e 0x26344208069136e) (w 0xdc48f40078096 0x17844d14017802e 0x130427d8d4d0b52 0x14d4122402f801e))))) (q (q (q (q (w 0x2fe43d040378a66 0x1fb436c89f10306 0xdc4cc8bb90ff2 0x13ec4458103123e) (w 0x5c4db83390cce 0x2104017803b126e 0x12e4d9800710ce 0x1562608d79172d)) (q (w 0x18ca02dc6df123d 0x1b7c48f89a303ea 0x26dc26080ff1116 0x12c01d8937002e) (w 0xba025c0071082 0xbe00384fb006e 0xbc19c88d71331 0x26dc4d9804b10ce))) (q (q (w 0x1c01d8937002e 0x130407f8cc0805f 0x1c4c3ba820c8097 0x247c47d8b9680d3) (w 0x24dc00b89b70dbe 0xbc44589a30076 0xfe2017c0071082 0x13046a685a90ae6)) (q (w 0x13ec2fb80cf801e 0xec49b80070d62 0x3c5694185805e 0x65e0cb855a8397) (w 0x24dc00386b1030a 0x6161fe802f0076 0x130c31e84531471 0xaec35884fb1346)))) (q (q (q (w 0x69c254803b126e 0x616003802f030a 0x200c05083c30d8d 0x1cd40a08109021e) (w 0x1fbc45786e90e1e 0xdc08189990386 0x17dc445881b019e 0x13ec433833909ae)) (q (w 0x1ac400b89b712b2 0x8cc4b7818500f6 0x1c01d8937005e 0xbc35881971082) (w 0xbe003803b126e 0xec49780071716 0x2cf2003c02f0006 0x10442cb402f801e))) (q (q (w 0x13ec050c4c11a9a 0x33e01d8937000e 0x33a081c6b10ab5 0xec003813f07ca) (w 0xf645a4896e800f 0x16a427083bd09da 0x26344d984c1099a 0x19541e882248077)) (q (w 0x41c2728303060a 0x2ec271814307b2 0x1ebc73d40cf9366 0x2a2c01887f701c2) (w 0x268a087c9b3000e 0x3b442c8403b8076 0x397417f865505ae 0x2e42164185801e))))))) (q (q (q (q (q (q (w 0x85c0c281d11742 0x1dcc06782b90c0e 0x2b6c3d987ab0de2 0xc456b80e112de) (w 0xfbc010891f03ea 0x26cc00384c103d2 0xec420898d1346 0x25bc2ea83428077)) (q (w 0x1ea43fc8adb081e 0xce46c286d10db2 0x2e4087891e8173 0x219c01d89b71346) (w 0xee4d9898d000e 0x1c56d81f90f65 0x8ba05cc96f1366 0x222c02e858f0c02))) (q (q (w 0x327c26283e918be 0x26344d989a30172 0x5cc0098b968173 0x25bc24889a30062) (w 0x14b405c891f0a96 0x21041a889b3131a 0x4144db40138076 0x31ba01dc8410026)) (q (w 0x268c00389b30062 0x4c4db803b123e 0x302c3b64013931a 0xaec00c84b70bd6) (w 0xe8200cc3831c4e 0xee00783050c8e 0x117c2f9846d0ed9 0x389c15d803b1cba)))) (q (q (q (w 0x2e600784c10706 0x2ff40f68039042d 0x2e45d0808b0576 0xbf42c040cf801e) (w 0x22c06783a11cba 0x389c15d80b91742 0x18c40d1800f0706 0xfc44db408b801e)) (q (w 0x2634010891f0116 0x86009884110ce 0xe8472e817f08bd 0x389c31a891f0c62) (w 0x4c15d838306a2 0x3612045c00f0042 0xcdc38e40b9950e 0x7944db40cf864a))) (q (q (w 0x744130410f8116 0xb6401a842d0156 0x1614182830103da 0x1bc40a181071902) (w 0x152418d85d30f66 0xaec3338ce913b6 0x25bc40d80bb0926 0x2ae6408352806b)) (q (w 0xd401980e11345 0x1c674831b0156 0x22c4db810f123e 0x263442080130042) (w 0x1ecc3a282348027 0x24dc4d9896f15b6 0x18a010c007131a 0xd649b852d0d72))))) (q (q (q (q (w 0xd4031c4f9136d 0x840098937000e 0x24dc420835910ce 0x37447640218026) (w 0x18640a582670616 0xe2c11f81770722 0xc3c44540358656 0x1a1c0a5804100e2)) (q (w 0x1ecc3ae86f10c32 0x25bc4d9849115b6 0x26ac4ac898d126e 0x152c4334041800e) (w 0x8448f80411c56 0x864208013126e 0x24dc0038d6b1115 0x9a408485fe8083))) (q (q (w 0x1bc41c781450296 0xca411387b30eba 0x222c676836d0a8a 0x25bc30b8959000e) (w 0x4c010898d126e 0x38ac49b40219082 0x247c66180148117 0x219c26080ff0082)) (q (w 0x263442080210116 0xfcc4b740138026 0x26641638242802b 0x2645d04021805a) (w 0x7a45348d6909ba 0x8448f81b90a32 0x26642b689b71b0e 0x1c4338015005a)))) (q (q (q (w 0x26cc009898d1082 0x52020c00f0982 0x26344d98013000e 0x8448f40159082) (w 0x210402080150a96 0x29444b740158026 0x26340098021800e 0x35a43b640419082)) (q (w 0x41c088891f0372 0xc42045c4c11082 0x278434a837708c2 0x297c2a386430592) (w 0x29744f887b31c76 0x1c37486e70de2 0x26601689990c2e 0x1d440d84b318e5))) (q (q (w 0x22c04c814100ca 0x21044c680131116 0x1d600a88670082 0x70c03a8993136d) (w 0x219c020802d1332 0x268a03ac013131a 0xd1c20982ab0b3a 0x24dc2968e2706a2)) (q (w 0x1b7c2aa408b801e 0x104445808b136e 0x5603a80151082 0x152c4f08341123d) (w 0x2664445836d0ab2 0x210400a8021005a 0x4e03a8013131a 0x268a00ac32d19d1)))))) (q (q (q (q (q (w 0x199c05c891f0062 0x5c4db8339000e 0x512010c8670026 0x1bec36c86f10b3e) (w 0x1a0c3f689f10ff2 0x39c42af40318672 0x67c53984f30ffa 0x2104018888a8083)) (q (w 0x5c4db89b30baa 0x844cc80070026 0xdc02a402190ce 0x31b40fc87f88063) (w 0x148c42080311332 0x15600389b30026 0x2b5c03ac2811345 0x22e260818301fe))) (q (q (w 0x26dc0458055123d 0x24dc0108013002e 0x222c2cf81408043 0x1b5c3ff87f90db2) (w 0x2d6c36886810dde 0x199c42080070672 0xc4105899880ab 0x1c02a88670a46)) (q (w 0x26cc0098017136e 0x844b7884100f6 0x3c11d4021926e 0x22e0078a5480ab) (w 0x2f2a04cc00f17c1 0x3c5fe40ab801e 0x386007834481bb 0x94a084c00f176d)))) (q (q (q (w 0x3c318410f801e 0x52e0078a68828b 0x39720b9c00f0955 0x3c25f4177801e) (w 0x60e007882c82ff 0x13520c2c00f1a1d 0x3c26d41a7801e 0x74600784508373)) (q (w 0x131a0e9c00f1629 0x3c42341e5801e 0x7e6007824e83db 0x9f2105c00f08c5) (w 0x3c190420d801e 0x89e0078a4a8433 0x202117c00f07ed 0x3c2d14081801e))) (q (q (w 0x8ee00785aa846b 0x15f211fc00f0a49 0x3c2df4243801e 0x3e00785bc848b) (w 0x8600982330041 0x4c49b801706d1 0x65c433424f9082 0x24dc01086b1049e)) (q (w 0x10405d41978026 0x1ac4445859f0282 0x1b6437888410042 0x1fb44f887f90df6) (w 0xce400386670d02 0x4c49b8017136e 0x65c48f81cb10ce 0x8600989370042))))) (q (q (q (q (w 0x13c06a80c31359 0xe9c0bb825b04ba 0x1ac425a819f0212 0x4c11980208187) (w 0xc206ac6c30043 0xc606a80130a4e 0x4444dd86650869 0x841b68841141e)) (q (w 0x42403a891e8213 0x37ec0778b7d1116 0x35400984c11bfa 0x199c05c40318062) (w 0x1c01b804b123e 0x4c2918021065a 0x206c35a80e88097 0x2e143fc875d0bae))) (q (q (w 0x148c02589990baa 0x35401889b7065a 0xe0c00980071366 0x1c25040318042) (w 0x1d60be80128097 0x26dc010832d0095 0x8cc01880d500ea 0x7b40f440138026)) (q (w 0x4c49b80a10822 0x3ec27a842c8043 0x12e6a6838c8063 0x26dc4b784910c25) (w 0x8601089b3131a 0x130407d82830269 0x1b0c010801300eb 0x2e63e787ec8043)))) (q (q (q (w 0x247c0978bc50719 0x1a043fc86d90c36 0x26dc19c89a30cce 0x1c49b80b5033a) (w 0x1be403140b58026 0x4c00384c11202 0x85a031c0b5123e 0x20c16183f5117a)) (q (w 0x2b5c182830313ea 0x18c09781f503fa 0x2d41c180131346 0x19fa031c8670042) (w 0x186c4db86f9025a 0x303c3aa899914ba 0xb1c44583651372 0xa6c1958013123e))) (q (q (w 0x219c01080b500c6 0x1be44db40639366 0x4c6d288fb045a 0x219c05a80631346) (w 0x2e454540218042 0xe41544063936e 0x8641d4821701ba 0xaec0cc8095036a)) (q (w 0x18ec21b8d768073 0x2843b6860b07de 0x4c71384c30576 0x219c03189370042) (w 0x1db40254063931a 0x130448081ed0982 0xc4227404b8026 0x2412018c4c11202)))))))) (q (q (q (q (q (q (q (w 0x4c01889990386 0xb1c4c6802110ce 0x268c031804b136e 0x1044486404b923e) (w 0x1db422f40638026 0xb1452689e08143 0x1fb436c89f105c6 0x4bc4c68a8b0ff2)) (q (w 0x2844db83390026 0xc46b489990386 0x8415888670982 0x4c0978063034e) (w 0x40a018c9370096 0x4c49b8031033a 0x232c4db40218042 0x219c71580208063))) (q (q (w 0x4c07b801300ea 0x54c07380828027 0x12e30080688043 0xdb45668a0109a1) (w 0x201c2e34063865a 0xbcc39e87450f72 0x2694431899080d3 0x1da403ac0031342)) (q (w 0x286009800705ce 0x8d407f80450999 0xd442f84c10a5a 0x1244378894b0eba) (w 0x2b6c3d986d90df6 0xd6001899d1342 0xd435b85f100e9 0x4c29f8003125e)))) (q (q (q (w 0xc41c80a1000e 0x294419e40358026 0xd60098007006a 0xd601a80090025) (w 0x11619686851599 0x1d601a844b0025 0x220a050c0030809 0x24bc4c885d506de)) (q (w 0x314400182e70142 0x1fe43ae861c8143 0x24d419680b5959a 0x2844c58b8b0173) (w 0xd4009800718a2 0xdc0e9407580ea 0xbc4050cdfd0a42 0xdc28f810a81ab))) (q (q (w 0x18c44140378a6a 0x2d449a4063925e 0x148c5c5827b00c6 0xbc416d8037005e) (w 0xd400380d518a2 0x2d603a80130006 0x1abc62880630171 0x132432d82f11d92)) (q (w 0x1d401a8007016a 0x217a01ac0130006 0x4fc00183e502ce 0xd403ac0f700c7) (w 0xc4d040358026 0x52c2378d76816b 0x366461e81e908e6 0x2e62608c59079a))))) (q (q (q (q (w 0x35600984a70069 0x26440e185d51749 0x1da44d28ba30cce 0xff432b8003125e) (w 0xc119898481bb 0x4c00380dc81cf 0x264206ec0d5006a 0x40e4d080e9836e)) (q (w 0x264468388990ad5 0x40c4d08003130a 0x1ada081c0031746 0x14fc76685ad0172) (w 0x14b415940b98706 0x11454489a510be 0x11605c80031322 0x130466185af05dd))) (q (q (w 0x1c1e78045006a 0x4c01a80d50206 0x4c01a80e701ba 0x1160098499006b) (w 0x2e600182091349 0x35601a8b5f0025 0x11406ec00714a1 0x11606a89271056)) (q (w 0x35402286ab1255 0x2692022c0350026 0x33cc01a4015802a 0x3744b340d58026) (w 0x4c01a84990006 0x1d740d7888281bb 0x31441968acd0ff2 0x4c001800701aa)))) (q (q (q (w 0x2f2003c0dd008a 0x1e022800701aa 0x4c01a85b30cc1 0x1e0098075000e) (w 0x15e440d87a715d5 0x219c082891f03a2 0x8c4db86b30a0e 0x25fc4d9853f1346)) (q (w 0x28c2009c841000e 0x1f8c39785dd08d6 0x140428487a1001a 0xd619c82c70cce) (w 0x8ba022c00701c5 0x3b842c5822b0c22 0x1d62b284b903ea 0x319205ec0071346))) (q (q (w 0x35619c87a10e66 0xb6409b805f0449 0x180417f83050caa 0x20144e185d106b6) (w 0x1edc17d87fb0f2a 0x222c08985790dce 0x1c4b7897f1356 0x26cc00b89b71082)) (q (w 0x50a02fc1f51332 0x17c4d140dd8176 0x2634022891f017a 0x81a009c9370026) (w 0x3b4445405f800e 0x1c4d9897f0922 0x7205ec84112de 0x1dbc36c89d70cd6)))))) (q (q (q (q (q (w 0x10fc4c487790ee2 0x33a071c4470886 0x1b643258d850766 0x17343cb878f06e6) (w 0x38c28584e912d6 0x199c1638119006a 0x101a01ac07b1a7a 0x7040998aed0eea)) (q (w 0x51c17282cb0dda 0x1cb419c807b01fa 0x22bc5498e1081c7 0x38c08b8a590382) (w 0x14243bf84290e0e 0x222a071c07b0a02 0x2dac335871d0002 0x275c4e687dd0c4a))) (q (q (w 0x1dc43b787770e2e 0x110c21f840b0ef2 0x1c4bf89ab088e 0xd343cb40018cce) (w 0x13a4445811317ca 0x34f407180010a16 0x25fc2b4803500f6 0x26cc4ac89ab000e)) (q (w 0x4c02f89b7017a 0x301a01ac84112de 0x2f633384fd0a06 0x15bc38181e31d59) (w 0x1ee43ec880516c2 0x1e3c3c987950e2e 0x1c8c4458be50f2e 0x428584e916de)))) (q (q (q (w 0xc9419b89a3017a 0x7242ea88d70ada 0xd44cc821b0386 0x17c4db86671a7a) (w 0x25644b7801300f6 0x25fc4d988411356 0x84c4bf4001800e 0x19e406f4013800e)) (q (w 0xc0c0328ae8806b 0x1fe40fa86f1047e 0x3463282c5123e 0x1754333833901aa) (w 0x21c62f400d9332 0x26cc082891f047e 0x1ef4181405f90ce 0x24c46382d9010e))) (q (q (w 0x35600381f5047e 0x268c01a800d00bd 0x26cc0008013126e 0x19c70a400d9082) (w 0x27f41bc405f87be 0x17c003897f020a 0x1b543a587671386 0x1e3c3ea87ff04da)) (q (w 0x70c1fe85830e1e 0x26ac46b8325066e 0x180c33485d080bf 0xd44cc85d500be) (w 0x21040008013001a 0x19d444540019366 0xd624e8012801b 0x44c1bc40018002))))) (q (q (q (q (w 0x326c17d8d850446 0x1c6c3a6857b1386 0x27343fc86d90de2 0x11ac4d5895913e2) (w 0x199c00086810fda 0x25bc003897f1082 0x9aa02fc0131366 0x19e4bf84b900ea)) (q (w 0x323c14983dd105d 0x26ac4ac8c7100ce 0x27c43fc86d9126e 0x1f643f987730fda) (w 0x25fc33386810fea 0x26cc24685db000e 0x222a071c99912de 0x17c0718b7f17ca))) (q (q (w 0x1fb44e688411346 0x199c34087f30f76 0x25bc4d980010026 0x34f202fc00712fe) (w 0xdcc0d6848700ee 0x46421a867d1462 0x19c48f87ed0fa6 0x25fc4d5895900ea)) (q (w 0x25bc49b86671366 0x1bc45794077800e 0x2914214857b100e 0x256403b807b1a7a) (w 0x268c4d9897f1356 0xc944cc800712de 0x4c0008841066e 0x1f6407a407780be)))) (q (q (q (w 0x1fb43fa89f108d6 0x256403b85d516ce 0x26cc000897f1356 0xc94003896f0cce) (w 0x1de009805f066e 0x19e4d1800700cd 0x3fc2c880db0b29 0xf741e0860115da)) (q (w 0x26244fc891f07b2 0x19c00e85df191e 0x107c19289ab12b2 0x1fe436c87ed091a) (w 0x1fd43ec87f30ee6 0x26cc33385db0cfa 0x219c003897f12de 0x21044d185650672))) (q (q (w 0xa8200ec0130002 0x27dc6388d3b0dca 0x1f6400e8999077e 0x1fd44f887730f76) (w 0x123433e87ed0fe6 0x44d580770bb6 0x25bc49b86671366 0x17c19b83251082)) (q (w 0x35448f401d8026 0x19e406f8841020a 0x37c4cc88d700bf 0x11a410040678cf2) (w 0x35203bc3371aea 0x19c03b891f0fd2 0x1d1436c89f10f76 0x2d9c3fc87ed0fe6))))))) (q (q (q (q (q (q (w 0x256406f89990baa 0x433386791082 0x19e4d180131366 0x26643f4805f0025) (w 0x1b644d1867901be 0x19f43f987bb0ff2 0x24dc00e80670bb6 0x400986671366)) (q (w 0x5740e388ae803b 0x26a43a586f30d82 0xc2c08c811706f2 0x3a5c59089c30af6) (w 0x27344f8872512d6 0x25643fc87ed0db2 0x25fc25e86671356 0x37cc067405f800e))) (q (q (w 0x10d44b583730f1e 0x12f433382c70232 0x270c2bd89a880cf 0x1de4e689f11d2e) (w 0x1b9c03d8c5d1115 0x19c48f807500ee 0x17f43408dc51332 0x26ac4b7805f18da)) (q (w 0x199c4d980011082 0x744d189370026 0x2d9a033c00712fe 0x19e406f899900be) (w 0x210400e80670cce 0x1a8c4d980130002 0x333a000c0010026 0xafc06140138656)))) (q (q (q (w 0xaec713803a803b 0x17e0b180548077 0x26dc445805b1081 0x268c003897f0046) (w 0x1004373814280b7 0x16c0fa85b700ca 0x24dc00082bb0986 0x268c44588410226)) (q (w 0xe92033c00712fe 0x29744e689eb1de2 0x19c5aa86e90dce 0x430b895912de) (w 0x25fc44588410226 0x3bc4334067800e 0x16dc04988c707e2 0x268c01189b700b6))) (q (q (w 0x25fc49b80010576 0x11da049c067000e 0x1bdc4f8818d0af6 0x183402f40c38dce) (w 0x2244053845b0c6e 0x64c054845d01b2 0x206c21484b3057e 0x52457b8af300ca)) (q (w 0xcc4cc89df0186 0x199c1f88d4710ce 0x8c77789b700b6 0x19c1fe80931346) (w 0x430b89ab12b2 0x25fc4458113126e 0x333a011c841000e 0x25fc44581130672))))) (q (q (q (q (w 0x263400b89b7000e 0x16e42089370046 0x24dc02d8b2310cd 0x19c011898d0002) (w 0x8e1868a508003 0x2492000c0350001 0x27344b5403586c2 0x27344f5888680b7)) (q (w 0x1ba4373805f94ba 0x1e9c36c8ca680cf 0x1c4bf85490f66 0x24e4d9896f0922) (w 0x25c21e8de10279 0x152440d84830332 0x13143c687a715d6 0xdd4176897f1346))) (q (q (w 0x1362053c09b1116 0x271c34d81e31d32 0x27444e689f105f2 0xa941cd810e8153) (w 0x7dc2cb40c3873a 0x13ec07d80c3043e 0x26c0cc881b1a52 0x13140008937136e)) (q (w 0x7dc2dc82e28187 0x30c6f086a112b6 0x1314054872f0f4e 0xb1c176897f1366) (w 0x24c04d888b06ea 0x2a64d18001000e 0x30e48f823f1345 0x449b809b0152)))) (q (q (q (w 0xbca054c093005a 0x308c39789d118ae 0xb4067c999058e 0x302054c0a90126) (w 0xd5c1f681fb0caa 0x3ec45080eb12b6 0x3562ba81990183 0x35404880850bdd)) (q (w 0x247c048c0011346 0x24e49b80930152 0x2540cc8ea301ad 0x15240c1881b0906) (w 0x2ec43d384fb1a06 0x2a64b782bb0f1a 0x86448f814d0075 0x389c054835b06ea))) (q (q (w 0x78201dc9371116 0x782054c5c301f6 0x2a42db80af0c2a 0xec04d84330442) (w 0x415d8e2712fe 0x6600389370032 0xe944f581c105c5 0x1ecc3d386d9139a)) (q (w 0x247c0c2881b1a06 0x44ac896f008a 0xee003897f0c2e 0x302054c033019d) (w 0x5140c289a302a2 0x401d80a9123e 0x24dc4db80930032 0x24e0c783068077)))))) (q (q (q (q (q (w 0x182054c2af00a9 0xee01d800101ee 0x1c030ced912fd 0x33e2bc8a42815f) (w 0x12444d180af123e 0x1c4bf896f1366 0x1e9c2bc89a281ab 0x48440d891f1a06)) (q (w 0x389c2c3888b0072 0xec49b89b701aa 0x1c4bf896f0002 0x26642ea82368073) (w 0x268c28a807506b6 0x20a03ac0071366 0x268c2db81f51b4e 0x48448f80750576))) (q (q (w 0x1c4bf80391116 0x401d8107126e 0x222c09080c28073 0x26c003897f005a) (w 0x24dc01c80758002 0x18401d40398076 0x281c6524061800e 0x26ca06ac34f1a3e)) (q (w 0x345a06cc96f159e 0x1f641aa89fb0516 0x1eac3d689f10ee6 0x46c08f80d90f4e) (w 0x256406a89991116 0x69c11e84911356 0x26cc003897f1346 0x2c2a06ac10712de)))) (q (q (q (w 0x1c84364807302f2 0x222c08d811f06aa 0x1bec4f887d90516 0x219c3d987a70f5a) (w 0x35427d852d15b6 0x25644d181a7047a 0x12444bf81071356 0x247c003896f1366)) (q (w 0xec49b89b700c2 0xf8c3a440398072 0xe44b789b30002 0x268c20b81a68073) (w 0x340c3d389f1194a 0x26dc71381851036 0x141c3a44061926e 0xe4057891f00c2))) (q (q (w 0x401d810712de 0x8f418586d481b3 0x69c25e84ef0f92 0x122c4d184770c12) (w 0x17442bd854107c2 0x1fdc4f887af1386 0x199c06c86810fda 0x44d5895900c2)) (q (w 0x1c4bf896f020e 0xe4057891f0c2e 0x256a01cc9370076 0x268c060808501d6) (w 0x25c4458121123e 0x25fc083800101f6 0xe401d8937000e 0xee33d80bc8073))))) (q (q (q (q (w 0x152438f846b0f4d 0x1244435850509fe 0x13fc1b98676810b 0xc8c19a80850a0a) (w 0x26ac4ac87490922 0x25fc4d980390002 0x1e9a04bc96f000e 0x26cc04b8adb1726)) (q (w 0x25e4b7800712fe 0x1c4bf8ed90031 0x268c04a85b4815f 0x340c17c881b03c6) (w 0x1d143d7888b0242 0xd6c4e18807100a 0x2bc4db8093073e 0xbb416380970576))) (q (q (w 0xe418d89370002 0x24e003897f12de 0x26cc24880cf1345 0x34c204ac97f12de) (w 0xd6c0bb81830be6 0x26dc71383a1023a 0x1d2204bc9370576 0x25404b80af8672)) (q (w 0xc6c0008093123e 0x1e9a049c0070072 0x2142a48605031a 0x13ec06a87490922) (w 0x24dc00089ab12b2 0x11448f80930072 0x25fc4db896f1366 0x2e240ba4085800e)))) (q (q (q (w 0x1cc58583c1004e 0x1c74114888b06ba 0x1f64716828b0492 0x1eb44e689f108d6) (w 0x25640428adb0f4e 0x24c24880391356 0x25bc003897f1366 0x34f401d8d2e804f)) (q (w 0x206c1d1807906b6 0x1acc43381d1031e 0x199c19c8325066e 0x25644d980270cf2) (w 0xc6c49b80011356 0x25fc29f896f0072 0x11448f8093000e 0x340c1d287a6804f))) (q (q (w 0x41c450881b003e 0x25644db8061030a 0x2bc30b896f126e 0xe4022891f004e) (w 0x9e003897f0002 0x404d802d0185 0x29a01dc937004e 0x9c0008075000e)) (q (w 0xee4d9803b126e 0x1860138091126d 0xb1c090837500d1 0xec0e18061123e) (w 0x222c4bf89b312b2 0x9c003802d1332 0x24dc03a8018805b 0x664db802d004e))))))))) (q (q (q (q (q (q (q (q (w 0x4841ba8c2505e5 0x26dc02189991116 0x24dc01c831b004e 0xb1c003897f005a) (w 0x53c79040198032 0x16740608d57072a 0x247c0a281851346 0xe418d84130032)) (q (w 0x26dc0168e27004e 0x222a00cc001126e 0x64003897f127a 0x3ac76d8574805b) (w 0x9c016891f0077 0x6419c8867031e 0x6600089370072 0x199c14d8cbb071d))) (q (q (w 0xb60758626804f 0x3c3a00cce2b0031 0x643a440398112 0x81410f40198002) (w 0x1c2ae40438836 0x6413989a280c3 0x26da034c00712fe 0x206c14f832b17ee)) (q (w 0x222c4d985750336 0x644c68513126e 0x219c034800100c2 0x1d6075808280e7) (w 0x20a039c00100e6 0x6440108575024e 0x18400c898d00e6 0x144c00040218002)))) (q (q (q (w 0x1ce0308019131a 0xa1c10b8641043d 0x24dc0108b8f17ee 0xb40f983051116) (w 0x644433832b01f6 0x644c680610aea 0x8603989370002 0x142414a87011559)) (q (w 0x30145f38bf7100e 0x26dc010810706da 0x206c433832b00d2 0x25642ba819b0322) (w 0x222c03989371356 0x400c898d00c2 0x2b0a010c00100ea 0x25fc00b89b70672))) (q (q (w 0x219c00c898d000e 0x222c61c881a805b 0x4003897f0336 0x1ce0108019131a) (w 0x24dc0398a350061 0x644c68867005a 0x201c3028eca8063 0xd6c01f89c314e2)) (q (w 0x25645e28577013e 0xce4030819d1356 0x644c68017136e 0x206c24a8021053a) (w 0xe64b780010072 0x15d401c80fb1141 0x2634030819d01d6 0x26da01cc0010032))))) (q (q (q (q (w 0x841b6802700d2 0x26cc01c89371116 0x582013c0010e92 0x69c12a825d1a42) (w 0x157c07d809d1142 0x1ac40558b310356 0x9c0008061033a 0x17a01cc019131a)) (q (w 0x2e04387870d020e 0x70c31c82870a2e 0x11d42a18999018a 0x2cc43fe854d08f6) (w 0x84003897f093e 0x18401386b10156 0x644c68001033a 0x9cc4db83390072))) (q (q (w 0x1e4003897f0032 0xe64b780211036 0x8f4238836b1385 0x34840dd81dd1236) (w 0x2b344cc850901f6 0x27c452e89d70fde 0x1243a987550ba6 0xe449b829914ce)) (q (w 0x185c01080011036 0x9cc4db8339004e 0xe6003897f0032 0x7600e800d126d) (w 0x9cc4db83390072 0x2634003897f1346 0x219c01380610032 0x2662013c00101ee)))) (q (q (q (w 0x24da01cc56d089a 0xe1c024c9b7002e 0x644c6888b127a 0x17e433800712fe) (w 0x4013819d0075 0x2662030c019131a 0x3324321844d181e 0x18449b832b06da)) (q (w 0x402f891f1116 0xa740138019131a 0x219c010881b1366 0x18607b800080bf) (w 0x3bd4607405f80be 0x2664195829906da 0x8400b8033126e 0x17c0138019131a))) (q (q (w 0xce40d88671116 0x67401d802d123d 0xcc4db8ab5126e 0x401380211116) (w 0xb640d8019131a 0x222c55a8b23126d 0x17c0168e2f136e 0x263401080011036)) (q (w 0x2662016c0270032 0x5c22689371512 0x644c680270042 0xce43389b30002) (w 0x219c0198039136d 0x400c898d0042 0x9e03089b3004e 0x740138031123d)))))) (q (q (q (q (q (w 0x28d44db88670672 0x2634016819b004e 0x3ca00ec0010032 0xe24198828917b2) (w 0x1ffc3ae86d913ae 0xcb4602836d100e 0x11448f81cb126e 0x26dc333801d1116)) (q (w 0xb40cd8027146a 0x401089ab12b2 0x245a000c019131a 0xc42f892f06b2) (w 0x2d1c0ff40198002 0x29428289bf15aa 0x252c4ce89a106be 0x434083832b0006))) (q (q (w 0xc4b38013022e 0x76001892f1072 0x400183f110bd 0x9e3b480008043) (w 0x217c013801d0031 0x400384090006 0x269200cc00105e2 0x261400080030042)) (q (w 0x18c00080030032 0x1c20440198002 0x704072401d8002 0xc1c9892e8043) (w 0x129c00040278002 0x36ec52c8c48805b 0x27343ec87af186e 0x2dd43a987590eb6)))) (q (q (q (w 0xcac010829b186a 0x25ec08b80348063 0x18ac009817b15aa 0x840188955134e) (w 0xb6013832b005a 0x2642018c00107ca 0xc54488390022 0xb401881cd094e)) (q (w 0xfc400e80190002 0x4001885e8023 0x4617a80110033 0x2016cb8b0001) (w 0x440168031804a 0xce2188000805b 0x220a01ac0b50001 0x19d4441403980a6))) (q (q (w 0xcc000832b0006 0x4600c802d0022 0x6624880ed1105 0x27340d88b21168d) (w 0x1ecc3d3875d0de2 0x252c24884650a92 0x245a016c003133a 0x129c4b3403b9c6e)) (q (w 0x18b4001802d008b 0x14e0b58003130a 0x2e5c30c84831c09 0x14c008405f879a) (w 0x9c00380010812 0x32443f780be80a7 0x83c03786c90fc2 0xfc4ce894b0536))))) (q (q (q (q (w 0x26440e18b5d18be 0xb44b380ff04b2 0xb32030c0030a5a 0x1fbc64886c900de) (w 0x2d740308119017e 0x96401f89910386 0xb44b380ff18be 0x14b4001894b133a)) (q (w 0x400384090022 0x2003c02700a6 0x3fc12c40278772 0x1e0038026805b) (w 0x1e00382f10001 0x5ac00080030c59 0x268400380278022 0x1e01980010006))) (q (q (w 0x27c45b5857b0cb1 0x351c3d487a713ae 0x199c08981390a92 0x26144b384911106) (w 0x4001894b133a 0x42538007003a 0x14e08988828067 0x259a019c0330069)) (q (w 0x7400080030032 0x2e8c4c840358066 0x7aa030c00311ae 0x1da031c6e90f52) (w 0x17c3d381ad0232 0x13ec4ee85451416 0x26744a5802d0b5a 0xc0308337064a)))) (q (q (q (w 0x18c2c189910cce 0x17e001899d1296 0x25ec4c884fb0059 0x17c196829b1132) (w 0xcc00e80350006 0xbc40008011000e 0x400189a10002 0x2e2c0184011804e)) (q (w 0x1a008c0010022 0x1e00880010ace 0x460018b8b125d 0x9e00380b90001) (w 0xb600084f1000d 0xc01686ad125d 0x72016c0070002 0x2018c02d1c6e))) (q (q (w 0x14aa018c031079e 0xc043648651003e 0x333c083810d03fe 0x267402c846506b6) (w 0x9c19680031296 0x74000802d0062 0x9e0018044803f 0x245a00fc001003e)) (q (w 0x4001899d08f2 0x24ba016c01d003e 0x4001802d1536 0x7401d80070c2e) (w 0x387a016c0010006 0x19c12089f11c5a 0x2d5410782650dce 0x11940e1807b113a))))))) (q (q (q (q (q (q (w 0xc029801c8063 0xc400e40338002 0x26444ce82ed003e 0xc003802d0f62) (w 0xc49780330002 0x16c011402d8002 0x10e45aa87850dce 0xb433c80530026)) (q (w 0x7400f894b133a 0x2292009c0010006 0x43421486c9037a 0x13f40108ccf14b2) (w 0x269400a832d0a06 0x252c00f84650026 0x740008003133a 0x14744d24013805a))) (q (q (w 0xb40098047002b 0x52009c0010006 0x2a6c4b3892f1802 0x1c30b80030026) (w 0x12b408540078002 0xc00889848027 0x400383e4802b 0x40018170803b)) (q (w 0x5a2000c01d000e 0x306a003c2ed000a 0x2a200ec0710052 0x2d0c38f401f854a) (w 0x187a010cd11188e 0x8cc4b640238a52 0xb632284448053 0xb52018c0010b91)))) (q (q (q (w 0xcfc0f380550002 0x1594167878703e2 0x21c20c40338002 0xf340ad84bb07d6) (w 0x2f5410e40358002 0x16ea01dc4b903ee 0x116000857f17ea 0x492023c0011821)) (q (w 0x2fd404040538002 0x16e1dc89b680b3 0x210202fc1310475 0x268a030c03105ce) (w 0xce17389b30066 0x24dc0228315123d 0x25bc03080330922 0x268a019c03505ce))) (q (q (w 0x2fd44ad803b05ce 0xcc0df80f108fe 0x417381d500b6 0x256c1e982908067) (w 0x26346fe8dfb01e2 0x13041738033006b 0xe12019c00100b6 0x14c4d1403b8062)) (q (w 0x1d62030c05b00a7 0xd9c55d88790096 0x268c2b281db123e 0x124449b829b00f6) (w 0x4046896f1366 0xd401d803300c2 0xd6000805b0982 0x2682025cba30011))))) (q (q (q (q (w 0x34b4260804b0bc6 0x2844c240618006 0xec01a800300c2 0x162019c03300b6) (w 0x12440ec40358002 0x2634046896f1366 0x14c01a891f002e 0x16c01980311082)) (q (w 0x16c01987690002 0x268c0ed806a8067 0xd6000803312fe 0x126c20640538772) (w 0x38413c800e80b3 0x75416980cd0276 0x942007c0010936 0x261448b89a10232))) (q (q (w 0x164253800f0012 0x102401d80030062 0x14c01a8d070066 0xc00c89a0801f) (w 0x3c696804b130a 0xcc204803b0006 0x3e02980351a0e 0x25f200cc0311081)) (q (w 0x45fa40298052 0xd602388448067 0xc1a025c04710cd 0x3c0b5805385da) (w 0x5cc5cd40598096 0x268c45483fb0842 0x25fc2608059131a 0x1f202cce4d0002)))) (q (q (q (w 0x164064405b86ea 0x1861f280598002 0xe0c031c203001d 0x18602c8c2d00c2) (w 0x35f421681291071 0x2e8c03082db006e 0x16400185ed0066 0x11c548885e80c3)) (q (w 0x245c4c283670cce 0x19e00780590006 0x245c33c8c0916ad 0x304401b802f09f6) (w 0xc007806705b6 0xde00080591746 0x19e4d085e31309 0x164001803712ed))) (q (q (w 0xc3d8892e806f 0x162034c03700b2 0x1304033406b85ce 0x1645d180090006) (w 0x1a403080590022 0x162004c03700d6 0x162004c0090812 0xc48b80090776)) (q (w 0x30b402c400980b2 0x17b402f82e6806f 0x402c82d317ea 0xdc29f806280bf) (w 0x22030c38300b2 0x79409d405f80be 0x17c2678061004a 0x400480590062)))))) (q (q (q (q (q (w 0x17e14d8c0c8013 0xdc05a80031106 0x54035800f00b2 0x152004c0590012) (w 0x4175400f99a6 0xde0008348802b 0xb4a02cc00101e1 0x417440618002)) (q (w 0x19e00081be80c7 0x22a034c00108cd 0x404c406b8002 0x1c600080e080df) (w 0xb42039c00108fd 0x424040758002 0x1f6000890880f3 0x123a040c00105b9))) (q (q (w 0x425240838002 0x226000817e810b 0x6e2045c0010365 0x4105408d8002) (w 0x24e000859a8123 0x8e204ac0010419 0x41a540978002 0x26e000813a8133)) (q (w 0x23a04ec001039d 0x4121408f8002 0x286000857e813f 0x268a000c0010489) (w 0x2a8a052c92f1716 0x128c00940a78536 0x1f1c75c401381a6 0x24dc48f888b0222)))) (q (q (q (w 0x20421640a98032 0xcc21640ab80b2 0x1f402240af80b2 0x2405480311082) (w 0x82054c98d12fe 0x2f61b18297137a 0x337a003c0070eb5 0x8405e87ab022a)) (q (w 0x1c55d8363051a 0xe3c0638148800f 0x27a43a986e70a92 0x562010c3670f8e) (w 0x17ea05ec549140a 0x19c041868f0d4e 0x89c5cf40bf8012 0xa12060c03300b2))) (q (q (w 0x14e402a847b054a 0x2fc33886731b1a 0xabc04e82168187 0x13040188ce6813b) (w 0x11bc22c40c580b2 0x89c0618023018a 0x30402e809d00ae 0x1642d08033085a)) (q (w 0xaec35383a08187 0x405540c580ce 0x13a000c0610142 0x2c1eb8a6308aa) (w 0x11c029404f8012 0x247a029c9b7131a 0x263403e80530002 0x2a4018884112fe))))) (q (q (q (q (w 0x13144d140538012 0x19c01e8397043e 0x128c3f2403d8012 0x8e01185290a32) (w 0x9fc3388a030025 0x8c0c180830d22 0x2bc065800b00fe 0x1a9c15d80670002)) (q (w 0xc404a81a3018a 0x206c036802a8017 0x1f9421486cb077a 0x5540b689f1082a) (w 0x11bc0dd84ff0a0a 0x84434c801f08ba 0x1d846c68015084e 0x194433286710ce6))) (q (q (w 0x304065805d007a 0x361c04383eb0186 0x2c43389ab12b2 0x19c057803f131a) (w 0xdd401888410222 0x564458001123e 0x27c42b0840300e5 0xfd40fb85910f72)) (q (w 0x18144d187a90f4e 0x152408080bd0c02 0x544b78491083a 0x4057891f06ea) (w 0x26cc033899912b2 0x244c6888b0016 0x11c054805312fe 0xc44c6884100fa)))) (q (q (q (w 0x2e24c80018012 0xc0c00ac1f3015d 0x40058b368047 0x28e4573802e8017) (w 0xcf2015c4c11a9a 0x129c015403d8062 0x1c444402b8012 0x13ec6b58035110a)) (q (w 0x245c01e802b0412 0x10240028003004e 0xc022892f0002 0xbc4000800b0812) (w 0x294c22040078002 0x35340af400b805e 0x9e004800b0982 0x2c0138a530311))) (q (q (w 0x1da40238001094e 0x420480070002 0x197c21d8660800f 0x20740d488288017) (w 0x9e03e882b0126 0x20fa005c00b0001 0x2c0188c0100fa 0x240008a9b000e)) (q (w 0x1f401888308017 0x2e00480070016 0x184015c0330475 0x1c0188027005f) (w 0x1322013c00900b2 0x11c013866119e6 0xff400080070006 0x1322013c0090016)))))))) (q (q (q (q (q (w 0x9c32f86610d5a 0x4001800b07fa 0xc4c28009000e 0x4c4017400b8002) (w 0xf92017c829004f 0x14e004800301d2 0x2c0298031005d 0x1c03e8001000e)) (q (w 0x400189850012 0x244cc40018bda 0x25ac230872a800f 0x1b4c2a482a318f2) (w 0x84120826913d2 0x2cac2e78367092e 0xbb400289ab126e 0x2e00080190232))) (q (q (w 0x1a3c043862f043d 0x10cc038808d015e 0x1682010c0550ce6 0x84153821f00b2) (w 0xaf406b40218866 0x4dc40d805700a2 0x844b780591a06 0x6942a484fb0906)) (q (w 0xd6c3d381071762 0x268c17f85790606 0x23c0308047002a 0x133c4d989b7123e) (w 0x400c813f0016 0x24dc559804a8017 0x2e005802f8cce 0x2c00180b91341)))) (q (q (q (w 0x2c24c8b3680a7 0x2642005c0530cf2 0x2acc42f40538012 0x176726800080ab) (w 0x1b663c85f90efd 0xa3c197862b12f5 0xdac1b0871c80e7 0x1fe3378cca80fb)) (q (w 0x1bac3d78a6d00d9 0x1d5c3ad81bd13e2 0x1fc38e8a750ea6 0x1f4036c07302f6) (w 0x26ac4ac862900e6 0x24dc00080738096 0x2d2005c00b0032 0x1f600583b919e6))) (q (q (w 0xc023866700a9 0xc497807d0016 0x44c5d8400b8016 0x13ec1d0888b06b6) (w 0x19c3538099012e 0x26cc726891f136e 0x400580311082 0xc2419d83b080ab)) (q (w 0x277c17b8a0b0eca 0x199c28381951a36 0xc2419d864e80fb 0x33a450582f70226) (w 0x11c433850700fa 0x644ac89ab1332 0xe0c02a866700ba 0x15600480010016))))) (q (q (q (w 0x203ec38307c9 0x24203fc0550776 0x2474041c015011e 0x22aa048c51b136a) (w 0x2445af89b50992 0x2454d83fd0006 0x24603f800b00aa 0x24e001851b1341)) (q (w 0x11dc19d832700ed 0x282c67487a704de 0x217c28389e305ee 0x277c3e6894b133a) (w 0x1ec3338383008e 0x2a6c03e809300a6 0x15403f80910006 0x173a005c0010016))) (q (q (w 0x408c8b2b01f2 0x6402ac3670016 0x14ec06b4077926e 0x9d4248827f12de) (w 0x206c27d84830112 0x2bac2a28549034a 0x268c2bc82ff0f4e 0x26dc0238015011e)) (w 0x185c35c8019027e 0x1dc48f80610016 0x778002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835094),(1,2040039),(2,1491011),(3,2031716),(4,229),(5,15033303137),(6,136347830984764),(7,9335115471767989502124),(8,16711950400),(9,72845824204910803681378440),(10,12282290216),(11,139104865755329),(12,2031640),(13,9445872501804441862332),(14,99136086609449549197156357),(15,106115355779112),(16,76473450412171253788229672),(17,100617260548136),(18,16711680064),(19,136903627563049),(20,1080987613143941192),(21,118209782366354),(22,59152937974805060812076298202421510180),(23,136352327770209),(24,153),(25,133),(26,245788),(27,12953559213),(28,8486065285989000552508),(29,24),(30,2039832),(32,9445849982156366422161),(33,594283460734899088633894076456),(34,14429904936),(35,157),(36,136354542354496),(37,2031644),(38,15385147569556372815908),(39,7379584935378174484615),(41,1884260),(42,1008859647207464985),(44,147),(45,391843406231576584),(46,16644833335),(47,563012080190693407),(48,1499315),(49,1548453),(51,16980123837),(52,12617965732),(53,12953559214),(54,65798935966957986979006765200545390617),(55,1153054008711504032),(56,16980091054),(57,9150021957556910759961),(58,1787960941527588882),(59,9150593972437907152936),(60,139101174423716),(62,16711688216),(64,12617924741),(65,139101174423592),(66,1153060609002799277),(67,110510113611816),(68,1153060607593136300),(69,1153060607593136293),(70,1153060609002799278),(71,139100503253032),(77,117660496355480),(78,869289846979493928),(79,1153054008711503912),(81,1032479775422553786822154231825),(82,15436881984),(83,1441214007527940127),(85,12617924742),(87,134),(90,16712073328),(93,1117002668414541833),(94,53331683139639),(95,9335178522163846586540),(104,557135585493246925617446846596),(110,10331293683945763446806),(145,14967029965),(149,100615582834820),(178,1153060607929049303),(189,5838675987),(190,1139543211977138333),(192,139103322161207),(202,436899197472710678),(215,175926223011871),(229,1085491218207924381),(235,227057540644926),(239,1026915284114505769),(247,96218475716648),(250,127005875298344),(251,127004801294376),(252,12819341489),(264,549473241480249366),(266,128104984256552),(267,792724804889280552),(271,1044931881714384936),(274,594283158466672309414565298359),(280,8892344059556766269576),(281,15101255881),(291,14429528199),(293,4058720595963330093081),(349,132504104607784),(352,1139543211977138364),(378,1835104),(446,1040437629077045423),(448,105016045519022),(474,16711688316),(475,9445602263833681199277),(487,16711598134),(499,30),(511,122113314174702019548659741),(534,9798992004),(536,16711950460),(537,132506789158952),(540,436896997912944662),(555,1135037413527888044),(562,47833654960135),(580,227057540194335),(595,16711753768),(610,128108608430120),(612,8855486620552901754921),(645,262472305979671133941301526556),(648,1040449723704950919),(681,614071458125209349542170599505),(685,1153054010859249824),(693,138555177050236),(716,1572928),(722,8781695141206379520040),(736,5838921759),(741,1135037413527748780),(748,1117016417613095127),(755,15238051037014466945046),(756,1860034479222153238),(758,1753174),(764,119996218165282677155110930),(805,1878068121400131634),(826,68723839303711),(853,16712081633),(868,1823994134176776196),(894,3383583),(896,3547423),(904,3449129),(905,3481897),(908,84633957858852359148658713),(910,1783483730447679532),(912,1819512527466643500),(953,3449161),(966,227054990114838),(968,3449175),(988,3416421),(1000,72845455382635813050351751),(1021,7221384604042931439801549088538628),(1022,136354543149262),(1065,131957436039345),(1081,1121521666641133632),(1103,131957302001805),(1108,1040455223410835663),(1125,68723839262749),(1127,62871706672328035255042184),(1145,16912449632),(1149,127008022913159),(1186,37783101282029214879703069),(1193,59152694578462176571797440854736879652),(1249,25636610110),(1250,210015109963807),(1251,25636266046),(1254,3383639),(1255,139103322128580),(1256,3383607),(1259,3416445),(1267,9335079445721226248392),(1272,3383679),(1278,1540278906014392345),(1288,1603336998251692068),(1308,14765711556),(1329,1026935627428962436),(1333,1139547611097202752),(1360,4612194980716792438815),(1376,37782916652445147639242774),(1390,4612235516959917588540),(1403,1261030437330010129),(1410,1139543211977056457),(1412,1441214007528054801),(1437,2629913),(1443,122414069741461539647537158),(1460,15385147566807593812028),(1464,131957436039359),(1470,1067478469435760772),(1471,13134590742770001485897),(1477,16711950529),(1491,109413689344135),(1496,436899747228794902),(1521,1040432131183132807),(1522,1540278906819698713),(1524,131403921899695),(1525,2878016373705731522564),(1540,1135033560404074557),(1548,15385147566807594008612),(1551,60477501997087),(1561,1720545485649076249),(1570,292760366138728456),(1586,1711436585461653564),(1590,1711436585461653596),(1614,10920927381589449711621),(1636,67074571878460),(1651,8191322758107861549202),(1660,563017030879158301),(1667,16980582625),(1681,3579060207452061687830),(1691,1040435979809603719),(1696,86441627476100410050322454),(1706,9445818456959444811977),(1725,1441187618577842207),(1734,138003609215111),(1786,139103456469188),(1789,139103322169540),(1790,139103322169477),(1830,16643711031),(1867,1540281106178498585),(1892,139104932921569),(1904,8855482117502895767718),(1940,1153060608063275196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695699 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x24dc03b80730031 0x2642017c02f0002 0xba039c0090006 0x1544974077807a) (w 0x156017800300ee 0x12440838d2307cd 0x18400a89670606 0x940018917094e)) (q (w 0x4005802f00aa 0xe3c59d85f8804b 0x5ec04d835b00da 0x26744a5885f0536) (w 0xc267892f122e 0x9401e8047027e 0xbc005800100aa 0x3e038800e804b))) (q (q (w 0x10ac33984fb017d 0x1804429801f0496 0x21c2d2821f013a 0x284200fc1f7098a) (w 0x1fec269801d0786 0x1eac3dc89cd0ee6 0x12442a487a90f4e 0x4644d1801f12de)) (q (w 0x7e4d580af0c2e 0x26dc00f8083123d 0x2c0008841000e 0xb200fc0250062) (w 0x1fec2698373003a 0x1ee44e6878d0ee6 0x2f43d487a70f56 0x259c24884390a92)))) (q (q (q (w 0x11c42f84a7032a 0x1408c8991133a 0x2403e800305da 0x26940418916800b) (w 0x400f8003000a 0x154a002c0250016 0x13ec2a4808b0732 0x15c2f38bb10f4e)) (q (w 0x7ec1ad810700a2 0x1e40308d3717c6 0x77c115824d1346 0x19c03c80810156) (w 0x17448f8061136e 0x14012800b0002 0x601283b50012 0x17540238cf910cd))) (q (q (w 0x4333800b000e 0x33e4023885e800b 0xc33380730baa 0xbd40058001000a) (w 0x192c25e89528003 0x1b2403a81c5193a 0x18401140058f72 0x2e03580aa800f)) (q (w 0x266200ec2330001 0x200fc00900e6 0x20fc42080238d56 0xdc1db40258062) (w 0x130402c8ce6805b 0xa61fe8028805f 0x91c05b82ad0025 0x1c422a80af0342))))) (q (q (q (q (w 0xb046fd855b13ce 0x2435281650982 0xde53589368027 0x14fc479817d0025) (w 0x409f83830466 0xdc5c580168027 0x14fc47980250026 0x3322009c5ed0002)) (q (w 0x11c43380378666 0xf61b380130cce 0x18e4373860103ad 0xcc5be8a630282) (w 0xba02ac0091472 0xbb409f80550bb2 0x444583750222 0x1ac415d80410176))) (q (q (w 0x1224373402f8002 0x25bc03d81110282 0xf449b888b005e 0x8c0128013003a) (w 0x2bc47d89a28027 0x18402c802a8047 0x43558013123e 0x9633380368027)) (q (w 0x232c433402b86ea 0x4c2f6402f923e 0xac022891c8027 0x341c2b5804710ca) (w 0x44d98b8b126a 0x1322015c01312fa 0x240018ec90052 0xa4012856a8053)))) (q (q (q (w 0xdb4015804710ca 0x45c589351112 0x19d2009c0131366 0x393400940258666) (w 0x7bc0104029923e 0x1a94042808d015e 0x1b9c5a383fe8043 0x1e340bd84650ea6)) (q (w 0x25bc445811306da 0x11c13188670042 0x5c2908937011a 0x429f88f30d4a) (w 0x12a010c9591356 0x64010800d0666 0x48c6aa400d8026 0x10cc31e84570b96))) (q (q (w 0xae0048001095e 0xe9c1d4827f0701 0x19405d819f0462 0xbb4016802b00b6) (w 0x1ac40108679099e 0x86000888b0576 0x1ac4010809f123d 0x400c800d126e)) (q (w 0x2b43e8400d8026 0x23404280330342 0x148458280af0abe 0x26da010c4af0d4a) (w 0x11c4338021004a 0x42f486e70e32 0x24dc4458113027e 0x10b469b89a28043)))))) (q (q (q (q (q (w 0x9603080590066 0x28c38e80050e41 0x62c0ab80b30162 0xbb44ac89ab030e) (w 0x7c00b89b70cce 0x1c4c37e86e902f6 0x2bc01f86450dda 0x2bdc37389cd09a6)) (q (w 0x1ac4037819f1036 0x840e588670226 0x640008029001a 0x92002c0131116) (w 0x1aac014800506b6 0x364d980058002 0x1600680050169 0x13c34785511b19))) (q (q (w 0x37ec0578b7d0036 0xc6c00485211bfa 0x23cc6bd81af050e 0x2c2440d80010a7e) (w 0x744458005123e 0x247c619888a801b 0x343a989d113e2 0x11c017400d8076)) (q (w 0x2006c023001a 0x302456e40138862 0x1402380530baa 0xc1b686670cf2) (w 0x220200bc00d0026 0xd9c48b401b8012 0x175401a833315ba 0x199c00180050036)))) (q (q (q (w 0x5e00b800d0026 0x3400b80270089 0x124000400d8bda 0x5e0008431001a) (w 0x2e1be85110015 0x6e00488731331 0x40068011126d 0x1ffc0b78b68803b)) (q (w 0x2a844e28211077a 0x1ff41ba81111472 0x11c45488671116 0x175433380010982) (w 0x640528005123e 0x400d85991716 0x29200bc017001a 0x5c030801d0016))) (q (q (w 0x2e2f6800d0002 0x3600589450009 0x133c6838181123d 0x169200bc0010016) (w 0x13140fb83ed0086 0x6604380050c2e 0x3dc00dcc090071 0x23cc00280031072)) (q (w 0x247a00ec0010a7e 0x3dc4458867128a 0x7c00580051082 0x429f801711e6) (w 0x7600b801f003a 0x247c44585c10015 0x4646048ac08043 0x23cc2ea800b06ce))))) (q (q (q (q (w 0x245c00280010a7e 0x740108003008e 0x12200bc01f002e 0x429f88f31a0e) (w 0x217c0068882803b 0x5c00e8991008e 0xf3c00480210006 0x64057400d8042)) (q (w 0x85c0318f28802f 0x185c5d38051044a 0x2fa400b8007000a 0x1484047808904ea) (w 0x5403082ff0002 0x660578009001a 0x5c2f486e701b9 0x210408980491346))) (q (q (w 0x2c000888b0062 0x279c53188ce803b 0x2dc41128653139e 0x1430b800101a2) (w 0x892010c009001a 0x3c4e78be90ca6 0x185c44f80ad08aa 0x42908061000a)) (q (w 0x8e004800d008e 0x8545be8df51dc1 0x7e413a8069001e 0x842ab802301a6) (w 0x429080050c2e 0xbfc023808f0066 0x1845d38017002a 0x34003805700a2)))) (q (q (q (w 0x6400e80af0012 0x429f88f31346 0x5545f584d8801f 0x1c440c389c7193a) (w 0x1d5c37e89cd13e2 0x307c05386030ea6 0xa6c005836d0226 0x219c01f83e7000a)) (q (w 0x26641fe8047015e 0x402480311082 0xf9a00ac009001e 0x544b7807b188a) (w 0xc4420800f0536 0x3e00280010092 0x142a00ac0171345 0x3a5c6a083db16fe))) (q (q (w 0x319463689fd17ca 0x1c043dc89d70f22 0x270c40387ff1002 0x4ac1ad888b1082) (w 0x7d400382ff020e 0xcc00a896f1346 0x18400580010a7e 0x3c4cc89591356)) (q (w 0x1e004800d000a 0x1c007805f0009 0x30646a0804c800f 0x270c40387ff0e02) (w 0x2ac0dd8d3706b6 0xdf4433806b00d2 0x44c0038937008e 0x144cc85d500c2))))))) (q (w 0x3c00680311082 0x222c00489a30016 0x6a004c013000f 0xc002801f008e) (w 0xe0048679000e 0xc00380110001 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h16 h28 h44 h47 h51 h52 h58 h59 h63 h64 h74 h79 h92 h106 h108 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,Z1822,Z2806⟩,⟨⟨Z174,(R Z3973 u79 79),Z174,Z174⟩,(R u85 Z1170 85),Z2009,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4045,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R (R Z1390 u92 92) u123 123),Z2339,Z3467⟩,⟨⟨(R u74 Z715 74),Z4131,(R u74 Z715 74),(R u74 Z715 74)⟩,(R (R Z1605 u79 79) u127 127),(R Z2593 u122 122),Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3920,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1041 u92 92),(R u37 Z1874 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z258,Z3990,Z258,Z258⟩,Z1203,Z2046,Z3302⟩,⟨⟨Z531,Z4063,Z531,Z531⟩,Z1504,(R u106 Z2367 106),Z3524⟩,⟨⟨(R Z824 u79 79),(R Z4150 u51 51),(R Z824 u79 79),(R Z824 u79 79)⟩,(R Z1654 u92 92),Z2681,Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3937 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4008,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1231,(R u121 (R u106 Z2093 106) 121),Z3319⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z4084,(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,Z1529,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3577⟩,⟨Z897,Z1725,Z2700,Z3783⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u37 Z1961 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4027 u51 51),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2220 u108 108) u123 123),Z3390⟩,⟨⟨(R Z644 u5 5),Z4104,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u63 Z1557 63),Z2488,Z3632⟩,⟨Z934,(R Z1791 u51 51),Z2770,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1012 u52 52),(R (R Z1843 u44 44) u52 52),(R Z2829 u51 51)⟩,⟨⟨Z178,(R Z3977 u79 79),Z178,Z178⟩,Z1187,Z2019,(R Z3205 u122 122)⟩,⟨⟨Z513,Z4050,Z513,Z513⟩,(R u21 Z1449 21),Z2349,Z3505⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4136,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R (R Z1628 u28 28) u64 64),(R Z2641 u123 123),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z288,Z3994,Z288,Z288⟩,Z1216,Z2051,Z3306⟩,⟨⟨Z542,Z4069,Z542,Z542⟩,Z1511,(R u106 Z2372 106),Z3546⟩,⟨⟨Z830,Z4155,Z830,Z830⟩,(R Z1658 u92 92),Z2685,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3942,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R Z379 u16 16),(R Z4012 u60 60),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z3325⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4088,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1537,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3602⟩,⟨Z901,(R u106 Z1749 106),(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨Z150,Z3959,Z150,Z150⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨⟨(R u74 Z488 74),(R Z4031 u60 60),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u74 Z1331 74),(R u37 Z2281 37),Z3433⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4108,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1561,Z2541,Z3645⟩,⟨(R Z959 u51 51),Z1799,Z2778,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,Z1863,Z2851⟩,⟨⟨Z182,Z3982,Z182,Z182⟩,Z1194,Z2028,(R Z3210 u122 122)⟩,⟨⟨Z518,Z4055,Z518,Z518⟩,(R u85 Z1478 85),(R Z2355 u42 42),Z3510⟩,⟨⟨Z816,(R Z4141 u51 51),Z816,Z816⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2646 u123 123),Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3928,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u101 Z1892 101),Z2902⟩,⟨⟨Z308,Z4000,Z308,Z308⟩,Z1221,Z2055,Z3310⟩,⟨⟨Z554,Z4073,Z554,Z554⟩,Z1515,Z2379,Z3564⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4159,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2689,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3946,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨⟨Z401,Z4018,Z401,Z401⟩,Z1256,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3331⟩,⟨⟨(R u74 Z602 74),Z4092,(R u74 Z602 74),(R u74 Z602 74)⟩,Z1542,Z2471,Z3613⟩,⟨Z921,Z1754,(R u101 (R u85 Z2746 85) 101),Z3825⟩⟩,⟨⟨⟨Z156,(R Z3964 u79 79),Z156,Z156⟩,(R u21 Z1145 21),(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4036,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2304 101),Z3439⟩,⟨⟨Z691,Z4112,Z691,Z691⟩,(R u63 Z1569 63),(R (R Z2565 u52 52) u58 58),Z3653⟩,⟨Z969,Z1809,Z2793,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R Z1868 u108 108),Z2862⟩,⟨⟨Z186,Z3986,Z186,Z186⟩,Z1199,Z2034,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z522,Z4059,Z522,Z522⟩,Z1496,(R u106 Z2361 106),Z3517⟩,⟨⟨Z820,(R Z4145 u60 60),Z820,Z820⟩,Z1642,Z2677,Z3733⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3933 u51 51),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),Z2909⟩,⟨⟨Z333,(R Z4004 u51 51),Z333,Z333⟩,Z1225,Z2060,(R Z3315 u127 127)⟩,⟨⟨(R Z561 u79 79),Z4077,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1519,(R (R Z2432 u79 79) u127 127),Z3570⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),Z2693,Z3776⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z405,Z4022,Z405,Z405⟩,(R u121 Z1277 121),(R (R Z2196 u47 47) u59 59),Z3339⟩,⟨⟨Z622,(R Z4097 u60 60),Z622,Z622⟩,Z1550,(R Z2482 u108 108),Z3617⟩,⟨Z927,Z1765,Z2766,Z3829⟩⟩,⟨⟨⟨Z160,(R Z3968 u79 79),Z160,Z160⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z3158⟩,⟨⟨(R u74 Z499 74),Z4041,(R u74 Z499 74),(R u74 Z499 74)⟩,(R Z1367 u59 59),Z2325,Z3456⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4127,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1574,(R Z2588 u122 122),Z3660⟩,⟨Z980,Z1814,Z2799,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3884,(R u1 Z10 1),(R u1 Z10 1)⟩,Z990,Z1825,(R u63 Z2814 63)⟩,⟨⟨Z175,(R (R Z3974 u51 51) u79 79),Z175,Z175⟩,(R u85 Z1171 85),Z2011,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4046,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R (R Z1391 u92 92) u123 123),Z2343,Z3488⟩,⟨⟨Z721,Z4133,Z721,Z721⟩,Z1606,Z2626,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3921,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u37 Z1875 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z261,Z3991,Z261,Z261⟩,Z1205,Z2047,Z3303⟩,⟨⟨Z532,Z4065,Z532,Z532⟩,Z1506,(R u106 Z2368 106),Z3525⟩,⟨⟨(R Z825 u79 79),(R (R Z4151 u51 51) u60 60),(R Z825 u79 79),(R Z825 u79 79)⟩,(R Z1655 u92 92),Z2682,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4009,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1232,(R u121 (R u106 Z2096 106) 121),Z3321⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4085,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,Z1530,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3578⟩,⟨Z898,Z1728,(R u37 (R u21 Z2710 21) 37),Z3810⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,Z1129,(R u37 Z1962 37),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4028,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R (R Z1313 u10 10) u58 58),(R (R Z2221 u108 108) u123 123),Z3395⟩,⟨⟨Z654,Z4105,Z654,Z654⟩,Z1558,(R Z2511 u51 51),Z3635⟩,⟨Z936,Z1796,Z2771,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3897 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u52 52),(R (R Z1844 u44 44) u52 52),Z2838⟩,⟨⟨Z179,(R (R Z3978 u60 60) u79 79),Z179,Z179⟩,Z1189,Z2022,(R Z3206 u122 122)⟩,⟨⟨Z515,Z4051,Z515,Z515⟩,(R u21 Z1461 21),(R Z2351 u42 42),Z3506⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4137,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2642 u123 123),Z3694⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3925,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2887⟩,⟨⟨Z290,Z3997,Z290,Z290⟩,Z1217,Z2052,Z3307⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,Z1512,(R u106 Z2373 106),Z3551⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4156 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1659,Z2686,Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1102,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z397,Z4013,Z397,Z397⟩,(R u57 Z1245 57),(R u106 (R u74 Z2161 74) 106),Z3327⟩,⟨⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R Z4089 u51 51),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44)⟩,Z1539,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3608⟩,⟨Z903,Z1750,(R u101 (R u85 Z2736 85) 101),Z3821⟩⟩,⟨⟨⟨Z151,(R Z3961 u79 79),Z151,Z151⟩,(R u21 Z1140 21),(R Z1983 u47 47),(R u57 Z3112 57)⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4032,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2285 37),Z3434⟩,⟨⟨Z671,Z4109,Z671,Z671⟩,(R u63 Z1562 63),Z2560,Z3649⟩,⟨(R Z962 u51 51),Z1800,Z2790,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R Z1865 u108 108),(R Z2856 u127 127)⟩,⟨⟨Z183,Z3983,Z183,Z183⟩,Z1195,Z2029,(R u63 Z3226 63)⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,(R u85 Z1481 85),(R u106 Z2356 106),Z3512⟩,⟨⟨Z817,Z4142,Z817,Z817⟩,Z1635,Z2674,Z3721⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3930,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1065 85),(R u101 Z1894 101),Z2906⟩,⟨⟨Z309,Z4001,Z309,Z309⟩,Z1222,Z2056,(R Z3311 u127 127)⟩,⟨⟨Z558,Z4074,Z558,Z558⟩,Z1516,Z2409,Z3566⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4162 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2690,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨Z402,Z4019,Z402,Z402⟩,(R u121 Z1265 121),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3333⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4093,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1544,Z2475,Z3614⟩,⟨Z922,(R u106 Z1755 106),Z2753,Z3826⟩⟩,⟨⟨⟨Z157,(R Z3965 u79 79),Z157,Z157⟩,(R u85 Z1156 85),(R u101 Z1988 101),(R u121 Z3138 121)⟩,⟨⟨(R u74 Z496 74),Z4037,(R u74 Z496 74),(R u74 Z496 74)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2310 101),Z3443⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4124,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,(R u63 Z1571 63),(R (R Z2567 u52 52) u58 58),Z3654⟩,⟨Z970,Z1810,Z2794,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3915 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R Z1869 u108 108),Z2863⟩,⟨⟨Z187,Z3987,Z187,Z187⟩,Z1200,Z2042,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z525,Z4060,Z525,Z525⟩,Z1500,(R u106 Z2362 106),Z3519⟩,⟨⟨Z821,Z4146,Z821,Z821⟩,Z1646,Z2678,Z3739⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3934,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2910⟩,⟨⟨Z345,Z4005,Z345,Z345⟩,Z1226,Z2061,Z3316⟩,⟨⟨(R Z563 u79 79),Z4079,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1520,(R (R Z2433 u79 79) u127 127),Z3572⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),Z2696,Z3778⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u101 Z1941 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,Z1288,Z2214,Z3341⟩,⟨⟨Z625,(R Z4098 u60 60),Z625,Z625⟩,Z1553,(R Z2484 u108 108),Z3618⟩,⟨Z929,Z1770,Z2767,Z3830⟩⟩,⟨⟨⟨Z161,(R Z3969 u79 79),Z161,Z161⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z3178⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4042,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1378,Z2329,Z3458⟩,⟨⟨(R u74 Z698 74),Z4128,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1580,(R Z2589 u122 122),Z3661⟩,⟨Z982,Z1817,Z2802,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,Z995,(R (R Z1839 u44 44) u52 52),(R u63 Z2815 63)⟩,⟨⟨Z176,(R Z3975 u79 79),Z176,Z176⟩,Z1180,Z2016,Z3187⟩,⟨⟨(R u74 Z506 74),(R Z4047 u60 60),(R u74 Z506 74),(R u74 Z506 74)⟩,(R (R Z1392 u92 92) u123 123),Z2344,Z3500⟩,⟨⟨Z736,(R Z4134 u51 51),Z736,Z736⟩,Z1608,Z2630,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3922,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R u37 Z1879 37),(R Z2882 u52 52)⟩,⟨⟨(R Z270 u5 5),Z3992,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1213,Z2048,Z3304⟩,⟨⟨Z533,Z4066,Z533,Z533⟩,Z1507,Z2369,Z3528⟩,⟨⟨(R Z826 u79 79),(R Z4152 u51 51),(R Z826 u79 79),(R Z826 u79 79)⟩,Z1656,Z2683,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3940 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z363,Z4010,Z363,Z363⟩,Z1235,(R u121 (R u106 Z2100 106) 121),Z3322⟩,⟨⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z4086,(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44)⟩,Z1533,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3579⟩,⟨Z899,(R Z1734 u42 42),(R u37 (R u21 Z2716 21) 37),Z3816⟩⟩,⟨⟨⟨Z141,Z3957,Z141,Z141⟩,(R u21 Z1130 21),(R u37 Z1970 37),Z3105⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4029,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2222 u123 123),Z3424⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4106,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1559,(R u121 Z2516 121),Z3641⟩,⟨Z941,Z1797,Z2776,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u52 52),Z1847,Z2839⟩,⟨⟨Z180,(R Z3979 u79 79),Z180,Z180⟩,Z1191,Z2023,(R Z3207 u122 122)⟩,⟨⟨Z516,Z4052,Z516,Z516⟩,(R u21 Z1467 21),(R Z2352 u42 42),Z3508⟩,⟨⟨Z814,(R Z4138 u60 60),Z814,Z814⟩,(R (R Z1630 u16 16) u64 64),(R Z2644 u123 123),Z3716⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3926,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1061 85),(R u101 Z1890 101),Z2899⟩,⟨⟨(R Z298 u69 69),Z3998,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,Z2053,Z3308⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,Z1513,(R u106 Z2374 106),Z3557⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2687,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨⟨Z399,Z4014,Z399,Z399⟩,(R u57 Z1248 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3328⟩,⟨⟨(R u74 Z592 74),(R Z4090 u51 51),(R u74 Z592 74),(R u74 Z592 74)⟩,Z1540,Z2463,Z3610⟩,⟨Z906,(R u106 Z1752 106),(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩,⟨⟨⟨Z152,(R Z3962 u79 79),Z152,Z152⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u74 Z491 74),Z4034,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1341,(R u37 Z2296 37),Z3436⟩,⟨⟨Z680,Z4110,Z680,Z680⟩,(R u63 Z1563 63),(R (R Z2562 u52 52) u58 58),Z3651⟩,⟨Z967,Z1801,Z2791,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R Z1866 u108 108),(R Z2858 u127 127)⟩,⟨⟨Z184,Z3984,Z184,Z184⟩,Z1196,Z2030,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z520,Z4057,Z520,Z520⟩,(R u85 Z1482 85),Z2358,Z3514⟩,⟨⟨Z818,Z4143,Z818,Z818⟩,Z1640,Z2675,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z2907⟩,⟨⟨(R Z323 u5 5),Z4002,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1223,Z2057,(R Z3312 u127 127)⟩,⟨⟨(R Z559 u79 79),Z4075,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1517,Z2413,Z3568⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4163,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2691,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨Z403,Z4020,Z403,Z403⟩,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),Z3334⟩,⟨⟨Z619,Z4095,Z619,Z619⟩,Z1545,Z2477,Z3615⟩,⟨Z924,(R u106 Z1758 106),Z2764,Z3827⟩⟩,⟨⟨⟨Z158,(R Z3966 u79 79),Z158,Z158⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨⟨(R u74 Z497 74),Z4038,(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2316 101),Z3446⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4125,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,(R u63 Z1572 63),Z2579,Z3656⟩,⟨Z971,Z1811,Z2796,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3918,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R Z1870 u108 108),Z2869⟩,⟨⟨Z188,Z3988,Z188,Z188⟩,Z1201,Z2043,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z528,Z4061,Z528,Z528⟩,Z1501,Z2365,Z3521⟩,⟨⟨Z822,(R Z4148 u51 51),Z822,Z822⟩,Z1652,Z2679,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 Z1906 37),Z2911⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4006,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1227,(R u57 Z2076 57),Z3317⟩,⟨⟨(R Z564 u79 79),Z4080,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1524,(R (R Z2434 u79 79) u127 127),Z3574⟩,⟨Z894,Z1712,Z2697,Z3780⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),Z1958,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z417 1),Z4025,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2217 u108 108) u123 123),Z3378⟩,⟨⟨(R Z639 u5 5),Z4099,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1554,(R Z2486 u108 108),Z3619⟩,⟨Z930,Z1774,Z2768,Z3831⟩⟩,⟨⟨⟨Z172,(R Z3971 u79 79),Z172,Z172⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4043 u51 51),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,Z1384,Z2332,Z3460⟩,⟨⟨(R u74 Z709 74),Z4129,(R u74 Z709 74),(R u74 Z709 74)⟩,Z1584,(R Z2591 u122 122),Z3663⟩,⟨Z983,Z1818,Z2803,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1011 u28 28) u52 52),(R (R Z1842 u44 44) u52 52),(R u63 Z2826 63)⟩,⟨⟨Z177,(R Z3976 u79 79),Z177,Z177⟩,Z1182,Z2017,Z3200⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,(R Z1393 u123 123),Z2345,Z3501⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4135,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R (R Z1627 u16 16) u28 28),Z2639,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1053 21),(R u37 Z1882 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z287,Z3993,Z287,Z287⟩,Z1215,Z2049,Z3305⟩,⟨⟨Z541,Z4067,Z541,Z541⟩,Z1510,Z2371,Z3545⟩,⟨⟨(R Z827 u79 79),Z4154,(R Z827 u79 79),(R Z827 u79 79)⟩,(R Z1657 u92 92),Z2684,Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3941,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1082 21),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z372,(R Z4011 u60 60),Z372,Z372⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z3323⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4087,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1536,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3598⟩,⟨Z900,(R Z1737 u42 42),(R u37 (R u21 Z2719 21) 37),Z3817⟩⟩,⟨⟨⟨Z149,(R Z3958 u60 60),Z149,Z149⟩,(R u21 Z1131 21),(R u37 Z1971 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u74 Z486 74),Z4030,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1319,Z2276,Z3432⟩,⟨⟨(R (R Z666 u69 69) u79 79),(R Z4107 u51 51),(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u63 Z1560 63),Z2537,Z3644⟩,⟨Z944,Z1798,Z2777,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u52 52),Z1851,Z2842⟩,⟨⟨Z181,Z3981,Z181,Z181⟩,Z1193,Z2025,(R Z3209 u122 122)⟩,⟨⟨Z517,Z4053,Z517,Z517⟩,(R u85 Z1475 85),(R Z2354 u42 42),Z3509⟩,⟨⟨Z815,Z4139,Z815,Z815⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2645 u123 123),Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1891 101),Z2900⟩,⟨⟨Z305,Z3999,Z305,Z305⟩,Z1219,Z2054,Z3309⟩,⟨⟨Z548,(R Z4072 u51 51),Z548,Z548⟩,Z1514,Z2375,Z3563⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4158,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2688,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3945,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u101 Z1935 101),(R u121 Z2940 121)⟩,⟨⟨Z400,Z4017,Z400,Z400⟩,(R u57 Z1251 57),Z2170,Z3329⟩,⟨⟨Z596,Z4091,Z596,Z596⟩,Z1541,Z2464,Z3611⟩,⟨Z920,(R u106 Z1753 106),(R u101 (R u85 Z2745 85) 101),Z3824⟩⟩,⟨⟨⟨Z155,(R Z3963 u79 79),Z155,Z155⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4035,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,Z1358,(R Z2299 u47 47),Z3437⟩,⟨⟨Z681,(R Z4111 u60 60),Z681,Z681⟩,(R u63 Z1566 63),(R (R Z2563 u52 52) u58 58),Z3652⟩,⟨Z968,Z1808,Z2792,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),Z1867,Z2859⟩,⟨⟨Z185,Z3985,Z185,Z185⟩,Z1197,Z2031,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z521,(R Z4058 u51 51),Z521,Z521⟩,(R u85 Z1488 85),Z2359,Z3515⟩,⟨⟨Z819,Z4144,Z819,Z819⟩,Z1641,Z2676,Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1898 101),Z2908⟩,⟨⟨Z332,(R Z4003 u51 51),Z332,Z332⟩,Z1224,Z2058,(R Z3314 u127 127)⟩,⟨⟨(R Z560 u79 79),(R Z4076 u60 60),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1518,(R (R Z2431 u79 79) u127 127),Z3569⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4165 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2692,Z3775⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨Z404,Z4021,Z404,Z404⟩,(R u121 Z1274 121),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3337⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,Z1546,Z2481,Z3616⟩,⟨Z925,Z1761,Z2765,Z3828⟩⟩,⟨⟨⟨Z159,(R Z3967 u79 79),Z159,Z159⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R Z3155 u127 127)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4040,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2317 101),Z3452⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4126 u51 51),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R u63 Z1573 63),Z2586,Z3658⟩,⟨Z972,Z1813,Z2797,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3919 u79 79),Z35,Z35⟩,(R Z1040 u92 92),(R u37 Z1873 37),Z2875⟩,⟨⟨Z190,Z3989,Z190,Z190⟩,Z1202,Z2045,Z3301⟩,⟨⟨Z530,(R Z4062 u60 60),Z530,Z530⟩,Z1503,(R u106 Z2366 106),Z3522⟩,⟨⟨Z823,(R Z4149 u51 51),Z823,Z823⟩,(R Z1653 u92 92),Z2680,Z3746⟩⟩,⟨⟨⟨Z88,Z3936,Z88,Z88⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨(R Z349 u69 69),Z4007,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1228,(R u57 Z2080 57),Z3318⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,Z1527,Z2435,Z3575⟩,⟨Z896,Z1724,Z2699,Z3782⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3954 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4026,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2219 u108 108) u123 123),Z3388⟩,⟨⟨(R Z643 u5 5),Z4100,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1556,(R Z2487 u108 108),Z3620⟩,⟨Z932,(R Z1788 u51 51),Z2769,Z3832⟩⟩,⟨⟨⟨Z173,(R Z3972 u79 79),Z173,Z173⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4044,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R (R Z1389 u92 92) u123 123),Z2333,Z3465⟩,⟨⟨(R u74 Z710 74),(R Z4130 u60 60),(R u74 Z710 74),(R u74 Z710 74)⟩,(R (R Z1603 u79 79) u127 127),(R Z2592 u122 122),Z3665⟩,⟨Z985,Z1819,Z2804,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
