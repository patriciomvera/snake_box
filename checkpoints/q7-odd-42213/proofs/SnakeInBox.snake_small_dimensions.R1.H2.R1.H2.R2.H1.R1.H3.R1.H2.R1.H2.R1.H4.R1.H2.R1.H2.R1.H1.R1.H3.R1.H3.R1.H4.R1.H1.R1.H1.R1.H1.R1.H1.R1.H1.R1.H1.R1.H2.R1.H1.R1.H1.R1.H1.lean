import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2740301 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 132505178579089) (lf 139105000063164)) (node (lf 110511187435657) (lf 103915996995749) (lf 6510338127) (lf 3309861)) (node (lf 10537312389) (lf 175926223028272) (lf 9076870068535266394278) (lf 3473761)) (node (lf 106113677893777) (lf 1794253) (lf 1144046262788145326) (lf 1884262))) (node (node (lf 10000343173) (lf 16040583343) (lf 14161584277) (lf 9445881521099197104318)) (node (lf 1171471) (lf 1581209) (lf 1008928926708973774) (lf 3375413)) (node (lf 14429642899) (lf 15369576645) (lf 1080992019110461608) (lf 3178861)) (node (lf 55528894275589) (lf 15906480269) (lf 9445818463007429755056) (lf 55528894275589))) (node (node (lf 9597689991) (lf 62125695639569) (lf 1108007568553951382) (lf 3187075)) (node (lf 7674638247921714299016) (lf 139100906021021) (lf 1153045214564843680) (lf 3293509)) (node (lf 10404369013426366930962) (lf 12027736546106405347334) (lf 132507057823917) (lf 3252619)) (node (lf 1324083581899038726) (lf 14966972615) (lf 1859763) (lf 1324083581899038726))) (node (node (lf 40134925950981) (lf 8855301943827497320616) (lf 68725718605853) (lf 3457297)) (node (lf 15944596496403) (lf 69823350956079) (lf 128108474179749) (lf 3359055)) (node (lf 103914654638229) (lf 12101424440460528091144) (lf 69826438291535) (lf 3506559)) (node (lf 1433773) (lf 62128917192777) (lf 16980599003) (lf 1433773)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 132506252353681) (lf 1720444884832075838)) (node (lf 7379454317793767399558) (lf 103915996881045) (lf 8523604059) (lf 3375401)) (node (lf 1237015) (lf 12953559201) (lf 9076870067985174806694) (lf 3375461)) (node (lf 123708011454617) (lf 5436448837) (lf 1657386792662171728) (lf 123708011454617))) (node (node (lf 13221601413) (lf 35737416622121) (lf 14094467220) (lf 141304359002337)) (node (lf 5301723143) (lf 12819341499) (lf 1144036915530088654) (lf 3506485)) (node (lf 1261021641035644936) (lf 13758931077) (lf 1941613) (lf 3285391)) (node (lf 125905692598437) (lf 6376005711) (lf 811091) (lf 125905692598437))) (node (node (lf 13355835527) (lf 97318524493969) (lf 1794139) (lf 3260675)) (node (lf 1204243) (lf 139101174472861) (lf 6913040483) (lf 3375433)) (node (lf 102265051635858) (lf 127008023060679) (lf 139104127590605) (lf 3375485)) (node (lf 127004935774343) (lf 14966972559) (lf 17114783959) (lf 127004935774343))) (node (node (lf 40134926082057) (lf 1482931) (lf 68725718491165) (lf 3408153)) (node (lf 29139004497941) (lf 12953575611) (lf 1044961022799544484) (lf 3408215)) (node (lf 1812127759) (lf 128107132035209) (lf 13503584176538181550126) (lf 1245208)) (node (lf 3288703013) (lf 101553901283135817486237712) (lf 16846119099) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 4228243471) (lf 6107619411) (lf 141304358887615)) (node (lf 9887797121270329483268) (lf 1564823) (lf 8523604047) (lf 3506473)) (node (lf 5838675991) (lf 1613893) (lf 132506789404873) (lf 3506533)) (node (lf 1008911880453030032) (lf 6241755205) (lf 1657386792661942320) (lf 1008911880453030032))) (node (node (lf 7231862348606289805445) (lf 62126769446959) (lf 1540282755446358086) (lf 141304358772929)) (node (lf 113811198697607) (lf 16845889723) (lf 193520556818524) (lf 3408193)) (node (lf 153933305790472) (lf 1630279) (lf 68727060930637) (lf 3408241)) (node (lf 125905692565637) (lf 7449731143) (lf 2056439) (lf 125905692565637))) (node (node (lf 1122313) (lf 132503030849681) (lf 6241869851) (lf 3416479)) (node (lf 10403094675) (lf 139100905906333) (lf 59930162274341) (lf 3490121)) (node (lf 51129237069845) (lf 127007486173319) (lf 1135039063399170220) (lf 3473789)) (node (lf 1035923583082487942) (lf 53331750412361) (lf 2023639) (lf 1035923583082487942))) (node (node (lf 110510650499207) (lf 1466515) (lf 1826911) (lf 3522841)) (node (lf 10182836931262867980292) (lf 140200686117039) (lf 61029808136231) (lf 3539287)) (node (lf 6375530511) (lf 1044945627757707400) (lf 140203907735759) (lf 1572928)) (node (lf 12685025453) (lf 132506252353743) (lf 208915598884972) (lf 12685025453)))) (node (node (node (lf 4630683653) (lf 11879702671) (lf 1728659) (lf 140203773386943)) (node (lf 112711552966797) (lf 1581237) (lf 140202833862871) (lf 3309867)) (node (lf 10268893331) (lf 1459208065542299652) (lf 132506789388457) (lf 3424615)) (node (lf 29139809902597) (lf 15906513101) (lf 9445818464107210014896) (lf 29139809902597))) (node (node (lf 1543626759) (lf 35737416605713) (lf 12617996332616565440534) (lf 141303419248833)) (node (lf 10035389090457605750792) (lf 106115557187741) (lf 123710025113761) (lf 3522881)) (node (lf 1269787) (lf 47833655336967) (lf 13429734148748914294828) (lf 3506545)) (node (lf 1026919682362613892) (lf 100949364644900102929432590) (lf 2056419) (lf 1026919682362613892))) (node (node (lf 40134925950983) (lf 132504104607917) (lf 16846119067) (lf 3383707)) (node (lf 12013723795) (lf 1564735) (lf 1603340847750348836) (lf 3244363)) (node (lf 1279072873654419468) (lf 1035945575865442438) (lf 62129856897103) (lf 3383707)) (node (lf 1333091880732508168) (lf 53331750395977) (lf 8389615675) (lf 1333091880732508168))) (node (node (lf 92918464454789) (lf 169328347856932) (lf 53332690001999) (lf 3522845)) (node (lf 86321931657349) (lf 1581121) (lf 13208364209366475784230) (lf 3318163)) (node (lf 1288081174635429902) (lf 745549) (lf 140203773452463) (lf 1753174)) (node (lf 11611185293) (lf 132505178579145) (lf 139105067180221) (lf 11611185293))))) (node (node (node (node (lf 141838207991812) (lf 8707709976289488437388) (lf 132506252353737) (lf 140754468831420)) (node (lf 110512261177481) (lf 12685058213) (lf 8523620447) (lf 3211559)) (node (lf 12147990677) (lf 175926223028272) (lf 8781695141208057757862) (lf 3490145)) (node (lf 123705863938193) (lf 1794255) (lf 1144045712428351662) (lf 1966192))) (node (node (lf 11074084997) (lf 16040452239) (lf 1720516) (lf 9445881518900173848766)) (node (lf 1140973575) (lf 1384601) (lf 1144037465621479638) (lf 3391797)) (node (lf 14429642887) (lf 13490495621) (lf 1049465172316979368) (lf 3309933)) (node (lf 10773348923201055662084) (lf 1062963875027648652) (lf 1007715) (lf 10773348923201055662084))) (node (node (lf 10134560903) (lf 62126769446929) (lf 1108003719927611542) (lf 3195139)) (node (lf 7674638256168252850316) (lf 139101174472885) (lf 1153045214564843680) (lf 3342661)) (node (lf 102814874558611) (lf 118211393167559) (lf 139104396091597) (lf 3449251)) (node (lf 1324114368627269638) (lf 16040714439) (lf 1728691) (lf 1324114368627269638))) (node (node (lf 22541666230281) (lf 1466419) (lf 68725987057741) (lf 3178773)) (node (lf 29138736029715) (lf 8523358271) (lf 130307497435301) (lf 3178833)) (node (lf 720662262378037388) (lf 1477220814650114056) (lf 69826438291503) (lf 3539327)) (node (lf 1532077) (lf 53331750363153) (lf 16980598971) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 7449485359) (lf 8855446076609906966728) (lf 1720444884831944766)) (node (lf 7379454317793767399556) (lf 846776247694688404) (lf 69825364418639) (lf 3408169)) (node (lf 1677910035) (lf 17248559293) (lf 132506789404901) (lf 3391845)) (node (lf 123708011454609) (lf 6241787981) (lf 1657386792662171696) (lf 123708011454609))) (node (node (lf 11074183301) (lf 26941189333009) (lf 1605780) (lf 141304359002305)) (node (lf 9961593105863934074886) (lf 12685107379) (lf 1843297) (lf 3522869)) (node (lf 1261021641035644936) (lf 125907840311429) (lf 68727060930661) (lf 3309935)) (node (lf 125906229469349) (lf 7449747535) (lf 811059) (lf 125906229469349))) (node (node (lf 13355901063) (lf 132503030849705) (lf 6376104027) (lf 3293443)) (node (lf 1543675923) (lf 103915996946589) (lf 15504023779) (lf 3408201)) (node (lf 119859250954395) (lf 118210990497927) (lf 139104127590573) (lf 3391869)) (node (lf 11745419399) (lf 16040714383) (lf 2089207) (lf 11745419399))) (node (node (lf 79791760605864921497911300) (lf 12550840499) (lf 12839492374438441861196) (lf 3424537)) (node (lf 29138736029701) (lf 140200686117051) (lf 1062975421309026468) (lf 3424599)) (node (lf 4228079639) (lf 1044949476249747652) (lf 140203907735783) (lf 1277980)) (node (lf 7315267629) (lf 123709085573321) (lf 1144052860663316666) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 5839151123) (lf 141304358756543)) (node (lf 86321394720901) (lf 1368215) (lf 123710025195735) (lf 3522857)) (node (lf 47830433718279) (lf 55530505183301) (lf 132506789404841) (lf 3539301)) (node (lf 1351717) (lf 7315628109) (lf 1657386792527724592) (lf 1351717))) (node (node (lf 1105927) (lf 35737416605737) (lf 1540282755446358038) (lf 141304224686305)) (node (lf 113261375774854) (lf 12550824091) (lf 1585320401457348688) (lf 3440961)) (node (lf 153933305774088) (lf 47834058006599) (lf 68727060930605) (lf 3441009)) (node (lf 125906229436549) (lf 5302181903) (lf 2023651) (lf 125906229436549))) (node (node (lf 13745036271623) (lf 97318390276241) (lf 6376087635) (lf 3457285)) (node (lf 12013707411) (lf 7084401006900703232156) (lf 1603340847750594628) (lf 3539273)) (node (lf 51129237020685) (lf 127008023044231) (lf 1135037413527748780) (lf 3506557)) (node (lf 1384489) (lf 62127843434569) (lf 2056315) (lf 1384489))) (node (node (lf 110511187370119) (lf 12550824083) (lf 53332690034775) (lf 3244315)) (node (lf 10268876947) (lf 17114325179) (lf 1612349146651181126) (lf 3178845)) (node (lf 6375858199) (lf 1044949476249747592) (lf 140203907735727) (lf 123158724870216)) (node (lf 11879686285) (lf 123709085573265) (lf 208915598884956) (lf 11879686285)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 14698602707) (lf 9445881521099734106334)) (node (lf 774704907479523460) (lf 1482921) (lf 140202833862863) (lf 3326251)) (node (lf 10268893319) (lf 1459221259950268420) (lf 128108474212521) (lf 3457383)) (node (lf 55528894308389) (lf 14027432077) (lf 8892402629997261095088) (lf 55528894308389))) (node (node (lf 2617434119) (lf 62126769446957) (lf 122609976533143) (lf 1157564758318907584)) (node (lf 10035389090457605734408) (lf 139101174472891) (lf 140752589668560) (lf 3547567)) (node (lf 1946378259) (lf 56629748359175) (lf 13429788191944442740780) (lf 3539313)) (node (lf 1368103) (lf 14027448519) (lf 2056403) (lf 1368103))) (node (node (lf 13745036271621) (lf 132503030833297) (lf 1126021967331868826) (lf 3178761)) (node (lf 14161207443) (lf 4362592315) (lf 128108474425541) (lf 3260747)) (node (lf 88521223397525) (lf 1646665) (lf 62129856897071) (lf 3408255)) (node (lf 1333091880732491784) (lf 62127843418185) (lf 8523833435) (lf 1333091880732491784))) (node (node (lf 110510650499205) (lf 169328347856916) (lf 69825498701911) (lf 3359007)) (node (lf 10537345173) (lf 175926223028272) (lf 128108608643239) (lf 3375457)) (node (lf 1288081174635397134) (lf 745551) (lf 131407143362735) (lf 1835104)) (node (lf 15906218149) (lf 114912724066449) (lf 140754468946156) (lf 15906218149))))) (node (node (node (node (lf 1106053) (lf 1433647) (lf 123709085524113) (lf 2089087)) (node (lf 110512261243017) (lf 12685058197) (lf 69825364451415) (lf 3227943)) (node (lf 12147925125) (lf 21475369008) (lf 9076843046387410583718) (lf 3514795)) (node (lf 123708011454621) (lf 14631420108) (lf 1974385) (lf 2064508))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 1720468) (lf 9408965512754617893054)) (node (lf 3154255887) (lf 105565197238424) (lf 1144037465621479630) (lf 3424565)) (node (lf 963853893275631750) (lf 125907571875973) (lf 1080992019110232232) (lf 3211631)) (node (lf 10773348927599370608644) (lf 1695823) (lf 1007699) (lf 10773348927599370608644))) (node (node (lf 11208302727) (lf 91882494582086001678942224) (lf 1108007568553853078) (lf 3227907)) (node (lf 7674638256168252850312) (lf 106115557073053) (lf 140752589553824) (lf 3227975)) (node (lf 120407060603027) (lf 127007486189767) (lf 139104396091565) (lf 3187075)) (node (lf 127005338443943) (lf 13893165199) (lf 1126035161941164210) (lf 127005338443943))) (node (node (lf 40133852274697) (lf 3959857203) (lf 53332555702301) (lf 3277077)) (node (lf 29139004465171) (lf 8523341883) (lf 1062977070778040516) (lf 3342673)) (node (lf 846764701413228684) (lf 1477224663142154248) (lf 13503521126143398363182) (lf 131951059927056)) (node (lf 1532079) (lf 62127843385361) (lf 17114816731) (lf 1532079)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 8855378520966094717072) (lf 1720444884026638398)) (node (lf 15944059559941) (lf 1466535) (lf 6376054863) (lf 3424553)) (node (lf 47830433718291) (lf 17248559265) (lf 128108608659657) (lf 3424613)) (node (lf 864779649611399312) (lf 7315529805) (lf 13577312605488510795824) (lf 864779649611399312))) (node (node (lf 13221666949) (lf 62125695688745) (lf 1761367) (lf 141304358904033)) (node (lf 96216999387271) (lf 12685107355) (lf 53332690051153) (lf 3350935)) (node (lf 153933305790484) (lf 15369543813) (lf 62129722662989) (lf 3342703)) (node (lf 125905424130181) (lf 5436465167) (lf 679987) (lf 125905424130181))) (node (node (lf 13356032135) (lf 106114751783057) (lf 6241869907) (lf 3326211)) (node (lf 1812111379) (lf 139100905971885) (lf 15436906723) (lf 3424585)) (node (lf 119859250946194) (lf 127007083520135) (lf 130307497500845) (lf 3416479)) (node (lf 15503581351) (lf 8781650092566125265038) (lf 16577781975) (lf 15503581351))) (node (node (lf 84122371432583) (lf 12148170899) (lf 12839366271999406604316) (lf 3473689)) (node (lf 29139004465157) (lf 12953575599) (lf 1062977070777794724) (lf 3473751)) (node (lf 6375563287) (lf 936859236700815496) (lf 132507192058063) (lf 1376296)) (node (lf 7315234853) (lf 132505178595529) (lf 2072701) (lf 7315234853)))) (node (node (node (lf 1409392645) (lf 11879702695) (lf 1761491) (lf 140204578824415)) (node (lf 95118293082253) (lf 12819259543) (lf 140202833862875) (lf 3162411)) (node (lf 5838659603) (lf 42336097181701) (lf 128108608430249) (lf 3359079)) (node (lf 29140078370853) (lf 7315496973) (lf 141303419363565) (lf 29140078370853))) (node (node (lf 1543577607) (lf 26941055115281) (lf 1540278906820018198) (lf 141304224686273)) (node (lf 44533509398541) (lf 16845856923) (lf 193520556818512) (lf 3473729)) (node (lf 10805780629) (lf 56630151028807) (lf 68726792429645) (lf 3457393)) (node (lf 810742502202318980) (lf 7449862223) (lf 2023635) (lf 810742502202318980))) (node (node (lf 22541666164743) (lf 132503030833321) (lf 16846151899) (lf 3514795)) (node (lf 14161191059) (lf 9298023808194401697964) (lf 1603340847750594596) (lf 3162443)) (node (lf 1279072873654468628) (lf 963883583378350214) (lf 1957999) (lf 3539325)) (node (lf 1333091880732508196) (lf 62128917192783) (lf 8523849851) (lf 1333091880732508196))) (node (node (lf 110512261111943) (lf 1482805) (lf 69825498701915) (lf 3391773)) (node (lf 10537312403) (lf 17114325167) (lf 1612349146651181094) (lf 3277149)) (node (lf 1288081172219478030) (lf 1044949476249731208) (lf 132507191861423) (lf 1638472)) (node (lf 15906250925) (lf 132505178595473) (lf 1711436586065690716) (lf 15906250925)))) (node (node (node (lf 78582687194285503361908741) (lf 11745419407) (lf 14430134419) (lf 9445881521099734106302)) (node (lf 918828891648401540) (lf 1482905) (lf 140202699612375) (lf 3178801)) (node (lf 118207768879239) (lf 13758963909) (lf 132506789159081) (lf 3506535)) (node (lf 55528088969221) (lf 15906480325) (lf 9445818464107209818288) (lf 55528088969221))) (node (node (lf 4764917767) (lf 35737416572945) (lf 1108007568553951430) (lf 1157563658807279808)) (node (lf 6493974569610265067656) (lf 103916399665309) (lf 123709957996704) (lf 3178821)) (node (lf 3959660571) (lf 56630687948871) (lf 139104396091621) (lf 3391859)) (node (lf 56628003282983) (lf 14966989007) (lf 2056371) (lf 56628003282983))) (node (node (lf 22541666164741) (lf 132503030800529) (lf 68725987057755) (lf 3326221)) (node (lf 7748434236364146507923) (lf 69823350956091) (lf 130307497681093) (lf 3293515)) (node (lf 103914654638235) (lf 44535120437257) (lf 69826572574799) (lf 3441023)) (node (lf 8560081976655523119240) (lf 62128917192781) (lf 8523833403) (lf 8560081976655523119240))) (node (node (lf 110511187370117) (lf 1387137825643986964) (lf 6510338135) (lf 3408159)) (node (lf 10268876933) (lf 175926223028272) (lf 131407143297191) (lf 3408225)) (node (lf 88521223381137) (lf 181425459019852) (lf 140203773255855) (lf 138553498501216)) (node (lf 12684992653) (lf 132506252353741) (lf 1153060609606910140) (lf 12684992653))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 132505178546321) (lf 1720444884832075870)) (node (lf 7379454317793297612932) (lf 12148056213) (lf 6376087639) (lf 3309863)) (node (lf 6641530511650192507012) (lf 12953559217) (lf 9076870068535266164902) (lf 3539297)) (node (lf 123705863905425) (lf 1679437) (lf 62129722499121) (lf 2080894))) (node (node (lf 11074117765) (lf 1450033) (lf 14094467220) (lf 141304359002353)) (node (lf 5301739535) (lf 1531963) (lf 1144037465621446862) (lf 3473717)) (node (lf 1253401) (lf 15369609413) (lf 1080992018976014504) (lf 3244399)) (node (lf 95119098552453) (lf 5436465223) (lf 1007667) (lf 95119098552453))) (node (node (lf 13355786375) (lf 91882494649641645491191824) (lf 9076798001593970114710) (lf 3252619)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 1859683) (lf 3342663)) (node (lf 120409073885339) (lf 113812943986823) (lf 132507057627309) (lf 3219847)) (node (lf 15503532199) (lf 16040845519) (lf 17114783975) (lf 15503532199))) (node (node (lf 40134926016521) (lf 3557187603) (lf 68725987057693) (lf 3375385)) (node (lf 15944596496389) (lf 8523341871) (lf 1062977070778040484) (lf 3359063)) (node (lf 846764701413179532) (lf 1477224663142137864) (lf 13503584177088541343790) (lf 1179664)) (node (lf 12483674284) (lf 62128917192721) (lf 17114816699) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 1728595) (lf 141304358887647)) (node (lf 42333143965709) (lf 1564839) (lf 8523604055) (lf 3457321)) (node (lf 1677910023) (lf 9445602264933595480224) (lf 128108608659625) (lf 3457381)) (node (lf 1008911880453062808) (lf 5436448781) (lf 13577312605488510795824) (lf 1008911880453062808))) (node (node (lf 13221798021) (lf 35737416622097) (lf 52232641372183) (lf 141304358904001)) (node (lf 113811198713999) (lf 16845873339) (lf 1585320401457348688) (lf 3375425)) (node (lf 1261021641035644936) (lf 1026932878649892996) (lf 62129722662957) (lf 3375473)) (node (lf 125906229502117) (lf 6375989319) (lf 1666398938913718322) (lf 125906229502117))) (node (node (lf 7305658333200028598407) (lf 132504104607919) (lf 8255152219) (lf 3350935)) (node (lf 10134659219) (lf 139100905971869) (lf 1876069) (lf 3457353)) (node (lf 1286173) (lf 127008023109831) (lf 1080994217999302828) (lf 3441021)) (node (lf 15503515783) (lf 1712209) (lf 2023655) (lf 15503515783))) (node (node (lf 92918464454791) (lf 1532083) (lf 12839492372788972978204) (lf 3490073)) (node (lf 10182728842672787832836) (lf 17114341567) (lf 1892455) (lf 3490135)) (node (lf 6375858203) (lf 8560226109437932765320) (lf 132507192058031) (lf 1474612)) (node (lf 11879686309) (lf 114912858284177) (lf 1711436586065690716) (lf 11879686309)))) (node (node (node (lf 2483200005) (lf 12819243183) (lf 1794259) (lf 140204578824383)) (node (lf 112710479126669) (lf 1107989973884518550) (lf 123710025162959) (lf 3244331)) (node (lf 5838659591) (lf 55530236715013) (lf 132506789388489) (lf 3408231)) (node (lf 55528357437477) (lf 14027432133) (lf 9445818464107210014928) (lf 55528357437477))) (node (node (lf 2617319431) (lf 62125695672361) (lf 1540282755446259734) (lf 141304224555201)) (node (lf 10035389073414974177288) (lf 9224227824150620029082) (lf 193520556802128) (lf 3506497)) (node (lf 720660063086346376) (lf 56630687899719) (lf 68726792429613) (lf 3482023)) (node (lf 1026915284316102788) (lf 7449731087) (lf 2023603) (lf 1026915284316102788))) (node (node (lf 40133852209159) (lf 106114751766673) (lf 14967070875) (lf 3547567)) (node (lf 10403111059) (lf 9298023808194401632412) (lf 1603336999258325028) (lf 3195211)) (node (lf 1279072873654468620) (lf 1035941177416278150) (lf 69826572574823) (lf 3359103)) (node (lf 1333088032240467976) (lf 53331750412305) (lf 8389615707) (lf 1333088032240467976))) (node (node (lf 84122371432581) (lf 29140480991253) (lf 6510338139) (lf 3490077)) (node (lf 12147925139) (lf 1144019871287689390) (lf 1612345298024710182) (lf 3342685)) (node (lf 1288081174635429910) (lf 647245) (lf 140203773452495) (lf 123159664394326)) (node (lf 12684992677) (lf 123709085556937) (lf 208915598770268) (lf 12684992677)))) (node (node (node (lf 9463472261) (lf 16040452263) (lf 14698569875) (lf 9445881521099733975230)) (node (lf 918828892453707908) (lf 1581225) (lf 140202699579599) (lf 3211569)) (node (lf 14429659287) (lf 125907840344261) (lf 1080992019110461640) (lf 3539303)) (node (lf 55528894341157) (lf 13758931085) (lf 9445818464106941382832) (lf 55528894341157))) (node (node (lf 4765048839) (lf 62126769446953) (lf 999917328870719638) (lf 3162371)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 140752589668512) (lf 3227973)) (node (lf 6107144219) (lf 56630687883271) (lf 132507057823949) (lf 3506547)) (node (lf 56627600613383) (lf 16040730831) (lf 1859795) (lf 56627600613383))) (node (node (lf 40133852209157) (lf 132504104607889) (lf 53332555816989) (lf 3211535)) (node (lf 1220629) (lf 4362592303) (lf 130307766132901) (lf 3342667)) (node (lf 103914386186381) (lf 1477224663142154308) (lf 69826572574767) (lf 3473791)) (node (lf 163831125229612) (lf 53331750395921) (lf 17114833147) (lf 163831125229612))) (node (node (lf 110512261111941) (lf 169328347742228) (lf 69825498701903) (lf 3522847)) (node (lf 12147957909) (lf 21475369022) (lf 9076870068535266394310) (lf 3440993)) (node (lf 123705863938201) (lf 1695949) (lf 1080995317645164718) (lf 1867876)) (node (lf 15906349229) (lf 123709085556881) (lf 140754468946108) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10c23c4c3370861 0x1bfa3c5c33d08f2 0x12c43c6c66b0e86 0x1e462ea860a8f1f) (w 0xbae17582f103cd 0x13123c9c5a50c15 0x1d3438547958c62 0x10da3cbc7310e17)) (q (w 0x196633386590dce 0x1e6e23e87998262 0x10da04ec39f0139 0x127c21e479d88fa) (w 0x1d64373479f8b92 0x1e8e3a6874a8f43 0x12c42f787a58dfa 0x1ea629a84630f4f))) (q (q (w 0x16de2db85c10a01 0xcba3d5c5570c11 0x108c212853d005a 0x1eb620b85e10bf6) (w 0x56e0ad80d10291 0x58c0b382ad0299 0x10cc3d086668f5f 0x1943d9c1310f63)) (q (w 0x1ede2d684328f6b 0x17ec3dcc5bb0849 0x1ef62ef85fa8f77 0x1d243dfc7590ead) (w 0x175424785f30c16 0x10fc2da84448f83 0x4141918426887f 0x1cc23e1c5bb088b)))) (q (q (q (w 0x1f162c485ef0f46 0x16b43e3c0e904f5 0x1e76088879c8f93 0x13ca3e5c5b10bf5) (w 0x1d3433a47cd8992 0x177c31585fe8ceb 0x1f463a686b08f9f 0x17fa3e9c7470dad)) (q (w 0x1d6437d47d58bbe 0x12d43ecc7570faf 0x177c16685fe8fb7 0x1d0c35247dd8c52) (w 0x1e1c31587708d4b 0x1cdc37647df8f0a 0x146c27247e18e36 0x1b9e3eb86e68fc7))) (q (q (w 0x1c1438147d78862 0x12d43f2c6b70e07 0x1fa63e886a28fcf 0x110a3f5c7030965) (w 0x169430347ed8692 0x108a3f8c4310fdf 0x177c2fe47f3863a 0x1fde3ac86ae8feb)) (q (w 0x10aa3fcc6290fa9 0x100c26247fb863a 0x1ffe29486008ffb 0x180a400c7590e5d) (w 0x195433b48038a7a 0x1a6437c86dc8cab 0x2a33bc1df06fa 0xedc3f8480581ee))))) (q (q (q (q (w 0xd2c00543b38766 0x201e16185fe8fe3 0x1a6e0ef864f0d35 0x135a404c4150849) (w 0xb3c2ff480b8b56 0x203e2f181e6901b 0x79a408c2d90605 0x1d34351481383de)) (q (w 0x205e2a18602902b 0x10aa40cc7050d51 0x207618e881b81ea 0x1d5a40fc2f303cd) (w 0x208618187f78fee 0x1c52411c7e90609 0x176c30548258eb2 0x20a629e8596904f))) (q (q (w 0x1d5a34cc69903bd 0x51422d47579002 0x1fdc3d54801883e 0x1a96352874e9057) (w 0x17ca416c7430e9d 0x2012352c27f0d4a 0x208c13f4805820a 0x10aa411c19b047e)) (q (w 0x1054220482f8056 0x1f463e8874a9063 0x1d34345483385fe 0x1d0c35948358d46) (w 0xc8427448378d1a 0x20ee20c84229073 0x15941be87d30e49 0x1baa41ec2e10fa7)))) (q (q (q (w 0x20fe3ae86eb8e86 0xb8c18148418862 0x21163a186cc9087 0x21261b288478dfe) (w 0x177c30d484b896a 0x213e3a08644909b 0x1542428c0030d2e 0x214e27284e903f6)) (q (w 0x1a3242ac2cd03cd 0x215e399868d8e86 0x1b6242ac2bf10a9 0x213e1be8003109e) (w 0x135242cc7a50be5 0x11ec218485b8b46 0x217e2a484e490bb 0x218616082d103cd))) (q (q (w 0x182a431c19b09ad 0xb8c24184b50fb2 0x1936327864c8fb3 0x1712136c26d01b9) (w 0x1e843a4464f84de 0x1bbe38286ee90cb 0x17ca0eac19b03a9 0x1e9425b48678baa)) (q (w 0x21ae3f282fe90d3 0x1f5c258486d8962 0x21be41985f28faf 0x21c613d87e905fd) (w 0xe12439c3e1096d 0x167c2cc83bb0a8e 0x216642c84b090eb 0x21de2cf81f50b2d)))))) (q (q (q (q (q (w 0x17c243cc5e703cd 0x21f6182887b8fa2 0x1e6a43fc5330be1 0x1c14368479b8222) (w 0x19c2440c6910da3 0x220e09986718cae 0x221611f852b10f9 0x12d2443c1090261)) (q (w 0x1914001488987ce 0x1e3c09946458c8e 0x1e3e03181308c8f 0x1cb2445c06906c5) (w 0x195c349472d8d36 0x7160e281e68d27 0x1a4446c3e106c9 0x195e32b86aa911f))) (q (q (w 0x12da428c85103bd 0xf841af4891908e 0x1a5e34b81de9127 0x134a44ac5a50bdd) (w 0x1b641be48978b46 0x22663e885f68db3 0x1c0439ac7370e69 0x227625b85931137)) (q (w 0x227e1f088911119 0x2286351874d0cd1 0x752451c70b0d95 0x1cdc36748a5847e) (w 0x4cc453c66d0d9f 0x22ae35983029153 0x223603488a91119 0x22a6099878d096d)))) (q (q (q (w 0x182a456c54b09cd 0x18fc00148af8b4e 0x1cdc347463f8c82 0x10da458c66d0c83) (w 0x1d0c33548b38212 0x4b445ac6b30cd7 0xada45cc303116f 0x37c09642b784de)) (q (w 0x22f62ef861c9177 0x1cb245fc5a70c0d 0x182c109856505ba 0x228413e472d8c0e) (w 0x17c09948c18266 0x231606f84249187 0x9ea1b0c31106c1 0x13a2463c6510d46))) (q (q (w 0x22d409848c9865a 0x1a4466c3051197 0x23460348130919f 0x234e0ff82af05ad) (w 0x75a46ac0eb0265 0x14a42f848d78336 0x236e02880c491b3 0x237613d85a70be5)) (q (w 0x194632886a30e96 0x1a8e337881904f5 0x1d2e21b86e70969 0x10aa40cc8a70261) (w 0x37c21448a7865a 0x235a470c27b11bf 0x9c42e248e380d2 0x220c38348e58832))))) (q (q (q (q (w 0x1d4c35488dc9107 0x239e3f284b691bb 0x31405e839b0815 0x23ae3ac868891d3) (w 0x17ba476c4190849 0xacc2e248ef8a56 0xab416a42b5856a 0x23c611e830485ab)) (q (w 0x1d5e30387570b15 0x4c2479c3110855 0x1a3e34787370cda 0x22dc18248f583b2) (w 0x23de20a8426916f 0x23e624782e30c15 0x9f447dc5ab09a9 0x1aec3a186ab0e1a))) (q (q (w 0x1662355c7550e9e 0x4ca47ec59f0732 0x22c603481d91162 0x10da47fc06903b1) (w 0x13ca480c337091e 0x241621a89038b52 0x181a483c3e506c9 0x10141b649098aae)) (q (w 0x4f409f86769217 0x243e3a1875c921b 0xbde0f081e305ed 0x244600380050249) (w 0x1c32489c57903cd 0x1074221482d905a 0x110a48ac5d10242 0x4840054917882a)))) (q (q (q (w 0xbbc24c861e9233 0xb140f3491b8ba2 0xf0c2c0491d8572 0x24860fc8166923f) (w 0x158e2b085630ced 0x1cca491c4cb0a01 0x1e5c2c549258e86 0x24a62d184f2924f)) (q (w 0x1c32495c3f70989 0x243c38c470d8e86 0x1c6e39b871a921f 0x130a496c3f10985) (w 0x12fa261c3f1092e 0x23ac38a492f8926 0x28c05288508e2b 0x5dc0bd813d0276))) (q (q (w 0x24c629585f091d7 0x1c3a499c3310a11 0x2494366470f8e6e 0x246a492c5930d9b) (w 0x14f42fe491b8c62 0x204e10b8812926b 0x187249bc0470a09 0x24e62e385090b72)) (q (w 0xd9a49dc31106cd 0x1934001493d87ca 0x24fe03383668c9b 0x207a3e0c2e30f81) (w 0x79416b481f85ea 0xc043fb860c9283 0x164436683648603 0x13d24a1c3e50aae))))))) (q (q (q (q (q (q (w 0x8f43b249458992 0x1aec35c4765847e 0x251e01381668d73 0x252619b84c909ed) (w 0x123c47c883f0865 0x21e430e483f8baa 0x1c663a187189297 0x1d0e29f831f09c9)) (q (w 0x253616382bb03cd 0x19fa4a7c4cb09fd 0x175447c467f8d76 0x187c2b9887892a3) (w 0xb8c41049538c46 0x16e4275482192a2 0x188a4abc5fb12ab 0x6da310c6210b62))) (q (q (w 0x272311c02703f2 0x17e4469409d8052 0x2406088890091a7 0x21621d9c48b0765) (w 0x192c001495988ce 0x190e32180028c97 0x72001c6490005 0x1a540ef401d8ca6)) (q (w 0x192636a837c83bf 0xdf2329c6d706f9 0x1b741be46958db6 0xdf636f837c8dab) (w 0x16ba1dcc6e10771 0x1cfc2d746d78e7a 0x19ee3ac867a8b5f 0x1b5a1dcc7590771)))) (q (q (q (w 0x1cdc33046d78e9a 0x7639b801c8cc3 0x19e2337c7050cdd 0x1d140ef46798d76) (w 0x19263a2864883bf 0x194a321c7470c85 0x1d0434246538e8e 0x1aee3a086be8d0b)) (q (w 0xa35fc7410d89 0x1ca434a40038e52 0x1b0637c86c08d2b 0x1b52325c6f90c95) (w 0x1ab432e46c58df2 0x1ab61c087ac8cbb 0x9e226cc19b09b1 0x2a36ac19b1016))) (q (q (w 0x109421584190646 0x99c13288508db7 0x9fc13d81990dbb 0x205438586d48dbf) (w 0x1ac438584d48dab 0x14ac44283050b46 0x46400546e18336 0x23ec13c46f98236)) (q (w 0x1d543a786570e1a 0x1c160cd852b0be2 0x71c394c5cf0a09 0x125424d83848e6f) (w 0x1cfe0ff85fe8e7b 0xe742dd87418a9e 0x1d163dd84250856 0x19123a3c311084d))))) (q (q (q (q (w 0x10cc21b84130672 0x123424386c48e9b 0x1d063a085fa8eb3 0x126c3d6c3f10975) (w 0x108c1ce87408f77 0x16da405c7bd0bbe 0x164a442c56b0a26 0x18c1f381db10ae)) (q (w 0x1c3c26a48578482 0x1c1413c85a30d4e 0x1b824adc52b0336 0x169c4ad46e1847e) (w 0x223c3ba47058e0a 0xd9a4adc3310692 0x22441b3495d87c2 0x257e0fd854e9123))) (q (q (w 0x180c2ff81f5101d 0x6f40df8850901f 0x258e2ef861e92c3 0x95e12b824d03cd) (w 0xdf2413c475104d 0x16224b2c3d507ba 0x39c09949678a5a 0x1ffe3ff859292d3)) (q (w 0x186a4b5c4770961 0xc124b6c55508e2 0x19c439d496f847e 0x1ec038800a92e3) (w 0x1b14391853a92e7 0x25d623a84b08a77 0xa2a4bbc49d0709 0x17fa4bcc0df0326)))) (q (q (q (w 0x25e40ed497b8bc6 0x25e6346866b0266 0x25d2001c0030cc9 0xbc197466588be) (w 0x25f6081842492eb 0x1fc23cfc3430f3d 0x109421e80d1020a 0x1fcc1c2849d08b6)) (q (w 0x17242ef84150f3e 0xa64421877092ff 0x41421249818d72 0x245422181230016) (w 0x174420a84cd12b6 0x110c091800a92b7 0xe141a18983922a 0x256c2e285e10f86))) (q (q (w 0x1dd43f989810da6 0x9a42e8841507c2 0x12d44c08706930b 0x1de43c389850906) (w 0x25e439987fe9303 0x25fc3ba806907c2 0x1de413489810bbe 0x1ffe070864a8e67)) (q (w 0x2606264855709e5 0x261619883490f02 0xd9c0ed84d10b25 0x2a4c3c06907c2) (w 0x110c2e281230f86 0x1744134895b122a 0x10544bf8787130a 0x1cd43bf89870eea)))))) (q (q (q (q (q (w 0x1ad4412868d108a 0x1dc418286af0d66 0x1cce39982c30ef2 0x1f0e049807b018d) (w 0x12da4adc62b12c5 0xb94305497f87ba 0x26163df866685cb 0x8fc4c3c2990ee1)) (q (w 0x134a399c7331313 0xa4197498b8a56 0x40c0b38429073e 0x263620a897c8053) (w 0x18924c7c5d90be5 0x120c3c349918b92 0x119c4c6876a9327 0x3dc3a384d2932b))) (q (q (w 0xd2c3c0800b0992 0x1d1e20a84450692 0xdb406f80510251 0x4241c2831d084e) (w 0x1e7c21e8443093a 0x22724cbc7870b92 0x14ac2fb489d87c2 0x246609189189333)) (q (w 0x155c3c085cd1305 0x164c2c583cf132e 0x19c438687350e8e 0x26643aa874f0ea2) (w 0x105444e8775088a 0x1e143bf852b0ef2 0x1e144ca89890e66 0x1822399c7330ef2)))) (q (q (q (w 0x213a3a3c2090416 0x37c099489d821e 0x2626134828a9307 0x91e12381df0d39) (w 0x1a761f486490dc5 0xd262e683490879 0xc64361c64d0d85 0x21324ccc019132f)) (q (w 0xc078499b8c4e 0x82c10389448007 0xebc1da84f281e3 0xed62b5859e875f) (w 0x1b624cec4c909a5 0xde41f4499f87a2 0x384237437b86f6 0x1b6434a86450dea))) (q (q (w 0xa2c2de85fe9343 0x177430549a38586 0xe4c26949a585ba 0x26a62b58620934f) (w 0x23da0a0c14102ed 0xb6c17f49ab8622 0x26be0348364935b 0x11fc25a83ab0c0d)) (q (w 0x26ce29b85f09363 0xa44bc8970be1 0x216c4d949b58196 0x7ac2fb49b38a6e) (w 0x67402e81da83d7 0x1fb620a87ec936f 0x26c24d5c0df1355 0x40c21449b98b46))))) (q (q (q (q (w 0x1c9c2b249bb882a 0xfa432e86e4937b 0x1822048c38f0122 0x15c442643e98bba) (w 0xb342a287f48c13 0x1b9631387d48cbb 0x1c8e36287230a71 0x21523fac78d0261)) (q (w 0x8cc34c49bf8ae6 0x73428049c18452 0x189c32e49c38ade 0x12d44238366938b) (w 0x1abc3df860a908f 0x26564ca8778938f 0x14d42eb84810ced 0x1e8c4c785f70be6))) (q (q (w 0x8cc11484b70dfa 0x263c3e889ac9393 0x1de24e5c4770cee 0x5bc0ab49cd931a) (w 0x1d5435c867905fe 0x272c29a838f0bee 0x27241d489cd0ed6 0xc120b7c2290466)) (q (w 0x272e383838f8d72 0x111448c49cd896e 0x17443ba84151062 0x27324e7c4710ef2) (w 0x32c44e49c99392 0x4c409989b70bae 0x1e8c335868d0be6 0x1a41ec86b10d66)))) (q (q (q (w 0xea40b789cf060a 0x221a0b7c77f1392 0x13ec3ba829700d2 0xe14200859b0a22) (w 0x13342b58625093a 0x19dc1d284150b8a 0x175c16c85290a6a 0x216417f85f70ba6)) (q (w 0x1ae43c382690ba2 0x1d9c11387070ce2 0x1e8c4c78229047a 0x8cc3bf84b10dfa) (w 0x5bc39987830ef2 0x221e4e584b089f7 0x21620b7c16f09f6 0x26540b785d50906))) (q (q (w 0x16e4312416f8ee2 0x174448c844089f7 0xd2c0918442913b 0x3dc21249958ba2) (w 0x11144ca800b1393 0xc741b649cf882a 0x1274021838507f2 0x17243cf843d0886)) (q (w 0x187a4e8c34b082a 0x177c313865d103e 0x275635c82fe93a7 0x12da4ebc415088d) (w 0x274c4c948499092 0x1e14399878308e2 0x264e3bc85d102de 0x207c45e89bf0fa9)))))))) (q (q (q (q (q (q (q (w 0x17443c286270cba 0x274e4e382fe8cbb 0x19dc16e89d98bba 0xa5c0dd81d693b7) (w 0x6dc36982f70d26 0xc440c9802f06c6 0xb3c08189bb0516 0xf444ed845f0ed6)) (q (w 0x111c198884b0716 0x9a42e8878503a6 0x8a43c1865d0f0e 0xbde20a87710466) (w 0xb8c4eec6b305fd 0x277e08481310cd6 0xc44338898311ed 0x260e25a88470e0e))) (q (q (w 0x1294145837f12e9 0x1dac16781031376 0xf444ed844908be 0x12ac17b89830716) (w 0x8cc4ef82690f0a 0x1e0c32e87870452 0xbde3b8877500d2 0x26dc0ec803b1341)) (q (w 0x19ac34681310266 0x25d603483050d66 0xb3c4bc82e31155 0x1e144ba845f0ed6) (w 0xe2c1e880690efe 0xbdc1c78707096a 0x19743c382690eea 0x19da17bc7710f06)))) (q (q (q (w 0xb8c17f48ab934a 0x1c1c4bcc6b912eb 0x19743c382f70962 0x1ccc3c187791326) (w 0x27720b7c16f0ee2 0x22d409942f78cd6 0x1cce2f186008cbb 0x5be0b789cf0ef1)) (q (w 0x264e31782eb12a5 0xd9a0b7c29902dd 0x252a4d2c66d0d9e 0x18bc12c824f05d6) (w 0x273e1a785089297 0xe242f7882d09a5 0x19040ed482d8a6a 0xd2620a834893b7))) (q (q (w 0xe124eec56d0709 0x30a4efc3ed07f2 0x20cc43349e18126 0x219e2f185fc9067) (w 0x21ba4f1c5b90a01 0x21ec17f486f88ce 0x279620a842290f7 0x164a4f3c311108d)) (q (w 0x119c25849e98a56 0x96412781e693d7 0x27be198844693db 0x4cc4f8c78d0969) (w 0xe124fac0df13e7 0x226c25943438686 0x226644c830493ef 0x1c41b949f98a66))))) (q (q (q (q (w 0x27f607b842693f7 0x20ae2ea882b0605 0x181a4ffc41d0015 0x15cc30e4a018baa) (w 0x28162a187bc9407 0x188e31185c30515 0x134a078c0f10605 0xcba503c3130a6a)) (q (w 0xebc25a4a09873a 0xeac1d384f2875f 0x1c942b343af875e 0x1c9611c83048acf) (w 0x10f2505c4810969 0x10ec1aa4a0d893a 0x12d221dc04b0782 0x138c2144a0f87c6))) (q (q (w 0x31400f809e9423 0x17543e2401f8186 0x17543ab47c58aae 0xf041ac47578aae) (w 0x28562e588bc9427 0x17ea50bc6330bf5 0x15ac4a54a198a7a 0xcdc4a1494b8b8e)) (q (w 0x24de02289369287 0x10ca50dc5a50865 0x287e2588a1d8dce 0x288624185d512b1) (w 0x164a511c62b1179 0x1cc0054a2587ce 0x28a61e08356944f 0x1832515c4430882)))) (q (q (q (w 0xb8c2418a2d8aae 0x164444d84b6945f 0x28ce2d28a1e9463 0x21a42fb4a3590b2) (w 0x15040d784e690d3 0x28e61e780c4946f 0x139a51dc47d0969 0xcdc21b4a3d8996)) (q (w 0x290616487ce947f 0x1932521c2270b15 0x1d34522c10d0226 0xee2523c6d906fa) (w 0x1e842ae83330766 0x1f8427943b38f7e 0x262a524c4370773 0xc84211498b8992))) (q (q (w 0x250e03289429497 0x2412526c0651279 0xd92482c7a1104a 0x48c48b4a4f8d92) (w 0x294e26484d494a3 0x11742398411143d 0x21cc3d285f694ab 0xc123d2c4630a62)) (q (w 0x132c2e241eb83d6 0x108c016842494af 0x296e074812c94b3 0x12ea52ec5730c41) (w 0xc8c2154a5f8806 0x10242604a618202 0x186a532c63314c7 0x1882533c5c70ad6)))))) (q (q (q (q (q (w 0x29ae2b88a698936 0x6d2536c5cd0885 0xc842154a6f83f6 0x29ce164860294e3) (w 0x17fa53ac5770a11 0xc842134a778592 0x17f616385fc884f 0x1c4a53cc54b0bbe)) (q (w 0xf042214a7b8cae 0x1a2c0ed4a7d8882 0x2a0611e830294ff 0x16ba541c6cf06c5) (w 0x105421e45af8dde 0x10f40258440950b 0x2a2622b814c950f 0x1e5e26987970b11))) (q (q (w 0x2a2e29e8543065d 0x1092546c4150fe5 0x2a4620a8a8f81f6 0x12fa549c3ed06e9) (w 0x2a5e31b8a958312 0x12ea54cc0ff14e1 0x14f44334a9b8932 0x2a76100855090cf)) (q (w 0x201a54fc419084d 0x179422d4aa18c6e 0xefc3104aa3892a 0x16ec2fd4aa5877a) (w 0xe5c1cc8aa78846 0x2aae0ff85509553 0x1642556c41b150d 0x1f6c3064aaf847e)))) (q (q (q (w 0x2ace04b80c69563 0x74c2914ab58802 0x2ade1a283728a47 0x10f255cc47d0961) (w 0xc844f2443d86ae 0x2af616c82969577 0x20c255fc41b0881 0x1392560c5d1023e)) (q (w 0x29be2df84e914de 0xa5a561c0f3153d 0x18cc4014ac59022 0x2b262e88296958f) (w 0x177c29e86270bf5 0x2b3631487bc9597 0x1822567c3810949 0x1a140e146098936))) (q (q (w 0x2b4e0fc81b495a3 0x51620f814501b9 0x27fa20fc07b06d9 0x173421f844106a6) (w 0x2b562e384fe93ff 0x193a3f6c5cd0fd9 0x171c2834ad78b9e 0xbc0da4ad98ad6)) (q (w 0x2b76265873695b7 0x2b7e16486350c05 0x1cce0f388610e65 0x2b8620c80f704d9) (w 0x2b8e1f583f70709 0x79a50ac81f1429 0x17fc2fd81ff0552 0x1b7636e827a95cb))))) (q (q (q (q (w 0x28362e4841b1419 0x1e40d3825303b9 0x94e2a684ea834f 0x15fa56ec50f15b9) (w 0x4b2573c2230796 0xcdc3cd42f785ee 0x1e4a575c06915d3 0x7344914aed8f7e)) (q (w 0x2bbe29484d49247 0x4ca3f7c7ef0865 0x10542134af180c6 0x15ac2e388bc95e7) (w 0x2bde1f1884a95eb 0xd5257cc109088d 0x2bee39b85010786 0x153a57ec40f0849))) (q (q (w 0x10a257fc3a10402 0x37c4794b018b76 0x2c161de84c49607 0x2172583c38b08dd) (w 0x2c264d883a70b4a 0x288a491c5cf1245 0x237a585c5cb05de 0x151430148df8622)) (q (w 0x2c3e0c38a62961b 0x2422588c2c9102d 0xe8454e4b13921e 0x29e63158a78953b) (w 0x2c4257ac62715e9 0x18b43dd4b118c6a 0x29462e88a508f77 0x20b258ac6291015)))) (q (q (q (w 0x7a44d9482d8716 0x27e611d89f89367 0x22a1d9c48b0765 0x129a044c089000a) (w 0x141a045c4a30706 0x2722251c5030b66 0xf4c1d944a78832 0x1db404187668767)) (q (w 0x1db403a800a8a07 0x218e26488628a0f 0x20323ffc0e70ffd 0x59a406c1030f72) (w 0x2c5e30189c995fe 0xc6636c86bb0631 0x298a58cc1a104f9 0xe743014a638c5a))) (q (q (w 0x2c7620284c49637 0xcdc209810d0869 0xf842958868963f 0x13ce19b84f29643) (w 0x172c2e24b238992 0xb343014b258bbe 0x4342194b278a8a 0x100c0c284c49653)) (q (w 0xcdc21a4b2b8c72 0xc4c29684d2965b 0x20142124b2f8b52 0x172420d84469663) (w 0x2cce10785688837 0x10da59ac4670ed5 0x216c49846e78dce 0x1f1629587c490b7))))))) (q (q (q (q (q (q (w 0x244e2e389130a11 0x111a582cb05097d 0x164259bc5c90932 0x242259cc207041e) (w 0x11c21f4b3b8fb6 0xc8c20f4b3d8086 0x176c2428606883f 0x44424787ee967f)) (q (w 0x44424384329683 0x1b1e36383409687 0x4c25a2c5bf0851 0xe2c2584b478222) (w 0xf4433b4b49896a 0x120c45788709697 0x1a5437a4b4d85c6 0x193237acb070d2b))) (q (q (w 0x3940bb81790072 0x5e25a7c0ed02a2 0x2c1a01cc1770072 0xdf432486f3169e) (w 0x12c425a8b490756 0x1adc38186af0cf6 0x13de19d84f6969f 0xce42b286450e4d)) (q (w 0x15963c4885d0762 0x8e634e82390ced 0x209c5a68b4f05fd 0x120c171860d0f22) (w 0x71c28785008e4f 0x27543b14b4d8996 0x196a393c2e30e4e 0x702035c06b0c7e)))) (q (q (q (w 0x16420e0c6970d0a 0x604187465b87c2 0x17440908440969f 0x66c13e4b51883a) (w 0x8040ff816696a7 0x128e0e284a296ab 0x2d5e32486f308d9 0x10fe4ff8357087d)) (q (w 0x2d660f081e505a5 0x2d6e23c84730db1 0x10aa5aec3990979 0xdb25afc32301fa) (w 0x2d86191842b0042 0x10ca5b1c1bb1265 0x2d325b2c48f0222 0x142c2804b678b9e))) (q (q (w 0x2dae0cd81da96d3 0xd0636c86bf0681 0x131235fc5330ced 0x171c30e4b6d8316) (w 0x24ee034893a96df 0x22ca363c64d0d8d 0x173c28482970662 0x139c56d84e49167)) (q (w 0x2dce20986d696e3 0x288a5bac32d09d5 0x3440054a238b8e 0x105452c402d805a) (w 0x1fa63f482fc96ef 0x1e625bcc19904f1 0x1c544a24b7b8222 0x209427941d583aa))))) (q (q (q (q (w 0x12d459d86fb0b46 0x2df623d855707c2 0x9fa5bfc7a11659 0x120c59d4b818326) (w 0xf8423d84ae9677 0x134c451835e895f 0x14bc296867689a7 0x2e0e32e83049147)) (q (w 0x13ca420c8411211 0x21043ae85a90e32 0x13ce19b85571212 0x9e2420c86b0969) (w 0x20dc0ed486b8336 0x220c4394b85860a 0x2e1e02483569107 0x213a5c4c02b0369))) (q (q (w 0x99413c4b8b81c6 0x11fc2b08606971b 0x21464d98850971f 0x76a390c1df0e41) (w 0x12da0cbc1970466 0x2e461ec83670722 0xf6418989a7096d 0x15c321869e934f)) (q (w 0xd9a122c24500be 0x101425e469f80d2 0x2e563db827c9727 0x12c425a845d12c9) (w 0x2e662ec85f0972f 0x17544844b9b8cee 0x2e7e3188620973b 0x2e8617082dd0d31)))) (q (q (q (w 0x229a3d5c9290f55 0x198c07748a78202 0x84c27a40ef8c7e 0x81c0e1420d841a) (w 0x164a331c1d703b6 0x66c13f4ba38486 0x2e9e5688696974b 0x76a5d4c1cf0a09)) (q (w 0x198a5d5c00f002e 0x8ac34b4bad8d06 0x2ebe0ca827e8457 0x1632172c5dd05c9) (w 0x8b611681d9041e 0x142c2b584cb15a9 0x2ec62e582968b1b 0x8d41154bb3903e))) (q (q (w 0xb6c16f86968457 0x14f45c08956846b 0x13ac0138ad29703 0x172c177895a95a7) (w 0x2ed62b58b6e92b7 0x171c265856b16d1 0x172c177861e96d3 0xce402c8362976f)) (q (w 0x2ee628584e480b3 0x2ee25ddc54b0369 0x7b40d24bb98996 0x7b611f8592834b) (w 0x18041d08b550a9d 0x1cd42c54bbd82ce 0x2f062d38278977f 0xce421a4bc38be6)))))) (q (q (q (q (q (w 0x2f1e26484d6978b 0x1f525e4c5550c41 0x296a5e5c62910c2 0x45c5e24bcd8222) (w 0x2f3e0fb8602978b 0x79a5e8c39906dd 0x2d32176c2ed05d2 0x2d362e78add123e)) (q (w 0x162a5e9c6331259 0xe2c1af455f8abe 0x2f5e17a8ae497ab 0x1642018ca9d0061) (w 0x44441f4bd99136 0x2f6e2b78500907f 0xfce1f983ff0709 0x16721ffc4090989))) (q (q (w 0xccc5274bdd8aea 0x18cc50c4a4f8766 0x24a62ab892897bf 0x12ea5f0c54b03cd) (w 0xdfc1c083990952 0x1cea5f1c7410bf6 0x1f845914be58d72 0x157e3a3855e8fc3)) (q (w 0x1d2a3a3c0330c95 0x2f9e23c83d5067a 0x287a35fc5310d7d 0xeac2c54be988fa) (w 0x19c45a34beb8b26 0x26964d2813097db 0x26025f7c3470709 0xcf45244bf1866e)))) (q (q (q (w 0xc942764bf38916 0xc94018851b035a 0x22840964031835a 0x1f863f0878897eb) (w 0xee229cc7210a71 0x13cc19b87890b46 0x168e1f384b68773 0x1312390c6450469)) (q (w 0x197417f4bf787fa 0xcfc19e884e8cbb 0x2fe62a48384909f 0x1b342c44bfb8c02) (w 0x18dc23d877a8d9b 0x2ff62f687710fbe 0x28925ffc23b0609 0xb8c5164a258486))) (q (q (w 0x123c4ad8786945b 0x155c1dc4c0188e2 0x300e088812c8773 0x12d2602c8610bfd) (w 0x10c244dc5891136 0x19c49e4c078dde 0x29e653c82ea927b 0x24ac2a74c098c3e)) (q (w 0x18741e389629817 0x1cd432d4c0d8bbe 0x303e5d786de8cb7 0x6d2608c8a1025d) (w 0x15b42cf4c1383ee 0x178c1c289df13da 0xc7c56d85fd0bc2 0x132c29e84e509ce))))) (q (q (q (q (w 0x2eec27445fd8a1a 0x6cc2744adb89ca 0x15e45114325864a 0x2eee2bc85009447) (w 0x253416382eb1445 0x3056450827e9447 0x2eea433c86713d9 0x2eee2e381e7038a)) (q (w 0x79a42fc31f10bd 0x14443ba4c178a8a 0xb442b98a148a23 0x1c3c5294c1990c2) (w 0x30763fb88ae9837 0x7bc2734c1f85fe 0x178430041ef96e2 0x181c16e85629843))) (q (q (w 0x142c51e4c238c16 0x30962bc8a14947b 0x294a613c57f1179 0x8641304927924e) (w 0xbf2130c0c7017e 0x2f82614c6d50d62 0x15242fd4be18bc6 0x17ec2dc8b709857)) (q (w 0x2efe2ab8bbe96e3 0x4c2616c2e10dbd 0x1a44f94c2f80aa 0x30ce1cc87409863) (w 0x21842ff8be10c05 0x309e6068c2697c3 0x17ea169c2a905a5 0xf846184c339866)))) (q (q (q (w 0x30d60348b829863 0x22b62a58bcf1159 0x3c5d5888112b9 0x2eae2bc89229103) (w 0x2b4616f8ad10469 0xc7c1fd80970745 0x1f9c1824bcf8a92 0x30de0ca82788fcf)) (q (w 0x9ea60ecc1d10e1 0x1ac43df8815115e 0x106a61cc2fd0d5e 0x18a4304441b893a) (w 0x270e2e789c28c13 0xc25a1c4111685 0x189c60c403180fe 0x293e1e98a4e9833))) (q (q (w 0x305a5f4c11117d1 0x305e2ff86030bc6 0xd1c1b74c3b90c2 0x306e60d86a6987b) (w 0xa5a5f1c5e117c5 0x2b1261fc5b10b7a 0x26fc50a4ac58376 0x26fe4e286270dca)) (q (w 0xbfa4e2c19904f9 0x1dc09b4c1d983a 0x8ec118869a80ef 0x21544bd81e68d37) (w 0x31062dc85fe92f7 0x1704621c26f1775 0x300c08887b08b83 0x311e1718c1c988b))))))))) (q (q (q (q (q (q (q (q (w 0x4ca624c81504fd 0x1a40cd8c15982a 0x181c4d8883c9897 0x1c1c3b18b490f26) (w 0x66c62446078b4a 0x23060cd88c0907b 0x300a4d8c6330ef5 0x313641e8c498cd2)) (q (w 0x4b2627c2f90549 0x2fd413e47b18f62 0x1ec25fac267021a 0x4b23d8c413021a) (w 0x2e8460e46598cb2 0x314e5d082fe98a3 0x28ec38386711805 0x315e2f0874098ab))) (q (q (w 0x12d262cc4170709 0x3d44764bd997b2 0x316e1778c0c91db 0x12d43c6c78d0259) (w 0x1f3e51187ce98bb 0x1664356832713b9 0x142c29e84e503de 0x2e520f7c4cb0bfa)) (q (w 0x19a433388150f42 0x2b6c01589468b33 0x132c28683211072 0xcb441788c88057) (w 0xc3c126880e8bfb 0x251e3db827a901f 0x1f3c3c3848f0222 0x19a433387a1102a)))) (q (q (q (w 0x1da43b78c030ee2 0x1cfc3de47cf989e 0x19344b2473f8bbe 0x2b6e58484b493bb) (w 0x198a584c1cd03cd 0x4040b34b958332 0x143441c4c4f8126 0xef40624c5f8996)) (q (w 0x152419384ea98c3 0x23e42478a1a98c7 0x161420886069437 0x1e1c31d847b0866) (w 0x16b46224c658ee2 0x85c0f34c6784f6 0x319e23e8c66842f 0x319c354866f1805))) (q (q (w 0x181a633c76f0ef6 0x10cc25a841107c2 0x251a303c70708f6 0x19a433388150f42) (w 0xe12634c12d128f 0x31ae2dd85e10fe6 0x2bee0e385cf15f5 0x31a2636c9750f0d)) (q (w 0x177c30f8c6f88e2 0x25d417b878705b2 0x444601866f0d6e 0x31c63b787710b9e) (w 0x300c6228aed0ccd 0x1e1c576c2e3091e 0x319c3b88c710c52 0x2e823e7c7cf053e))))) (q (q (q (q (w 0x6b44644c678476 0x1cfc6124c718996 0x2f25e5c6291796 0x319c18240bd82be) (w 0x16ec50b415f85fe 0x9ea3f9c5430fe6 0x1f3c3b44c6784ca 0x106453b81068f9f)) (q (w 0x18dc525842b0b76 0x3d40054c738642 0x9fc0f4830498eb 0x2dc64568b7083d3) (w 0x2d3263bc57b0a11 0xf0c1c24c7996b2 0x71419385050a02 0x16ec2f185e10852))) (q (q (w 0x31ee28784cb0b62 0x31f606f84cf0e89 0x22b463c8c7b0bfd 0x284263cc50f0996) (w 0x24dc1c281dd082e 0x2d3457d83c30436 0x132c2e78add16ce 0xb040e28a710a1e)) (q (w 0x31ec2ff85fb1856 0x132c28788ad18f2 0x37c2168c7d0efe 0x128a0e2c7cf0c0a) (w 0x2d0421b85550662 0x128e08887a10f7e 0x128c35789750ee1 0x1ee42ff82d10582)))) (q (q (q (w 0x37c0e2876b0a26 0x71624787cf01d2 0x2992160c0e90ed5 0x8f40ed42d18306) (w 0x22b619383848947 0xa92508c1cd1875 0xec44de41c5838a 0x26f621b87ef0e9a)) (q (w 0x10941a685bf0e6d 0x1e62532c5150db6 0x286a56ec0570672 0x1abc50dc7a10f7e) (w 0x44456e864b02be 0x1e0c5328775091e 0x38c07580df0ee2 0x7144d882a50f9e))) (q (q (w 0x21842ca860082bf 0x16ec2df8bdb0a02 0x173c0e3876b084a 0x18ec07480df0a26) (w 0x15922cac6050956 0x104459f882705c2 0x1eca2b2c3d1148e 0x1094034840f0222)) (q (w 0x15436347b38eea 0x1fbc33883b10262 0x1e843df8c65086e 0x26c623d84ab0c0a) (w 0x1b8c379837b160d 0x12c425a80550c7e 0x199c37d81310f1e 0x161423d85ed1362)))))) (q (q (q (q (q (w 0x44430284ab0c76 0x13bc3b687b306b6 0x38c07580e901be 0x15922cac59508f6) (w 0x16540af456588f6 0x2eb20afc7cf038a 0x1ee42ff41c58c86 0x3a406f876b0592)) (q (w 0xc6a2cac15f0f9e 0x2bf4219463f8d7a 0x23cc4ae46bd8f42 0x2bc11247b380d2) (w 0xe140e6857b049a 0xac4e48c210e66 0x25417687b30eea 0x1d9c0c08167012e))) (q (q (w 0x1af433386c90f1e 0xb2414f876d0222 0x1dac5fe877b0f06 0xbe42ca86370c6a) (w 0x1f3c06f80e902be 0x2be0898c2e8057 0x1e4a0afc11315b9 0x26f43f784330426)) (q (w 0xae015876e849b 0x12d22cac23f1199 0x1b443818b910aca 0x1efc126456588f6) (w 0xc44445424d8f42 0x93433381308d7b 0xbfc16e89c08f67 0x2f2c3c349b1860a)))) (q (q (q (w 0x272611d8234937b 0xac3b589bd0ef5 0x1d124dec7cf01d2 0x2b763148a6594e2) (w 0x301257ec02b0f0d 0x2c1e2ef873f184a 0x205a532ca650ee9 0x287451d48179832)) (q (w 0x1e0c1f0811108fa 0x26f406f8425081e 0x15dc4564a1d8f9e 0x18444888bb0969b) (w 0x1cdc280834d0016 0x10942e185bf0832 0x2c1c2e381c70a2a 0x1b1c02a88cc8c23))) (q (q (w 0x1c1c3ce8a3b07aa 0x8fc088838f0de2 0x13bc21686110eda 0x1e0c07180eb01be) (w 0x29043b88a1d0eea 0x26f457e87cf0582 0x1dac3138b068583 0x1f3c074802b0f0e)) (q (w 0x27c4098402b8582 0x1846015876e8583 0x1cde23885551135 0x1d323e7c4110865) (w 0x267a466c645022e 0x24465a484b50cca 0x2202308c6110ed1 0x8fc3f348818032))))) (q (q (q (q (w 0x30b461c47e787c2 0x1ac440a848f175e 0x1db4019823f060a 0x3f415187870016) (w 0x18443c180df01e6 0x22b41e384bc933f 0xd9c2938509079e 0x4dc0288937008e)) (q (w 0xd6c2e7811b039e 0x1d9a293c42b0622 0x211449e8527030e 0xa5c16c82fd0d66) (w 0x173c37c800b039e 0x1db411f842b0622 0xb8c61445278f06 0x8fc293832d0efe))) (q (q (w 0xa8c3c387830eda 0x16fc20c84170622 0x1dec212842b0b86 0x13a293c99f0c22) (w 0x73c28483850796 0xd3418e80730236 0x16fc20b87750db6 0x267c2e784250856)) (q (w 0x1dc2039c6110a4e 0x1844039811b8542 0xff41c240738ede 0x131458286ad0797) (w 0x1ab631985278ffa 0x2f7c3b6886b0efd 0x23e445785d30546 0x1abc35887bf102a)))) (q (q (q (w 0x1dc4171848f05fe 0x1cc35681890f0e 0x23ec43540738c22 0x20f446f86d4926f) (w 0x1b54581827e91bf 0x1dbc039877a927b 0xcbe197842280e7 0x21aa4cfc83504fd)) (q (w 0x105c21247e98fd2 0x66c60d886a937b 0x2b2c3de877f0a52 0x2bf62e58c5a943b) (w 0x2662511ca230fa9 0x108a581c27f04ce 0x20543e44b07882e 0x3a45e68c450cd2))) (q (q (w 0x2eb62ef8ae496cf 0x1a8c09642f585ea 0x3a44a38a5a8d47 0x2f2e5b38768928f) (w 0x2c41a389df0799 0xe140058a090aea 0x16ec2f0842314b2 0x23b461d85ff1006)) (q (w 0x2f2a058cb1115be 0x1dac3c3847b0542 0x66c2cc43cd8592 0x444074877f179a) (w 0x1db413a876903de 0x2c43b5829f0542 0x11ec255842d0116 0x1f82058c3cd0f0e))))))) (q (q (q (q (q (q (w 0x2b2c50e877f0b5a 0x2d645d688bd0aaa 0x9d43b685cb1832 0x1dd20f7c78108fa) (w 0x17121e6c76700ca 0xcdc3cc4599882e 0x296c4508b528fc3 0x16b442e48a181d2)) (q (w 0x1c2432b87a110d6 0x1e843db47098e26 0x44433388a110bb 0x217433348a1979a) (w 0x91e103824690bb 0xd924efc0e91829 0xe7421548199032 0x1d062ef87bd0e82))) (q (q (w 0x285a50ec1890d59 0x21ac2dd85ab15de 0x237e0cd870b11be 0x9fa293c3090a4d) (w 0xf1c2ce4a5b94f6 0x10a253dc3f117a6 0x2f72577c4eb1712 0xaee15d894d13da)) (q (w 0x237a5c4c49514cd 0x1a45a348df902a 0x3025e9c775175b 0x253460b4bdb815a) (w 0x30160888c6897bb 0x2922197ca59065d 0x6243ca4c17866e 0x30a607f8740984b)))) (q (q (q (w 0x152454b84950709 0x2aa41c24a97959a 0x2f8e0c484c517c6 0x30ca615c1891609) (w 0x2a5e2ef8c25152e 0x41a612c3eb0975 0x305c3ba4c2d819e 0x292c6128c58982f)) (q (w 0x2f8e6158be2985f 0x1daa1fbc3f70975 0x66c4ef4c399796 0x150c2dd832e9877) (w 0x149e29386030bfe 0x30cc622c3090989 0x311458d4c5b8bfe 0x16ec19784231552))) (q (q (w 0x2a9a293c52718b6 0x309a553c8ad17f2 0x1cfc0b082d316b2 0x2c9c4bd4c278ff2) (w 0x31162478b7a92f7 0x12da62dc6c51381 0x31e61ec8c6588ca 0x128a63dc2290605)) (q (w 0x14a449b44a380ce 0x2c0249bc19b0f7a 0x20f641e85fb01be 0x31ea580c4c9075d) (w 0x7f400f4c7b85c2 0xa24214401f8186 0x9440f3428992ae 0x13cc2d283b892af))))) (q (q (q (q (w 0x13ce1ee8c648773 0x1d363a681151199 0xa6014862302cd 0x1b52311c69508dd) (w 0x1b560cd886b1606 0x2912466c26510d5 0x1744b44b0380ba 0x319602e88d492d3)) (q (w 0x1f362ac833d0f99 0x2b6e3df87a115b5 0x228a4ccc99916a5 0x7b44528b39119a) (w 0x19342098434919b 0x8cc1824435948a 0x31f607d842a9673 0x13ac27684cb0a49))) (q (q (w 0x76c18885290326 0x904033893f0b26 0x11944d0493f86b6 0x117c4b249a188be) (w 0x2cfa63fc4b50962 0xb9c3064c818aae 0x21428d83749907 0x83c2b340858642)) (q (w 0x83e59189490ca6 0xd941af80130635 0x159e1f78ab686bf 0x194e07580e30c99) (w 0x252628d832106dd 0x222a55bc51b1071 0x16943c4488b866e 0x1efc3d088f9091e)))) (q (q (q (w 0x1af619b86bc9647 0x1312642c0ff0e89 0x30a461985b5184e 0x177c3148b150e82) (w 0xdd4023836a8e83 0x30ac54b8be2962b 0x38c3d84a978c6e 0x44c19f843697c7)) (q (w 0x2ca62098b28984f 0x230a5c9c1831725 0x1a0c34386430ffe 0xade17482b68d07) (w 0xba6300895f0515 0x16ec2a78b1b0851 0x2a84301868783f6 0x257e31b82c31346))) (q (q (w 0x230e3ff88c30c95 0x1dc24d1c1b316e9 0x2ff41dc4aa18c6a 0x1f7c3ba87810f06) (w 0x1b9258dcaa10bda 0x1f9c3c141ef83de 0x1db417c81ef16eb 0xcdc38441ef88fa)) (q (w 0x174c3ad88f88e13 0xc4429485fb107a 0x1e1c38484d714a6 0x1e040cd84c903de) (w 0x1cd446641ef8eda 0x1acc35a88150d1a 0xc1423c84730d62 0x1e0c11f83e10fce)))))) (q (q (q (q (q (w 0x1dfc3b687750c4e 0x1c9c3c347098ede 0x1dbc0f78709107b 0x46c3bd87750efe) (w 0x1c26575876883df 0x1e043bd876d03de 0x1c540ed41ef8eea 0x1a4622471597e2)) (q (w 0x8f40338a7e919b 0x1dfc3b3819b11be 0x61c3b6877111f3 0x29fe3b48a1d0d5a) (w 0x76c431835d155d 0x2094349870b0e5e 0x8fc5f8871f0e2e 0x1e1c3c1819b0aae))) (q (q (w 0x1d043bf876d0ee2 0x29fc3b4842d152e 0x19a45e9435d83de 0x7bc3b6877f11be) (w 0x11c45e5474186ba 0x177c5208bb70ed6 0x29fe24783b891bf 0x237e09388df0f0e)) (q (w 0x209449b89810f0d 0x1a2c34488150e16 0x237c3b8823f03b6 0xcdc3bf87830336) (w 0x1c52344c76d00d2 0x1e1c11f819b00d2 0x2c6c3bf876d0f06 0xd743a086890c52)))) (q (q (q (w 0x1dbc3ba878103de 0x7bc14e876883df 0x1db414e870886bb 0x22aa344c1ef0ef6) (w 0x1a243c0470987a2 0x1c5616e86768d13 0x1e1a344c6890ee9 0x1a44df8741988a)) (q (w 0xcdc3b681ef06ba 0x305a1aec7750f02 0x258c2aa811108e2 0x1f7440f85cb142a) (w 0x32143b480690e82 0x1e04264833706ba 0x1a243ba877f0eda 0x2e8417e41ef83de))) (q (q (w 0xf6c1e9852f0d8a 0x1d7c557858b167e 0x209438d86b90e5e 0x8fc2ab8bf10e3e) (w 0x1e043b887830f0e 0x18a43ba877f0eda 0x1a240f786370c66 0x1dbc51180b083df)) (q (w 0xbd617a8af48163 0xbd43c387270edd 0x2c60f780b10ee2 0x44457680e70f65) (w 0x19c43d0860681cf 0x39a17ac1310cce 0x11ec14e876900d2 0xa643b889bf0f0e))))) (q (q (q (q (w 0x1dac2c2876d09de 0x1dd40f780b1101a 0x1e0c23d87e68163 0x1ae44088b6e81cf) (w 0x28ec5ec87070aaa 0x1e1a17ec5df08fa 0xf8411f82fd01ce 0xa8430840e78f06)) (q (w 0x1db4073898685fb 0x1db4073877105fa 0x1dd43bd81ef0162 0x28ec11f89ca8163) (w 0x17b43ef83e101cf 0x18ea17ec76d0ef6 0x1e0c17e86050532 0x1814150863a85fb))) (q (q (w 0x39c3ef435d8c22 0x1e0c1f082fd06ba 0x1db43bd81ef0bda 0x22aa073c0b10eea) (w 0xbd217ec72d0bb6 0x5f43b480690222 0x19c479884686bb 0xa41ae876707c6)) (q (w 0x7bc2778103059e 0xa623d87750eda 0x1ae43df8c7b05f9 0x1bec189833305fb) (w 0x12d4423884b0e0e 0xbf437d435d88f6 0x8a438442fd8e0e 0x65c63c84b50cca)))) (q (q (q (w 0x1efc346870303b6 0x181e35786b30d6e 0xbf433286c518a5 0x11ec1ae83d107b2) (w 0x6742b242fd9672 0x1adc30387a10f7e 0xbf4034847b0d5e 0x1da403482f5021a)) (q (w 0x13bc014876b053a 0x1db43bf877503de 0x1e1c393876f0f0e 0x39c2c286271542) (w 0x76a014c77b0162 0x8fc4ae81ed09a2 0x1cd4367864107c2 0x2bb44c386108163))) (q (q (w 0x37c14287f90f0e 0x2622073c7690c22 0x67630185ff0d0e 0x23fc08986830385) (w 0x1acc346866b0262 0x30d4182820501c2 0x1dc411f819d10aa 0xa427780e712be)) (q (w 0x1db43b480690f06 0x1844406876b0eea 0x37c41140e783de 0x32143a287710ede) (w 0x10b43c180e7152e 0x39e3b6877f0052 0x61c14e88f90edd 0x1db450e86ad0ee2)))))))) (q (q (q (q (q (q (q (w 0x25d44df8786833b 0x1dc45e9866f0d6e 0x67430887690eda 0x39c01481ef0eea) (w 0x39c0ce86110532 0x39e3ba802903de 0x4240988a1b0ccd 0x23fa0cec7690ee2)) (q (w 0x19bc32086b7158a 0x6745e9823f0cda 0x1da403482690b9e 0x18cc3c187710eea) (w 0x18dc31487870eda 0x7bc308802901ce 0x39c3148073053a 0xa60f780290956))) (q (q (w 0x270c27f887503cd 0x2dbc2dc85e50bce 0xbbc317856b1296 0x67624c883081cf) (w 0x253a0e1c38f0e75 0xb8c43d41ed8ada 0xbd643285f0840b 0x3ba17ec4810965)) (q (w 0x3be32286d908c2 0x56a1aecbe50b1d 0x105c212845b055a 0x12fc2f085ff0bc2) (w 0x10b60268296855b 0x13462a282c70c05 0x18dc27fc4930559 0x163e24a8bb68acb)))) (q (q (q (w 0x18dc2f083090bfd 0x15962b287788613 0x12fc2388c390edd 0x18dc2b28309100e) (w 0x1da2184c1270bc2 0x178453b83090542 0xb1c60543098c6e 0x7bc2ff85fb0ffa)) (q (w 0xa7c14c86110c6e 0x17ec5828bf88acb 0x159631b83090aca 0xc1c4568a7b0a49) (w 0xb1c2fc8aef16e2 0xa642dc829f0612 0xb1e2dd8a4b0c6e 0xc3c3b382271285))) (q (q (w 0x1dd43c182ed101e 0x152c3b487810f0e 0x292c1638603158e 0xa6430885df0b76) (w 0x31aa163c5650c6e 0xa6430881ef160a 0x18dc14f8565058e 0xfac1e08b6083df)) (q (w 0xdfc31b8c2f18e6 0x1dd403287e0858f 0x18445538781058e 0x1da418486370532) (w 0xa7c626876c858f 0x6143b5876f01d2 0x44460082c70efe 0x7bc0c587670ed2))))) (q (q (q (q (w 0x41c21241ef8532 0x2a163c41516ee 0x2a344ca8343122a 0x18dc20a8b770a4e) (w 0x76a183c7790612 0x66c03488d7040e 0xc1e0f78306840f 0x2ddc44e8497154d)) (q (w 0x18dc1848779082a 0x16720f7c1ef060e 0x3440a643078786 0x2c2428440d182ca) (w 0xa840f7414d8996 0x7be03487f482cb 0xacc3ea860f08b5 0x7d42a88bbb0556))) (q (q (w 0x11c19384e303ba 0x105c2f285c5110a 0x171c0e48501115a 0x310a0e4c4cb0a1e) (w 0x143c0e484e70352 0x171c26585e50b8a 0x27fa0e4c8ad082e 0x2c1aa80d9093a)) (q (w 0x105c2f285c50392 0x143c63884cb115a 0x2b5206cc3210b8e 0x4b20e4c577069e) (w 0x2e12155c131001e 0x177c31d42b38466 0x2da2184c6030c02 0x108a1f5c58d009a)))) (q (q (q (w 0x11741be44e3915a 0x8bc118869c8a4f 0x9c409080dc845f 0xf9449f4551883a) (w 0x17e61ee89668acb 0x17ee23e846710d9 0x17fe2ec85d70d7d 0x1e84482896d086d)) (q (w 0x2cb4229820e8c0f 0x1c2c3d08825140e 0x206433486670752 0xcdc26487990262) (w 0x4960678124841f 0x64c2d388d909d9 0x2cb2229c27f04f6 0x199c40a87a10f92))) (q (q (w 0x183e074812d0cd2 0x1a0e19b83e10e95 0x2f52343c53d1479 0x161c1af46898722) (w 0x28a4221435f8a56 0x10542e8811f1582 0x177c31389348e13 0x1d061ab84468e5b)) (q (w 0x187c31085bb0ae2 0xeec1ab47458b92 0x2c435a83048ebf 0x23ec58c40b1847e) (w 0x1ece0d088150e16 0xc123e4c2d91761 0x9a459242438486 0x1f76086806a8fab)))))) (q (q (q (q (q (w 0x1f8643f819f1781 0x2d5427581f71241 0x171422c838483ef 0x2aaa3fac4cb069e) (w 0x268c4c484e90a16 0x1ff6265832d0366 0x201e14188d309d5 0x10a42dd841717f5)) (q (w 0x203e30882870506 0x204657084190569 0x5342bd88ad101d 0x173c2f185e103ce) (w 0x141426f8600901f 0x203c472800b039e 0xa0c0d781b30996 0x8fc4ed42838b9e))) (q (q (w 0x2f4c3c180690cda 0x137e286850b0eea 0x1e1c2ccc5e50b31 0x1de43ba8069188a) (w 0xe7462f83850662 0xa9413484e909ce 0xe7609384cb0eda 0x20843c380d909d1)) (q (w 0x11c1a881dd044e 0x18443c28afb038e 0x1de43b881270996 0x19b206ccc5f0536) (w 0x2f4c18880691506 0xe741a284e90eea 0x1de426580d90eda 0x6942c540d98662)))) (q (q (q (w 0x1a04395801b1666 0x1cd43ac88ff06c6 0x31141e986410d9e 0x19b411f83db0f32) (w 0x137c13a80691032 0xa943ba8bd30f06 0x143c286850b0eda 0x13bc267877101b2)) (q (w 0xcc43bc8111024e 0x69631482ac81b3 0x143442983fb06dd 0x18c3ba87670642) (w 0x1da4098805100d2 0xc14359866b0996 0xdba1cec783047e 0x7ec1cc81b50046))) (q (q (w 0x2db2011c85309ca 0x190a1b7c6390812 0x834078464381c6 0x1f444b740f18992) (w 0xf0c2cd420d8bee 0x20543d18bc28eb3 0x203e23184b68fa3 0x1a4160482387b2)) (q (w 0x22161a781ec908f 0x1bf2417c02f105d 0x236643988d38fa2 0x23c246fc53f09c9) (w 0x1a0a473c3e311ce 0xf443a5468388fa 0x169c49848f988f2 0x1c3c32b875104f2))))) (q (q (q (q (w 0x23ee2958a530e26 0x248629587550bed 0x1a3e034868f11ad 0x9fa498c4cb0e51) (w 0x10644fe493581d2 0x24fe3ff89c0926f 0x59e0b182d502cd 0x2afa16ac3890635)) (q (w 0x18b41da49438926 0x253e193842a876b 0xffa419c2e31065 0x8f441043ff830e) (w 0x162c0de88a292bf 0x1efc39a894507d2 0x1ad42448491104a 0xb8c18183010d5e))) (q (q (w 0x1408343e9847e 0x228e61684248b17 0x258e2cb824f0b05 0x27c24b3c35314a1) (w 0xc3a4b6c78f07ce 0x258c2d04987923a 0x8de11b859292c7 0xad42e284590bd5)) (q (w 0x106e198841a9313 0x219e127894d10cd 0x1712139c27301b9 0x33c069844108aa) (w 0x11562e6888481a7 0x2216456853f1771 0xd5a3c6c78d096d 0x19124a6ca0d155a)))) (q (q (q (w 0x2ada4dfc05f00ae 0xfac1aa49c1835a 0x5409943eb8b1a 0x1eaa00ac05b016e) (w 0x16e2ab88250f7e 0x303205bc63510cd 0x30223d5c5c914f2 0x1eaa433c62b0b92)) (q (w 0x120c25a47ab8c56 0x1f603e8a2693b7 0x266a4f8c37f159d 0x97c5a7499b8b92) (w 0x15c424f899a93fb 0x115628584549337 0x160a4ffc6271409 0x28762cd85a10c5e))) (q (q (w 0x29b24c9c5c91325 0x18d45ee4a2386a6 0x206e190881a944f 0x285a514c4770ced) (w 0x25e43b14a6d9412 0x29ee24184b094f3 0x162a541c63917ed 0xb422d458b8012)) (q (w 0xcb447b402d8846 0x26a631789a8952f 0x187c57282211099 0xf445054aa78bbe) (w 0x2ab63138aa69557 0x225e38587a3112d 0x1cc629585890e62 0x1fb255fc2210b01))))))) (q (q (q (q (q (q (w 0x2602562c3231232 0x190a487ca2d121e 0x11ec56d464381d6 0xaa40f88216945b) (w 0x85e56983a283e3 0xaa6085810f0e41 0x2b1e085810f0c89 0x77e16f82db03bd)) (q (w 0x2ea2567c1831639 0x9b2569c5cf069a 0x88414b426d8526 0x173c0e689230443) (w 0xe143a183548527 0xa5c1e1891f0242 0x17a400487290a02 0x10642e288790562))) (q (q (w 0x7942e784cb04d2 0x3dc13641e583c6 0x173c20c82b503ca 0x3dc14541e58996) (w 0x79c0d784e703fe 0x79413484cb039a 0x139c2a08abe84db 0x17140f382870c2e)) (q (w 0x33c06a8293052e 0x1ca41e181e504d2 0x173c265826d0a02 0x139c0ff828a84db) (w 0x36c5984743835e 0x9b43a181e70526 0x9a4265800903ca 0x22b446f838481b7)))) (q (q (q (w 0xa5c15885c5082e 0x9a427e83550096 0x132c4e18a3703ce 0x2a0f2c56d0b9e) (w 0x2a136c1cf0366 0x73c13682b19192 0x36c0f2850504db 0xac20f2c5cf0996)) (q (w 0x1402158c00b0366 0x173c06d84cb04da 0x1d0c21084e884db 0x185c40f85c5035e) (w 0x12c1498297123e 0x132c15881cf0e52 0x9b42e780db04d2 0x2b4c192800a8527))) (q (q (w 0x132c136829303ca 0x36c15841e581b6 0xd4c5d440db8996 0x79406d826d8b9e) (w 0x137c3b840db8996 0x143c3bc87690eda 0x36606c876883cb 0xa64149c19303c9)) (q (w 0xa6406c80db053a 0x10a21aac5cf053a 0x48457087f5064e 0x10544028a970016) (w 0x9a42e7835506a6 0x2afa210c91506ab 0x142456483c70c2a 0x173c09181cf088e))))) (q (q (q (q (w 0x13f60828a9689bf 0x137c27e84210015 0x132c2e784150b8a 0xd5406d850b04d2) (w 0x6bc166828a8843 0x5340e68220859b 0xd5413485cf03ce 0xa2c165814a8443)) (q (w 0x204422c8221035e 0x239407b826915c2 0x2f4a0a5c4cb0b9e 0x1e0c3b8896f116a) (w 0xa643b487790eda 0x143c210814b0232 0x46606d850d0a16 0x16020a5c2930515))) (q (q (w 0x2d32110c5eb0706 0x73c28482210bca 0x7fc40389a30016 0x78c0d7828b0596) (w 0x9a426585cf03c2 0x4641aa80db0a16 0x318c2bd83848443 0xb34141814d03ce)) (q (w 0x132c2e785e10bc6 0x1de414e835504d2 0x20843c342838842 0x173c0a681e70af2) (w 0x8fc210877906aa 0x143c3b6850b0f06 0x52a149c0db0f0a 0xa0c1108293055e)))) (q (q (q (w 0x108406d829d0ee2 0x173c26582690b8a 0x105c456842a8297 0x173c0a681e70af6) (w 0xe720a5c14b06aa 0x794088819318c6 0x1de43b4876d0ee2 0x36c287850b0996)) (q (w 0x94a0f2c42106aa 0xa740f24221835e 0x60c26041e58532 0xb8c247830084a7) (w 0x1e0c3c3823f0507 0x143c28587790eda 0xd5426585090aaa 0x173c0e780db0842))) (q (q (w 0xe1206dc2990ee2 0x142406d85770b32 0x9a40f28355039e 0x52a06dc5cf0996) (w 0xa64145854b057e 0x4140d989a30ffa 0x132c0f280db0016 0xbfa06dc11904d2)) (q (w 0x26fc08cc3051392 0x79646588428297 0x85a149c8ad09c9 0xabe1d0839f0736) (w 0x29d215fc5c30845 0xc060e785cf06a2 0xd4607980fd0015 0xd5618e83f906e9)))))) (q (q (q (q (q (w 0x17dc104838d0ced 0x7ac4c7830505fe 0x25a405786448413 0xe760c18a62871b) (w 0x2d2a0cec5c90339 0x2d2425884b508ba 0x116626389328843 0x84e3c882131401)) (q (w 0x692263c62b15f9 0x17942c741a5892a 0x7b628581ec89bf 0x532073c5cb01cd) (w 0x15845f9414d8b9e 0xaee31a82ba89fb 0x2fd2282c33311f1 0xa24301450981c6))) (q (q (w 0x152e1c586f48513 0x8e22b6c8150da9 0x74c2b2422f845e 0x2a745aa81668473) (w 0x27604e81668acb 0x17a448e8147056d 0x18b42f28b88828f 0x5161388144856f)) (q (w 0x15ee2e5881f12a5 0x16e443c82150a01 0x7844a042158b8e 0x175c22585f283c3) (w 0x163e53c89508b03 0x174400481210e81 0x16662ea88ee8013 0x17162e48499150d)))) (q (q (q (w 0x13a22f4c6330c05 0x6b60d6832d168a 0x21ca274c8610c01 0xb541b141ef83de) (w 0xd8e36182d586ca 0x28b22f5c4171495 0x185633386710e0e 0x185e18f8bd109c9)) (q (w 0x1934361cb5b18fd 0xba236ac0030c8a 0x10943fd85bb0b86 0x191a174c103059e) (w 0x2c0c099464780d2 0x14dc44c46f5825a 0x259440747298466 0x2e5c23c847306fa))) (q (q (w 0x8041d085528e83 0xe8623d82128403 0x16523a1c62d14bd 0xd344fd47f58222) (w 0x156c0de84f48ffb 0x70e0e18592837b 0x255a27ac3290855 0x4e406e455b84b6)) (q (w 0x4e6338878e81bb 0x1abc35b87031459 0x203e23389cc900f 0x11f4373c6e71571) (w 0x1a0e08886829023 0x137a44cc50b01cd 0x21e456b44df8c62 0x177c31e487983ce))))) (q (q (q (q (w 0x232e1e884b49193 0x204203bc0f900ed 0xa7c0e840f98662 0x23be088843691bf) (w 0x2e1a11bc533046d 0x18cc41443c5878a 0x126e24d892c9053 0x2f62161c2c30edd)) (q (w 0x6418c48f98aae 0x171c2f2861e8033 0x248e23e8846923f 0x302496c6330975) (w 0x127c4bb49338126 0x2546511800a9283 0x2a494c9291211 0x10542128b7701e6))) (q (q (w 0x47608e8a2292a7 0x24d24abc10118e9 0x306c49a49778336 0x20043f8498f8a52) (w 0x12fa400c5e5093a 0xd1c1b549a3830a 0xa6e14d876e939b 0x2dca14cc2990edd)) (q (w 0x1141b649fb84ce 0x12642bd404d809a 0x24544a183429403 0x89248ac5d10242) (w 0xdf20e5c1cb015a 0x2d24311422588ee 0xd761ae83049447 0x12c2516c0eb1715)))) (q (q (q (w 0xefc20548d391a6 0x1ac42d388c68817 0x231e11f896f10fa 0x247a2f8c5a70be1) (w 0x23b40054a37892a 0x2ca41c64a5f94c2 0x175c23987a694c7 0x17c62f8827a94eb)) (q (w 0x24f60cd88151279 0xc1411982290841 0x254253cc47d135a 0x2a7652c89519232) (w 0x25ba55fc64d0e81 0x5bc3b74ad38d62 0xfe01f8ad082df 0x216a491c1111245))) (q (q (w 0x216e295870b0f46 0x1e3a568c4830c8d 0x1fdc3c84ad58cce 0x4a433788dc8f23) (w 0x154e0ff85528fef 0x4dc03b806d0015 0x1de23987ce80db 0x7aa239c4f50709)) (q (w 0x19a433787a30d6e 0x29a62bb8a688f9f 0x2b5e29588f3112d 0x180207fc0ff0edd) (w 0x178420b8a570502 0x2fc0f9809e8503 0x40c3b740bf818a 0x7ce35585988207)))))))))) (q (q (q (q (q (q (w 0xe2626c83890b25 0x136609880e3137d 0x18fa355c9bf0261 0xce416a463f8c92) (w 0x3a460887c685ab 0x17ac57183748c93 0x67c4934a578642 0x10920cfc23b0a5e)) (q (w 0x315a016c5e1005a 0x22b44f2452f8702 0x60412f8ab2924f 0x17c075812e9567) (w 0x16062c0820895b7 0x24b24c6c98d0edd 0x26fc46a492d87fa 0x232e23c88ca91ab))) (q (q (w 0x25d417184830f21 0xe0c24e894c8f23 0x175c22e8858929b 0x1d4411d8b9a92eb) (w 0x1c5c387830501e2 0x14ac56b899d0d62 0x14d41ef88688e2f 0x21bc2d3887087bf)) (q (w 0x21c62a185e890df 0x134227ac0fd09e9 0x5ac09644d18c6a 0x55433886b905fe) (w 0xb2c3b74ae18cf2 0xa2e145876e8597 0x1dba083c275020d 0xa143b740f781ee)))) (q (q (q (w 0x416082876e850b 0x1dba143c2870edd 0x9a43b7429d853a 0x9ae135876e84d3) (w 0x1dba15ec2bd0edd 0x6bc3b741ab8356 0x6ce0d9876e835f 0x6d2152c2750549)) (q (w 0x9d40dc41b584ea 0xb3e167876e8373 0x1dba42ac8550edd 0x129c3b7497d92fa) (w 0x1116222876e894f 0x29ba54cca990edd 0x2c9c3b74a6f84ea 0x2036406876e95cb))) (q (q (w 0x2d62402c8050edd 0xc943b74aed84ea 0xae13a802a864b 0x1ca169c27505a5) (w 0xa243b7407384ea 0x25ee4bd876e8513 0x30b2308c2750c21 0x9d41634aef84ea)) (q (w 0x59e13a8166858f 0x304a011c2750045 0x24dc3b74afb84ea 0x228e13a88a2926f) (w 0x1dba3eac7d50edd 0xac43b740db81b6 0xabe13a82ae8563 0x272110c2210edd))))) (q (q (q (q (w 0x9d410b409d84ea 0xb36166876e842f 0x15922c5c2750b15 0x26ec3b7427584ea) (w 0xba6174876e8acb 0x2a140c2810edd 0x71c13885c1034e 0x7645b18364834f)) (q (w 0x1c8c103867683b3 0x1706034888286cb 0x159a3b7c0eb1389 0x18822b3c0830a2a) (w 0x220e2e386251192 0x1db2464cadd0f09 0x1ac412149bb92de 0x1d9c3b889c595ae))) (q (q (w 0x35c3e482fe95bb 0x105c22d83230016 0x1ff40e381a70bca 0x159c28a838506ea) (w 0x1cf456b86b11376 0x35e3b8877f0ff6 0x69e3fd89bd0709 0x17dc23484610e2d)) (q (w 0x14ac4ce870f0ea2 0x1e040d383a511e6 0x1dfc3c18add01ae 0x23243b8876b14e2) (w 0x26ec56b86b081af 0x1dfc56e877f0106 0x101456e40838ee2 0x29c43bf808301ae)))) (q (q (q (w 0x1d9a041c8c90f06 0x1fec39e8b93138a 0x29c43bf80830ee2 0x69a041c8c90f06) (w 0x18c43fd873d184a 0xaf414540838106 0xd3415840d784d6 0x24dc265850d06d6)) (q (w 0xac62e489d684d7 0x10940678a870015 0x12642e4841516ee 0x298463a40cf833a) (w 0x101620a879e857b 0x16fc07e8afb09d5 0x2a9207ec4230856 0x1cfc2a4838505a6))) (q (q (w 0x1fe456681a50976 0x19ac53142d38c52 0x116e35786b30f42 0x11ec36286d91362) (w 0x1ec228ac46508be 0x1a5c05786450ffe 0x31ec4b482dd1742 0x201c30a82ff1672)) (q (w 0x22aa28ac47b0a2a 0x1efc38386651692 0x2ce433386710c2a 0x3843d8456798f6) (w 0x2c0457a87808e1f 0x23c417f869d05b2 0x2b2c3bf802906b6 0x117c4b781d30f06)))))) (q (q (q (q (w 0x1e1425884b51692 0x2094383878713d6 0xe3433386710ace 0x2562014c70f08b6) (w 0x1e8c2f8445b8b4a 0x2a3448a4567902a 0x1c5e62387868be3 0x10544ca8b770015)) (q (w 0x127430d45f18be2 0x279230dc5c90bca 0x17c42f48b771516 0x29f44a188ac8bd3) (w 0x7123e4c41513ca 0x145c27247fd8d26 0x2aba18fc31f0a7e 0x2ce438a47ff8aae))) (q (q (w 0x29c238ac2ff18f6 0x1f41b6834706a2 0x20aa1a8c3211586 0x1e0c3c287870eca) (w 0x207c13087810eda 0x12c14b813505b2 0x1e12130c2f906b2 0x1d963b68783118e)) (q (w 0x15342a482610235 0xa741578a71042e 0xd441c28359009a 0xdd41b685170a1a) (w 0x170c2da8321010a 0x1f420a84170b7e 0x1fac46e404d9586 0x1dec3b5846708fa)))) (q (q (q (w 0x10543bc83cf0f0a 0x1345718a7101be 0x2161908c7d082e 0x1b72130c3bb0709) (w 0x6540cc85ab037a 0x19420cac27f04f6 0xe6413041bd88ce 0xc8428d87e306e2)) (q (w 0x2b0c03e84170b7e 0x217c13042af809a 0x1802130c5bf06e2 0xe141cc80fd81fa) (w 0x3f21a8c4170b76 0x28bc3b840fd8b76 0x2a021ccc7bf0542 0x213431287df05b2))) (q (q (w 0x1cbc35c83990f0e 0x1d9c12085930e76 0x1db43bd87830f02 0xfbc1de80fd0a52) (w 0x145c2868351077e 0xc8404285ed04c2 0xf3c03e85bb0b6a 0x2b0c20b804d15c6)) (w 0x1365258a99055e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1918587496001439842308),(4,69521425950599287018160275),(10,84634842762101855451463685),(12,3320765255824928448533),(14,128450877253388956818538501),(15,515044718533180521813973803150),(17,343044507402265591544174252189366109904949),(20,982953711112097327789247799321),(21,9335092916379678318617),(22,1139532766213980294),(24,76171182104311845520310405),(28,1288081174635429895),(31,3763455582348647956519),(38,15369576601),(44,12101455965657785245703),(45,15237582624166085443646),(53,21762140573662811898560516),(54,48362825751357528080531601),(57,9372085527150213128245),(59,1540284404982276118),(65,1148549861475950740),(68,900812294652559497),(69,139653010940118),(72,277323052425788736680382013444),(78,5111655026530485128788836026023989),(87,1261055727171215367),(88,34155881083305463906639880),(91,1139543212245393585),(94,467994533489602041545992814728),(95,515044717463179285298995593348),(103,17114603735),(104,65893393982526506971340940),(105,74357276821027540949966995),(107,842263300809064500),(108,609136323244062505578733535384),(109,15504023604),(110,7748434234164989026331),(115,1148550411701772481),(119,2535531480880623379406947543465988),(120,13209309965288424874031),(123,10000425012),(124,896269658335404054),(127,10268876852),(129,10537312308),(130,10000310324),(131,5756068780064155664437),(140,217724778061889),(141,1253440),(142,1040449725516685447),(146,963853893275656326),(156,1950081180317696017),(160,5801467373239612149856074912153618),(162,986374640124461203),(163,986394433817002141),(165,96718234862129500938977289),(166,8781690636507039613100),(173,102265387180181),(175,423386198627786759),(178,16980385985),(179,623979814585573784367605579829),(183,8412152194057900466201),(202,886458159585870663834012909574),(203,10920927390935567114248),(206,140202833797270),(207,34156213151735781605679149),(210,140204712927451),(211,13826072724),(213,125905424130100),(214,1044961018973945989),(215,125905692565556),(217,125905155432500),(218,774711505958502453),(220,1026913085091250229),(222,15385147560757058314260),(224,2140029502325107515398),(225,508966136890007600),(226,732891332378140449311146688516),(228,9408884439714182652111),(229,8781505959783715446919),(234,33249260523574189116170278),(236,446499651826177397732060062507843207897096),(239,213859374194732),(240,1135012671898640540),(242,4685765755087962161160),(244,11807303351597028188180),(245,14020966716625669070893),(246,9076883578784258318534),(247,34155733486834874482630678),(248,12819341489),(249,2576175538829722844657364599341076),(251,69219341984059482428383380),(256,138554371768461),(258,572025880340955201),(259,89464237222577361268318233),(260,940931148534558578333876600897),(262,4612194984565083217961),(263,20937876512142583823452369075241664520),(265,1720444885033271343),(266,77078282337941882249027756),(267,584376917884737610024945516597),(272,8449626711987856973876),(274,1837521980657090636),(277,1783457341564592145),(278,911213333594141958286417928200),(279,2271852729299684337516471925555249),(282,217707664891948),(283,13577366650331427348521),(284,7464738912278952045497303785873425),(289,175929444278289),(290,18610672678221916912980718385530798089),(291,33852284393686771089858576),(294,8376949636931804880066891426742276),(297,9445746397715199402129),(299,106115355779217),(308,1466420),(309,8523427200731180466228),(310,1044962122311327879),(313,7748474768760792842387),(314,623994324093630006337891106869),(320,626472017524212379006811807796),(321,572017631654584368),(322,12684795956),(323,11074183220),(324,77380587570812984449597492),(325,846774597487591476),(329,8707908163813708087502),(332,1581108),(333,1384500),(334,1253428),(338,105564391800885),(340,2398360480549699772420),(341,153933305790469),(342,1153060607929073883),(344,1148539965200187542),(345,292758717542465544),(346,1108009767241474203),(347,1148550411634614491),(349,76473450484232698465886397),(350,110511455903878),(351,1605811),(352,3579091732646768853000),(353,139101174472756),(355,968359691993366581),(357,103915459944500),(358,9335083923479846879284),(359,139100905775156),(360,9335137992517186986129),(361,631425893043256783227663384629),(362,812186592452338913339179589636),(370,210015244501051),(372,9335133490565417771060),(373,140200686117036),(374,12953575596),(378,188574633771116),(379,292768062317445140),(382,1585320401323032655),(384,1148544913740783751),(387,77380144848943670346965168),(388,9335133494965008072892),(396,3320765255824928448516),(399,1085493419445952713),(402,8560320698774203703348),(407,125358420099272),(416,30830929165428868883472390),(417,981902929958609095),(420,127008492937417),(426,1085495067304075400),(430,4169459615996366561328),(431,6653432572926306143524798847303729),(432,12101951365465422479368),(433,812118891610239722694845186052),(434,3300662753995469857954343727406486902555353113),(439,132506252222609),(445,12396716470724299653136),(446,224306412503116),(452,7464808181607925262507409217552425),(454,119996218165268932454457362),(455,29058670640),(462,9408924968812025192593),(464,14093884498192760496175),(471,13209454080476299665487),(473,15237582624165011775561),(474,77077913376038260135559344),(476,4685981958111276752969),(482,126457260597391),(485,1085491219885859022),(486,109960826658825),(495,4612140935322240917521),(500,38387564232377725293699113),(501,77077913371533560258347208),(505,123709689569425),(507,1153045214564819145),(511,1153054010858741905),(514,140202162643145),(517,8855513638850856059080),(525,1148538315932352583),(527,936859236700397701),(528,871547570167862399491385966636),(531,125908175888532),(534,9076694405056497369223),(538,123625283020393902612987908),(541,122608969900183),(542,609136020754357694537387278470),(543,67103316016415098771914884),(546,115462210887732),(553,940927525705320017646215143444),(554,1085494519158989007),(556,9076870067981147463751),(557,563003286044172317),(569,119860593066117),(589,9445881516150522241184),(593,10920801290145732263953),(595,1204276),(599,106390158108042179981795401),(609,9445818456958974943392),(611,140204712779969),(616,139104395731117),(617,32644723813294625893433412),(620,119996218102225134472577045),(623,140202833830081),(625,125908712833230),(628,1139548160517324957),(633,1585329197751574557),(634,13758570629),(635,13208332681418627137543),(637,9408947493957323702462),(638,4685936919365754150934),(639,1153060607929049303),(641,110510112833552),(642,436896997912944662),(643,905303798645293096),(644,391842307055493139),(648,132506789404744),(650,314466089861098491196301615129),(657,1049465172316979241),(659,15053106167432971141196),(663,1153060608935755995),(668,33853944789819433645621292),(669,37480722248671019093557292),(677,4575211414528773963804),(680,118207835963539),(681,1135037413527748797),(685,132503634845841),(687,115465993148859566883962927),(689,38387490413869084560539692),(690,118210654609460),(691,1878069771338424340),(694,126034243279441138448408582),(701,1153061708514443436),(704,940931148534572090232270340161),(709,702645114753835061),(710,1148550411634647238),(711,69827377684545),(714,4169256917175804018696),(716,14020097521898996146268),(721,1585329197751697425),(727,1544801748974714930),(731,1071984270166614182),(736,34155733486834874482630676),(738,1148541614467727495),(756,1139543211977138364),(757,15369724105),(760,15101255881),(764,13577312605488041173069),(765,4612122915424361234461),(766,127558718603397),(767,4612240023311276949550),(771,8377269068686499480202566817071126),(772,9408979023553701355727),(775,31133049917337438513209366),(776,1139537709519003701),(778,1265581320789745743),(779,70126147164360480325681288),(781,1153061708313092311),(784,1153061708313116862),(785,4575211414528572620828),(799,3689754181594427990020),(800,3481897),(801,1769943792292634630),(802,218254266122244),(803,29319919527911915526496276),(804,1955580067739177500680),(805,222652312633348),(806,224851335888900),(807,1126035161941164219),(808,1878069770264682516),(809,1842001386330562566),(810,3514653),(811,3547445),(812,3468379737509561810964),(813,15680241429890661425200),(814,292768062317428744),(816,3481873),(817,89471357796387604540751878),(818,1585336894333083677),(821,3449113),(823,3514649),(824,3547417),(826,3416349),(827,3320765255823988736044),(828,3547421),(829,3383583),(831,3547423),(833,4169428084752130842649),(834,3252519),(835,1139543212379906212),(836,1477231810236194886),(838,3449129),(839,30528070408617471045214230),(841,3547433),(842,191870819483724),(843,217707194990636),(844,222105241501740),(845,1842034374364053553),(846,33853243727977340482420752),(847,12101424440460393652249),(849,238718269719232532),(850,4612235508163019046932),(853,14647975842554900037650),(854,139104395993248),(860,3547457),(861,3252549),(862,99139185689483229163495449),(863,37783101318059662709833774),(864,3318085),(865,1010278768700028940587551522845),(866,222657145061452),(867,30830486416546749686530052),(870,1481746407194722384),(871,3481929),(872,3514697),(874,58488323967008175608605106137265651716),(875,1878068121400131634),(876,217709342736460),(877,13490094214),(879,93089243672388034531328006),(880,4612194980714980483113),(882,140204713058492),(883,3579091739247999762454),(885,3449175),(887,3514711),(890,15090697708021584437268),(892,10268893316),(897,3514721),(898,563012082606710825),(900,1035946125218226310),(901,3416421),(902,3449189),(903,423386195674996755),(906,96718751447531908720238633),(907,1143965986761121812),(908,3449191),(909,3481959),(912,2398360480549229871108),(913,33853944789827131569438764),(914,175926222888977),(915,69825498456117),(916,4612140932571649646633),(918,1148557009375502524),(920,4612194985665198948420),(921,1139540459775164573),(922,3481969),(923,8818548032079724814416),(926,140202833862860),(927,140754603188397),(928,15054128499942889365591),(929,1148550411231936713),(930,42540468476322859470383818767812706438),(931,222660164468740),(933,3579091736498750930966),(934,14648255077280830267396),(939,38388006967749042118574128),(940,72846488539933675336818864),(943,1035942826683719814),(946,76171181829541133979918356),(951,11363433067675876794373),(964,12618036868861838114889),(965,12618036870511105556559),(966,3579082725447514112020),(967,1261030437330010129),(968,69827377766465),(969,1720444882952806462),(970,1148541613997826208),(971,34156213174253781957345348),(972,3468379737509561810952),(973,436896997308571656),(974,1540284404713701401),(975,1148536116574019785),(976,3383639),(977,3416445),(978,563012082338472009),(979,4612235516962065334364),(980,4612235513113774637133),(981,9408979014206107541697),(982,1153054010859307215),(983,8043501078399339872396),(984,423386195406520339),(985,15385071001762416197637),(986,28412966863747914364272657),(987,1540282755446104086),(988,2056340),(989,140203907621071),(990,140754603188460),(991,3383679),(992,572025878327517249),(993,62871559003799854209179781),(994,38388006967746293205270608),(995,1387137825643929625),(996,1108011417515778198),(997,140754468921580),(998,13208377720165559361615),(999,1265580220942393389),(1000,1878069770264682532),(1001,33854018585810625662386222),(1002,1148557008368713780),(1003,3579091739247999860806),(1004,572024229395562561),(1005,210562987049040),(1006,1764747910973533058584561686986756),(1007,141295700901952),(1008,114859316620751259287593005),(1010,2892097),(1011,4169401061504159588393),(1012,30527775301251286213984297),(1014,127008023060630),(1015,115465033918161135642271766),(1016,968384434159108228),(1017,1139543211977056457),(1018,4169356009562819469320),(1019,37782326302571249889607688),(1020,140204712927420),(1021,13758963860),(1022,1072086903142334644633506725892),(1023,111225861386503994410016809),(1024,77077101642721328830324868),(1025,1153060609002873020),(1026,10000318516),(1027,1445725305884565583),(1028,1761428),(1029,9445881522748598812882),(1030,140754468184116),(1031,4612122911576070422557),(1032,436899747228860438),(1033,105015844151461),(1034,3416373),(1035,9445881522748665733277),(1036,2951807853050911178760),(1037,125907571548307),(1038,112713432014995),(1039,17114325164),(1040,572025877991792688),(1041,1585335794821341257),(1042,3383655),(1043,1720444883154198590),(1044,76473450493253093336817872),(1046,4612235513113841639501),(1047,1351813),(1048,135254830145686),(1049,69827377725505),(1050,2531625),(1051,2629929),(1052,1044961022799585444),(1053,1605779),(1054,139644486819893),(1055,4686035992509906690073),(1056,436900846270685246),(1057,175930383802416),(1058,3449161),(1059,29319919473868719998050326),(1060,3579082725450735730696),(1061,3579091732649990471688),(1063,31133160660864922755940356),(1064,63145550647117941295935112918241165316),(1065,76171182117838041390874820),(1066,139100905914420),(1067,34156139337704901708029969),(1068,563017030140936284),(1069,1878069771674361892),(1070,1265563178176503830),(1071,9335097462319832735945),(1072,139100905914525),(1073,13134545706772720951337),(1074,3121495),(1075,77078356178959722744570049),(1076,563009333559525456),(1077,1387164214124494889),(1078,436900847075991614),(1079,37782510824075525559132180),(1080,1139543211977056444),(1081,1585329197751697481),(1082,633898146676441616215547707565),(1083,9445818464106941382829),(1084,9408879933364702134444),(1085,563017030878896190),(1086,563017030878896176),(1087,1711436586065731629),(1088,34155733401252737667211269),(1089,631421964366411451708906930366),(1090,8892371100950639263949),(1091,436900847075991600),(1092,1585329197751713809),(1093,99135717629532080812924953),(1094,34155733401264832295149588),(1095,99136086609449551411879961),(1096,3579082725450735714312),(1097,12101573072442572193860),(1098,1711436585126035539),(1099,1878069771338817604),(1100,1148550411634647233),(1101,4169459615997507649616),(1102,122060220809348),(1103,4169401060404648001544),(1104,30528845324997551448104985),(1105,7748335156072899706933),(1106,89464680070542517336350758),(1107,15369216133),(1108,3579082725447514095624),(1110,125908712800453),(1111,1720444882952634419),(1112,2693440830086247030804),(1113,6937173413731375992848760355668055),(1114,2629913),(1115,292760365736050708),(1116,2398355979149095649300),(1117,153941627314198),(1118,9445881522749001547966),(1119,1720444884026638387),(1120,30527332525343722908581896),(1121,122414069741441198682423302),(1122,1720341),(1125,1585320400987480137),(1126,4685864848026679713817),(1127,2693517395128404353046),(1128,1261048030589820950),(1129,4612122919274463797284),(1130,119996218102225134472544261),(1131,10920927384338228887560),(1132,37783101264017566357430308),(1133,7674638256168252850185),(1134,1927609366165757972),(1135,1035934028845604998),(1136,1387224147104800818),(1137,89464237222577360865640473),(1138,137455464104083),(1139,3579082721601907925009),(1140,4868332964281059952614886513688712),(1141,708130114515592900495888490500),(1142,1286291),(1143,1540282755446259737),(1144,175926222856209),(1146,1771072099553237975048),(1147,14430011540),(1148,38387564200849228897583152),(1149,4612194981816908029988),(1150,9445818464106941358256),(1151,10920801280799883444249),(1152,12618144960200697258009),(1153,1612349146651058246),(1154,15237506057473788264470),(1155,12101573059248230899720),(1156,14093884496544566927454),(1157,8301940165559205372040),(1158,2878034374362090676251),(1159,38387564200851427920756801),(1160,119696643221686665119080477),(1161,77077544414117043620905126),(1163,135254360244374),(1164,14429642884),(1165,1148555359034204353),(1166,106115557081245),(1167,9445881510652762874046),(1168,1945623766084919388),(1169,3579060207452598640665),(1170,1481746407060275248),(1171,125908712874190),(1172,115465624213973144219402310),(1173,1153045213423935648),(1174,1139543211977195725),(1175,1153045214363574432),(1176,1044962122512515238),(1177,62870636581019528467644549),(1178,1387137824704405529),(1179,13154541620),(1180,77380661366797577248817318),(1181,12101951365465422241817),(1182,229254952820777),(1183,160949736339449430612774133766),(1184,140202699579596),(1186,1612349146651205670),(1187,3468379728163981434902),(1188,8449545644995675234440),(1189,1148550411634352305),(1190,9408947489558740263112),(1191,15369609364),(1192,1040449725516628100),(1193,14429659270),(1194,1130533264211607716),(1195,10537312390),(1197,140204712902849),(1198,12101573072442572177416),(1199,4686035992508765642769),(1200,31131979875570177766735876),(1201,5192925804921273141655915116216513),(1202,1837530776884428881),(1203,15503908999),(1204,1261030437598470149),(1205,193520556802139),(1206,34155733495824480477560849),(1207,175929444278313),(1208,3023129),(1209,110510717673609),(1210,68725987065947),(1211,11363649242107258052633),(1212,29059178561),(1213,1153060609002422324),(1214,14094147636),(1215,1585329197751697485),(1216,13208440776058035019846),(1217,64983341896018968130560008),(1218,3137817),(1219,77378373754329416970010781),(1220,76776087812551869449257115),(1221,13134644792563942072388),(1222,14429691956),(1223,71632655296338664607686681),(1224,9408965508355497582782),(1225,9408924967162288283820),(1226,118211594494087),(1227,2804229396311381688324),(1228,51177326549277879107529656045695811590),(1229,1148557009375387855),(1230,1603340847884836932),(1231,163281033789460),(1232,2515258979330831625076551089963012),(1233,1153045214564720797),(1234,2951807851951399550984),(1235,107607384908447333017559113),(1236,9408924972110560370878),(1237,14428971029),(1238,21475369019),(1239,12101424440460527869977),(1241,14021128846212858257453),(1242,1918587497101152796676),(1243,10920927381589449711621),(1244,14094897809208564785231),(1245,175933135659073),(1246,1794196),(1247,1787969185918369801),(1248,1031448572972048517),(1249,1085495069049110703),(1251,1445725307562344510),(1252,1783487579208278065),(1253,23689961520),(1254,8560226112736668975239),(1255,74357719596934553157623974),(1256,1148550410560675975),(1257,572024229194113086),(1258,29058670654),(1260,572008834085142587),(1261,193522570109008),(1262,34155733477832071730741252),(1263,238710573406298120),(1264,62870636594536924620898437),(1265,9261373541367982907558),(1266,1761476),(1267,7268454065887834087432),(1268,13577366650332836921392),(1269,1585335794821480477),(1270,132504104681649),(1271,9076798001593969721415),(1272,139653010940109),(1273,3579091732646768836616),(1274,5497566634811716739080),(1275,1661881595122647120),(1276,563012082002829357),(1277,15385134050510213914643),(1278,77380144655278989489971345),(1279,140204713058509),(1280,9445881516150522306732),(1281,77380661420849022000152751),(1282,1153061709319905485),(1283,13134644785966536564809),(1284,1067478469435760772),(1285,193520556703823),(1286,140202431144134),(1287,1585320401457192977),(1288,9445872508951669825693),(1289,1035950524204638342),(1290,1153061709319880876),(1291,1139548160853377249),(1292,1153060609606951141),(1293,1860056470931382294),(1294,4888645092304779248445423617441966),(1295,3579091739247999860758),(1296,69827377766429),(1297,871547267936407506831356313628),(1298,13577312604388260847633),(1299,139104395731118),(1300,29319956358351318570876972),(1301,74357424376962982666748038),(1302,27203708975707365537128454),(1304,4169459609949858037808),(1305,4538335942979625869334),(1306,4612122919274464075798),(1307,9445881510652964200638),(1308,6493974569610265034833),(1309,193520556761168),(1310,1085497268072390820),(1311,12618036868861838041110),(1312,140204712665245),(1313,1657421977235603564),(1314,1842020078028251140),(1315,6936816844380297962602180143947780),(1316,33249260510085932839911446),(1317,15369650377),(1318,12101573059248096747537),(1319,4685981949314176983048),(1320,14430027911),(1321,1603340847884836900),(1322,563003285842878486),(1323,1044961022732476552),(1324,1720453),(1325,196266382622740),(1326,9445881516150320775343),(1327,13490167942),(1328,13490167941),(1330,1153060608935100488),(1331,9445881521099398504670),(1332,9445881510652964102334),(1333,9445881516150522241214),(1334,626473226634485921373901856900),(1335,70126147096801535897665589),(1336,15369576596),(1337,1153060608667033757),(1338,4612172460519632625751),(1339,1153060609606557853),(1340,871606506334599799287858077737),(1341,193522570109020),(1342,1108003719927685270),(1343,572019281995948105),(1344,1441187619047546897),(1345,1085491219013312672),(1346,135254830145734),(1348,122608030015634),(1350,14430085321),(1351,14094147737),(1352,14429692057),(1353,8892375592454497796232),(1354,1153045214564720793),(1355,125908510998661),(1357,1153061707440644304),(1358,127008023134354),(1359,125907571474579),(1360,141304224686144),(1361,1148541614736162970),(1363,1153061709319946462),(1364,140754468610253),(1365,193520556695625),(1366,1148557009711145182),(1367,13577312605486631624745),(1368,4685968444013859700798),(1369,72845455400660107969831048),(1370,72845344589573134576918664),(1371,1031448572972048548),(1372,193520556802135),(1373,15369691337),(1374,1107983376009314367),(1375,871547570758171728342870441988),(1376,14899929241),(1378,127008023060677),(1379,218254736023556),(1380,968378385436033174),(1381,140204713058533),(1382,140204713017569),(1383,1153045213155139729),(1384,38386973855486076594102292),(1385,228706002411561),(1386,1855505588142915601),(1388,9408924972660920205478),(1389,10330505473188882989061),(1391,1139543212715155613),(1392,15975294734734264049684),(1393,123709689569481),(1394,1153060609002414132),(1395,131957436235919),(1396,3800466176181677531144),(1397,3800466176181677662233),(1398,864795044049289269),(1399,5756068781163868618805),(1400,1261030437329993745),(1401,125908511432852),(1402,1148557009375518910),(1403,3579091728801498013704),(1404,9076798001593970114583),(1407,131957302001805),(1410,140752589545632),(1411,1794244),(1413,140204713033921),(1414,1153060609002537133),(1415,9445818456959444263057),(1416,1139543210634780829),(1417,13245334269153927553118),(1418,1044949476249731207),(1419,633901773527669405504108732564),(1423,12618036865012607426579),(1424,4612194980717128286281),(1425,15237582618667453587521),(1426,1148557008368713906),(1428,1540282755445891091),(1429,1085491218744877213),(1431,13134590742770001485897),(1434,85770296369245),(1435,9408852905719624155286),(1436,175926222889001),(1437,4686022496006085288016),(1438,122060220211335),(1439,1720444884026613847),(1440,14094852773213029195801),(1441,188022595969049),(1442,15235317908),(1443,153937466564616),(1444,193520556818509),(1448,14899929235),(1449,11363649242107862130708),(1451,3542193746400837730332),(1454,1067476821644779680),(1455,13490135173),(1458,1540300897388216345),(1459,423386197285642265),(1461,10920927384338698674184),(1466,8854874056226385698857),(1467,1761413),(1468,1387137825644027909),(1469,423386198426460168),(1470,4685981958111478079561),(1471,15237474523479968129046),(1472,762648444787387580319506276372),(1473,292760365736034312),(1478,169328750534692),(1479,14093884496543895789647),(1480,12987985061900783788040),(1482,732949363068061302342146899973),(1484,208915598770235),(1486,14093884498193834369118),(1487,9408911458013143376062),(1488,1819524072808636460),(1489,13577312604387119996945),(1490,1387164214124421140),(1491,3763397025106856566790),(1493,1148545463832322223),(1494,1261055729318830105),(1495,1387137825308483604),(1496,1148522370530853014),(1497,1148515773058433174),(1498,9445881521099398504638),(1499,1153061709118423233),(1502,626473226597592412882832957588),(1503,15680304481935450497072),(1506,1540278906820042759),(1507,1603338098971279396),(1508,1153061707239112815),(1510,1261055727976554521),(1511,9335083938325132976273),(1513,1261117852665323545),(1515,1153061709319979199),(1517,62870636662084321626095751),(1519,1139548160853319905),(1520,1153060608197116061),(1521,423386197285609491),(1523,4169428084752130891798),(1524,436899747228958745),(1525,1657386792527716400),(1526,238050106089480),(1527,981896882443313287),(1531,1153054010859167904),(1532,1139541013222342862),(1535,175929444278317),(1537,153937466564628),(1538,423386197285609492),(1539,1932095923027591238),(1542,9445881522749001294014),(1543,11363433065476853497862),(1544,1391626030229389320),(1546,238710573137821704),(1548,1148557009375174813),(1550,4685896368825488023572),(1551,572008834085142579),(1552,139104060399804),(1553,7748194942240954539450896461865004),(1555,12618036868861837647879),(1560,34155733495842073737371668),(1563,1387137825644060713),(1565,3726481016211514793992),(1566,70125372315538792245166215),(1567,138001461330070),(1568,140754468757692),(1572,228704257253396),(1573,3726571094801937276948),(1575,846764701413154949),(1576,122106193677446371529293844),(1577,1819630179841482796),(1578,436896997979660308),(1580,14161658060),(1581,27203708975713964821717033),(1582,3579091732646768853012),(1583,127008962584740),(1584,67405252188283597323616392),(1586,1261037035473543173),(1587,169328750534676),(1588,3468379728163712974868),(1590,21476917313),(1591,8227639699180777291796),(1595,74357461319989076585472166),(1596,1585320400316342301),(1597,1441221704109383721),(1598,13154623641),(1599,15054128493344745832477),(1600,14093884491596093415511),(1601,1720444884026638383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740301,get4 s2740301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc20c85fd020d 0x13419084230856 0x2a4c1c2407d8a2e 0x29bc005831f00ea) (w 0x229c47685bf082e 0x1f428b83210846 0xe141f689cc80fb 0x1f449b800a810b)) (q (w 0xfe458a40fd8642 0x16fc2224085810a 0x21407e4261864a 0x145c03e82610642) (w 0x2cf41b8407d8bd6 0x1d461e40858696 0x12c21640fd8016 0x9862d984fa8097))) (q (q (w 0x2ae2157c62f1405 0xc7e2fb87530e06 0xc12192c47d0ef1 0x1efc3f7422f845e) (w 0x206c00543518f42 0x31521b8c07b00e2 0x2e743c0439987ce 0x18dc3c3850d0f0a)) (q (w 0x2c143ca8b1508e2 0x1efc1cc877b097a 0x40400581290cce 0x1f43c1832101be) (w 0x44440d876700a2 0x1da41b88abb0ef2 0xfb6190842b009a 0x2141fcc3990ef1)))) (q (q (q (w 0x29c406f81010016 0xef41b4877b1036 0x1e0c19083ed15c6 0x1d9c026876900fa) (w 0x20e2042c38306e2 0x1f4190885f0046 0x164c4b88af08047 0x1e1a1c1c24107ce)) (q (w 0x12f43ca84710eae 0x15243c283830ef6 0xda43c082170a52 0x1da419080230a1a) (w 0x2c03a804701be 0xdc43b387830482 0x1f440d81010a0e 0x8e0268a710206))) (q (q (w 0xc840118b070709 0x16fc5254023810a 0x1d415240238046 0x10aa042c04d14be) (w 0x21619080850206 0x1de4088847d0581 0x144026876915e6 0x1d9c03e878307ce)) (q (w 0x8c0c2877b0302 0x2aec1fc42c1810a 0x1dec3b382c101be 0x21401181850302) (w 0x1343b4807d0f06 0x140c3b7884e8047 0x1e6c1cc8b430f6e 0x324028811108fa))))) (q (q (q (q (w 0x1e8440a8021020e 0x19c438384f30cce 0x6f43c2802b0f02 0x3a402881330cd2) (w 0x1f43c180230ed6 0x2a042c04d0ed2 0x1db403a807f153e 0x11e429d859280eb)) (q (w 0x168c444824108be 0x25cc3b3407f87ce 0x1d45d78a9f00fe 0x1cd440a84cf010a) (w 0x19c438384f30cda 0x1440998669037a 0x1e0c011876b01d2 0x1d6026876900fa))) (q (q (w 0x168a03fc29b0ed9 0x1c0c57880bb02a6 0x1ad435b866b0cc2 0x90c1f3823f0d66) (w 0x2bc27986d4810b 0x19ac38189690266 0x3244b786b30d6e 0x1d9c03d80710016)) (q (w 0x1443b8807f010a 0x1343b480230ed6 0x1ee03a807d0f06 0x1d603d80750531) (w 0x1d403dcabb0ef1 0x19ac088812880eb 0xa5c16c8a810d66 0xa643b88a4b0b6a)))) (q (q (q (w 0x10c022876704d2 0x41c283800b00e2 0x1343b480df0042 0x17c43bc802300a2) (w 0x20ec53880750ef6 0x13cc36140218642 0x1abc02d87868047 0x25ba022c2d9103e)) (q (w 0x1dc4337805b8d6e 0x1c0c01140758f06 0x1bd4086838d00b6 0x1db43b88075025a) (w 0x40c3b5829b0532 0x1de4026876901be 0x8e03e87831576 0x1bc202dc96f0ee1))) (q (q (w 0x8fc23e8433071e 0x1de420782990ee2 0x1f43c1876d1576 0x1de40888023084e) (w 0x1d602687691576 0x2d1403a81ab156d 0x12a011c3210046 0x1dc411f8305008a)) (q (w 0x1db462c82210532 0xcc440283470f02 0x16d42e185bf0a36 0x29c452b836d04d6) (w 0x1dec2f58ae31496 0x1f43c183210046 0x12a45ae40238042 0x1d943b881850f2a)))))) (q (q (q (q (q (w 0x15241ac85290b16 0x11606f837f042e 0xb4c35a8bbf0f0d 0x1dc411f87651376) (w 0x20bc2758529061a 0xaf400584bd0976 0x11462c83470782 0x29c42df841901be)) (q (w 0x8c3c1804d1496 0x14343c0836d0be2 0x2b8c1ba851b0eda 0x8403e877b0bd6) (w 0x2bc32940458642 0x10445f440758dea 0x1e9c2d287d6810b 0x326198878508fa))) (q (q (w 0x1e6c3a5805513b9 0x142402ac11108fa 0x3408081ad0eda 0x11743b5881b0016) (w 0xcc41a680c908ce 0x13940c986170a52 0x132c2868c5f10a6 0x1f43c180210642)) (q (w 0x2aec3bc80230f0a 0x360268769008a 0x1e8441289030861 0x32623c8559067a) (w 0x19bc38182ab157d 0x404018876c821b 0x419f800b00aa 0x44452a87810066)))) (q (q (q (w 0x11403e87830f0a 0x1de4006804d0ed2 0x2772018c81b1576 0x1e6c32c874b001e) (w 0x2fa2007c47d0222 0x1562318531112a 0x3ac155885d04f9 0x1d4c0078055109e)) (q (w 0x24d43b58031021a 0x44452a847d0f02 0x1424006807d0f06 0x1e140268769008a) (w 0x54e0118abb0ef2 0x1e84086cc270219 0x14240a986a10d52 0x8c3c2807d0f06))) (q (q (w 0x1da4088800d0f02 0x1de4022847d009a 0x1bbc08641539576 0xc459a86e6821b) (w 0x343c08785067e 0x11f402687690222 0xc655d8779008a 0x31543b683cf1291)) (q (w 0x191419880eb0332 0x15436c8031001e 0x8c010810d0ea6 0x4445f38a5508fa) (w 0x1de403e87830f0a 0x1343b480451576 0x2f8c0a9800d0f02 0x11f402687690046))))) (q (q (q (q (w 0x3655d8779008a 0x3172007c0eb0cb1 0x3c1988949079e 0x8c02280eb0042) (w 0x1da4088804d0ed2 0x4443b4400f809a 0x66460a4031809a 0x3ac007876d00ba)) (q (w 0x11f402687690046 0x1fba007c07b008a 0x1563df87a108f6 0x2d243b08b3f0c45) (w 0x10cc50f86fb0dde 0x2f9c23d855706a2 0x146c4e080fc80bb 0x2f3c1c289bb0642))) (q (q (w 0x222425a8767079e 0x3403e8783008a 0x2d1422486fb0d5e 0x28ec5f380df0a96) (w 0x44423e8c031572 0x17b4190814f1036 0x1e0403e8783008a 0x2aec3bc800d0056)) (q (w 0x8c3b886fb0cce 0x1f7203dc04d0ed2 0x4cc4b782430226 0x1ec3b580e9025a) (w 0x3c011835b0ee2 0x2aec3bc804d0ed2 0x199c357807d0f06 0x31fc522812c80f7)))) (q (q (q (w 0x256c3c3847b01fb 0x3c006802301d2 0x2aec3bc804d0ed2 0x199c03e8783008a) (w 0x1720a9c07b0df6 0xf542a584110222 0x1e1c23d84b1096a 0x1ec0a9876b1482)) (q (w 0x1e0c02285ed0df6 0x8c015878100fa 0x1de40268769001a 0x37c62a405d9576) (w 0x213c20783dd084e 0x11f43ce8b290866 0x1e0c022800f00ee 0x34015878100fa))) (q (q (w 0x1743d08abb0ef2 0x44402687690046 0x1343b48abb0ef2 0x2aec018877880bb) (w 0x103c06f84268063 0x19c40188433025a 0x1e0c4b284b50e0e 0x3c594864d00fa)) (q (w 0x340158781184e 0x2aec3bc805d08e2 0x1343b48023008a 0x2aec3bc87a11686) (w 0x3f2015c04d0ed2 0x2904018c76b01d2 0x199c007800d0046 0x1f43c1802b0df6))))))) (q (q (q (q (q (q (w 0x1343b48abb0ef2 0x1ee022805d08e2 0x3f62ef861317ad 0x2f3c31184490709) (w 0xf0401885ed029e 0x1ec02d876d1292 0x34011800f0042 0x2d2425886670d5e)) (q (w 0xf541e788890ece 0x1da401586fb096a 0x11c455d8779009a 0x11403e878300ba) (w 0x12ac55d805d0116 0x12445ab400f808a 0x18b453540218912 0xc60d7828a8057))) (q (q (w 0x4ca022c3d30b11 0x484223405b92e2 0x160202ec5d1083a 0x28fc3bc407b8752) (w 0x124c1c2408b8eea 0x4c29689968243 0x2602009c4d709aa 0x2aac51441539626)) (q (w 0x258427b41ab8842 0x9941338199032a 0x65613d827f0b56 0x1de43c383b90f01) (w 0x85e29784a0835b 0x4cc278865b0cd9 0x8fc034888d1162 0x90e1f28ba28443)))) (q (q (q (w 0x9ae0cd899f16d5 0x167a14bc13f0db1 0x15ac1f5894b0776 0xa6e285862f0b1a) (w 0x1054546802d0685 0x964101402d8696 0xb4e3168a9a8583 0x1db2186c5d11579)) (q (w 0x18b424d43218a3a 0xd2e0808472868f 0x25321a6c37f1109 0x100455943518b92) (w 0xabe17882ae86b3 0x22178c5df10cd 0x18b45004009883a 0x34e06a80d286d3))) (q (q (w 0x29d206ac5d50409 0x5f4036420588ba 0xd7e298835e80db 0xfa21b6c52d0711) (w 0x9543b643718aae 0xe0e28c876c84ab 0x1db21c4c50f0ed9 0xa7c3b643998a26)) (q (w 0x97612e876c853f 0x1db2125c24b0ed9 0x1e43b642498492 0x1be037876c80f3) (w 0x1db2151c2a30ed9 0x6a43b641c7838e 0x7760ee876c8353 0x6da0e8c1d303a1))))) (q (q (q (q (w 0x74c0da41b783a6 0x6e60e981b8836b 0x1492044c1d30111 0x74c29043a983a6) (w 0x21e0e980868783 0x8e20e9c1d30549 0x11744b542398b0a 0x2e3401d8850854b)) (q (w 0x66c471820716d6 0x26cc123403b80d2 0x314a123c1db03ae 0x1d8c5a043e78e4a) (w 0x4413e43e98de2 0x28f2008c0eb025e 0x178453b427d8a82 0x95412581e687d7))) (q (q (w 0xfb655088028497 0xfe63b0871d1251 0x1dd43bc833711dd 0x48624b8120883b) (w 0x105421289950579 0x109e31388168843 0x105419481010851 0x1d9c1e689068653)) (q (w 0xbac5cf44298eea 0x24143c384710aaa 0xcdc088890111de 0x6c1b142eb8f42) (w 0x2c7c47f81db037e 0x1a419b86eb0d1a 0x2dea1b1c8451116 0x1564022442d88e2)))) (q (q (q (w 0x31c02080c2808b 0x7e401381b4888b 0x14fc0dac4eb0746 0x9c4005447387fa) (w 0x40308b9488f3 0x182a000c6850e9a 0x5542d3816b02da 0x2004506406184f6)) (q (w 0x50c139416d94c2 0x9d42df84e68287 0x3940774273884a 0x126e52c8aee8913) (w 0x245a250c4151455 0x9fa021c043008e 0x11ec61344a99822 0x1154140829289ab))) (q (q (w 0x14f434384cb0a16 0xeec18342818b9a 0xc1e45688f68527 0x1a3a1abc3570561) (w 0xe6c2ce44d78376 0x111a101c5470406 0x2fe43de439b877a 0xbc63d582f1093a)) (q (w 0xbc617884151015 0x15ea272c4970f59 0x148c12544f3961a 0x168227bc5970b3a) (w 0x13ee1c1854104aa 0x172424c85c50879 0x26c23984fa887b 0x108c1d180ff0b7e)))))) (q (q (q (q (q (w 0xffc456894f0a7e 0x2fdc0bf83fd09ea 0xed443b82148137 0xcac4aa40ff8ad6) (w 0xe120d8c54d0362 0x261a10aca69146e 0xfc41c2432b830a 0xff42a3859c8747)) (q (w 0x48c0258b36876b 0x287429181b10016 0x16ec2de83690a8e 0x126448d8a5d0012) (w 0xac1c283fd0b96 0x11ca0d8c4df05de 0x148c1ffc5b9064e 0x2fdc1c2447391fa))) (q (q (w 0x12fa261c4c3125e 0xbfa27ac92b0e7a 0x1a6c1be45038552 0xbf2286c3050a0f) (w 0x17c15442fd87a2 0x24b41c2450f8476 0x145e2aa89908a27 0x13ca28cc3d51415)) (q (w 0x109c60c8385093a 0x114a213c6271336 0x7241e5445381be 0x126453385b901fe) (w 0x162207fc2b70c5a 0x186c1c241c98a2e 0xf2e4cd8627140a 0x1a244d3855508b1)))) (q (q (q (w 0x2f1439044598bf2 0x2ec410f81d089e7 0x2b3210fc04b0c4a 0xb2c01845178a92) (w 0xb2e41181aa8063 0x10d228dc46312fd 0xf541ee89650682 0x182415685128683)) (q (w 0xab624c85c90c5a 0x1cb41e5857310a9 0x10d616d81aa8797 0x18bc1b482590361) (w 0x25040168a848363 0x912016c5c9151a 0x1e4005424580ca 0x27bc344407980de))) (q (q (w 0x53c08086231232 0x290c4994369882a 0x13a403c89190a52 0xf0c2be805d088e) (w 0x15542ef84150b92 0x25c10d80c08787 0x241c2857f00f2 0x1432004cae70786)) (q (w 0x1724556421b935a 0x2ec41a984788787 0x71c2e48919088e 0x1fc440e834286a7) (w 0x2a5a23cca6102da 0xe6407f450d8202 0x3fc3dd843c81ff 0xbc207fc5f1082a))))) (q (q (q (q (w 0x71c56c42f18c56 0x18d416489fc887b 0x14761f087fe8a27 0xc36131830d115d) (w 0x148623a83d90e29 0x14962b18c830ced 0x7a635c865703d1 0x11fc1e885611561)) (q (w 0x1d8c4dc83ae8a5f 0x25021d7c7070e3e 0x14fe2e48aad13fe 0x1d9c1e683e31305) (w 0x14fc41e454d8eea 0xbfc5ff81de8ac3 0x1bcc28c87070d72 0x17b4311846f0f06))) (q (q (w 0xac2237c561029e 0xda41988a971232 0xda61bb85c90d12 0x17b41b489d50da5) (w 0xe1c4a0802d0eea 0xac414a86248ac7 0x1e5c59283310aaa 0x1dfc26684c909a6)) (q (w 0x1e042ef85c9082a 0xb6439c81c8852b 0x17b41b485630da2 0xb43ba85df0f06) (w 0x7261c389410726 0x211439a870308b1 0x1acc35a86b70e16 0x24cc0c843698d62)))) (q (q (q (w 0x940fa80050166 0x13a447b8bbd0a9e 0x102c2bc810110c2 0xb644c883530aee) (w 0xa540e3836905fe 0x12ac17c81c90efe 0x25042ef85c9082a 0x11bc1c383910726)) (q (w 0xb43c1877507c2 0x9654885610f0e 0x13c274821903b9 0x2f1c19885290326) (w 0x2382059c893133a 0x98c14680b30622 0x239459280790016 0x177c3bf851f099a))) (q (q (w 0x1e63c087830eea 0x924056806f11d1 0xc24274895702c2 0x246403c8549060e) (w 0x12ac17c837f0652 0xb42ef85c9082a 0xb41df800880df 0x189416c82fe8013)) (q (w 0x1bc4a083850012 0x195c35c85df0b92 0x211437e870b0e0e 0x12d438087350dfe) (w 0x15343c1877507c2 0x265488769005a 0x2464564827112a1 0x15dc441406f838e)))))))) (q (q (q (q (q (q (q (w 0x1bc1948941070a 0xbe4004884105b2 0x1dd41f084150956 0x112c3c18787005a) (w 0x1c9c2b080250892 0xbfc154812c8013 0x17c35c867103d2 0x11c425a89f30e0e)) (q (w 0x141c5c1402581d2 0x1b641338265137e 0x22dc16d850680df 0x94220407985ee) (w 0x1094151876915de 0xb43ba83e114b2 0x10543b587870b92 0x9639385610f06))) (q (q (w 0x1054079811d0015 0x2600480248167 0x2aec1c284cd01a5 0x41c2508a7d151a) (w 0x9620a8aef0b16 0x1dac069ca8f0ed1 0x136417b40f3882a 0x42c46a8ac6820f)) (q (w 0x1c0c55586d9020e 0xbfc35986b70cd6 0xe5c060854c820f 0x9bc15f824b073e) (w 0x12841e280430096 0x127c1a58919122e 0xd442e484711282 0x72652c889c8323)))) (q (q (q (w 0x1dd408382d90322 0x10543b5845d08c6 0x1e14233878701e6 0x1fec1c241918012) (w 0x27443cf816d057a 0x10ec56441dd882a 0x2b6428085b704c2 0x172408382d9038e)) (q (w 0x6442b583990eea 0x118c3c380f303ba 0x1e14233876b08ba 0x34a079c7270012) (w 0x1aec1af4191882a 0x141c11a8335008a 0x211439a83050476 0x1c1c37f87010d72))) (q (q (w 0x2f241ae404585b6 0x12d435f850708e2 0x1143c041f58a32 0x5c0718746808b) (w 0x9e413d83290016 0x246200bc26304e2 0x127400b8bb10696 0xca41c240179282)) (q (w 0x71c00b891f06a6 0x141c34c83a5008a 0x1ae432b83050476 0xb7c16d81f50e0e) (w 0x1c9c083878705b2 0x6443c183e1082a 0xe2427340178eea 0x11e448c8916808b))))) (q (q (q (q (w 0x298439387870b92 0x1dac079863d002e 0x1e14233846308ba 0x2600484ab05f2) (w 0x19c44238c650551 0x19dc38383d10902 0x41c16d82df086a 0xbe409381d2802f)) (q (w 0x11541a6838481e7 0x105407980d28323 0x296c43140d38ed6 0x119c06940f38336) (w 0x1f9c3ba40d38012 0x74e29f802d0f06 0x34c3c28471107a 0x249434f41f58012))) (q (q (w 0x8fc31183910726 0x1e0c25684770902 0x1e140048aad03a6 0xd243ba85cd01a6) (w 0x86641e878103ea 0xe3c47b86d31275 0x12b411f822101be 0x172455681d30f06)) (q (w 0x74e00480d30f0a 0x92611f83e111f1 0x1dd40fa81d31079 0x74e3b584210432) (w 0x1a1c35b896f0f05 0x4cc0c9877f0cde 0x1dd40348c151876 0x126c3f641f581d2)))) (q (q (q (w 0x105409381f51012 0xebc38a41f5829e 0x19c429f86b70f0e 0x88409987830cde) (w 0x3ca10cc77500d2 0x3c3bf84230622 0x3a40fa87810432 0x10540e9846508be)) (q (w 0x74e06987850012 0x164c55785590a75 0x1ad440a8735175e 0x8fc1f0896f0d62) (w 0x7d42b0878283eb 0x3cc3bf800f0eea 0x117c3c087850622 0x108c06f80b308ca))) (q (q (w 0x2a442128a590ed6 0x1da40698009082a 0x22d4478400983a6 0x58426140d395e2) (w 0x3ce40485e90c66 0x3544e983930041 0x2542010c5d505c6 0x35620a8b7711da)) (q (w 0x1dfa0b0c9570849 0x1f242388331121e 0x174448c889d14a2 0x33c3c38b77082a) (w 0x7d63c081d38f06 0x23b4079800b01aa 0x356004877b16ee 0x1e14004814f0041)))))) (q (q (q (q (q (w 0x17140b0402181aa 0x1dec20a80210f0e 0x143c09940218012 0x19a417f8305025a) (w 0x18cc26140d58d62 0x11c424c871682c3 0x8663b5876901d2 0x24b427f84e50709)) (q (w 0x2d44163424b8c66 0x98e24d842484c3 0x1dec010821904c1 0x160c27b42618012) (w 0x26c50b80b30bc6 0x18cc2f8880916ee 0x58425c8493092e 0x2bb412581210a86))) (q (q (w 0xbe4125812110e2 0x4740fa40b38c0a 0x2ce059841512a6 0x243bd82610042) (w 0x18341db80ee823b 0x19ec3df81790072 0x39407681510d5e 0x11c41718c1d05fe)) (q (w 0x1e142348261024e 0x2b04010876b023a 0xadc1a8402184c2 0x1eec20183fd070a) (w 0x1264560403985a6 0x1dec13080210f0e 0x1e8c01d40098012 0x38c34986570e16)))) (q (q (q (w 0x211c38386fd01d6 0x861f18a0f13e6 0x2c5a077c4831861 0x3463018aff01a2) (w 0x47619a833b1459 0xf8453b85d31675 0x4863bd87750f06 0x1e041a781cd18ed)) (q (w 0x2f842a483850242 0x29cc1f585d107da 0x1dc41648c410842 0xeec57c88d08243) (w 0x1c4c2cf8671077a 0x5462778a530a46 0x5443c08a11139d 0x2c444f683850aea))) (q (q (w 0xfac2e88415144e 0x29cc29482c91882 0x10843ba8a770bc6 0x60406841518efe) (w 0x5443c188570ece 0x178c090877f0336 0xfac5398a770a52 0x243b8877b0592)) (q (w 0xa4c1cd82ba81a3 0x178419688ad1232 0x14f405b8a191702 0x174420a800907da) (w 0x4860778782816f 0x4cc3348815016e 0x1dc4007877500d2 0x312c3ba40b78012))))) (q (q (q (q (w 0x2964562802482a3 0x544012c8090846 0x1dac07480b70efe 0x1da43bd85d101a2) (w 0x4843ba40b7882a 0x1c044ed40d18842 0x23dc188895d0d9e 0xf8403480d101be)) (q (w 0x1dec3c184210eea 0x2405b8aa10ed2 0x3c077877481a3 0x3a40348c1481df) (w 0x174420a80248243 0x940908774804b 0x3a4077877f0336 0x1e0c06887690ed6))) (q (q (w 0x1dec00480b71542 0x34614f8770816f 0x2a5c00541218012 0x6c18d415192ae) (w 0x1dc405b829e82c3 0x14fc17840b78012 0x243b880b70f0e 0x5e6241877a816f)) (q (w 0x1a41f089e711ed 0x3c077877501be 0x986382877e81df 0x1e0c3c2817901de) (w 0x1dec3b480b70242 0xf443ed8b8e81df 0x1d9c1e68af682f3 0x6044f0426f8eea)))) (q (q (q (w 0xcc41e2875f04de 0x29843ba427b800a 0x860318020851b 0x212c0c0825f1471) (w 0x1a4024804704de 0x1d62023c3310eea 0xc1c26d84dd0ebe 0x23dc4c489ed0322)) (q (w 0x9c42a88143028a 0x111c023800b01ea 0x1054007850d1232 0xc2c2ce40478ba2) (w 0x9ec425856f079e 0xd6c2e884470662 0x2e341234049923a 0x205438587a30c82))) (q (q (w 0x42446886690cda 0x1ebc1c085530092 0x60412f8c4f0126 0x1dc403480210ece) (w 0x66c2c284150012 0x1dac08080070efe 0x1dac146878508ce 0x20c2024c78508ce)) (q (w 0x1dc402380491232 0x1814233876b0012 0x174407781210906 0x2dc3c2877b0ed2) (w 0x319c5d78524808f 0x19a433388150f7e 0x5e41be86530266 0x9b2024c0690baa))))))) (q (q (q (q (q (q (w 0x1243c0850b0996 0xef42cd41798066 0xc1c26d84dd078e 0x51447b898913da) (w 0x3d413885510286 0x1dd448c81790016 0x181420a800f0a1a 0x58a0a1c7850ba2)) (q (w 0x313c04982b91512 0x1e08080070302 0x1c3b380210519 0x4cc4c2830c8127) (w 0x1c0c55541019182 0x194c0e2837d0d22 0x73c08080eb01c6 0x66c01980490f02))) (q (q (w 0xf24630404980d2 0x21c07a8145094a 0x60412f80490016 0x18141ad80210ece) (w 0x863bd87691232 0xaf43f881450685 0x843ba8443132a 0x50c3bf80931232)) (q (w 0x1dc42e8804713e2 0x1dac22e84630012 0x120c302841508ce 0x2dc3c280ef0242) (w 0x6aa010c77b0ed2 0x2e644f485890416 0x1e8c39a87070fc2 0x19a43368671102a)))) (q (q (q (w 0x4ca023c52b07c2 0x1204338837d0ca6 0x206442586d3021e 0x1261f08069111e) (w 0x23440a880470efd 0x17415881090246 0xec3bf40478f06 0x195c38587a3060e)) (q (w 0x37c07580e30d26 0x30c442387070dfa 0x11c424e849f096a 0xf840248331008e) (w 0x22ec3fd403b8f06 0x245c1c286690212 0x10140b6877f127a 0xec3ba800d08f2))) (q (q (w 0x117423187850b92 0xee3c284670ed6 0xac42de804b0e89 0xbbc48c8bb71132) (w 0x77431785c90a1a 0xca40dc82c0808f 0x15c41c280990a8e 0xbbc5db86210bca)) (q (w 0x18bc4c982c5008e 0x1a44fa8306808f 0x119c3b581dd0eea 0x43c08e87fc8093) (w 0x12d4423884b0e0e 0x27cc07180eb00d2 0x118c024877f0336 0x7743ba806908ba))))) (q (q (q (q (w 0x21a024c4670ed6 0xd6404b80c30082 0x1d9c0c0825f000e 0x127c02483cf07c6) (w 0x11c2388941093a 0x7743ba80090ee2 0x1dac3b481210076 0x1e14010878708ce)) (q (w 0x722003c77b016e 0x125c4934021882a 0x143444e403b8926 0xec0104041882a) (w 0x48413080070043 0x1dc40b287850f06 0x1642023c0070012 0x1a412083e500b6))) (q (q (w 0x190436781d88093 0x1242aa81330cda 0x126034824107ca 0x1094131858b087d) (w 0x130a02dc41514b2 0x263c4b1405d830a 0x12e43bf85230336 0x1da43c0805b0076)) (q (w 0x139401c84c30ed6 0xc5c00e40938c72 0x42c08781c5011a 0x19a434586a70252) (w 0x1dfc0cd893d126a 0x24c277805b0076 0x3a41b784e50ece 0x48403486390ed6)))) (q (q (q (w 0x1dc402385f10eea 0x1743b480070012 0x243b880470c72 0x243b882a1000e) (w 0x110422b8384800f 0xf8c454400994fa 0x763ba8767079a 0x10544f88a611139)) (q (w 0x4cc02f8502808f 0x1ae4338878d03d2 0x1e0c1f088730e0e 0x1c3bd87710eea) (w 0x4c401e889e80b7 0x191408c403d80ae 0x16c07580e3007a 0x21cc38386b90ce2))) (q (q (w 0x1dec3b887750f06 0x2b84490403d800e 0x1c9c3c3802d0f0a 0x1e0c003800f0efe) (w 0x1daa02bc76901d2 0xf402b805b8842 0x1dec3b4829f0ee2 0x12c423883c2807b)) (q (w 0x19c40de87070f0a 0x89202bc0070cd2 0x1762588c7905fa 0x1c1c35c81e90a05) (w 0x17c085864d00ba 0x15c0968133006a 0x3a400387270f0e 0x1da414f876b0ee2)))))) (q (q (q (q (q (w 0xd63ba803d0ef6 0x1c1c258807b096d 0x19bc33887a30d6e 0x1c9c3b8405d8cd2) (w 0x5cc258405f8ef6 0x4b435886fd05fe 0x1ee003805d0ca2 0x41c36c81730d55)) (q (w 0x12c441182fd054a 0xaa4098409380ba 0xc140f582df048a 0x1bf435c87a305fe) (w 0x3ac07180930e0e 0x109c3c2805d00f6 0x1dc4003805f0f0e 0xd43ba85850ef6))) (q (q (w 0xd63b4829f007a 0x14441883551281 0x15c09681330212 0x3a43b887270f0e) (w 0xd402d83210ba2 0xa7c3bd8769007a 0xf62e08774806b 0x1c3b580e9004a)) (q (w 0x1e0c01a877b0ed2 0xf44d5889080b7 0x1c3ba83e100d2 0x1e0c01a877b0ed2) (w 0x21ca01ec05b0842 0x16e11f87751396 0x15c3838a7b0f0d 0x1dd403481330ce2)))) (q (q (q (w 0x1dec01e8035000e 0x1dac012876901d2 0x14fc5688786804b 0x17bc411836480af) (w 0x19043838baf18ce 0x19b433888150f46 0x4cc23a847f0cd2 0x17e2ea80690c8e)) (q (w 0x18bc16282ef13f9 0x17c23887871326 0x15c3c2801d0c8e 0x1dec3b480070eea) (w 0x9401e8585006a 0xaf42a8800a803b 0x11c2e8800914c2 0x2462004c415132a))) (q (q (w 0x740ee800914c2 0x26012803d0ee2 0x14fc1e885210f0d 0x1adc3838785096e) (w 0x4cc337867100ba 0x1c3ba80690c8e 0x1dec3b480090842 0x2314012803d006a)) (q (w 0x8ac05c4009882a 0x2340948ac702d2 0x131200ec13d00c6 0x62c497802587e6) (w 0xf601d8040806b 0x1d5432b80610251 0x17cc33786550eb6 0x1da400388dd0ca2))))) (q (q (q (q (w 0x14ac0f940418baa 0x1dac01e877f0336 0x5943c280070082 0x1a446287830012) (w 0x10620a87750ed2 0x4243b580e90fed 0x1264318819d1346 0x1e1400380410f0e)) (q (w 0x1da43ba806902ca 0x17c43b880d10012 0x3fc3c340418012 0xb9c24888ea808f) (w 0x23404785390e46 0x2ebc63385f5027e 0x1e8c33d815502b2 0x19a43338675102a))) (q (q (w 0x15e2ea80e90252 0x133c02b81090f91 0x16140b28785000e 0x17443b480d100d2) (w 0x6143b580350ece 0x1dc402086390986 0x2d400e40578012 0x19bc32a815502b2)) (q (w 0x24d435386a90cc2 0x3a4034819b04d6 0x1e1c44c81b0803b 0x1dac00e877f00ae) (w 0x130c01a81850ece 0x10431c8769000e 0x1dd406880090ee2 0x110200ec0090be2)))) (q (q (q (w 0x10545bb88a30432 0x174401ac01d0012 0x255c4a881f48083 0x10544048b7711da) (w 0x15e020801d0012 0x92a01ec03d0011 0xee02b80090076 0x11c00e80071065)) (q (w 0xec023c7850012 0x16c4536403b80ae 0x2401a8b7713ca 0xd602b803b008e) (w 0x1e1a01dc0f30011 0x2400380391066 0xec3c28047803a 0x15a01ac057006a))) (q (q (w 0xee020800901e6 0x1e0c370803d0efd 0x1e140208035003a 0xec3c280470076) (w 0xa84004c0090be2 0xa8c004401d8ee2 0x12cc2388ac0806b 0x8fc18286b70e06)) (q (w 0x740048007006a 0x1dec3c1877507c2 0x1dfc38287848077 0x1e1c3c1800f005a) (w 0x1dec00e80350e4e 0x74c384403b8076 0xec3c0801d0012 0x244b38952807b))))))))) (q (q (q (q (q (q (q (q (w 0xee01d85f1007a 0xec15680b30f0d 0x158401d403d8012 0x1c9c00e4041803a) (w 0x2ce41e8890c808f 0x1ac416f81550966 0x6f443786550e06 0xe1c15188c511ba)) (q (w 0x1e1402387871282 0x105456084710082 0x743ba876b000e 0x1e12020c77b0012) (w 0x67401e87871066 0x47c00e8041000e 0x66c469403d8012 0x14fc3bf84710f0a))) (q (q (w 0x24003807d1582 0x20f401a803d0076 0xf42f8877b003a 0x1c5488008800f) (w 0x2653f8780800f 0x1dea00ec3cd0255 0x18440b2878116fa 0x1a2201ac0070ef2)) (q (w 0xee1c9838b0d9a 0x1dd400380090ef1 0xf61f089228013 0x1dd400387830ef2) (w 0x3a402440418ed2 0x6140c5876b0ece 0x162023c77b0ee2 0x6640b086450d9e)))) (q (q (q (w 0x4bc25482670cda 0x1aec07480690c92 0x24d441a866280af 0x15c0898a450332) (w 0x11a436c837d0d0a 0x202bc06908c2 0x21fc5cc8697091e 0x1e8c3d08739045a)) (q (w 0x1b2c36486d10d26 0xe441c583670da6 0x175400387790726 0xb5432540598f0e) (w 0x84c07186990d82 0x4bc56d887f05ca 0x19c43d186cf0ec2 0x1bc437486ed0dde))) (q (q (w 0x1214226811116ca 0x175402b805916ae 0x133c2778069149e 0x1e0c3c380070ef2) (w 0xd43c280090082 0x3443c187870ee2 0x1e1413087690eea 0x1e0c3ba80d1006a)) (q (w 0x1e5a004c7710f0e 0x188c2a583930722 0x1694377878a8083 0x11ec19e815307f2) (w 0x1efc45f8b5280af 0xe343348667102a 0x3a423287b10db2 0x15b202cc47b0082))))) (q (q (q (q (w 0x32040a9875b067e 0xa7c02c83790bb6 0x1dfc23d84c900ae 0x1e04007877b0aae) (w 0x1da43c2861102ca 0x1dc400387790f0e 0x17b4006405986b6 0xe441c5879680bb)) (q (w 0x34402e826080bf 0x263c1800900b2 0x122c02cc69508d5 0xcdc1dc803b0896) (w 0x155c3bc877516fa 0x1761c9805e8077 0x166225847b00b1 0x10436280e918a1))) (q (q (w 0x3c40e0404180ba 0x1b5c38c8265128a 0x1d6c3ae833f0d72 0x113464081530ec6) (w 0x67c02c80410bb6 0x17e2ab84c900ba 0x54c1fc85a5180d 0x76a030c33d0916)) (q (w 0x1a4c38589fb0026 0x7543b1875b037e 0x8fc0cd85db1902 0x18402c805f0082) (w 0x1dfc264819f00ba 0x155c01d835b001e 0x1de43c286110f02 0x4e3c38769000e)))) (q (q (q (w 0xee074806f0f8d 0x13ac0fb802702cd 0x255c0058275065a 0x1c2c78778804f) (w 0x1e1c00480130083 0x68413f40098f06 0x135459486530c8a 0x1d8c3ae86570dd6)) (q (w 0x16945f4401388f6 0x1dec23d80131212 0x1de43c2877102ca 0x15c36c837d000e) (w 0x1dec3ba800f0efe 0x1de43c2877102ca 0x27dc2fc4013800e 0x2143bd405787ba))) (q (q (w 0x1dfc02b801302ca 0x1dec3ba847b001e 0x1da43b88165006a 0x18443c085570012) (w 0x1e0c00387790f0a 0x25e41f440138f0e 0x1e043c385570ed2 0x1e1400387790c22)) (q (w 0x2b6a009c0130f06 0x19c42478a470222 0x1d241d987a10eaa 0x1e1c2ea80090be6) (w 0x1dd400387790ed2 0x4c201ac0130f06 0xa7c03489af085e 0x1dd43c183db0ee2)))))) (q (q (q (q (q (w 0x214a02bc0070ef2 0x8e452683890622 0x1d3c42287550d26 0x16626587510e6a) (w 0x1a640fb82a70299 0x37c074864b0ed6 0xce436f8311062a 0x26bc11b869f0662)) (q (w 0x1643b3818b053e 0x162402b85551652 0x19c43b885ed0abe 0x1efc3d087550cae) (w 0x1cd43a788450e92 0x1c0c257877b0ea2 0x1e1c2ea85f30ea6 0x14c41c380070ef2))) (q (q (w 0x132c3ba878307b6 0x2cbc5b240578efe 0x1da43c0803500ae 0x1d3c38687490f42) (w 0x1e1c00985d50be6 0x1de43ba87830012 0x123c3bc4035800e 0x1dfc382829e80af)) (q (w 0x1e0c2f68059801a 0xd63b880350026 0x1de43a487a11685 0x243b485f3000e) (w 0xd43c380130baa 0x1c53f8778806b 0x6c18c405d8eea 0x262c529882d00bf)))) (q (q (q (w 0x1dfc29584c90f8a 0xd6c2ea85ed001a 0x1efc3868b9d0916 0x1c3bc87490e9e) (w 0x1664006877e80c3 0x1742f6806100c7 0x1e1c0048013006a 0x1e8c03140618f06)) (q (w 0x1740308c810eb6 0x240038779006a 0x1e0c3c380130bda 0x1e1c00480130f82) (w 0x2c2a004c0070ef2 0x1ef4294895b0e6e 0x1dd40b2877b07c2 0x18143c187850fbe))) (q (q (w 0xc92009c7710012 0x248c14f4035800e 0x1da4003877907c2 0x1d9a02ec7750f06) (w 0x253c1f980df0092 0x1dfc26580470f2a 0x137c10a829f0e0a 0x1e0c02e877b0c62)) (q (w 0x171c00987690eea 0x1e043b8800905de 0x1c60287788027 0x1de4341877a808f) (w 0x1dd43c18769000e 0xfcc12b88da8093 0x199c00e812b0316 0x1dac0748111120a))))) (q (q (q (q (w 0x1dd40038779066e 0x172c30f85e709be 0xbbc31886210aaa 0x188457389a30ee2) (w 0x18c417784ef0ed2 0x1dc400480130092 0x10a40c58024803b 0x11c420e86ed0d9e)) (q (w 0x12431884df003a 0x1c3bc83370ed2 0x243ba87830026 0x1dc402c80138ee2) (w 0x1e0430887850f06 0x1e9a00ec0070ef2 0x3c10b40259466 0x1f7c0b2895b098e))) (q (q (w 0x1263b886050f0a 0x1c2c3d983191315 0x2f9c295812d0cd2 0x434388899c80b3) (w 0x14ac02c80e30032 0x44423e805997ce 0xd6c3bc845d08c6 0x1e0c2f6800d0efe)) (q (w 0x24009801d0092 0x31ba006c0070ed2 0x2b8c06f84bb0222 0x1dec31884df0106) (w 0x4c3b88779001a 0x3600387690012 0xc741b583c1053d 0x9202ec73d1426)))) (q (q (q (w 0x1de4007877f0a56 0x1240888783000e 0x3401a80070ef2 0x3600987690012) (w 0xe1461f857d11bd 0xbbc1fb8bb70c42 0x49402e84df0c62 0x20c57181850b16)) (q (w 0x1dec31884df09ea 0x4c003800f001a 0x243b8801d09de 0xdf43298c68801b) (w 0x444009c15f0a0a 0x1c3bc845d08fa 0x11200ec7830f4a 0x1dfc0c985290996))) (q (q (w 0x16c59088d910d2 0x1e0c3ba83e1003a 0x1c3bc86110f0a 0x86a00ec769001a) (w 0x14ac00c88970d62 0x1d2c1d8889a804b 0x31a4295802507aa 0x1dfc295820506b6)) (q (w 0x1c3bc8785001e 0x118c19281110f06 0x1de430887850ed2 0x1e0400e800d000e) (w 0x3c3bf852b063e 0x1e043088785003a 0x7600387790f06 0x1e0c00386830ef1))))))) (q (q (q (q (q (q (w 0x161c18240258eea 0x4b413b84b514a6 0x19c438586d70df6 0x1bc437487a10d72) (w 0x188c227844d00ee 0x1164a38be70992 0x213c33886570021 0x16b420884130e0e)) (q (w 0x1143738a1f0962 0x2ca4512806a8023 0x1cd445281310556 0xcfc33886930f42) (w 0x1c1c37d870109e2 0xf745a4889b0e96 0x1de401a80110a5a 0x1dfc1ad8783000e))) (q (q (w 0x1de40888025001e 0x118c02c4011800e 0x14ac1028035146a 0x62022c0070ef2) (w 0x225c2b380c908c6 0x259437e86fb10d2 0x6840228a450e82 0x4429588fb040a)) (q (w 0x941ad800f0efe 0x7400387790f06 0x2992008c00d0ed2 0x31a452480df066e) (w 0x1dfc26480070ef2 0x444238873d0a2e 0x1cfc50a8aa70aaa 0x1de430886290f02)))) (q (q (q (w 0x443bd8769000e 0xe1200cc0090b96 0x132c4a780270602 0x12341c9803a803b) (w 0x20542b38651090e 0x9607480d518d2 0x35403c85310acd 0x19a40d187d0804f)) (q (w 0x27e44df8b470b2a 0x1b145ab86d90d02 0x9c07180eb004a 0x140201dc487091a) (w 0x11626581c70712 0x21e2024c0690fe9 0x15dc06c8c590352 0xe2402289311756))) (q (q (w 0x71c2e584cb129e 0x26fc5f68754808b 0x1665ab86d90bee 0x225c4d286b10295) (w 0x14ac02c83db0626 0x37c07180450efe 0x24243848d004e 0x12417c80250022)) (q (w 0x3400c87850eea 0x1c3bc87690f06 0x17dc43288ee804f 0x1bdc1be846d0666) (w 0x15a4118830480b7 0xc4c44b87310d62 0x176295837707b6 0x175c43e89c910f5))))) (q (q (q (q (w 0x1dfc295805d00b6 0x194c32280450e56 0x37c07580e30c96 0x1240138c6902be) (w 0x18143c18779004a 0x1c17c87690012 0x3400c87850022 0x1de408887750f02)) (q (w 0x3122013c0070ed2 0x1dfc06f852b0ace 0x9c022c00f0106 0x1da400487830ef2) (w 0x1e14008877b000e 0x16b45bf40278032 0x300c351805b8cce 0x17600387790222))) (q (q (w 0x8d434b85d910f5 0x26fc0e1823b0462 0x175c17a40619032 0xf6c01d80590116) (w 0x444012833700c2 0x17407180070ef2 0x8d417f40638eea 0x57c37886450d72)) (q (w 0x14c4299803b0116 0x3ac00387790222 0xee3ba805d01c6 0xec03083d300c5) (w 0x1c3bc83370222 0xee3ba805d01c6 0x175c20885af1685 0x9dc1ed83d300b2)))) (q (q (q (w 0x132429588fb00c2 0x9402e80e30076 0x1de40888775066e 0x1de40138045000e) (w 0x343b480090f06 0x1e14008877b000e 0x16c09740098032 0x3a414f80690c92)) (q (w 0x1da400387750ef2 0x460a381e6801b 0x663c3829b0efd 0x1da43c08aeb01a1) (w 0x9600387750ef2 0xbbc49c84d70efd 0x1e1c317829b0ad6 0x1e843db876f049a))) (q (q (w 0x19a43338331102a 0x34403488d10f36 0x16143ba802509de 0x1da408887710012) (w 0x96003877908fa 0x1d9a013c47d1141 0x294c28987130272 0x2b7c268852905da)) (q (w 0x1edc29a89988077 0x1e844318a53184e 0x19a433388150e16 0x88c48e40458336) (w 0x16612f89fd0b3a 0x175427e87a906f9 0x1643178a550f0e 0x31404a820105da)))))) (q (q (q (q (q (w 0x101c12f8181018e 0x1e3c03a80510ece 0xec3c280450262 0x66c28480270ed6) (w 0x1e0403e877f0992 0x1da408887710012 0xd6c003877908fa 0x1f4a013c0d1004a)) (q (w 0x18543df80550742 0x15bc008403b8cce 0xe1404a82010b36 0x6041ac83a5018e) (w 0x1d9c1be840704be 0x4c43c7807500a2 0x1f43bf87a90076 0x17545108a550ed6))) (q (q (w 0x14443c280e70f0e 0x34401384ef0c22 0x161423e802506b6 0x1de408887710012) (w 0x1e62008c769000e 0x1dd419b8069091e 0x1c3bc811101a2 0x11cc15740258ed2)) (q (w 0xd1c19583850ae6 0x1e1c17785cb09be 0x6140048639004a 0x3443c0800d0ed6) (w 0x1da400387790222 0x36008877b0ee2 0x9643b382eb15a9 0x243c0800d04be)))) (q (q (q (w 0x1c3bc81110ee2 0x1dd4008877b0ed2 0x123c00c400d81a2 0x3a42548c690336) (w 0x1c3bc81110012 0x1dd406880690ee2 0xcaa00cc00d0ed2 0x132c49889c3051e)) (q (w 0x1dfa012c6390a16 0x291c2d48025140e 0x1edc5a184330ede 0xccc40a870b0f42) (w 0x1e6433486670662 0x1e1408880090262 0x1dc4008877b02ca 0x1da43ba80d100d2))) (q (q (w 0x123c00c876b001a 0x9600387790f0e 0x81c19c8c37174d 0x2e3421b87b711ae) (w 0x19b440a87a10c82 0x66c03486690cce 0x2ecc21d8912804f 0x16f42f382c5039a)) (q (w 0x26a4187832b0b72 0x942b582ef0c3a 0x342e780090c72 0x1dc400c876b030a) (w 0x138a012c0110ef6 0xcc43bf840f03da 0x123c3cc80270f6a 0x1d9c3c381470f1e))))) (q (q (q (q (w 0x97c4f6894b049e 0x173c00c876b004a 0x344034800d09de 0x1de408880090eea) (w 0x363b88769000e 0x1dfa00ccb2b0ed5 0x19a403e881512ee 0x1da40038779179a)) (q (w 0x64068800d0012 0x1dc4008877b0012 0x844055400d801a 0x188c228817502ee) (w 0x11f428288111692 0x29545a480128023 0x19fc37d865f0022 0x1bc43d080650c86))) (q (q (w 0x1e743cd815f0cb2 0xcdc088847d16ce 0x1c3ba87790f02 0x2b62008c7690ef6) (w 0x4c0e3846301f2 0x11f42c789750f0e 0x18441cc87850222 0x1dd400487790022)) (q (w 0x1da4006877b000e 0x4e60c86e48023 0x1e143088aeb0f01 0x1da400387750ef2) (w 0x5a00cc0110ef6 0x233c4ba83d90466 0x64088847d1246 0x343bc877b0022)))) (q (q (q (w 0x463b480070eea 0x1e1c3b58c190ff1 0x1da4088848f0c1e 0x1e0400887750012) (w 0x1c3bc87850c22 0x2ad439e8c6c802f 0x1ae4168818304ba 0x1dac3788051079a)) (q (w 0x4445b3841d0f32 0x240088769001a 0x1e143088781066e 0x5c3ba80070ef2) (w 0x640348b7a8033 0x18443c08337002e 0x1c3ba87790f0a 0x71c4f140178ed2))) (q (q (w 0x171c3168a670732 0x1743c387810ad6 0x1de43b580e90b1e 0x1da400387750012) (w 0x11c400680170022 0x13b41e783608033 0xe0c27d85410352 0x161419b820f0efe)) (q (w 0xadc43a8ad8804b 0x1e041cc81c70ad6 0x1b3c2bd8255004a 0x4443ba8b470cda) (w 0x1da42c787870c5a 0x5c0038779001a 0x94a012c0110012 0x18b401283cd0812)))))))) (q (q (q (q (w 0x1de400c858f0f0e 0x443b48009000e 0x66238800d002e 0x1e02012c6bd12a9) (w 0x183c3bf819304fa 0x4440348c3b13be 0x18b43ba80190af6 0x1e1c23880110012)) (q (w 0x1de400687690b1e 0xe1201dc017000e 0xac30f83ff0bca 0xbec5b582d90efe) (w 0x1dac1ce8767047a 0x190435b85cb0076 0x1e1c336866f0c5a 0x64034858f175a))) (q (q (w 0x1dd4004877908e2 0x5c0088769000e 0xe6421e4019801a 0x1e1c19883370f02) (w 0x1de4088858f0f32 0x1da400387750012 0xee00c800d002e 0x5e0068041002d)) (q (w 0x1e04013858d0efd 0x2eb43cc8331066e 0xec00b87870222 0x1c3ba80090ef2) (w 0x1daa013c0190ed2 0x64003877916ce 0x1cf426040198ed2 0x18b400c8183156a)))) (q (q (q (w 0x102412e80170f0e 0x9c02883cd00d2 0x243b487750022 0x5e00380568023) (w 0x194c1be846307bd 0x1d0c3bd401980a6 0x11c400b8787006a 0x2d9c00bc0110012)) (q (w 0x1da400387790ed6 0x5c0238768804f 0xee41e800c806b 0x663a583d70031) (w 0x502020c58f0f09 0x274c33d85db0bba 0xf9c08882e30d5e 0x191432587670ce6))) (q (w 0x1b6c3198033159e 0x1dec020814f0ef2 0x1c3bc87870076 0x5c008800d0012) (w 0x38c07580df004e 0x6c769006a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8052963453100858569074884066320425),(1,1918587496001439842308),(3,1761333),(4,16107372597),(6,17046896693),(7,1876169),(8,13423018037),(9,140204713058461),(10,84634842762101855451463685),(11,10201325621),(12,11419107861325383464841818948308002302797939875849),(14,2843688057320036433725326418492650698090627125),(15,515044718533180521813973803150),(16,15369773271),(17,15369576500),(18,54503439296368982955200902276212662297),(19,10470228021),(20,982953711112097327789247799321),(21,1148550411231813822),(22,140204712845513),(24,8449410521610939695156),(26,10200981524),(28,140203907621079),(30,4169401057655868694553),(31,3763455582348647956519),(32,138546988638273),(33,135254359744647),(36,4169356013962476724249),(37,1107994922492248199),(38,15369576601),(47,3320765255824928448549),(53,21762140573662811898560516),(54,5792966772361092284561),(57,9372085527150213128245),(58,15090697708022389874713),(62,16175112393),(63,426024),(65,1148549861475950740),(67,7379382251952721133609),(68,900803498022608937),(72,277323052425788736680382013444),(77,633898146344368697691854184601),(78,5111655026530485128788836026023989),(87,1261055727171215367),(88,34155881083305463906639880),(94,467994533489602041545992814728),(95,515044717463179285298995593348),(103,17114603735),(105,292756517445337105),(107,842263300809064500),(109,15504023604),(110,7748434234164989026331),(121,1139543211977138333),(123,10000425012),(126,140204712911039),(129,10537312308),(130,10000310324),(141,1253440),(173,102265387180181),(175,423386198627786759),(178,16980385985),(183,8412152194057900466201),(202,7261865243327452568206824983306260),(203,10920927390935567114248),(210,140204712927451),(211,13826072724),(214,9371981935014075678793),(215,125905692565556),(217,125905155432500),(218,584376917884737610024944574505),(219,1026915284114505769),(227,15503515688),(229,8781505959783715446919),(232,1035923583015108649),(239,213859374194732),(240,1135012671898640540),(242,4685765755087962161160),(247,34155733486834874482630678),(248,12819341489),(257,633898146676320002531390759076),(258,563009333559517271),(260,940931148534558578333876600897),(262,4612194984565083217961),(263,20937876512142583823452369075241664520),(271,42374213577181127120700462805611102249),(272,279805582297348167637781389332),(279,6490648398941154126036352402726970),(282,217707664891948),(283,13577366650331427348521),(289,13577312604386650234897),(292,314470925933356883128531558441),(308,1466420),(313,41875550220003122713249457427409174581),(320,9335137995816192106548),(321,572017631654584368),(322,12684795956),(323,11074183220),(324,77380587570812984449597492),(325,846774597487591476),(331,1783468338492710939),(332,1581108),(334,1253428),(335,1581096),(337,1253416),(338,193522435891291),(341,153933305790469),(344,1148539965200187542),(345,292758717542465544),(346,1108009767241474203),(347,1148550411634614491),(353,139101174472756),(357,106390084248995094684090412),(358,9335083923479846879284),(359,139100905775156),(372,9335133490565417771060),(384,1148544913740783751),(396,3320765255824928448516),(400,132506789158952),(407,125358420099272),(416,465525055362330247098734015886471240663044),(427,631418941461494537286145196166),(433,1042376646607885936211198812185),(438,911231467481404650877782196265),(440,4685981958111746334761),(445,12396716470724299653136),(446,224306412503116),(454,119996218165268932454457362),(465,1085491219885859020),(468,1080992019110232105),(471,1945624864925425743),(474,77380144857960215316136109),(480,1080992019110461481),(482,126457260597391),(485,9408979020804116897844),(502,1139543212245352512),(505,123709689569425),(525,1148538315932352583),(527,936859236700397701),(534,1004350550357254152),(542,9408924972660920205352),(546,7674638256168252833927),(553,940927525705320017647826346037),(557,563003286044172317),(580,20771073891374067794048902647787864068),(593,10920801290145732263953),(595,1204276),(609,1153054010859249824),(633,6936799510801379760661065411739652),(634,1153061707440529568),(639,1153060607929049303),(646,125908511072389),(650,314466089861098491196301615129),(652,193521630584911),(653,1585335795895246925),(654,911162256478240731553243602985),(659,15053106167432971141196),(663,4685936918815461417022),(678,7933000750791928823833),(680,118207835963539),(685,132503634845841),(690,118210654609460),(691,1878069771338424340),(694,126034243279441138448408582),(701,1153061708514443436),(711,69827377684545),(756,1139543211977138364),(760,15101255881),(765,4612122915424361234461),(767,4612240023311276949550),(771,8377269068686499480202566817071126),(784,1153061708313116862),(799,3689754181594427990020),(800,3481897),(802,218254266122244),(803,29319919527911915526496276),(806,224851335888900),(807,1126035161941164219),(810,3514653),(811,3547445),(814,292768062317428744),(816,3481873),(818,1585336894333083677),(821,3449113),(823,3514649),(824,3547417),(827,3320765255823988736044),(828,3547421),(829,3383583),(831,3547423),(838,3449129),(843,217707194990636),(846,33853243727977340482420752),(850,4612235508163019046932),(854,139104395993248),(860,3547457),(867,30830486416546749686530052),(871,3481929),(872,3514697),(876,217709342736460),(877,13490094214),(880,4612194980714980483113),(892,10268893316),(897,3514721),(898,563012082606710825),(901,3416421),(903,423386195674996755),(906,96718751447531908720238633),(909,3481959),(913,33853944789827131569438764),(915,69825498456117),(916,4612140932571649646633),(921,1139540459775164573),(922,3481969),(926,140202833862860),(927,140754603188397),(929,1148550411231936713),(933,3579091736498750930966),(934,14648255077280830267396),(943,1035942826683719814),(964,12618036868861838114889),(967,1261030437330010129),(968,69827377766465),(969,1720444882952806462),(972,3468379737509561810952),(973,436896997308571656),(974,1540284404713701401),(976,3383639),(977,3416445),(983,8043501078399339872396),(987,1540282755446104086),(988,2056340),(989,140203907621071),(991,3383679),(993,62871559003799854209179781),(997,140754468921580),(998,13208377720165559361615),(999,1265580220942393389),(1000,1878069770264682532),(1002,1148557008368713780),(1004,572024229395562561),(1010,2892097),(1011,4169401061504159588393),(1012,30527775301251286213984297),(1017,1139543211977056457),(1020,140204712927420),(1021,13758963860),(1027,1445725305884565583),(1028,1761428),(1030,140754468184116),(1031,4612122911576070422557),(1032,436899747228860438),(1033,105015844151461),(1034,3416373),(1036,2951807853050911178760),(1039,17114325164),(1040,572025877991792688),(1041,1585335794821341257),(1042,3383655),(1043,1720444883154198590),(1044,76473450493253093336817872),(1049,69827377725505),(1051,2629929),(1055,4686035992509906690073),(1057,175930383802416),(1060,3579082725450735730696),(1063,31133160660864922755940356),(1066,139100905914420),(1068,563017030140936284),(1069,1878069771674361892),(1077,1387164214124494889),(1078,436900847075991614),(1084,9408879933364702134444),(1085,563017030878896190),(1088,34155733401252737667211269),(1089,631421964366411451708906930366),(1091,436900847075991600),(1099,1878069771338817604),(1102,122060220809348),(1106,89464680070542517336350758),(1107,15369216133),(1110,125908712800453),(1113,6937173413731375992848760355668055),(1114,2629913),(1115,292760365736050708),(1116,2398355979149095649300),(1118,9445881522749001547966),(1121,122414069741441198682423302),(1122,1720341),(1125,1585320400987480137),(1126,4685864848026679713817),(1127,2693517395128404353046),(1128,1261048030589820950),(1129,4612122919274463797284),(1134,1927609366165757972),(1138,137455464104083),(1139,3579082721601907925009),(1142,1286291),(1144,175926222856209),(1146,1771072099553237975048),(1157,8301940165559205372040),(1160,119696643221686665119080477),(1164,14429642884),(1182,229254952820777),(1183,160949736339449430612774133766),(1191,15369609364),(1199,4686035992508765642769),(1203,15503908999),(1204,1261030437598470149),(1206,34155733495824480477560849),(1207,175929444278313),(1209,110510717673609),(1210,68725987065947),(1213,1153060609002422324),(1214,14094147636),(1221,13134644792563942072388),(1222,14429691956),(1232,2515258979330831625076551089963012),(1234,2951807851951399550984),(1238,21475369019),(1242,1918587497101152796676),(1243,10920927381589449711621),(1246,1794196),(1251,1445725307562344510),(1257,572024229194113086),(1260,572008834085142587),(1266,1761476),(1268,13577366650332836921392),(1269,1585335794821480477),(1279,140204713058509),(1284,1067478469435760772),(1287,1585320401457192977),(1293,1860056470931382294),(1297,871547267936407506831356313628),(1304,4169459609949858037808),(1306,4612122919274464075798),(1309,193520556761168),(1321,1603340847884836900),(1322,563003285842878486),(1324,1720453),(1328,13490167941),(1331,9445881521099398504670),(1340,871606506334599799287858077737),(1345,1085491219013312672),(1354,1153045214564720793),(1355,125908510998661),(1358,127008023134354),(1361,1148541614736162970),(1364,140754468610253),(1365,193520556695625),(1366,1148557009711145182),(1380,968378385436033174),(1381,140204713058533),(1382,140204713017569),(1385,228706002411561),(1394,1153060609002414132),(1396,3800466176181677531144),(1402,1148557009375518910),(1410,140752589545632),(1415,9445818456959444263057),(1425,15237582618667453587521),(1436,175926222889001),(1443,153937466564616),(1444,193520556818509),(1455,13490135173),(1461,10920927384338698674184),(1466,8854874056226385698857),(1467,1761413),(1468,1387137825644027909),(1480,12987985061900783788040),(1488,1819524072808636460),(1490,1387164214124421140),(1494,1261055729318830105),(1496,1148522370530853014),(1498,9445881521099398504638),(1513,1261117852665323545),(1517,62870636662084321626095751),(1519,1139548160853319905),(1524,436899747228958745),(1525,1657386792527716400),(1527,981896882443313287),(1531,1153054010859167904),(1537,153937466564628),(1542,9445881522749001294014),(1543,11363433065476853497862),(1551,572008834085142579),(1552,139104060399804),(1553,7748194942240954539450896461865004),(1563,1387137825644060713),(1580,14161658060),(1581,27203708975713964821717033),(1596,1585320400316342301),(1597,1441221704109383721),(1598,13154623641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3401380130011 0x23c445a878e804f 0x14042df84248077 0xc842e5856b038e) (w 0x25d400c8798808b 0x213c2318a348033 0x25d4198843d0f02 0x1e0426484f8808f)) (q (w 0xeac01b871b008a 0x1ac37684630d3a 0x10dc408874b0032 0x161419080470f32) (w 0x38c07580df06b6 0x1dfc00b8975001a 0x24008803500fa 0x9c3c287690222))) (q (q (w 0x21aa00cc0070ef2 0x199c40a87a10f6e 0x15b437e40458cd2 0x14e2b686e8808f) (w 0x12d402983a70f39 0x2bc03a837d008e 0x66c4698463008a 0x1de44ba81110032)) (q (w 0x1dfc00b835b000e 0x24008876900fa 0x1d0a00bc0270f0a 0x9e3fd80198e7a) (w 0x37c00680170ef6 0x260048011006a 0x463b8800d8542 0x175411f89c70605)))) (q (q (q (w 0x1e1c3938010802f 0x1161518008806b 0x11e50787e511e1 0x8cc0cc87a109e5) (w 0x221c46986fb022a 0x116c4f585fb146a 0x79a029c47d08ce 0x2b2c39f84cd0c9e)) (q (w 0x303445e8c590ae6 0x189c2ef85cb15ea 0x3f4556405593fe 0x14c3c2805580aa) (w 0x172c02287e70f06 0x1dd4008803508fa 0x2dd2029c0070ef2 0x1c3bc877508fa))) (q (q (w 0x1d3202bc011008a 0x9e461b82350332 0x1ae432b87a105fe 0x1d3202cc7070df6) (w 0x1b643d0881516f2 0x208c46586af0d62 0x11f44ba805914f2 0x1a343c4800080b3)) (q (w 0x1abc35986d90f42 0x11f44ba8a791196 0x8cc19986768003 0x1e8418284310452) (w 0x438386fb0d72 0x16b4132885908c6 0x11f44ba80590b4e 0xd40098785008a))))) (q (q (q (q (w 0x1c3bc87750022 0x602b80530ed6 0x22940ed80370ad9 0x1c2c346873506da) (w 0x25bc35886b30d6a 0x1dfc022819b047e 0x41ad8011001e 0x172c02a40138f06)) (q (w 0x5ac1d38438806f 0x16943aa81550412 0x237435286570caa 0x1f4437486b1174a) (w 0x19e40ab40538336 0x2a410480910eaa 0x1be406e405582ea 0x2c20c827100aa))) (q (q (w 0x1914019811716be 0x14c06f80e501da 0x77c25986e306f6 0x23c417f847d046a) (w 0x1f44358867d0dfa 0x1de43b584670e52 0x242c2835b000e 0x1dfc022819b0022)) (q (w 0xdc3c28001001e 0x1dfa01ac0350026 0x4022800f127a 0x1f0c37c8136801f) (w 0x89c0be8081080e 0x1ac447883050ece 0x11401a80fb001e 0x4c00080110012)))) (q (q (q (w 0x2aa41f9840c8003 0x2a52007c4c5160a 0x18b40c48a830e7a 0x5c03987848023) (w 0x114171848f035a 0x1de43c387750002 0x241508771000e 0x12242f940138f06)) (q (w 0x2b343c285ff181e 0x29c0cc8529072a 0x90c05d80a3014a 0x19c1f280b90946) (w 0x205411f8009024e 0x1acc34686b10f46 0x25bc35a87350cc2 0x5e02280010ef6))) (q (q (w 0x3e31481a5001d 0x8dc20b88c50329 0x114a01ac3cf07e6 0x12f439e894f064e) (w 0x20943c083a9006a 0x1ac43d188150d5e 0x1dfc4b786b50e6a 0x61c00787850dc2)) (q (w 0x1dd43b580170ece 0x4c15087710f06 0x114000877b0012 0xad44728148806b) (w 0x172c20b85e51546 0x6d4294856680a7 0x1cf44a7832701be 0x132c02983f3097a)))))) (q (q (q (q (q (w 0x1dfc4b786b1006a 0x61c00787850dc2 0x1dd43b580170ece 0x4c15087710f06) (w 0x114000877b0012 0x1ebc0fc8272802f 0x7403683a9013a 0x229c47689bd0df2)) (q (w 0x3c3c286e10efe 0x5c0bf8c7d01f6 0x2400982a10ee2 0x1e0c02280010ef6) (w 0xbec59186ae801f 0x1dc43b382e3047a 0x1c3bc8189030e 0x43bd80450012))) (q (q (w 0x1de435680408027 0x1e1c3c08013000e 0x3c15087710eea 0x4e00480010ef6) (w 0x5e150858f0ee1 0x1e1c00980730f0a 0x400480070ef2 0x3c00880088027)) (q (w 0x1a2a008c0010ef6 0x26a00ecb6b127a 0xd6316873d092a 0x2a8c212815b097d) (w 0xff40f1838518b2 0x1dfc01a84bb0af6 0x19c3168009003a 0x1dc4022823d0eea)))) (q (q (q (w 0x1dec00987bb0022 0x2c3a008c00f0002 0x61c3168bf70e7a 0x1dec00480110ece) (w 0x3e00780130002 0x46382804d0efd 0x1e14009c1650ee1 0x1343f4877e803b)) (q (w 0x1dc417189d30b4e 0x3c004848f001a 0x90400387790f0e 0x3602287670f06) (w 0x8f41718c1f0fd1 0x59403e87710efe 0x3c000877b008a 0x1de43c3848f001a))) (q (q (w 0x46a006c767000e 0x114006878512be 0x1c3bc87870012 0x24f4569400d8ece) (w 0x59402687710efe 0x43bd800f008a 0x1e1201ac7830012 0x2402280350022)) (q (w 0x1de2008c783001e 0x443568785002e 0x43bd800d030e 0x1e3c380070012) (w 0x1dec00780110e86 0x4d43fd400d8002 0x3c003800d0e7a 0x13d400480010ef6))))) (q (q (q (q (w 0x3c00380110c5a 0x25ba000c0010ef6 0xe12003c3630d66 0x37c45b400987de) (w 0x3e51184b0801b 0xc12008c3630d65 0x10041c240178452 0x1161fe83a2806b)) (q (w 0x149a004c3fb0011 0xb3c300404d88c6 0x414e40538002 0x15e000807e80ab) (w 0xb3c4be85c30515 0xa0202cc0010206 0x1ee4029405b8002 0x1860828a9680bb))) (q (q (w 0x166a031c0550ed1 0x1f642a683cf0ab6 0xe1439985750906 0xc9c27085d30bc6) (w 0x14c61080310516 0x1dc408182cf0aca 0xf2c3c3853d00c6 0x413480230f0a)) (q (w 0x199463c871480cb 0x19c435b8707075e 0x14bc4d040678cde 0x120c171810f10da) (w 0x19c4b4813311a2 0x1e1c3c080650ed6 0x1a43c283cb00b6 0x1dd4031877100ae)))) (q (q (q (w 0x1c5202dc0010046 0x28c439d84650d72 0x155c28e847f08ea 0x1961f0823f0492) (w 0x1dac03280db0f01 0x12ac302863b101a 0x8c3ba87830ee2 0x87c22340658002)) (q (w 0x1f9c46784710212 0x37c13482cd103e 0x1dd420a87810442 0x177c2e4823f0046) (w 0x1943c380db0002 0x1dc43c2805b0f06 0x16e000806300ae 0x16e02d80210ef5))) (q (q (w 0x16c032c0010531 0x4081805c80b7 0x1a5c5d089d880bb 0x19c459c8c7b1186) (w 0x1c3c48887070d72 0x19e23d815f0052 0x1dac03380370f0d 0x8c3ba853d00ba)) (q (w 0xf43c140678002 0x8c3ba8067007b 0x16c3bc80550ed2 0x402b87710f0a) (w 0x1e04008830480cf 0x20a42ce850b044e 0xa2445683f10aea 0x2f7c4bd85bb0bc2))))))) (q (q (q (q (q (q (w 0x1dd4267853d0c66 0x1de402a87690046 0x1dec02b877100b6 0x46000878500ce) (w 0x133c06d80070f01 0x16c3bc8001047e 0x1543b480230eea 0x1dc402b80110f06)) (q (w 0xbe41f640118002 0xa7c01e80010586 0x1de400881650ef6 0x1da43c280230eea) (w 0x46000805b00aa 0x4201ec00100c1 0x1de4010877b0f22 0x198400a864c80b7))) (q (q (w 0x32c08781710cd6 0x1acc35a8481009a 0x11c473803b01a6 0x2f200ac3e311e2) (w 0x2ec42a8821d02ba 0x143448c800b010e 0x543b3855b0396 0x35c14581e70ae6)) (q (w 0x15c09387750022 0x8c03180210ef6 0x40c1348031103e 0x316c18240158002) (w 0x2e441528aab135a 0x190436887030d6a 0x2ec40dd81d70d22 0x540c981b31232)))) (q (q (q (w 0x18c3ba805700d2 0x44010877b0046 0x40c1348031103e 0x24fc44340158002) (w 0xa9c15884710c8e 0x9a440f82d70096 0x48c01982f90ba2 0x106c1c240318002)) (q (w 0xf3c1fa84011092 0xc412d81fd088a 0x1d9c3b580690246 0x1c1c165403191ce) (w 0x19c43e782290077 0xa9c08488d1119e 0x17b440f82d71762 0x11e00082f904d2))) (q (q (w 0xf143af837f003d 0x21b4238844706ae 0x17441348ac905b2 0xf448c401f8002) (w 0x744023825b003e 0x36c2f681e10062 0x119c4738767082a 0x15c3ba80110ed6)) (q (w 0x540c780230ef6 0xbe403181270042 0xb6c01d401f8002 0x197433887cf05be) (w 0xa2a018c4670266 0xc406f8269003e 0x843bd80150ed6 0x1dd4031805700d2))))) (q (q (q (q (w 0x7e00080110046 0x2e441528aab0e45 0x1e8c36887030bee 0x6ec0eb868b0d22) (w 0xacc40f89191762 0x7c0c981af0366 0x15c0348269099e 0x119c01180630eea)) (q (w 0x443c180150ed6 0x1e1c00080210ef6 0x26d200ac77900b6 0x18fa00fc001021e) (w 0x2694231845d066a 0x203c00f81ef1032 0x8fc11083e11102 0x1a400884cf002a))) (q (q (w 0x36c3c0877500ae 0x18c3bc80210ef6 0x1dc2008c0010046 0x400880158532) (w 0x36c57487808023 0x44031805700d2 0x7e00080230eea 0xcdc03188cd00ad)) (q (w 0x1e0401187750022 0x92010c00101b6 0x199c33686070d9e 0x150419b8111175a) (w 0x10b4316857b035e 0x1a401087870b96 0x4419b806300ae 0x36c3c080230eea)))) (q (q (q (w 0x7e000801f0ef6 0x7c3c1823f000d 0x1e043ba8057099e 0x18c011801101b6) (w 0x1e00080150002 0xa2a008c00112f9 0x408140158002 0x8600080f6803f)) (q (w 0x412011c0010509 0x414340258002 0xee00082688063 0x129a01ec00110a9) (w 0x400140478002 0x136000816e8007 0x203202dc00115c9 0x44bd40618002))) (q (q (w 0x1ae000898c80cf 0xba2036c0010fa9 0x8fc42140018002 0x3041fa803480df) (w 0x84012800a806b 0x1da402680568043 0x963bd800700aa 0x1dfa017c02f036d)) (q (w 0x15140db4073800e 0x1c530805d00b2 0x10ac2a2802e80eb 0xbe003805d00b2) (w 0x2d24007838d0db1 0x8cc28a8886801f 0xb7434b405d88f6 0x209c007407785c2)))))) (q (q (q (q (q (w 0x201c3df866b0e06 0x31ec35786b30d6e 0x11ec38789d90d2e 0xa402e807700ba) (w 0x7c017400f88f6 0x943c2800f0ed6 0x15c03187710f06 0x175423d89d28053)) (q (w 0xbe3b8802505c6 0x1daa014c0650052 0x18c3c28061001e 0x161431d877100ae) (w 0xbc01286050052 0x1b6a007c77b00ca 0x94401a40258042 0x6343e58043015a))) (q (q (w 0xf4504839f0042 0x279440484c3065e 0x13fc20a85e916ee 0x1e1407980070c66) (w 0x3c09382f90be2 0x3c3c280630026 0x308c3c040138ef2 0x8444e896708e2)) (q (w 0x1efc20a842514b2 0x11a423085370d5e 0xb8c419887b05fe 0x1943b840298baa) (w 0x1ac3b58029005f 0x1e0c3bc801300e6 0x27c4b98bda8027 0x11c002818d04a2)))) (q (q (q (w 0x94262806700b6 0x10420186330fe6 0x1e14207883e800b 0x2f4c00280750022) (w 0x49c0078a1b0cce 0x15c03287710222 0x2ce2002c01300c6 0x1e0a008c197106e)) (q (w 0x11c54e4005800a 0x15c1b88781082a 0x1de400380050efe 0x1e02009c0650ee2) (w 0x15c00e877f06e2 0xa6003800f000a 0x26dc09d86c70871 0x1efc34681770f26))) (q (q (w 0x1abc359867b0f42 0x444141806f0aba 0x8fc009848f05c6 0xcc01484ef000a) (w 0xd6c00080250ed6 0x1543b4877f0b0a 0x15c007801d0f0a 0x792000c007000a)) (q (w 0x1dd403480130222 0x1da402b823f0002 0x14007801d00aa 0x1411f88208003) (w 0xbc02b80010026 0x1fe401180828003 0x3e0008786800b 0x262c3e6805f14a5))))) (q (q (q (q (w 0xdc3c240138a56 0xeb434e401d8f06 0x19fc37d81751476 0x2fa437887a108c6) (w 0x11f40888a550866 0x3340038057009a 0x300c15580030826 0x3c00e80af0f1e)) (q (w 0x15c031804d0222 0xe9c1174003800e 0x26b451d82a51692 0x1e8435b87070f3a) (w 0xc333866f0ce2 0x74031804d08fa 0x53c0038057001e 0x44423e8a348007))) (q (q (w 0x134001876b08ce 0x15c007801d00c6 0xe017877b000e 0x6200ec01f004d) (w 0x156c1014019863a 0x8c018873d0c32 0x12c3a182f3103e 0x8403880191216)) (q (w 0x13d400e818d004e 0xec03181270c5a 0xbe4001800f0b96 0xe3ba802f0f06) (w 0x65c4d680170595 0x19c432086b70e0e 0x1e145a3866d0cde 0x15c02680690efe)))) (q (q (q (w 0x18c01b877b000e 0x1e0c017800f0006 0x6611383b4802f 0x1a43c08111041d) (w 0x15c3bf80370f0a 0x21e200ec001000e 0x6ec0e688f50032 0x11c42dc85bb1166)) (q (w 0xac3108bb5070a 0xadc2b5803b0c5a 0x8400a401980ae 0xe140fd81ff0602) (w 0xbec11383b50b3a 0xec3168a670b72 0x8e15b80450ad6 0x6ec148804f0041))) (q (q (w 0x7c447a8089002a 0x284113855b1026 0x10b40bd83b50662 0x207c01184710e7a) (w 0x1adc00c82d905e6 0x199c337867b0f42 0x742b58111168e 0x49c1ad80390ef2)) (q (w 0x18b4001806300d2 0x15c01d8017001e 0x1df2001c783005e 0x1343b98777005a) (w 0x2a00ac057000e 0xdd4191831d17de 0x105c4b9800906e6 0x13341e0806d11ca)))))))) (q (q (q (q (w 0x1c02b85cb0bbe 0x14c0fd81b68013 0x1c02b805914c2 0x14645a482968017) (w 0x19ac381838d02ee 0x1acc35b80e10cf6 0x8fc18188b90d5e 0x5e02b811108fa)) (q (w 0x4447a803f0f35 0x2fa008c0570222 0xfbc20f88830792 0x661bf83450aee) (w 0x14400c800d034d 0x63c00b82d90022 0x25b43b3800909de 0xbe42c2847d0222))) (q (q (w 0x1dfc3bd8127047e 0x15c2ef800b0ed6 0x3c00a8785000e 0x263ba800300c6) (w 0x27a428d80130681 0x1cd438189b7015e 0x2094385868d0cd6 0x1acc35a86b70f42)) (q (w 0x13410286af0d62 0x1c02b80030a56 0x2411f877f12de 0x1c02b80630006) (w 0x143c240098ef6 0x242c280010f0e 0xc62002c7750006 0x216c39a801b17d6)))) (q (q (w 0x11a435886b5112e 0x1dac106896f08c2 0x1dfc041852b003e 0x1411f85850f0e) (w 0x1c02b80090006 0xa000c7750002 0x15c00080690162 0x1603180730ef6)) (q (w 0x1400780cf0ef1 0x140248056800b 0xbc000800300c6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h30 h44 h52 h58 h59 h64 h79 h92 h106 h108 h110 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u91 := (R (R (R Z4062 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2740301 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),Z2053,(R (R Z3209 u110 110) u122 122)⟩,⟨Z185,Z1319,(R u15 Z2391 15),Z3495⟩,⟨(R u106 Z503 106),(R (R (R Z1630 u16 16) u30 30) u64 64),Z2642,Z3761⟩,⟨Z817,(R u101 Z1891 101),(R Z2856 u117 117),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R u106 Z2152 106),Z3261⟩,⟨Z300,(R u92 (R u91 Z1426 91) 92),(R Z2430 u79 79),Z3563⟩,⟨(R u91 Z554 91),(R u106 Z1752 106),(R Z2695 u124 124),Z3810⟩,⟨Z903,(R u101 Z1941 101),Z2911,Z903⟩⟩,⟨⟨(R u65 Z115 65),Z1201,(R Z2219 u108 108),Z3318⟩,⟨Z402,Z1536,(R Z2485 u110 110),Z3639⟩,⟨(R Z643 u5 5),(R Z1788 u33 33),Z2792,Z3854⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1995 101),(R u121 Z2943 121),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z157,Z1230,Z2339,Z3395⟩,⟨Z460,Z1562,Z2583,Z3680⟩,⟨Z709,(R Z1840 u44 44),Z2823,Z3885⟩,⟨(R u85 Z1060 85),Z2028,(R u121 Z3137 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1131 21),Z2057,(R (R Z3233 u59 59) u64 64)⟩,⟨Z192,Z1331,(R u15 Z2398 15),Z3508⟩,⟨Z512,(R u92 Z1644 92),Z2646,Z3775⟩,⟨Z822,(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64),Z822⟩⟩,⟨⟨(R u65 Z68 65),Z1187,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3293⟩,⟨(R u15 Z318 15),(R u85 Z1475 85),(R Z2434 u79 79),Z3569⟩,⟨(R (R Z586 u16 16) u28 28),(R u106 Z1756 106),Z2753,Z3823⟩,⟨Z922,(R u37 Z1960 37),(R u57 Z2926 57),Z922⟩⟩,⟨⟨(R u65 Z127 65),Z1214,Z2276,Z3323⟩,⟨Z406,Z1542,(R u57 Z2490 57),Z3652⟩,⟨(R (R Z665 u69 69) u79 79),Z1799,Z2796,Z3873⟩,⟨Z972,(R u101 Z1999 101),(R u121 Z3037 121),Z972⟩⟩,⟨⟨Z161,(R u121 (R u91 Z1265 91) 121),Z2349,Z3433⟩,⟨Z471,(R u91 Z1580 91),(R Z2591 u122 122),Z3718⟩,⟨(R u15 Z735 15),Z1863,(R Z2832 u53 53),(R (R Z3937 u60 60) u124 124)⟩,⟨(R u21 Z1077 21),Z2034,(R u121 Z3150 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1143 21),(R u57 Z2076 57),Z3246⟩,⟨(R Z270 u5 5),(R u92 (R u91 Z1373 91) 92),(R u15 Z2402 15),Z3514⟩,⟨(R u15 Z519 15),Z1712,Z2679,Z3782⟩,⟨(R Z828 u79 79),(R u37 Z1910 37),(R (R Z2884 u52 52) u64 64),(R Z828 u79 79)⟩⟩,⟨⟨Z87,Z1191,(R (R Z2191 u44 44) u59 59),Z3300⟩,⟨Z345,(R u85 Z1488 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3615⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1765,Z2767,Z3827⟩,⟨Z928,(R u37 Z1970 37),(R u121 Z2935 121),Z928⟩⟩,⟨⟨Z141,Z1218,(R u37 Z2285 37),Z3331⟩,⟨(R u65 Z437 65),Z1546,Z2560,Z3658⟩,⟨Z678,Z1810,(R Z2803 u117 117),Z3877⟩,⟨(R Z985 u81 81),Z2016,(R u121 (R u91 Z3041 91) 121),(R Z985 u81 81)⟩⟩,⟨⟨Z174,(R u121 (R u91 Z1277 91) 121),Z2382,Z3439⟩,⟨(R Z484 u42 42),Z1588,Z2613,Z3724⟩,⟨(R u15 Z742 15),(R Z1868 u108 108),Z2840,(R (R Z4076 u60 60) u124 124)⟩,⟨(R u85 Z1104 85),Z2045,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1158 85),(R u121 (R u106 Z2100 106) 121),Z3257⟩,⟨Z293,(R u92 (R u91 Z1421 91) 92),Z2414,Z3524⟩,⟨(R u91 Z541 91),(R (R Z1734 u33 33) u42 42),Z2686,Z3787⟩,⟨Z897,(R u101 Z1934 101),Z2907,Z897⟩⟩,⟨⟨(R u1 Z99 1),Z1196,(R Z2196 u59 59),Z3310⟩,⟨(R Z378 u16 16),Z1529,Z2470,Z3619⟩,⟨Z618,Z1774,(R Z2776 u53 53),Z3831⟩,⟨(R Z933 u81 81),Z1983,(R u121 Z2939 121),(R Z933 u81 81)⟩⟩,⟨⟨Z151,Z1223,(R u101 Z2322 101),Z3341⟩,⟨(R u65 Z446 65),Z1553,(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨(R (R Z697 u16 16) u30 30),(R Z1817 u97 97),Z2812,Z3881⟩,⟨(R (R Z1014 u28 28) u52 52),Z2022,(R u57 Z3112 57),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z179,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2387,Z3458⟩,⟨Z496,Z1606,(R Z2620 u59 59),Z3756⟩,⟨(R (R u15 Z748 15) u16 16),(R u37 Z1875 37),Z2850,(R (R Z4130 u60 60) u124 124)⟩,⟨(R u85 Z1108 85),Z2049,Z3193,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1128,Z2054,(R (R Z3210 u110 110) u122 122)⟩,⟨Z186,(R u92 Z1325 92),(R u15 Z2392 15),Z3500⟩,⟨(R u106 Z504 106),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2643,Z3762⟩,⟨Z818,(R u101 Z1895 101),(R Z2858 u117 117),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3262⟩,⟨(R u15 Z305 15),(R u92 (R u91 Z1428 91) 92),(R Z2431 u79 79),Z3564⟩,⟨(R u91 Z558 91),(R u106 Z1753 106),(R Z2697 u124 124),Z3816⟩,⟨(R Z906 u17 17),(R Z1957 u110 110),(R u57 Z2923 57),(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),Z1202,(R Z2220 u108 108),Z3319⟩,⟨Z403,Z1539,(R Z2486 u108 108),Z3641⟩,⟨Z650,Z1796,Z2793,Z3861⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1996 101),(R u121 Z2944 121),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨Z158,Z1235,Z2343,Z3412⟩,⟨Z462,(R u15 Z1563 15),Z2586,Z3689⟩,⟨(R Z719 u110 110),(R (R Z1842 u44 44) u52 52),Z2824,Z3886⟩,⟨(R u85 Z1062 85),Z2029,(R u121 Z3138 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1133 21),Z2058,(R (R Z3234 u59 59) u64 64)⟩,⟨Z193,(R Z1339 u122 122),Z2399,Z3509⟩,⟨(R u15 Z513 15),(R u92 Z1645 92),Z2674,Z3776⟩,⟨Z823,(R u37 Z1907 37),(R (R Z2881 u52 52) u64 64),Z823⟩⟩,⟨⟨(R u65 Z69 65),Z1188,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3294⟩,⟨(R Z323 u5 5),(R u85 Z1478 85),Z2435,Z3570⟩,⟨(R (R Z587 u16 16) u44 44),Z1757,Z2764,Z3824⟩,⟨Z924,(R u37 Z1961 37),(R u57 Z2927 57),Z924⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R u37 Z2278 37),Z3325⟩,⟨(R u1 Z408 1),Z1543,(R u121 Z2516 121),Z3653⟩,⟨(R (R Z668 u69 69) u79 79),Z1800,Z2797,Z3874⟩,⟨(R u91 Z979 91),(R u101 Z2000 101),(R u121 (R u91 Z3038 91) 121),(R u91 Z979 91)⟩⟩,⟨⟨Z164,(R u121 Z1268 121),(R Z2350 u42 42),Z3434⟩,⟨Z473,Z1583,(R Z2592 u122 122),Z3719⟩,⟨(R u15 Z736 15),(R Z1865 u108 108),Z2837,(R (R Z3958 u60 60) u124 124)⟩,⟨(R u21 Z1080 21),Z2042,(R Z3155 u117 117),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),(R u57 Z2080 57),Z3247⟩,⟨Z284,(R u92 (R u91 Z1375 91) 92),Z2409,Z3515⟩,⟨Z521,Z1724,Z2680,Z3783⟩,⟨Z883,(R u37 Z1913 37),(R (R Z2885 u52 52) u64 64),Z883⟩⟩,⟨⟨Z88,Z1193,(R (R Z2193 u44 44) u59 59),Z3304⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1490 85),(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1770,Z2768,Z3828⟩,⟨Z929,(R u37 Z1971 37),(R u121 Z2936 121),Z929⟩⟩,⟨⟨Z146,Z1220,(R u37 Z2287 37),Z3334⟩,⟨(R u65 Z440 65),Z1547,(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨Z689,Z1811,(R Z2804 u117 117),Z3878⟩,⟨Z989,Z2017,Z3105,Z989⟩⟩,⟨⟨Z176,(R u121 Z1280 121),Z2383,Z3445⟩,⟨(R u106 Z489 106),(R u91 Z1592 91),(R (R Z2615 u52 52) u59 59),Z3742⟩,⟨(R u15 Z743 15),(R Z1869 u108 108),Z2841,Z4105⟩,⟨(R u85 Z1105 85),Z2046,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1159 85),(R u121 Z2102 121),Z3258⟩,⟨(R Z294 u69 69),(R u92 (R u91 Z1422 91) 92),Z2416,Z3525⟩,⟨(R u91 Z546 91),(R (R Z1737 u33 33) u42 42),Z2689,Z3789⟩,⟨Z898,(R u101 Z1935 101),Z2908,Z898⟩⟩,⟨⟨(R u1 Z102 1),Z1197,Z2214,(R Z3315 u124 124)⟩,⟨(R Z379 u16 16),Z1530,(R (R Z2482 u108 108) u110 110),Z3620⟩,⟨(R u15 Z619 15),Z1775,(R Z2778 u53 53),Z3832⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z2940 121),Z936⟩⟩,⟨⟨Z152,Z1224,(R Z2325 u110 110),Z3351⟩,⟨(R u65 Z447 65),(R u15 Z1556 15),Z2570,Z3666⟩,⟨Z698,Z1818,Z2813,Z3882⟩,⟨(R (R Z1015 u28 28) u52 52),Z2023,(R u57 Z3117 57),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z180,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2388,Z3460⟩,⟨(R u106 Z498 106),(R (R (R Z1627 u16 16) u28 28) u30 30),Z2624,Z3758⟩,⟨(R (R u15 Z749 15) u16 16),(R u37 Z1879 37),Z2851,(R (R Z4138 u60 60) u124 124)⟩,⟨(R u85 Z1109 85),Z2050,(R (R Z3205 u110 110) u122 122),(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1129,Z2055,Z3211⟩,⟨Z187,(R u92 Z1326 92),Z2394,Z3501⟩,⟨(R u106 Z505 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2644,Z3763⟩,⟨Z819,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z65 65),Z1180,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3263⟩,⟨(R u15 Z308 15),(R (R u92 Z1446 92) u124 124),(R Z2432 u79 79),Z3566⟩,⟨(R Z560 u79 79),Z1754,(R Z2698 u124 124),Z3820⟩,⟨(R Z908 u17 17),Z1958,(R u57 Z2924 57),(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),Z1205,(R Z2221 u108 108),Z3321⟩,⟨Z404,Z1540,(R (R Z2487 u108 108) u110 110),Z3645⟩,⟨Z651,Z1797,Z2794,Z3866⟩,⟨Z969,(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122),Z969⟩⟩,⟨⟨Z159,(R u57 Z1242 57),Z2344,Z3417⟩,⟨Z465,(R u15 Z1569 15),(R Z2588 u122 122),Z3696⟩,⟨(R Z721 u110 110),(R (R Z1843 u44 44) u52 52),(R Z2829 u53 53),Z3914⟩,⟨(R u85 Z1066 85),Z2030,(R u121 Z3143 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),Z2060,(R (R Z3236 u59 59) u64 64)⟩,⟨Z258,(R u92 (R u91 Z1369 91) 92),(R u15 Z2400 15),Z3510⟩,⟨Z516,(R u92 Z1651 92),Z2676,Z3778⟩,⟨(R Z824 u79 79),(R u37 Z1908 37),(R Z2882 u52 52),(R Z824 u79 79)⟩⟩,⟨⟨(R u65 Z70 65),Z1189,Z2170,Z3298⟩,⟨Z332,(R u85 Z1481 85),Z2437,Z3613⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u106 Z1758 106),Z2765,Z3825⟩,⟨Z925,(R u37 Z1962 37),(R u57 Z2928 57),Z925⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R u37 Z2281 37),Z3327⟩,⟨(R u1 Z411 1),Z1544,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3654⟩,⟨(R (R Z670 u69 69) u79 79),Z1801,Z2798,Z3875⟩,⟨(R u91 Z980 91),Z2009,(R u121 Z3039 121),(R u91 Z980 91)⟩⟩,⟨⟨Z172,(R u121 Z1271 121),(R Z2351 u42 42),Z3436⟩,⟨Z476,(R u91 Z1584 91),(R Z2593 u122 122),Z3721⟩,⟨(R u15 Z737 15),(R Z1866 u108 108),Z2838,(R (R Z4031 u60 60) u124 124)⟩,⟨(R u21 Z1083 21),Z2043,Z3158,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1156 85),(R u121 (R u106 Z2093 106) 121),Z3251⟩,⟨Z287,(R u91 Z1379 91),Z2411,Z3517⟩,⟨(R u15 Z525 15),Z1725,Z2683,Z3784⟩,⟨Z894,(R u37 Z1915 37),Z2887,Z894⟩⟩,⟨⟨(R u1 Z90 1),Z1194,(R (R Z2194 u44 44) u59 59),Z3305⟩,⟨Z369,(R u85 Z1493 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3617⟩,⟨(R u92 Z603 92),Z1771,Z2770,Z3829⟩,⟨(R Z930 u81 81),(R u37 Z1972 37),(R u121 Z2937 121),(R Z930 u81 81)⟩⟩,⟨⟨Z149,Z1221,(R u101 Z2316 101),Z3337⟩,⟨(R u65 Z441 65),Z1548,(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1813 u97 97),Z2806,Z3879⟩,⟨(R (R Z1011 u28 28) u52 52),Z2019,(R u57 Z3106 57),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z177,Z1288,Z2385,Z3452⟩,⟨(R u106 Z492 106),(R u91 Z1597 91),(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨(R (R u15 Z746 15) u16 16),(R Z1870 u108 108),Z2842,(R (R Z4111 u60 60) u124 124)⟩,⟨(R u85 Z1106 85),Z2047,(R (R Z3183 u30 30) u58 58),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1167 85),(R u121 Z2106 121),Z3259⟩,⟨(R Z296 u69 69),(R u92 (R u91 Z1423 91) 92),Z2420,Z3545⟩,⟨Z547,(R u106 Z1749 106),Z2692,Z3791⟩,⟨Z899,(R u101 Z1937 101),Z2909,Z899⟩⟩,⟨⟨(R u1 Z103 1),Z1199,(R Z2217 u108 108),(R Z3316 u124 124)⟩,⟨Z400,Z1532,(R (R Z2483 u108 108) u110 110),Z3632⟩,⟨(R u15 Z621 15),Z1782,Z2790,Z3835⟩,⟨Z943,(R u101 Z1986 101),(R u121 Z2941 121),Z943⟩⟩,⟨⟨Z155,Z1227,Z2332,Z3380⟩,⟨Z455,Z1557,Z2573,Z3668⟩,⟨Z700,Z1831,Z2814,Z3883⟩,⟨Z1038,Z2025,(R u57 Z3118 57),Z1038⟩⟩,⟨⟨Z182,(R (R Z1312 u28 28) u58 58),(R u15 Z2389 15),Z3462⟩,⟨(R u106 Z500 106),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2639,Z3759⟩,⟨Z814,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2852,Z4139⟩,⟨(R u85 Z1110 85),Z2051,(R Z3206 u122 122),(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1130 21),Z2056,(R (R Z3232 u59 59) u64 64)⟩,⟨Z191,(R u92 Z1328 92),(R u15 Z2395 15),Z3505⟩,⟨Z506,(R u92 Z1643 92),Z2645,Z3764⟩,⟨Z821,Z1905,Z2875,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3292⟩,⟨(R u15 Z309 15),Z1447,(R Z2433 u79 79),Z3568⟩,⟨Z565,(R u106 Z1755 106),(R Z2699 u124 124),Z3821⟩,⟨Z921,(R u37 Z1959 37),(R u57 Z2925 57),Z921⟩⟩,⟨⟨(R u65 Z118 65),Z1206,Z2222,Z3322⟩,⟨Z405,Z1541,Z2488,Z3651⟩,⟨Z654,Z1798,Z2795,Z3868⟩,⟨(R u91 Z971 91),(R u101 Z1998 101),(R u121 Z3036 121),(R u91 Z971 91)⟩⟩,⟨⟨Z160,(R u57 Z1245 57),Z2345,Z3432⟩,⟨Z470,(R u15 Z1573 15),(R Z2589 u122 122),Z3716⟩,⟨(R Z723 u110 110),(R (R Z1844 u44 44) u52 52),(R Z2830 u53 53),(R (R Z3915 u60 60) u124 124)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R u121 Z3144 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1142 21),Z2064,Z3245⟩,⟨Z262,(R u92 (R u91 Z1372 91) 92),(R u15 Z2401 15),Z3512⟩,⟨(R u15 Z517 15),Z1656,Z2677,Z3780⟩,⟨(R Z826 u79 79),(R u37 Z1909 37),(R Z2883 u64 64),(R Z826 u79 79)⟩⟩,⟨⟨(R u65 Z71 65),Z1190,Z2188,Z3299⟩,⟨Z336,(R u85 Z1482 85),(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1761 u97 97),Z2766,Z3826⟩,⟨Z927,(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z927⟩⟩,⟨⟨Z139,Z1217,(R u37 Z2284 37),Z3328⟩,⟨(R u65 Z434 65),Z1545,Z2541,Z3656⟩,⟨Z671,Z1808,(R Z2802 u117 117),Z3876⟩,⟨(R u91 Z982 91),Z2011,(R u121 (R u91 Z3040 91) 121),(R u91 Z982 91)⟩⟩,⟨⟨Z173,(R u121 (R u91 Z1274 91) 121),(R Z2354 u42 42),Z3437⟩,⟨(R Z481 u42 42),(R u91 Z1586 91),Z2594,Z3722⟩,⟨(R u15 Z740 15),Z1867,Z2839,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u85 Z1103 85),Z2044,(R (R Z3179 u58 58) u64 64),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1157 85),(R u121 (R u106 Z2096 106) 121),Z3252⟩,⟨Z288,(R u91 Z1393 91),Z2413,Z3521⟩,⟨(R u15 Z530 15),Z1728,Z2685,Z3786⟩,⟨Z896,(R u101 Z1932 101),Z2906,Z896⟩⟩,⟨⟨(R u1 Z91 1),Z1195,(R (R Z2195 u44 44) u59 59),Z3306⟩,⟨(R Z375 u16 16),Z1496,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨(R Z613 u108 108),Z1773,Z2771,Z3830⟩,⟨(R Z932 u81 81),(R u37 Z1974 37),(R u121 Z2938 121),(R Z932 u81 81)⟩⟩,⟨⟨Z150,Z1222,(R u101 Z2317 101),Z3339⟩,⟨(R u65 Z443 65),Z1550,(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨(R (R Z695 u16 16) u30 30),(R Z1814 u97 97),Z2811,Z3880⟩,⟨(R (R Z1013 u28 28) u52 52),Z2020,(R u57 Z3111 57),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z178,Z1296,(R u15 Z2386 15),Z3456⟩,⟨(R u106 Z495 106),(R Z1603 u79 79),(R (R Z2618 u52 52) u59 59),Z3749⟩,⟨(R (R u15 Z747 15) u16 16),(R u37 Z1873 37),Z2849,Z4124⟩,⟨(R u85 Z1107 85),Z2048,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1168 85),(R u121 Z2109 121),Z3260⟩,⟨(R Z298 u69 69),(R u92 (R u91 Z1425 91) 92),Z2425,Z3546⟩,⟨(R u91 Z548 91),Z1750,(R Z2694 u124 124),Z3792⟩,⟨Z901,(R u101 Z1938 101),Z2910,Z901⟩⟩,⟨⟨(R u1 Z104 1),Z1200,(R Z2218 u108 108),Z3317⟩,⟨Z401,Z1533,(R (R Z2484 u108 108) u110 110),Z3635⟩,⟨(R u15 Z622 15),Z1785,Z2791,Z3840⟩,⟨Z946,(R u101 Z1987 101),(R u121 Z2942 121),Z946⟩⟩,⟨⟨Z156,Z1228,Z2333,Z3384⟩,⟨Z459,(R u15 Z1561 15),Z2580,Z3670⟩,⟨Z705,(R (R Z1839 u44 44) u52 52),Z2815,Z3884⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2026,(R u121 Z3132 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z183,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2390,Z3467⟩,⟨(R u106 Z501 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2641,Z3760⟩,⟨Z816,(R u101 Z1889 101),(R Z2855 u117 117),(R (R Z4145 u60 60) u124 124)⟩,⟨(R u85 Z1111 85),Z2052,(R (R Z3207 u110 110) u122 122),(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
