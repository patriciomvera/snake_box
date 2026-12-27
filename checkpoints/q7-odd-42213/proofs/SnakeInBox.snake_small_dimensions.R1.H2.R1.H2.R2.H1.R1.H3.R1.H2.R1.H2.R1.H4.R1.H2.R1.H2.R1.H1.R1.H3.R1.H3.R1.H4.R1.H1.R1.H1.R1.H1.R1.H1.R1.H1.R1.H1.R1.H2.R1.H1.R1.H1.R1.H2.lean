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
private def s2743075 : Store4 := (node (node (node (node (node (lf 155655) (lf 12685107355) (lf 127008828350631) (lf 3514795)) (node (lf 7674638256168252850316) (lf 127008023060679) (lf 140203773452463) (lf 131951596797976)) (node (lf 1288081174635429902) (lf 62127843434569) (lf 208915598770268) (lf 138553766936676)) (node (lf 1433647) (lf 68725987057693) (lf 3490077) (lf 1433647))) (node (node (lf 13221666949) (lf 1564735) (lf 132506789388489) (lf 3211631)) (node (lf 10182836931262867980292) (lf 110514274869385) (lf 141303419363537) (lf 125355600674856)) (node (lf 55528894341157) (lf 123709085556937) (lf 141304358887647) (lf 55528894341157)) (node (lf 35737416622097) (lf 69825364418639) (lf 3178801) (lf 35737416622097))) (node (node (lf 13356032135) (lf 21475369008) (lf 13429734148748914294828) (lf 3375485)) (node (lf 47830433718279) (lf 7315529805) (lf 2023635) (lf 1867876)) (node (lf 127005338427527) (lf 1728659) (lf 141304358904033) (lf 127005338427527)) (node (lf 132503030849681) (lf 1585320401457348688) (lf 3227973) (lf 132503030849681))) (node (node (lf 92918464454789) (lf 125907571875973) (lf 69826572574823) (lf 105562780467216)) (node (lf 6107144219) (lf 5302181903) (lf 8523849851) (lf 126457259802696)) (node (lf 163831125229612) (lf 999917328870719638) (lf 3252619) (lf 163831125229612)) (node (lf 169328347742228) (lf 59930162274341) (lf 3359055) (lf 169328347742228)))) (node (node (node (lf 1204359) (lf 103916399665309) (lf 8781695141208057757862) (lf 3424613)) (node (lf 10134659219) (lf 127008023044231) (lf 1974385) (lf 109961632350236)) (node (lf 123705863938193) (lf 62128917192781) (lf 140754468946108) (lf 139653412798566)) (node (lf 4228243495) (lf 1826911) (lf 3309863) (lf 4228243495))) (node (node (lf 2617319431) (lf 69823350956079) (lf 16175145161) (lf 3375473)) (node (lf 10537345173) (lf 1044945627757707400) (lf 9445818464107209818288) (lf 139649252048936)) (node (lf 125906229436549) (lf 123709085556881) (lf 9445881521099734106302) (lf 125906229436549)) (node (lf 62125695672361) (lf 140202833862875) (lf 3473717) (lf 62125695672361))) (node (node (lf 40133852209159) (lf 17248559281) (lf 132507057823917) (lf 3473789)) (node (lf 117657945956486) (lf 14027432133) (lf 1859763) (lf 2080894)) (node (lf 26940786663461) (lf 1720516) (lf 17249050817) (lf 26940786663461)) (node (lf 132504104607889) (lf 193520556802128) (lf 3375433) (lf 132504104607889))) (node (node (lf 1155085) (lf 1630279) (lf 69826572574767) (lf 126453501706256)) (node (lf 1286173) (lf 14027448519) (lf 8523833403) (lf 123159664394326)) (node (lf 12483674284) (lf 1794139) (lf 3350935) (lf 12483674284)) (node (lf 12685058197) (lf 1603340847750348836) (lf 3424599) (lf 12685058197)))) (node (node (node (lf 4630585349) (lf 139101174472861) (lf 128108608659657) (lf 3359079)) (node (lf 1220629) (lf 1646665) (lf 62129722499121) (lf 131951865233436)) (node (lf 864779649611399312) (lf 62128917192721) (lf 69826438225983) (lf 864779649611399312)) (node (lf 12819243183) (lf 53332690001999) (lf 3457321) (lf 12819243183))) (node (node (lf 4764917767) (lf 140200686117039) (lf 1941613) (lf 3482023)) (node (lf 12147990677) (lf 181425459019852) (lf 1007699) (lf 123157382692916)) (node (lf 1368103) (lf 132505178546321) (lf 9408965512754617893054) (lf 1368103)) (node (lf 62126769446953) (lf 140202699612375) (lf 3375425) (lf 62126769446953))) (node (node (lf 22541666230281) (lf 55530236715013) (lf 139104127590605) (lf 3383707)) (node (lf 153933305790484) (lf 15906480269) (lf 2023655) (lf 125357211287616)) (node (lf 1333091880732508168) (lf 1605780) (lf 17248952545) (lf 1333091880732508168)) (node (lf 3557187603) (lf 140752589668512) (lf 3490121) (lf 3557187603))) (node (node (lf 112710479126669) (lf 47833655336967) (lf 13503584177088541343790) (lf 92369177608216)) (node (lf 88521223397525) (lf 14966972615) (lf 17114816731) (lf 139652339056726)) (node (lf 11068532859376786243596) (lf 6376087635) (lf 3383707) (lf 11068532859376786243596)) (node (lf 1482921) (lf 1062977070778040484) (lf 3178845) (lf 1482921)))) (node (node (node (lf 10000343173) (lf 139100905906333) (lf 15638257865) (lf 3539303)) (node (lf 15944596496389) (lf 1477220814650114056) (lf 1657386792661942320) (lf 105564391079976)) (node (lf 55528357437477) (lf 114912858284177) (lf 1720444884026638398) (lf 55528357437477)) (node (lf 16040583343) (lf 6510338127) (lf 3244331) (lf 16040583343))) (node (node (lf 13355786375) (lf 175926223028272) (lf 68727060930637) (lf 3252619)) (node (lf 1677910035) (lf 14631420108) (lf 679987) (lf 1572928)) (node (lf 1324114368627269638) (lf 6107619411) (lf 141304359002305) (lf 1324114368627269638)) (node (lf 91882494649641645491191824) (lf 1144037465621479630) (lf 3506497) (lf 91882494649641645491191824))) (node (node (lf 92918464454791) (lf 125907840344261) (lf 1080994217999302828) (lf 3506559)) (node (lf 10805780631) (lf 6376005711) (lf 16577781975) (lf 139650862661696)) (node (lf 11342766217) (lf 1540282755446358038) (lf 3162371) (lf 11342766217)) (node (lf 29140480991253) (lf 6913040483) (lf 3244363) (lf 29140480991253))) (node (node (lf 44533509398537) (lf 12027736546106405347334) (lf 140203907735759) (lf 109961363914776)) (node (lf 846763051944411276) (lf 16040714383) (lf 2072701) (lf 138553498501216)) (node (lf 11611185293) (lf 68725987057755) (lf 3424537) (lf 11611185293)) (node (lf 1384601) (lf 1612349146651181126) (lf 3408225) (lf 1384601))))) (node (node (node (node (lf 141838207991812) (lf 12550824091) (lf 131407143297191) (lf 3539297)) (node (lf 7674638256168252850312) (lf 118210990497927) (lf 1080995317645164718) (lf 138548666662936)) (node (lf 88521223381137) (lf 62128917192783) (lf 141304224768237) (lf 139653278580836)) (node (lf 3288719399) (lf 12839492374438441861196) (lf 3359007) (lf 3288719399))) (node (node (lf 13221798021) (lf 4362592315) (lf 132506789388457) (lf 3244399)) (node (lf 10268876947) (lf 128106595131529) (lf 132507057856689) (lf 126455112319016)) (node (lf 55528894275589) (lf 132505178579145) (lf 141304358887615) (lf 55528894275589)) (node (lf 62126769446959) (lf 8523604055) (lf 3375413) (lf 62126769446959))) (node (node (lf 7305658333200028598407) (lf 12953575585) (lf 13429788193594314162220) (lf 3391869)) (node (lf 118207768879239) (lf 6241755205) (lf 2056419) (lf 1884262)) (node (lf 95668787273862) (lf 14698602707) (lf 141304358904001) (lf 95668787273862)) (node (lf 132504104607917) (lf 193520556818524) (lf 3342661) (lf 132504104607917))) (node (node (lf 110510650499205) (lf 15369609413) (lf 62129856897103) (lf 109960827043856)) (node (lf 120407060603027) (lf 7449862223) (lf 8389615707) (lf 131954818023496)) (node (lf 1433773) (lf 1108007568553951382) (lf 3260675) (lf 1433773)) (node (lf 12685058227) (lf 1603340847750594628) (lf 3178833) (lf 12685058227)))) (node (node (node (lf 9798992004) (lf 139100906021045) (lf 9076843046387410583718) (lf 3457381)) (node (lf 10403094675) (lf 963883583378350214) (lf 62129856946257) (lf 117658213859356)) (node (lf 123708011454621) (lf 62128917192777) (lf 139105000063164) (lf 138554572243056)) (node (lf 7449468967) (lf 53332690034775) (lf 3375401) (lf 7449468967))) (node (node (lf 4764803079) (lf 8523358271) (lf 16175145129) (lf 3408241)) (node (lf 10268876933) (lf 1044949476249747592) (lf 9445818464106941382832) (lf 1474612)) (node (lf 810742502202318980) (lf 132505178579089) (lf 9445881521099733975230) (lf 810742502202318980)) (node (lf 35737416605713) (lf 123710025162959) (lf 3506485) (lf 35737416605713))) (node (node (lf 13745036271621) (lf 17248559265) (lf 139104396091597) (lf 3506557)) (node (lf 1253401) (lf 15906513101) (lf 1728691) (lf 109964048269376)) (node (lf 22542605918217) (lf 1720468) (lf 141304224686305) (lf 22542605918217)) (node (lf 7084346957107568115856) (lf 123710025113761) (lf 3408201) (lf 7084346957107568115856))) (node (node (lf 24740957921293) (lf 47834058006599) (lf 69826438291535) (lf 131951059927056)) (node (lf 51129237069845) (lf 14966989007) (lf 17114833147) (lf 126458199326806)) (node (lf 3288703013) (lf 6376104027) (lf 3416479) (lf 3288703013)) (node (lf 12148056213) (lf 130307766132933) (lf 3473751) (lf 12148056213)))) (node (node (node (lf 2483200005) (lf 103915996946589) (lf 128108608659625) (lf 3408231)) (node (lf 15944596496403) (lf 44535120453701) (lf 1657386792662171728) (lf 139648446742556)) (node (lf 1008911880453062808) (lf 101553901283135817486237712) (lf 1720444884832075870) (lf 1008911880453062808)) (node (lf 12819226791) (lf 69825498701911) (lf 3506473) (lf 12819226791))) (node (node (lf 4765048839) (lf 105565935583406) (lf 68727060930661) (lf 3539313)) (node (lf 12147925125) (lf 1695949) (lf 1007667) (lf 126455917625396)) (node (lf 56628003282983) (lf 132506252353681) (lf 17249067261) (lf 56628003282983)) (node (lf 62125695639569) (lf 140202699579599) (lf 3408193) (lf 62125695639569))) (node (node (lf 40133852274697) (lf 1459208065542299652) (lf 139104127590573) (lf 3408255)) (node (lf 1261021641035644936) (lf 1062963875027648652) (lf 2023639) (lf 126456722931776)) (node (lf 1333091880732491784) (lf 1761367) (lf 17248952513) (lf 1333091880732491784)) (node (lf 12550824083) (lf 1153045214564843680) (lf 3539273) (lf 12550824083))) (node (node (lf 918828892453707908) (lf 56629748359175) (lf 140203907735783) (lf 98966247473176)) (node (lf 88521223348365) (lf 16040714439) (lf 17114816699) (lf 125359358771296)) (node (lf 12685025453) (lf 14967070931) (lf 3277077) (lf 12685025453)) (node (lf 1482905) (lf 1044961022799544484) (lf 3277149) (lf 1482905)))) (node (node (node (lf 13221568645) (lf 7084401006900703232156) (lf 15638257833) (lf 3178861)) (node (lf 29139004497941) (lf 1477224663142154248) (lf 1657386792527724592) (lf 109962437656616)) (node (lf 29139809902597) (lf 132506252353743) (lf 141304358985967) (lf 29139809902597)) (node (lf 1450033) (lf 8523620447) (lf 3309867) (lf 1450033))) (node (node (lf 13355835527) (lf 21475369022) (lf 68727060930605) (lf 3449251)) (node (lf 47830433718291) (lf 1679437) (lf 1666398938913718322) (lf 1638472)) (node (lf 96218610196615) (lf 5839151123) (lf 17249067249) (lf 96218610196615)) (node (lf 97318524493969) (lf 1144036915530088654) (lf 3522881) (lf 97318524493969))) (node (node (lf 110510650499207) (lf 112713432342661) (lf 1135039063399170220) (lf 3539327)) (node (lf 10805780629) (lf 7449747535) (lf 2105577) (lf 117661166649416)) (node (lf 11879653541) (lf 1540278906820018198) (lf 3187075) (lf 11879653541)) (node (lf 169328347856932) (lf 15504023779) (lf 3260747) (lf 169328347856932))) (node (node (lf 6493974569610265067656) (lf 118211393167559) (lf 140203907735727) (lf 123155503644696)) (node (lf 846764701413179532) (lf 8781650092566125265038) (lf 1711436586065690716) (lf 139653010145376)) (node (lf 15906218149) (lf 53332555816989) (lf 3473689) (lf 15906218149)) (node (lf 105565197238424) (lf 1612349146651181094) (lf 3440993) (lf 105565197238424))))) (node (node (node (node (lf 1106053) (lf 16845856923) (lf 9076870068535266394310) (lf 3375461)) (node (lf 7674638256168252833928) (lf 127007083520135) (lf 1144046262788145326) (lf 139648178307096)) (node (lf 123705863938201) (lf 53331750395977) (lf 140754468946156) (lf 131956831289446)) (node (lf 4228259887) (lf 12839366271999406604316) (lf 3211559) (lf 4228259887))) (node (node (lf 1105927) (lf 69823350956091) (lf 15638241481) (lf 3285391)) (node (lf 10537312403) (lf 1044949476249747652) (lf 9445818464107210014896) (lf 131952670539816)) (node (lf 125905692598437) (lf 114912724066449) (lf 140204578824415) (lf 125905692598437)) (node (lf 35737416605737) (lf 8523604047) (lf 3391797) (lf 35737416605737))) (node (node (lf 1122313) (lf 12953559201) (lf 139104396091621) (lf 3416479)) (node (lf 83573018345606) (lf 7315497029) (lf 2056403) (lf 1966192)) (node (lf 126455515512999) (lf 14430134419) (lf 17249050865) (lf 126455515512999)) (node (lf 132503030833297) (lf 1585320401457348688) (lf 3227975) (lf 132503030833297))) (node (node (lf 110512261111941) (lf 15369543813) (lf 62129856897071) (lf 117657408552976)) (node (lf 102265051635858) (lf 7449731087) (lf 8389615675) (lf 138551887888456)) (node (lf 1532077) (lf 1108003719927611542) (lf 3293443) (lf 1532077)) (node (lf 12148170901) (lf 1603340847750594596) (lf 3359063) (lf 12148170901)))) (node (node (node (lf 1089541) (lf 139100906021021) (lf 9076870068535266164902) (lf 3506533)) (node (lf 12013707411) (lf 1035941177416278150) (lf 62129856946225) (lf 125354795368476)) (node (lf 123705863905425) (lf 53331750363153) (lf 140754468831420) (lf 139654083887216)) (node (lf 7449600047) (lf 69825498701915) (lf 3408169) (lf 7449600047))) (node (node (lf 1543626759) (lf 8523341883) (lf 15638012073) (lf 3441009)) (node (lf 12147957909) (lf 1044949476249731208) (lf 9445818463007429755056) (lf 105565196386356)) (node (lf 1026915284316102788) (lf 132506252353737) (lf 9445881521099197104318) (lf 1026915284316102788)) (node (lf 62126769446957) (lf 140202833862871) (lf 3522869) (lf 62126769446957))) (node (node (lf 22541666164741) (lf 1613893) (lf 139104396091565) (lf 3539325)) (node (lf 13745439023113) (lf 15906480325) (lf 1126035161941164210) (lf 117660629778496)) (node (lf 1333091880732508196) (lf 14094467220) (lf 141304224686273) (lf 1333091880732508196)) (node (lf 1466419) (lf 140752589668560) (lf 3424585) (lf 1466419))) (node (node (lf 86321394720901) (lf 56630151028807) (lf 69826438291503) (lf 139647641436176)) (node (lf 1279072873654468628) (lf 16040730831) (lf 16980599003) (lf 131955757547606)) (node (lf 7315267629) (lf 6241869907) (lf 3514795) (lf 7315267629)) (node (lf 846776247694688404) (lf 130307497435301) (lf 3490135) (lf 846776247694688404)))) (node (node (node (lf 4630683653) (lf 139100905971885) (lf 16175145191) (lf 3424615)) (node (lf 29138736029715) (lf 1477224663142154308) (lf 1657386792662171696) (lf 98967321215016)) (node (lf 1351717) (lf 123709085573321) (lf 1720444884832075838) (lf 1351717)) (node (lf 11745419407) (lf 6510338135) (lf 3522857) (lf 11745419407))) (node (node (lf 10134560903) (lf 1581121) (lf 62129722662989) (lf 3359091)) (node (lf 6641530511650192507012) (lf 1794253) (lf 811091) (lf 131953475846196)) (node (lf 56627600613383) (lf 8855378520966094717072) (lf 141304359002353) (lf 56627600613383)) (node (lf 62126769446929) (lf 9371954918371161194702) (lf 3440961) (lf 62126769446929))) (node (node (lf 40134926016521) (lf 1459221259950268420) (lf 130307497500845) (lf 3441023)) (node (lf 153933305790472) (lf 1695823) (lf 17114783975) (lf 131954281152576)) (node (lf 11342766245) (lf 52232641372183) (lf 17248821441) (lf 11342766245)) (node (lf 102266662445202) (lf 140752589553824) (lf 3162443) (lf 102266662445202))) (node (node (lf 96216999387271) (lf 56630687948871) (lf 132507192058063) (lf 1245208)) (node (lf 103914654638229) (lf 16040845519) (lf 16846119099) (lf 126458870415456)) (node (lf 15906250925) (lf 16846151899) (lf 3375385) (lf 15906250925)) (node (lf 1581225) (lf 1892455) (lf 3318163) (lf 1581225)))) (node (node (node (lf 13221601413) (lf 9298023808194401697964) (lf 128108608430249) (lf 3309933)) (node (lf 29138736029701) (lf 1477224663142137864) (lf 141303419363565) (lf 117659019165736)) (node (lf 55528894308389) (lf 123709085573265) (lf 141304358985951) (lf 55528894308389)) (node (lf 35737416622121) (lf 69825364451415) (lf 3326251) (lf 35737416622121))) (node (node (lf 11208417415) (lf 175926223028272) (lf 68726792429645) (lf 3187075)) (node (lf 1677910023) (lf 5436448837) (lf 2056439) (lf 1753174)) (node (lf 127005338443943) (lf 1761491) (lf 17249067233) (lf 127005338443943)) (node (lf 132503030849705) (lf 1843297) (lf 3547567) (lf 132503030849705))) (node (node (lf 110512261111943) (lf 15369576645) (lf 1135037413527748780) (lf 83572547584016)) (node (lf 1946378259) (lf 6375989319) (lf 17181884648) (lf 123158724870216)) (node (lf 11342749833) (lf 1540282755446259734) (lf 3195139) (lf 11342749833)) (node (lf 169328347856916) (lf 15436906723) (lf 3293515) (lf 169328347856916))) (node (node (lf 7674566190327676371080) (lf 127007486189767) (lf 132507191861423) (lf 125354526933016)) (node (lf 6375858203) (lf 1712209) (lf 208915598884972) (lf 126459138850916)) (node (lf 15906349229) (lf 68725987057741) (lf 3490073) (lf 15906349229)) (node (lf 11585104751532957909018) (lf 1612345298024710182) (lf 3473761) (lf 11585104751532957909018))))) (node (node (node (node (lf 1204357) (lf 139101174472891) (lf 9076870068535266394278) (lf 3391845)) (node (lf 1543675923) (lf 127008023109831) (lf 1144045712428351662) (lf 1277980)) (node (lf 106113677893777) (lf 62127843418185) (lf 1153060609606910140) (lf 138553901154406)) (node (lf 7449485359) (lf 12839492372788972978204) (lf 3227943) (lf 7449485359))) (node (node (lf 1543577607) (lf 4362592303) (lf 15638241449) (lf 3342703)) (node (lf 12147925139) (lf 936859236700815496) (lf 8892402629997261095088) (lf 138549740404776)) (node (lf 125905424130181) (lf 132506252353741) (lf 9445881521099734106334) (lf 125905424130181)) (node (lf 26941055115281) (lf 123710025195735) (lf 3424565) (lf 26941055115281))) (node (node (lf 22541666164743) (lf 12953460897) (lf 132507057823949) (lf 3441021)) (node (lf 117657945956498) (lf 7315628109) (lf 1859795) (lf 2064508)) (node (lf 1384489) (lf 14698569875) (lf 17249050849) (lf 1384489)) (node (lf 132503030800529) (lf 193520556818512) (lf 3293511) (lf 132503030800529))) (node (node (lf 110512261177481) (lf 1026932878649892996) (lf 69826572574799) (lf 125353990062096)) (node (lf 119859250946194) (lf 100949364644900102929432590) (lf 8523833435) (lf 139651399532616)) (node (lf 1532079) (lf 1108007568553853078) (lf 3326211) (lf 1532079)) (node (lf 12685058213) (lf 1603336999258325028) (lf 3408215) (lf 12685058213)))) (node (node (node (lf 1409359877) (lf 139101174472877) (lf 15638257893) (lf 3539301)) (node (lf 14161191059) (lf 1035945575865442438) (lf 62129856716849) (lf 126454307012636)) (node (lf 123708011454609) (lf 62127843385361) (lf 2089087) (lf 139654889193596)) (node (lf 11879702695) (lf 6510338139) (lf 3424553) (lf 11879702695))) (node (node (lf 2617434119) (lf 140200686117051) (lf 8855486620552901755048) (lf 3457393)) (node (lf 10537312389) (lf 745549) (lf 1007715) (lf 109963242962996)) (node (lf 1026919682631049348) (lf 123709085524113) (lf 9445881518900173848766) (lf 1026919682631049348)) (node (lf 35737416572945) (lf 140202833862863) (lf 3391803) (lf 35737416572945))) (node (node (lf 40133852209157) (lf 55530505183301) (lf 132507057627309) (lf 3359103)) (node (lf 1261021641035644936) (lf 13758931085) (lf 2089207) (lf 123158187999296)) (node (lf 1333088032240467976) (lf 14094467220) (lf 141304224555201) (lf 1333088032240467976)) (node (lf 3959857203) (lf 123709957996704) (lf 3457353) (lf 3959857203))) (node (node (lf 95118293082253) (lf 56630687899719) (lf 13503521126143398363182) (lf 85772107743256)) (node (lf 1279072873654419468) (lf 14027448463) (lf 16980598971) (lf 138552827412566)) (node (lf 7315234853) (lf 6241869851) (lf 3547567) (lf 7315234853)) (node (lf 1581237) (lf 1062977070778040516) (lf 3539287) (lf 1581237)))) (node (node (node (lf 4630814725) (lf 139100905971869) (lf 132506789404873) (lf 3457383)) (node (lf 29139004465171) (lf 12101424440460528091144) (lf 13577312605488510795824) (lf 1376296)) (node (lf 29140078370853) (lf 132505178595529) (lf 1720444884831944766) (lf 29140078370853)) (node (lf 16040452263) (lf 69825498701903) (lf 3162411) (lf 16040452263))) (node (node (lf 11208302727) (lf 175926223028272) (lf 62129722662957) (lf 3391859)) (node (lf 1237015) (lf 1794255) (lf 811059) (lf 139650057355316)) (node (lf 1324083581899038726) (lf 1728595) (lf 141304359002337) (lf 1324083581899038726)) (node (lf 91882494582086001678942224) (lf 1008928926708973774) (lf 3473729) (lf 91882494582086001678942224))) (node (node (lf 40134926082057) (lf 13758963909) (lf 139104127393965) (lf 3473791)) (node (lf 153933305774088) (lf 5436465223) (lf 17114783959) (lf 138551351017536)) (node (lf 11879653543) (lf 1540282755446358086) (lf 9482770506746634698944) (lf 11879653543)) (node (lf 1482805) (lf 1859683) (lf 3195211) (lf 1482805))) (node (node (lf 113261375774854) (lf 56630687883271) (lf 132507192058031) (lf 105563317338136)) (node (lf 720662262378037388) (lf 14966972559) (lf 1144052860663316666) (lf 131956428636256)) (node (lf 12684992677) (lf 1126021967331868826) (lf 3408153) (lf 12684992677)) (node (lf 1581209) (lf 61029808136231) (lf 3375457) (lf 1581209)))) (node (node (node (lf 11074183301) (lf 9298023808194401632412) (lf 16175145189) (lf 3342701)) (node (lf 29139004465157) (lf 128106595147973) (lf 132507192074417) (lf 123156577386536)) (node (lf 55528088969221) (lf 132505178595473) (lf 141304358953199) (lf 55528088969221)) (node (lf 62125695688745) (lf 8523604059) (lf 3391789) (lf 62125695688745))) (node (node (lf 13355901063) (lf 175926223028272) (lf 68726792429613) (lf 3219847)) (node (lf 5838675991) (lf 6241787981) (lf 2023651) (lf 1835104)) (node (lf 127004935774343) (lf 1794259) (lf 17249067201) (lf 127004935774343)) (node (lf 132504104607919) (lf 53332690051153) (lf 3178821) (lf 132504104607919))) (node (node (lf 84122371432581) (lf 13490495621) (lf 1957999) (lf 1179664)) (node (lf 3959660571) (lf 7449731143) (lf 2056315) (lf 125357748158536)) (node (lf 8560081976655523119240) (lf 1108007568553951430) (lf 3227907) (lf 8560081976655523119240)) (node (lf 1387137825643986964) (lf 1876069) (lf 3342667) (lf 1387137825643986964))) (node (node (lf 7674638247921714299016) (lf 113812943986823) (lf 140203773452495) (lf 126454038577176)) (node (lf 1288081174635429910) (lf 53331750412361) (lf 208915598884956) (lf 131956697071716)) (node (lf 15906218125) (lf 53332555702301) (lf 3522841) (lf 15906218125)) (node (lf 12819341499) (lf 128108608413863) (lf 3490145) (lf 12819341499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd5a388c26f06ad 0x17ea389c2750722 0x145a38ac5790c76 0x8c40b4471789c2) (w 0x12c428b422f845e 0x181e32286068e33 0x17941ae471b8c56 0x35438ec5750ae2)) (q (w 0xd72390c3950e3f 0xecc1af4723872a 0x19442f2472589ae 0x190a394c5c90e4f) (w 0x1cb62fc872b8c8a 0x10f41be83c309f6 0x3e616780f88e5f 0x149a398c4610a29))) (q (q (w 0x99a399c4c1098a 0xd241a584450042 0x1cd619f84ed0a0a 0x396078808b01c9) (w 0x3c61ac87270ae9 0x2a39bc4b906b1 0xd2c0108739814a 0x13141a5473b8692)) (q (w 0x141239fc5050e7b 0x1944327474189d6 0xd9a3a2c6410e87 0x9ec1b0c3610982) (w 0x97c1a643678756 0x18aa3a4c0b30e8f 0x124c27d874b8e56 0x12e404d81dc8e9b)))) (q (q (q (w 0x1c8e05f87228e9f 0x1b3a3a8c5330e81 0x1b5a3a9c5490a8e 0x1d563a986f90aaa) (w 0xfe23abc4bd0a09 0x14e4284475987b2 0x19142d9475b89d6 0x14fc29986d68ebb)) (q (w 0x1c3c2a486d88ebf 0x18fc2eb47618ebe 0x1d9627585088ec7 0x193c3b3c6510bed) (w 0x12ea3b5c3c70ed3 0x137231ac5710c6a 0x18ec2d3476d8a66 0x185c31885ea8b4f))) (q (q (w 0x1a6421386d08edf 0x1d9e3b385e48ee3 0x18042ff477386ae 0xf1c3bbc5b90eeb) (w 0x16923bdc23d0ef3 0x1dd41e2477d8eba 0x12c4289477f8cb2 0xd223c1c3570f03)) (q (w 0x13ac283478584ae 0x1e2632885b08f0f 0x19023c5c5370ec9 0x95c1a8478d8ca2) (w 0x1e4619683d48f1f 0x14323c9c6510c51 0x15b42c04795888a 0x1e662fb83c68f2f))))) (q (q (q (q (w 0xac42cd85f50bb9 0x29c005479b82c2 0xb8417287828f3b 0xb96141800a85c3) (w 0x16760b085690b39 0xf9a3c1c33d0695 0x85c284479f896e 0x1e8e110823e8f43)) (q (w 0xaa615482c90555 0xd423d2c6450b49 0x1ea612b87a7814a 0x8fc3c4c7890c9d) (w 0x1eb63be82408f57 0x145a3d7c6510c21 0x166c0b047b189ce 0x1ece0fc869e8b37))) (q (q (w 0xdda3c9c7930c9d 0x1cc2071c34701c6 0xe0407743478f12 0x1ed60bd84a481df) (w 0x7742d3c5a70c8d 0x1ede04d838109fe 0x13fa3dcc63b0c8d 0x1ef60f087bb8b4e)) (q (w 0x7823cec0b30f39 0x1eb608e81b10f5a 0x1efe270838109fd 0xae23e0c01f06a1) (w 0x1f0e1a5833f0f1e 0x2bc1a847c58f3a 0xd0415c800b04ae 0x2a3e3c73b067e)))) (q (q (q (w 0x1f0c3e4c0ab0146 0x1f2e19e83628f87 0x13da3e4c7c90695 0x13de0b383750a3a) (w 0x1aaa28ec33d0f91 0x1f3633a87c983e6 0x190a3e7c5b10475 0x1f4611d875d8eba)) (q (w 0x1f4e2d286450b19 0x1f562c7863b0b69 0x9f43e147d78482 0x9741f947c38082) (w 0x1f6e19f82b88fb3 0x1eee1c087bb03b5 0x18823eec0890015 0x8a423782b10ec6))) (q (q (w 0x1f7e19e873a8ec7 0x17a23f0c0410516 0xd5c32a85e98c76 0x1f960eb87cc8fc7) (w 0x17323f3c22b047d 0x1fa62fd85cd8c76 0x1fb61e387eb8536 0x19723f7c4eb0a4d)) (q (w 0x18e42af47f180aa 0x116a3f9c0030b32 0x1fd61f783f302f6 0x163a3fbc21502d1) (w 0x82c3fb458f8c76 0x15ac32184fe8fef 0x1fee39684fe8ff3 0x12bc1f247fd8792)))))) (q (q (q (q (q (w 0x20061c983568fff 0x866106821902d1 0x159a401c11d07cd 0x17e41e145678ad2) (w 0x17b630085ec8ad3 0x1332402c11d0299 0x138427f480789da 0x202e39683c89013)) (q (w 0x1dde1e187770475 0x1b123b9c7730785 0x13fa406c6c10866 0x1df411d480f8fa2) (w 0xf22408c1dd0efb 0x1fec1e148138616 0x205626884dc8ff7 0x55c0a1481787fe))) (q (q (w 0x13cc0b44157831e 0x206e3ae84fc9033 0x1794391481d8482 0x1724410c571103f) (w 0x208e18580570536 0x10ec27e482584d2 0x1c8605f8720904f 0x164c2e8c6010ba1)) (q (w 0xc2c0a8829b1053 0x15bc2bf482b8362 0x20b6219881c8aff 0xc441e3482f8362) (w 0x15842af80029063 0x15862bb80d68abf 0x129425582cb08b9 0x20d602b882a9067)))) (q (q (q (w 0xa6241bc05101a9 0x1674313483980ae 0xbf421884a69077 0x20fe05b80d0907b) (w 0x5a22cac56f0b29 0xc2c14d413d827a 0x16b2421c0571083 0x1fcc0b0456f8ade)) (q (w 0x1fce3f483c88b5b 0x582422c30b0529 0x12bc1f145998b32 0x17662ec82b0908f) (w 0x826109820902d1 0x18ba109c75d0a01 0x21262fe862f8c62 0x1fce18587f31081))) (q (q (w 0x1c0a425c7e90529 0x1c2a426c7010a66 0x1c32427c5330a76 0x213e427870f0a8a) (w 0x21462d286450aed 0x2012429c6070b95 0x18c42e748558362 0x35c42bc57b0b9f)) (q (w 0x1ae441a869690b3 0x15c42c884090b7 0x216622983f09083 0xa42ec4b30a2d) (w 0x9022acc55b0ab2 0x18c42c8455b8b66 0x15a2430c57b10bf 0x15e22b4c56b0712))))) (q (q (q (q (w 0x218e2da85798c76 0x13ac294486581a2 0x21a6259851290cf 0x63423782251075) (w 0x77a41dc5130a2e 0x35a435c0d710a2 0x21be04e886d809e 0x1b6a438c0910695)) (q (w 0x1b34376869d106a 0xc2c42583c6906b 0x21ce3c282b89097 0x21d63ed84cd09da) (w 0x17e4120848f078d 0x144c2d2856b0b66 0x193c40084b10e9e 0x95c156464f8bca))) (q (q (w 0xf1c0e682fd10ea 0x15c42d185f703ba 0x1aac362809b0c9e 0x1af413486b90d0e) (w 0x1344140827d0f8e 0x151420083ff0082 0x8ea327c5490736 0x15b42dc88758456)) (q (w 0x1b1418583c70bfe 0x1ae42a2839b0d76 0x7ec0ac864f0a92 0x17fe33a88170a92) (w 0x193e2b585a503b9 0x17fc43bc5330d91 0x9f43e245ff902e 0x1e0c14547c58082)))) (q (q (q (w 0x1aec41286c490f3 0x4c41348147106a 0x15243e28879050e 0x17fc020879d0a8a) (w 0x1a6a412c675102e 0x9a435287c510b6 0x17fc41281f10262 0x19d440b85490a8a)) (q (w 0x1a6e13283f28bff 0x1174253855709b9 0x14c41a0800b0d36 0x78c0f3873d099a) (w 0x100c1ff84d103de 0xef42ff879d0802 0xacc0c7819302c6 0x1f1414582f105d2))) (q (q (w 0x7bc10f41e78082 0x1040f3833d0e76 0x79e0b381630bfe 0xd040f680230015) (w 0x1e741a583510996 0x3520f3c1e70082 0x50a10fc24110c6 0x79e02081f103ce)) (q (w 0x20f23e2c09d01ad 0x9041e384fd0336 0x20962d885f70c82 0xd8a41ac11d029d) (w 0x3441e180b70712 0x190c2b585770bf2 0x1a1c04d838109fe 0x10419e86c70e76))))))) (q (q (q (q (q (q (w 0x1cec27086c68e77 0x1cee2ff867509a2 0x1f1e02087c70515 0x1fd435d824d1089) (w 0x122413482b304fa 0x10c427e483d8b92 0x20f4145825d07de 0x10041ff80410c82)) (q (w 0x9a440f44018bfe 0x203427e481f8d7a 0x207c2b886410802 0x17fc36384e10912) (w 0x2092200c73b0cea 0x1b142a986b91042 0x138435e83930802 0xffc134873b0d8e))) (q (q (w 0x10062ff86750806 0x1c8e35e82690e45 0xf1a037c06f0101 0x17942b885f7072a) (w 0x1b1418586bd0e46 0x15c625984fe8103 0x169432185e583ba 0x20435d47238ad6)) (q (w 0x8ea040c28704fa 0x14c42b582210b66 0x1edc0ee84df0b4a 0x1fc32f473b8136) (w 0x1e40cd82fd00d2 0x9041e480ef008a 0x16cc2fc858101ae 0x192c2b5856d0aee)))) (q (q (q (w 0x1692034c3810c86 0x26c0ee873b0ad2 0x65403b40798702 0x1e425984ff00d2) (w 0x1f82034c09b0702 0x1a434387c70502 0x14fc29d86b90102 0x10426886c70d92)) (q (w 0x10042ff86750806 0xd743b383c680d3 0x1e642b80d480ef 0xf1a040c26506a1) (w 0x2441a740ef8bf2 0x15a626283488803 0x15ae34e83930d51 0x205c0f380690d55))) (q (q (w 0x192c2d585e480d3 0x17e02f807c83cf 0x162a03ec0551055 0x10428e456d8ca2) (w 0x7e4034451d80d2 0xc2c115877a8b03 0x16960d883930d76 0x12aa2f2c6c50d7a)) (q (w 0x63c2f284ab8a8a 0xffc2c081430d2e 0x147414582e90806 0xd041a5418f8082) (w 0x13742a486b88b03 0x63e1ff84d1031e 0x13440c7887709b9 0x1b1c03487c307fe))))) (q (q (q (q (w 0x17963be81da831f 0x13322ffc43309f5 0x2092101c2050406 0x1ae411585170e86) (w 0x13e41de81f70aae 0x100c1ff839b09c2 0x63e364818f00d2 0x17a102c7670781)) (q (w 0x80410e405f80da 0x8760d7824080db 0x190e0c7853f0d71 0x20c325c0db0695) (w 0x1f4415865f008a 0x131414586bb05d2 0x6540c985310f86 0x55c36281430d2e))) (q (q (w 0x9a4268813103f2 0x14ec03484030082 0xa2a03ec643031e 0x10403e82f10f86) (w 0x1252034c51d00d2 0x137203ec5130f26 0x1a61ff84d100d2 0xd420c7c4550255)) (q (w 0x16540a643ff849a 0x18c42bd80d48807 0x2194120451d8b22 0x1b2429e86be8b23) (w 0xd32321c069102e 0x8ac28b469d867a 0x12dc1f2473b8746 0x35a3bec1df0ef7)))) (q (q (q (w 0x1e4e02b815110c2 0xfe23dbc05702a1 0x118428947c3896a 0x37c070879a8f8f) (w 0x1f8631d865481c3 0x134420783db0815 0x1ee63dc8608902f 0x198a40fc33d06c9)) (q (w 0x1842410c05700a2 0x10cc1fd84fd0f1a 0xbcc242478d87b2 0x20f60bc80fa904b) (w 0x215e235846d0f35 0xa6242dc4b507f9 0x11843c647298e52 0x1c6c24a478d89c2))) (q (q (w 0x182631d860890cb 0x185a3f0c7e10c29 0xc6c1e946178c62 0xc6c1d583d290ef) (w 0x21e61d383d087a7 0x13f22b6c56d0c21 0x18c430546118866 0x18c612683e68c17)) (q (w 0xa7243dc4c30a51 0xb2c1ea487d849a 0x159e2b3800290ff 0xd82440c3a706c1) (w 0x1e2428c4883875a 0x2216230823d847a 0x2212443c3d907f5 0x6bc33548858362)))))) (q (q (q (q (q (w 0x16f42dd466b8362 0x9bc1ec83fc8b77 0x206640c85288b7b 0x31e0648009018d) (w 0x5a2064c63b0c29 0x1b52103c20f040e 0x1cea30ac6610366 0x16ec11f463b89c2)) (q (w 0x18ec11587aa9113 0x14b425e852e8f57 0x14be26984dc8a5b 0xb8202fc10300bd) (w 0xe043fd41038742 0x15962b2800285c3 0xa2aec55d0005 0x165c0b040038ac6))) (q (q (w 0x5c62cf817082c3 0xac20fec5af03f9 0x175c15845638baa 0x167e2ed82b08b2f) (w 0xac22d7c5dd0561 0x178417342b18bbe 0x12ee31b84ba85cf 0xb9a2c1c6510b05)) (q (w 0x19140b842e78ca2 0x7f632281fc82e3 0x15f225dc6450975 0x18f40b0457d8c02) (w 0x158e31e856282c3 0x165a2aec63f0ab9 0x18e42c345978c7e 0x170631c85c08b0f)))) (q (q (q (w 0xa2e2c6390b89 0x18942cf40038c4a 0x171e2fa85c68b3f 0x16ba2b2c5f50ac9) (w 0xad439a45af8bea 0x175e08e877c8bab 0x176e39984790571 0x76a1f4c11d07d1)) (q (w 0xae22eec11d0f3e 0x112c2ed85df875e 0x176e1a5873f067e 0x16b22f0c25f0015) (w 0x17722fac1d1039e 0xf922eec7a50c0e 0x90425785b30c0e 0x180608e8433105e))) (q (q (w 0x1824312c77b03b5 0x13f432686470ade 0x177a31bc11d0866 0x5f428445df8752) (w 0x131431ec4590c73 0x1cfc1a58351059a 0x14ac0cc82328c7f 0x157a322c4eb0fde)) (q (w 0xd641ae833b04e2 0x1cd611586c88ca3 0xb3431ec63d0a09 0x1d04275877d8692) (w 0x16a430583e48f3f 0x47431b81db095e 0x6c4300488b8866 0x18dc259888a8c03))))) (q (q (q (q (w 0x222e05b83648c6f 0x158c08f85bf04a5 0xc2c18183e507c6 0x126c25784e306fa) (w 0x1cac31786110a02 0x9042d985b70c0e 0xa72446c1b10866 0x5ec22c488f8616)) (q (w 0x4cc09a85ac9123 0x2256275852a9127 0xac244bc38d0f61 0x35a44cc3030612) (w 0x14441e3489b8132 0x6c4120489d8932 0x22862bf8632913f 0x227630186331139))) (q (q (w 0x228e32f81070d0d 0x15ca452c38d0785 0xdec45240038006 0x1ce16780728ae7) (w 0xa9a452c0b10695 0x9ec39248a784fe 0x22ae04985649153 0x22b61ec846107f1)) (q (w 0x352116c22d0a2d 0x1d0c2ba48af9116 0x22ce21983e29163 0x229245ac4e10c21) (w 0x139427f48b7867a 0x16860b085a09173 0x158c2f141b98372 0xa041af43138626)))) (q (q (q (w 0x159c2e145e389b2 0x5445ec2531177 0x230629a87ee917f 0x10f415e884709f5) (w 0xe00180a09187 0x221a018c03107f9 0xfe2050c1870306 0xc20c3c2dd05c6)) (q (w 0xaf41294031805e 0xb8e1ec83e285bb 0xe1a462c2ff0bb1 0x167c2af85f30126) (w 0x13a428b48c78bb2 0x88c11d48c9844a 0x233621885049197 0xe5c1e382db0a25))) (q (q (w 0x234621f84fc919f 0x13f2469c2250475 0x21c0014847908e 0x23560b685008007) (w 0x235e08f804d02a5 0x54a45bc8b70d0d 0x233a430c0d710c2 0x72432f48d9895e)) (q (w 0x188c23748db8d8a 0x237e274851491bb 0x1102470c4790fdd 0x166a30ec5af0c3a) (w 0xa72471c19d034a 0x234a3f4c3c70fd2 0x1d0c28b48d38b76 0x16ec12048e58b62)))))))) (q (q (q (q (q (q (q (w 0xf24474c60311cf 0x23a647483c291d7 0x23b611f87d502a1 0x8ea477c0a70695) (w 0x1fac1e448f18b76 0x2396472823a8fd7 0x1e6a479c5b50475 0x15e447948c99192)) (q (w 0x218e43180d691e7 0x206247ac4ef0a15 0x150c0e181bf045e 0x70e3dc83e2837f) (w 0x178a2a1c16d07c9 0x1f4440445e3867a 0x1f4627785068f73 0xd7c01f88ef0189))) (q (q (w 0x32c269833d06c6 0x23de02b86ba9033 0xd8c1af803f0189 0x23ee126829891f3) (w 0xe6c47ec4e10ff5 0x2c407c82b891ff 0x2406170868681f3 0x137c27980e701f2)) (q (w 0x1e1c36340e7899a 0xd2c0f281e901ce 0xf741a482b9059a 0xec41d9852f082a) (w 0x23bc1c484d30a76 0x240436340e7867a 0xe2436384e1114a 0x22ba07cc6c9067a)))) (q (q (q (w 0xee432d82f10afe 0xe2426f83750a2e 0x13340f18508915f 0x14bc20a83dd115e) (w 0x1b2439a80f90a8a 0x1ae426983bd01ce 0x39e47b8819067a 0x11cc29384c3080d)) (q (w 0x101207cc4150a76 0x11cc03485270986 0x3e629d841501f2 0x8ea0f1c381101d) (w 0x1f5411b480f9036 0x206e19e8348846f 0x222a457c0910f05 0x14ec297488b84d2))) (q (q (w 0x241627081e29207 0x1fa23c3c5330f0d 0x1b14185881b049a 0x20641c488f70d76) (w 0xbcc29840e781ce 0x206638a83c68a63 0x7bc07348f781ae 0x241e30383e281cf)) (q (w 0x1b2213dc27b0571 0x1cd448249098a76 0x14ec48486b90d8e 0x223436249058a8a) (w 0x242635c86c10d8e 0xa042f185210819 0x241429989088bc7 0x11c08c85ac9217))))) (q (q (q (q (w 0x23b40a680df01ba 0x103405b813101fe 0x163c14088d706ca 0x16c42da86c30b06) (w 0x8fc22f846108d2 0x1cd41cd81b1047a 0x1ae436486c10d8a 0x134c19e89051216)) (q (w 0x37607388b709b6 0xc9406fc25b0559 0x84e1098240829b 0x1d74120425b8876) (w 0x10140cb814291af 0x18c0a641978816 0x16c19882aa80c7 0x1cd41cd823c829b))) (q (q (w 0x241636481b108c2 0x242e35c86c50d86 0x18f2486c0a70699 0x2424275890f8f0a) (w 0x134c26e8429067a 0x24460cc84829213 0x242607380dd1211 0xd1e2708347047d)) (q (w 0x137420c84291215 0x242407384d301ba 0x221c0a4849481bb 0x144a073c62f07ca) (w 0x3723b4c3c30ed2 0x138428940dd83de 0x242e22587409213 0x8f206ec0dd0d79)))) (q (q (q (w 0x1372489c39b0456 0x1db248ac4cf0a76 0xbb42424917899e 0x286050823e9233) (w 0x10f6127843d07c5 0xf1a48dc2cd04cd 0xb5c1fc4187830e 0x11c20c3c18705b6)) (q (w 0x6ac12044718c42 0x24761cc83c68c43 0x101a48fc3b106bd 0x133c28784050c86) (w 0x2486179828c8c87 0xf1a096c25d0259 0x13843a64923861a 0x138403e474d88c2))) (q (q (w 0xbc4147407d88c2 0x24962a58504851f 0x1fb2493c4450a09 0x12c41ac492984de) (w 0x10cc0e185009257 0xf0c3b383588387 0x24be27082e0925b 0x1c42498c4b10ff5)) (q (w 0xbc414649338e4e 0xd1449ac36506c6 0x118428c434589a6 0x4b612f812c926f) (w 0x1c42405c80b0a01 0x1a4203485b90b6 0x4b41a84069880a 0x1d6e108875a825b)))))) (q (q (q (q (q (w 0x134420783db00d1 0x2ec06085669273 0x176415886511277 0x9ac08182e6927b) (w 0x40e3a1872708ce 0x22ca173c76f07f1 0x9341a4476f87b2 0x24fe26788949167)) (q (w 0x12b24a0c25d0691 0xf641f24943865a 0x251e19c892c928b 0x10e4409872d0a01) (w 0x2354120494986fa 0x252e1ed84cc91ab 0x25361a480210695 0xf324a7c09b01a1))) (q (q (w 0x97c1a8432d865a 0x13641b24951815e 0x25560bd812a92a7 0x14324abc25d06a1) (w 0x84428449598422 0x257612e834c92b7 0x114c275820f0a0d 0x257e2b781dc8a0f)) (q (w 0x183a201c4030c1d 0xbc41b249618ade 0x134c1b1496386c6 0x259e214891492cb) (w 0x205249fc533127d 0x182c1f349698832 0x1064154496b8b52 0x105426e42a98502)))) (q (q (q (w 0x103c40a496d89a2 0x14f426784dc92df 0x25ce19e835e92e3 0xfe1af803f06c5) (w 0xfa4bac2cd08b1 0x12124bbc4d3067a 0x102c202814105ea 0x25e62a884dc8283)) (q (w 0xd840a0897b89a6 0xa24205803d1106 0x11141f8414189a6 0x25f602b87ec9107) (w 0x1c6e1f1871b0925 0xd4426083eb09b9 0x112c133497f8e7e 0x14c06a4981888a))) (q (q (w 0x149c488852a9307 0x1e12488c4cf0a4f 0x2a41a54985867a 0xab24c4c33d130f) (w 0x11e4296498b862e 0x12f4262803e931b 0x264643f850c931f 0x1f42056c0ad12ad)) (q (w 0x5fc22d47d1888a 0xd2426285049327 0xfa4cac2c90596 0x10ac26e49978686) (w 0x266e0d884989333 0xf0a038c0710109 0xa341af499d872a 0x268612e881a933f))))) (q (q (q (q (w 0xfba4d1c34306c5 0x131c4aac3f312aa 0x111429a8504934b 0xad41dc49a789d6) (w 0x26a611088888773 0x4e2470c3af11c1 0x8c09549ab8b0e 0xfc41f78177135b)) (q (w 0x11143ca85050986 0xff40c581368f2b 0x153428649af87f2 0x86447a49b18422) (w 0xc8415c48f582d2 0x5a24dac3151367 0x1424282817d03fe 0x2340f281d4936f))) (q (q (w 0x17d62fa81dc83cb 0x247e26b8343123d 0xf924dcc2d704f1 0x23cc06849bb8866) (w 0x15c137872091e7 0x20c079807e937b 0x18c6318834e8107 0xd624dfc43107c9)) (q (w 0x14406b47818f02 0x270e1c985129383 0xa1420549c589c2 0x14fc26e49c7827e) (w 0xb2c1f749c9899e 0x273619b834a9397 0x11624e7c4730c85 0xd3a4e8c2d102fe)))) (q (q (q (w 0x2441ff49d3898a 0x275e17583d493ab 0x20024ecc2bf070d 0x276e46782d70962) (w 0x10024e7c415139d 0x1f843e34401849a 0xb4616889928fc3 0x141a4b2c33d12c9)) (q (w 0x135407c45078a72 0x1a6268806881f3 0x176a1a2c0090689 0x14dc3cf45398a82) (w 0x176e26c85e28a83 0x40a12dc1ad04b5 0x12fc20641038742 0xd0447744098812))) (q (q (w 0x178e2998764881b 0x40a3b2c2bf1185 0xf6440141038602 0x200e04c88aa8f3f) (w 0x1cf6058873d0f41 0x1e8641087f10cf1 0x1fc62ec85c104a5 0x53a410c12303bd)) (q (w 0x1432455c135008e 0xcbc1ea48c3859a 0xcec05d835a91df 0x77a4eec26f1327) (w 0x10cc405496b92d6 0x9bc1fc49df8616 0x14324f0c3d907f3 0x22fa10ac44d042a))))))) (q (q (q (q (q (q (w 0x21e06b80d5010e 0xd6a4f1c0bb06b1 0x10d41f149e584de 0x1bc24f3c4b5049e) (w 0x13324f4c39b072a 0xd7228fc51f0a36 0x1ffc30847678ece 0x275e4eb83d08fff)) (q (w 0x12624f5c5330fdd 0x175a4f6c1830316 0x1dac3e345d78c0e 0xb1421b879a93df) (w 0x144a4f8c3e707ca 0xae24f9c4e7073a 0x35218ec329063a 0xafc1e149f5817e))) (q (q (w 0x151426e49f7878e 0xbfc3cd49f989a6 0x27f626886c293f7 0x8ac1cd885d1021) (w 0x167e2cf85f293ff 0xb42b345f393b2 0x3ac04b80ff0202 0x158c2f889d9013e)) (q (w 0xf1c4fb82db0562 0x1dd42d885830786 0x9cc1fe402d8b72 0x11bc2af862281d7) (w 0x1c4440082df04e2 0xc4c0d5879a81ff 0x27fc016823a8203 0x8ac28c8717112e)))) (q (q (q (w 0x23c432d402d8736 0x4da016c22b005a 0x27aa16dc5990b0e 0xc2c24c43fd899e) (w 0x133c26887088b07 0x23c62b382b08c47 0x3ea4ecc11d03bd 0xe120bec17f02fa)) (q (w 0x5fe1b785630be2 0xdbe0b181670435 0x136409f82890815 0xe441c585d8870b) (w 0x97c05583508ac7 0xd4400c82a68be3 0x4740a9425f84be 0x17642e28278854f))) (q (q (w 0x1716270873084f3 0x134c4bb833d133d 0x267e21d879a8e63 0xa52201c40307c9) (w 0x135429449eb84de 0x21f602b887c93ff 0x26b61f889ad07dd 0x2a500c33b0975)) (q (w 0x2532010c0210116 0x1c64388408b867a 0x224a501c7270e86 0x23b2502c1cf03a2) (w 0x9bc42d48ed80ae 0x2226444863290b7 0x2fc38f4a078936 0x282e02b81529413))))) (q (q (q (q (w 0x216e39387af10b5 0xfe2506c4650f35 0x27bc2fb84af0f5e 0xe4c230830b078e) (w 0x26bc2b2858893df 0x25140a483fa941f 0x39a0a4c6070192 0x191c32487af0c12)) (q (w 0xfe2073c3d90c82 0xf02508c711096a 0x1842509c30b0726 0x285627086130e56) (w 0x285e1f188530529 0x286621b84350f35 0x13ea431c8630481 0x1f8c3e340e781ce))) (q (q (w 0x12d406483f88fc7 0x11843e387e30caa 0x4740ed43f984de 0x9043ea81528fc7) (w 0xf6408e89ba8fab 0x286e04a88f09377 0x6e450ec1cf03b5 0xe5c2358512943f)) (q (w 0xe00a8002872f 0x238a0b0c1610c35 0x6940a9446b8aca 0xb0c1e4461b8232) (w 0xa72510c305053a 0xcbc1e74a2380ae 0xf1c1bc8898865f 0x139427e4a258786)))) (q (q (q (w 0x1f1a514c79b144f 0x93c14a4a2b89c2 0x8a4112859a945b 0x2060578080945f) (w 0x11843e384af07f5 0x6240c683fa9463 0x28ce18583c08313 0xe841ab82df1211)) (q (w 0x54c0c18138946b 0x1440a94a37829e 0x28ee019814e9473 0x166251ec12103c1) (w 0x4c0a949ab9356 0x13a41164013801e 0x28fe27382b0845b 0x290634382110d71))) (q (q (w 0x290e0d4819f0b31 0x291611182270b31 0x53a015c02b1475 0xac1ad802f004e) (w 0xac4162849a8057 0x224c1fd402f9132 0x28ee229812a86b7 0xfc2523c1b10935)) (q (w 0x108e21181250892 0x76a224c031135d 0x253a4d7c4ff0966 0xbd41db4a49817e) (w 0xd5a525c89510ce 0x1262394c26f0e52 0x151c28448499092 0x21660928858949b)))))) (q (q (q (q (q (w 0x101a3a5c74b0c21 0xccc1ea4a4f88ee 0x114e22981688667 0x116a528c3890e51) (w 0xf32529c3f1059a 0xacc15a82cb0776 0x18ca52ac63d0a0a 0x9d403b4a578b76)) (q (w 0x267a52cc3910606 0xe54496499f8872 0x27c625789f094b7 0x293e0b4813d149d) (w 0xac252ec45f0811 0x9c44784a5f9276 0x298e42880d094c3 0x1c420b0c1610881))) (q (q (w 0xb9a102c30b040a 0xfe41378711095e 0x11062af8a4485cf 0x299602981b510c5) (w 0x1c12533c32707a9 0x23c2534c42b0836 0x2972535c27704ea 0x8ac49b4a5d84d2)) (q (w 0xb9e23082e6926f 0x1422536c0bf01a1 0x25a435d4a6f8432 0x1b12539c6c314e3) (w 0x1b0253ac6c1083e 0x8ba53bc6bb084a 0x127c0df422f8a0e 0x14a417a8894837f)))) (q (q (q (w 0x18bc2c1449f89d6 0x14a619884ac8a0f 0x28dc0a985871485 0x29e60f786aa9487) (w 0x102253dc42509b9 0x119c4f84a7d88ea 0x8b428c851708d2 0xfbc51d83f2845b)) (q (w 0x98409483f288cf 0xf601e840a84c3 0x28c2205c481080d 0x78228cc7af0e86) (w 0x9f453e49f190a2 0x5a409e840a9463 0x11dc0b4413d89aa 0x113426184ef00d2))) (q (q (w 0x11de22681688817 0x77a255c1c10955 0x182c4a24a3b90ba 0x21763c4885c94fb) (w 0x125253fc7430a25 0x120c4334a818c56 0x141443f863c8907 0x2196432894490ff)) (q (w 0x114a541c5b30471 0x1144282445389de 0x118449c86c2950b 0x11c06a4a8788be) (w 0x23de02b88f69513 0x1432545c2cb0c79 0x114e10c850908a6 0x86a241c49f0905))))) (q (q (q (q (w 0x2a2c282421b83fe 0x2a3618588f69517 0x223a431c05710c5 0x4e00780131052) (w 0x266a414c4631419 0x1de41204a0d87ee 0x2a3e08b81da8ef3 0x1ca42ec85d1021)) (q (w 0x105c5184073803a 0x238629b88e0882f 0x296a205c4150815 0x151c4b44a31817e) (w 0x26a64d4860294b7 0x142428684ef08ed 0x7e433a42198432 0x29f653e85a888ef))) (q (q (w 0x110a548c1f70d71 0x1e9451d44438c3e 0x4742c6858b0e86 0x217642e823a8c3f) (w 0xf6c207847f0c85 0x28ee2a2896c88ff 0x167222cc45911e9 0x3c22cec1ad0346)) (q (w 0x78247aca6d017e 0x27c406b4a938f4a 0x15c54ac11d13e3 0x144c4678762952f) (w 0x180c32d89f70e32 0x47454947638962 0x21ae08e886a9527 0x77a078c0f101a1)))) (q (q (q (w 0x298e0e880bb14c6 0x3c619d80bb01e1 0x17d238ec71d01a1 0x2a6651e81e10246) (w 0x16bc4dc836d06ad 0x3041ac45c78b8e 0x171e2d785c706da 0x175a4dcca2f10b9)) (q (w 0x2a5c37145d78f4a 0x28bc11d4a9b8dfe 0x2a062eb8a80953b 0x18f254fc54709b9) (w 0x8d40fd4aa189da 0x5ec00f812c9547 0x9743ec83ef08ce 0x119e13488fa825b))) (q (q (w 0xae2424c849078d 0xda447dc27d04ae 0xbf444c82ab055a 0x11c02685671092) (w 0x77a022c861008a 0x17dc2b7874310d2 0x13a42cd41df8c06 0x179c32985c70a26)) (q (w 0x27dc18184910bae 0x6a40ef83c70786 0xa441fa8045033e 0x11608e8a630726) (w 0x165430f848b1139 0x162409c88050806 0x2184023804d0aca 0x3ba023c469023a))))))))) (q (q (q (q (q (q (q (q (w 0x11c246848f0bae 0x11422f806907ae 0xe4c20c83f514c6 0x2942c04045823a) (w 0x13e40228760808f 0x13742a485450daa 0x1b4435684d10832 0x2a8c20c84dd0a92)) (q (w 0x2a5c35d404589a2 0x114077c6ab0d82 0x13e43aa8814808b 0x1d544b480ee8273) (w 0x11655184f9008a 0xf1c077c71501a1 0xc2c0cfc395017e 0x28ec36286bb03bf))) (q (q (w 0xf6c2078139025a 0x19d45518697008a 0x9943e0869a808b 0xda639b81dc825b) (w 0x100e27586390e81 0x1f62234c9db078d 0x24aa208c3db0822 0x1422245c73b0746)) (q (w 0xc2c3b1440b8816 0xe4c1ac83c70672 0x106c40a448d8c06 0x1e943938368891f) (w 0x3441b4c5770aea 0xe4c2c0c0bf09d3 0x1afc24785330d92 0x2172247c0450d56)))) (q (q (q (w 0x106c54f459b8456 0x116022848f09a2 0x1a6a247c1ad145d 0x902093c3db024e) (w 0x1762247c23b091e 0xd64328833913ce 0x40e39383930206 0xf9a2e3c2c904cd)) (q (w 0x11433a461f8022 0x18e62688a9e808b 0x1ab60f0816b0481 0x54a312c11d0c49) (w 0x98c15c4763835e 0xa6c1278a608f83 0xb7c46e429d853a 0x21a61ae87810ca2))) (q (q (w 0x227602482710e3d 0x3fa46ec11d146d 0xce44f988970452 0x3fe1c982ff127a) (w 0x17641a7830710f9 0xd6432883370672 0xd3e4e68358860f 0x2272328c0c11511)) (q (w 0x63438c487d8182 0x225e434878106b2 0x1c9c20d848b0271 0xe4c1a7448b8e86) (w 0x24405f87270916 0x106c31c86be869f 0x11c2f083508917 0xc2c2b286bb004a))))) (q (q (q (q (w 0x1ae436283c7091e 0x17dc24583930d0e 0x26c048834f0b62 0x7d40228095013a) (w 0x25bc31f434f9476 0x6c410f448b8a8e 0x288407f83c6843f 0x3fe1c985d10eea)) (q (w 0x16fc2c288dd04a9 0x9c416185590aba 0x15c421888f1426 0x15662fb85c90b16) (w 0x1afa2dfc34f03f5 0x214c08145c98916 0xb7c34b86c1060e 0x1e0422f893906ba))) (q (q (w 0x17243a187270726 0xb7e2a48a708207 0x63416f810310d1 0xfd41ac87810e32) (w 0x172439387430726 0x40e048809d017e 0x1b141fa85590d2d 0x2442e481030d76)) (q (w 0x15244b48095013a 0xb7e20589b08207 0x105409c86871482 0x16fc11a85490206) (w 0x40e1a780450136 0x4e63938743112d 0xb7e2a2821105bd 0x352183ca3b0915)))) (q (q (q (w 0x238a09cc1390aea 0xd3e120823b044a 0x87a081c1030d55 0xd541e3440b80ae) (w 0x239c2e986031086 0xd5618581b10816 0x352081c1030d91 0xad41db440b9032)) (q (w 0x120453743b78566 0x120627585331272 0xedc2408a3b0c79 0x142410686450d7e) (w 0x13ac29986870eb6 0x2441a983070206 0x1aac26880450136 0x40e19c8358808b))) (q (q (w 0x27dc1e385731189 0x4e00a8012841b 0x1e6a022c0450ce9 0x6c43bc448186fe) (w 0xc9c15c448b8616 0xf544eb85d50ab3 0x17262a585bf8f22 0x100654984010bb9)) (q (w 0x174e2ee89d503c1 0x13142f0c2670691 0x103c1ea8a55132a 0x151c52d80ab01b6) (w 0x28ec2688307153e 0x19163e981e08c73 0x18f238cc33f0695 0x74445f4779876e)))))) (q (q (q (q (q (w 0xcfc1a447d383c2 0x15dc3d2874e90a7 0x21a604d8a4911ea 0x253a44bc0911399) (w 0x20121b4c09b06d2 0xc34370489d8336 0xc1451648c58cd2 0xcdc25a863091eb)) (q (w 0x197c02a87288c63 0x17c36186970d76 0xd4419b824d1236 0x64405489870952) (w 0x10ac0ff823306de 0x133c26e841f0852 0x14241fe83891476 0x11e41fe82f705d6))) (q (q (w 0x10a42ea8a4b0572 0x13ac1de835309ba 0x7ec02fc90b099e 0x12a20c8c4cf1332) (w 0x1a1a0b9c44d02e6 0x24fc1c4867510d2 0x15da0ffc1f70eb6 0x2fc4a7809b0bae)) (q (w 0x19d434b86870d82 0x81c3c38431045e 0x7fc118875b03ee 0x81e10d85e283ff) (w 0xd22117c4510571 0x8c6282894d1236 0x2fc28483691481 0x27a411a84bd0cea)))) (q (q (q (w 0x21444ec423386a6 0x2002228c09b129e 0x15bc39387e30972 0x1cda2ebc60f0c0a) (w 0x2fc2ba84510e4e 0x27a434387299492 0x1a5c33a86c106a6 0x214621484dc8f0f)) (q (w 0x1b0c434c9bd0d75 0xb7c34b867510a2 0x1e52119c2330f0e 0x8ce0fb8233083e) (w 0xb7e34289bd0dcd 0x15b62de856d1069 0x8c625e84c10461 0x245203cc0790535))) (q (q (w 0x21a434b4787883e 0x1e5451d86c28f2b 0x1e563f284cf10a2 0x1d0431e82cd06a1) (w 0x7bc35c474189d6 0x12dc4df892490d3 0x181c20087e3098a 0x9142df492b823a)) (q (w 0x24f64b081e08b7f 0xf9a495c7a51255 0xae2128c11f04a2 0x253e2ea873f0896) (w 0x28422f0c94d0bc1 0xc541e6499988be 0x26fe04480b49363 0x1ae44e6c1f70ce9))))) (q (q (q (q (w 0x36c275887e93ab 0x178231cc63f0c72 0x1424225887f898a 0xf522dfc5bf0a1a) (w 0x142454589db848a 0x26544ed88c293cf 0x279c26285e10692 0x246c2b445bf8b7e)) (q (w 0x2cc4edc50d0a12 0x6bc54149e783d2 0x197c49585390e6a 0x172408680db0d2e) (w 0x10c449e89448a73 0x182c3cf4a11823a 0x2a641a485a9049a 0x53a509c925098a))) (q (q (w 0x1e840ed861b140a 0xbdc307807f0ade 0x2514006801b003a 0x10c4251891b079a) (w 0x253c39f83510636 0x163408e823109ba 0x32c0fd401d9256 0x29441e64a05846a)) (q (w 0xd4419b831b049a 0x1fa510c34b129e 0xf34088801b05ee 0x275c251891b00e6) (w 0x253c39f83510636 0x265443f494f842a 0x12f454f4a2d9516 0x292620f8927146f)))) (q (q (q (w 0x15a24bfc97f0695 0x28dc286850907d6 0x12e44f24a378a12 0x29561d18a0894a3) (w 0xf2223dc47b0955 0x8fa255c30506fe 0x1543b14a61833a 0x141404889d28ec7)) (q (w 0xf640c349d39526 0x29861148a6094e3 0xb9a541c1c102d1 0x1422173c3f90962) (w 0x131446643f98ad2 0x100630384010c4a 0x17721c3c59f070d 0x15a608e87e30fa6))) (q (q (w 0x24ea312c1cf0fc5 0x13444d47d3809a 0x233602687c49137 0x11a63a1872708d1) (w 0x21544f686251431 0x17a44004625948e 0xf1c46782d70caa 0x69412042d78726)) (q (w 0x144c0c6846e919f 0x144e054835088df 0x9bc25a844906b9 0xdfc46349ed8e22) (w 0xf0c1bd8898918f 0x11844f94a89878e 0x161c1cb85d89517 0x1c444f684b10672))))))) (q (q (q (q (q (q (w 0x161e3a187af0e4e 0x16f42cb818b08e1 0x4412a418b93c2 0x159a14ac29b052a) (w 0x187a238c09d012a 0x19fa2cbc7c50246 0xb241f7461f808a 0x9bc41c49ed8596)) (q (w 0x2a8e1d182e69073 0xa92552c0ab1349 0xd72553c2ad0072 0x278a554c0c104ee) (w 0x277450749e38676 0x4241974a0f84de 0x2aae55186f6865f 0x16242ae880310d9))) (q (q (w 0x30454c4aad8b0a 0x28e60d98a38955f 0x131c260841d138d 0x142c44881ec883b) (w 0x200c43685649123 0x1b2c17386d490db 0x15244e3c3930da6 0x151427c87610ea6)) (q (w 0x1a9417386a88ea7 0xd4c34f86a30ad6 0x175e13785d68d4b 0x274c26f86530e75) (w 0x1d8612684310a0a 0x274e2eb83e7128a 0x1e942c7862f0c49 0xe2c2d985b50b6e)))) (q (q (q (w 0xc2c24582410722 0x15143b046258362 0x175c36283e7128a 0xf6408e839305ce) (w 0x1a5c35d86c10d92 0x245c35f86c30d56 0x151402f42e79522 0x17c4e986c880bf)) (q (w 0x1a5c35d83d9023a 0x29d435f86c30d56 0xb9c21785450912 0x19da02fca91046a) (w 0x17c0ff82e7937a 0x7fe35f86c30d2e 0x1b22119c23305cd 0x8cc173c6c513de))) (q (q (w 0x7fc34b875300be 0x7fe35d86c30d7e 0x1ac435789bd0d29 0x7fc119c6b30ce6) (w 0x1ebc50741ff80be 0x13c2fb85d78e4e 0x9bc3f683c70092 0x64611a81908ce7)) (q (w 0x26f433e86250d01 0xd5433f46af8d2e 0x64435787050d46 0x64635f805f03fe) (w 0x89411485a1036d 0xf9411d82410242 0x110a0dbc5050862 0xb8c0688a3d1276))))) (q (q (q (q (w 0xd241a5824d0122 0x6dc26283d90b2e 0x16c42ba85a30c0a 0x19cc182830d0b0e) (w 0x19c42b586a907b2 0xd4c27c86a30d42 0x4744e941b78912 0x110e33e868507b2)) (q (w 0x110a2b5ca030f9d 0x1e942004443937a 0x15942c488dd0b1a 0x25404e81390182) (w 0x19fc54b839300ae 0x6dc22186fd0e12 0x27bc34041398912 0xd5438241b78d0a))) (q (q (w 0x1a94173867f0803 0x15c52a41398272 0x1bec33d844384de 0x64409c86f50d3e) (w 0x6da09cc05f03fe 0x186a0c8c5330a8a 0x89451788e30fae 0x25404e856b0aca)) (q (w 0x4d43868a9b0726 0xd5437f80570ada 0x6442a285330d4a 0x64609c805f03fe) (w 0x1a8c33f85450801 0x4e402f81ff0322 0x1dca09cc6bb0d7e 0x24ec158833906f6)))) (q (q (q (w 0x15cc42b40998132 0x180c4f082250c36 0x15fc3d78a0310be 0x26406b85750af6) (w 0x17c09c82328133 0x275429c86c080bf 0x4d40998a128273 0x184c04885bd1422)) (q (w 0x19f44ea892b003a 0x762a581390ce2 0x151c09cc23109b9 0x17c00e8191885e) (w 0x28142df8698803b 0x2442b041b78a96 0x152c3608a211256 0x7402f81b700ae))) (q (q (w 0x76361805f0322 0x10bc29c8a050cf1 0x8c42df8a9f0d96 0x17c00e86df0a8e) (w 0x17e3f2801d8d56 0x646065879505bd 0xbfc38f80990d0d 0x9bc1c987ed060a)) (q (w 0x7439e819100ae 0x21a402f86970d7e 0x231a04cc6c1003a 0x1fac00983910716) (w 0xc2c42081350fda 0x1b1434381b11056 0x1a5c02b86b90d7e 0x1cf404c81ef00be)))))) (q (q (q (q (q (w 0x17e137801d09f2 0xb9c35f40998a8a 0x17e02f80990a66 0x1b0a04cc2ff1191) (w 0x8943cd405f80be 0x17e02f86ba8323 0x8c431f894f153d 0x1cf40f981ef13ce)) (q (w 0x17c2a3805f003a 0x15fc393848c803b 0x122a02fc0d50aea 0xe2442441b78726) (w 0x13ac4ff889508be 0x139c46441ff89aa 0x16ec3a18a611076 0x17dc127826b0463))) (q (q (w 0xf1c3f487ed0c06 0x8c42fb42338726 0x67404c42318c06 0x186c25583c70ae6) (w 0x1d0c2c7877502a6 0x2662d885b50b72 0x8c42b985af1539 0xe4c11982ff060a)) (q (w 0x47c07f419d919e 0x16e404c87270e86 0x67402b83930b62 0x15c05d86c10d0e) (w 0x15144b6801c8133 0x291c1f0815281ff 0x217c18581b1111e 0x1e8a08fc62f0b9e)))) (q (q (q (w 0x6c408f81ff0b6e 0x1b1436086c90616 0x26a40ff419d80ae 0xc2c0d88395078e) (w 0x1a5c0ce86810d0a 0x1afc00e80ff0d76 0x2a41038a4a833b 0x100c31e8741056a)) (q (w 0x7cc07f823506a6 0x1b24275801d09a2 0x6dc539419d833a 0x3fc1fa86970d8a) (w 0x17a0cec19d003a 0x1a0202fc0570132 0x1b8a04cc679036e 0x17e04c85a500be))) (q (q (w 0x8b204cc19d0d7d 0x17c364419d8f62 0x142c166889080bf 0x22941a884c50996) (w 0x1a5a0ffc0b1042e 0xfd402281ff00be 0x156a02fc533003a 0x189435b42078bba)) (q (w 0x1ad2116c84f109a 0x13e4116802d036e 0xb435441b78a66 0x7cc29981b70d2a) (w 0x26407f86bf00be 0x21a4022405f8d76 0x17c548801d00be 0x279c31c804480bf))))) (q (q (q (q (w 0xd4c2a3830712da 0x1f2a00ec05f003a 0x105448a405f875a 0x3fe47386328133) (w 0x6de18d85510799 0x1a5a116c22b101d 0xf12118c2410362 0x2a941a442338732)) (q (w 0x504005424f86a2 0x1e0c1ed80ab0146 0x1eac1a386bd0d86 0x6c430086c10e6a) (w 0x14f42a886c90d8a 0x7e434b86c70d7e 0xd6a055c7c909b6 0xfc41ed86c31052))) (q (q (w 0x77408a811b012e 0x12cc25784e303b6 0x13fc45c84310872 0x1ebc3d2872b0a02) (w 0x96c36085b10b66 0x14ec362888d0462 0x1b1c1c0802d0d92 0x136c0fc86970d0e)) (q (w 0x277a0a0c0ab0f92 0x295c24b42318702 0xddc10080e485bf 0x1424276833f0696) (w 0x1432072c3d109da 0x392100c44d041e 0x914284420f874e 0xc1e2a785be85cf)))) (q (q (q (w 0x15c41a818302a5 0xba415c4183823a 0xf860fa869686b7 0xd5a200c0050189) (w 0x342201c90914ba 0x1f52007c0d5001e 0x52432a444d834a 0x28ac230807d0ca6)) (q (w 0xac20a4c43307b2 0x68c189448d86f2 0x103c1f941a18342 0x125e1c087768627) (w 0x6bc02a823702a5 0x13fc271899e846f 0x62a26ac3811172 0x1ebc21e89e506e2))) (q (q (w 0x15d416c86070e4e 0x1c7c06a80790aee 0x27921b8c26f07b2 0x15d43d287270e9e) (w 0x10f604d80d10aee 0xecc285c3b10571 0x156e20f89548a73 0x1586137830b00ed)) (q (w 0x124621984910529 0x230a2c1c8890b05 0x244a2c3c5490422 0x1dec410458988c2) (w 0x165e09187a50c0e 0xf422d0c1b110c1 0x3d41ea42e785ce 0x1d2c24a45a59186)))))))) (q (q (q (q (q (q (q (w 0x16f6219846109c2 0x2d41ea80f513b5 0x9022dfc63f145a 0xa4c1f145cf836a) (w 0x177621287f48527 0xfa0bbc1771079 0xe9c01f461b8756 0x35400180d6807f)) (q (w 0x14de29b80e48007 0x1572312c9cb0fe9 0x6240504639812a 0xea44d940a187b2) (w 0x6261e889d707aa 0x1d7444f46718a7a 0x15c43f146738a02 0x26ba2b8c7a50e56))) (q (q (w 0x18fa34ac7a50e56 0x1242eb463f92fe 0x14740a945d7809e 0x1a661be83c88a3b) (w 0x1ea205c0570815 0x1ee083808505de 0x160a042c6950bf1 0x6c411c42ef8362)) (q (w 0x160e1ec896a8473 0x1a7e1c882ff00ed 0x19240ed84b30c21 0x2514307860b0ade) (w 0x7c1a646a18866 0xd7a1a6c33d0046 0xbd626c840505ea 0x78201ec03d032d)))) (q (q (q (w 0xd0448644058136 0x3dc03680fa8d4b 0x3de15e825480db 0x16fa07dc11d0b05) (w 0x14bc215841b068a 0xc1c04581fb0a8e 0xd161d389a284ab 0x1a4a189c3db0625)) (q (w 0x131c1f945838152 0x1aa612e842512ba 0x782357c42913f1 0xe4c47e46b182d6) (w 0x1ade13183508d6b 0xf3406c82e906c1 0x177206cc3ab13ae 0x130425f878504ba))) (q (q (w 0x177611587b886c3 0xcca3a0c4d312e5 0x28544564333821a 0x1d4e21684dc8e97) (w 0x237c24a81331431 0x1ebc3a1862f110e 0x16c42db839f074a 0x6c4115823f047a)) (q (w 0xe7e2a28850847f 0x1e21d2c1b11225 0x25941af80b704d2 0x1fb23b0c33d09a6) (w 0x1d841c4840b1116 0x1dee00280b48ec3 0xd244a6891b12b1 0x15623cac549067a))))) (q (q (q (q (w 0x2944df47a38636 0x22c12a863f0b7e 0x138440e42558a8e 0x6c411583468b7f) (w 0x1ec620f89708f57 0x1ebc30482930eb1 0xa4e1ec86410c8e 0x182641b83111031)) (q (w 0x191e267887b00d1 0x1f2e2a9841f09b9 0x13320d4c1a90935 0x224046836306ea) (w 0x136419e834b06c7 0x3bc1e444d987b6 0x247c4cb828c81df 0x13c024855e8f9f))) (q (q (w 0xba439987248fab 0xc51142e985da 0x1e6a001c0570ca2 0x170414a42ed8e26) (w 0xadc1d38730852b 0xee615983b88e27 0x11e41d984d71181 0x11be237851688f3)) (q (w 0x254a28bc5351215 0x9743d347d78512 0x1f961c7879a8f4f 0xd241dcc3b904cd) (w 0x2bc39c47e9929a 0x25dc3ee89648e73 0x196c2dd88748fbb 0x208611588e49033)))) (q (q (q (w 0xdda3bdc0090ef5 0x149a010c3490042 0x99434e452789e2 0x26dc0cc87ee84cb) (w 0x1e0a0ccc4eb0a56 0xcf44a6869d8fba 0xf3e08483ce9057 0x66241ec2ff1239)) (q (w 0x1cac423484d8a6a 0x124c31588478c0e 0x7e4341484f8866 0xb1c2d746a78d4e) (w 0x13f427f83a1145e 0x19344f989090a2a 0x13842d1856f0e86 0x145604e86388743))) (q (q (w 0x94a234c39308d1 0x12d422442538022 0x1ebc393835d06ae 0xa2c17885308893) (w 0x2e405e844085e3 0x2e405e855e8883 0x12d608488ee817b 0x2a298c69b0015)) (q (w 0x201a094c5310252 0x19ac30a45318686 0xfba30ac7a102a2 0x115622a86398f82) (w 0x1f0431c818f0625 0xab20c7c40f07b6 0x1e6a335c2570646 0x8ec28081850582)))))) (q (q (q (q (q (w 0x201e46a88b90482 0x215e15982b50769 0x218644d86510abd 0x13ce26184f30279) (w 0x27ea02fc4d700bd 0x27dc1e183c706f2 0x1c5c0c6890890d3 0x6560ca8142831b)) (q (w 0x14da093c413024d 0x151c4bf44138752 0x21ee2a38a368a6f 0x18fa01fc343007d) (w 0xecc17443438a8e 0xa1e14382f485d3 0x298a17ac26b0d3d 0xafc2f9469f812a))) (q (q (w 0xb9e2a782e68be7 0x15a22a7c0570bad 0x68408045698f4a 0xb440be806c8203) (w 0xac41ce846e80db 0x13fa0beca3f0c4e 0x18ea0d0c4e306d6 0x5ac1f242d19032)) (q (w 0xe7627085fe82d7 0x25ea237c54b0a19 0x1d2c36044ff883e 0x166a2ebc6c70d92) (w 0x1c241a586d30122 0x13b4209837312b6 0x275c1e882b90712 0xdce2a3873d0d66)))) (q (q (q (w 0x28b41a180f510f5 0x39415c83150636 0x151c4ca83730796 0x194c54986a281cb) (w 0x99c384873b0ea6 0x1e2c25e84df0dfa 0x29341fc887b1186 0x1acc04880af01ea)) (q (w 0xf5408586d30e7a 0x396375854701ca 0xe7c00e8a6909b9 0xd0c29b84c10912) (w 0x1bac2a380e50696 0xae44ca85a481cb 0x206c41587830756 0x3960728547041e))) (q (q (w 0x263c1af83210519 0x131425e82b3079a 0xa6c07b8298851b 0xa66214897a81ef) (w 0x63a14dc9b50799 0xc5620783db025a 0x250207bc8bb01ed 0xfdc3c0431b867e)) (q (w 0x15fc30184688643 0x4642a143738aea 0x14ec23986468797 0x1c1c4f786e48a87) (w 0x131426588908b4b 0x2c410b834b0f1e 0x3443e980d6842f 0x69421f82128997))))) (q (q (q (q (w 0xac444c86988427 0x17fe51283910716 0x87a0c6c3930319 0x94a10fc057017e) (w 0x22fc04384cb0b86 0xe0433940878ca2 0x119409983fa8c4f 0x3fe07f849a87f7)) (q (w 0x5f415787650539 0x14f41ea417d8ace 0xacc15a83290776 0x205c2338312853b) (w 0x5445058131022a 0x54602b85cd0b1e 0xabe05f830f00f1 0x37a0e2c1c51505))) (q (q (w 0x28d446440df80ca 0x1c9c3a18a6111a2 0x17e42fb85bb0e56 0x196a1ddc4e10c06) (w 0x119e464879b11a6 0x191e0d288d711a1 0x119c38b878914c1 0xeec16b85af145e)) (q (w 0xe4c39786b506f2 0x63216bc4e10c8e 0x11a20c6ca610f12 0xeee2d885b90eea) (w 0x267234cc38111d5 0x1fe2351c3950ece 0x65a359c5f90962 0x544316419785e2)))) (q (q (q (w 0xc2c49c845f1336 0x9ac3f642f18362 0x119e233873b85fe 0x1d2e1c583390ee5) (w 0xf222a7c54f0bed 0xb0427d47538702 0xd72160c37d0782 0x10ec0d444fb817e)) (q (w 0x13d42118a4e8353 0xadc293442387b6 0x149e1d7887689eb 0x4640d3806b02e1) (w 0xb14043406b887e 0xae2043c3e707ca 0x1fc201fc03f0c36 0x9e44c94015802a))) (q (q (w 0xe5420540018002 0x1e6c0d1861c82e3 0x9e619e85e0834f 0x156a057c0af0e8d) (w 0x9744ae87d9003e 0x1304360801f8852 0x75c2a98851097e 0xb040268a6a858b)) (q (w 0xd744f18339029e 0x18d442f87750c9a 0x16a42d5856f0e4e 0x21c44ec42c18b46) (w 0x4741c982c1087f 0x287a160c4e107b2 0x15bc41b8153151e 0xd722adc57f0b2a))))))) (q (q (q (q (q (q (w 0xc862f7865b0642 0x287402680951125 0x15bc2ad89d9151e 0x1b1c16081330642) (w 0x8d4228868712b6 0x14a2099c11d0726 0x251432f88db0862 0x179c2bf8607106e)) (q (w 0xe4c09987370bde 0xf640434133823a 0x14435881b8810f 0x11b40a78805019a) (w 0x1d0c40089c307ee 0x15bc04386050e4e 0x47411a857f0b2a 0x73c25c84b30176))) (q (q (w 0x129442f889c819b 0x10c42bd845f07ee 0x20044a280871386 0x3342f7860f0cb6) (w 0x2ec08e84b30972 0x182c2be8086819b 0x33421f85a90b56 0x130425e81330176)) (q (w 0x214436482c5023a 0x7d421485531392 0x21444fe8a790d8a 0x7d434b86c50aa6) (w 0x154c214852f0d7a 0x7a043c6bb0d8a 0x7e3e584bf0982 0x21e0fb80870ce9)))) (q (q (q (w 0x21c2a987910d7d 0x7a043c6bb0d8a 0x101200fc6bb03ae 0x250c343843114fa) (w 0x4ca066c11d0216 0x1af406686bf017e 0x12f412386c10d86 0x21444e486c90982)) (q (w 0x10a42a9852f12d2 0x1aec043801f0d2e 0x29e40fb867503ea 0x38c172401f8d8a) (w 0xf42043c4f10762 0x9fc15240cd8216 0x4ce0e88a0081c7 0xcb20a7c16308b9))) (q (q (w 0x5bc0f04247874e 0x1b24270822c82df 0x4941f8843104ff 0x103c1ed88590d8e) (w 0xd2a160c1f50d72 0xae419f894b03ca 0xb0423f86430a36 0x49418983f1059a)) (q (w 0x103c1ed84d102ca 0x294c189412592de 0x197a160c40f07b6 0x29943bd803b0106) (w 0x20ac35d80910516 0x116c16582ad06a2 0xdda041c6c507da 0x20c31c833f0406))))) (q (q (q (q (w 0x5540ae815b102e 0x4f432185210582 0x134448b847f09e6 0x7e44b7840f07b6) (w 0x7d435c81f108ee 0xe8435e4083824a 0x13dc326882b104e 0x7940f0894b0ade)) (q (w 0x1b1419f834b0122 0x20940b3845f022a 0xf6c268840f080e 0x1aac4b78155102e) (w 0x13840fa86b903e2 0x4f604186c90d8e 0x24427e85a703c1 0xae431c86b70862))) (q (q (w 0x1aac36384e1027a 0x45404186c903e2 0x554203881705e6 0x20e1ed84d1081e) (w 0x2c26c822f0c71 0x20c02286bd070a 0x55440b840705e6 0x7e420783db09a2)) (q (w 0x1332041c12703e2 0xcf43c1800b011a 0x140c02286bd070a 0x49c04183f10582) (w 0x25bc20783db09a2 0x20e09281f103f2 0xa243a189c50d79 0x74c0ed800b0b46)))) (q (q (q (w 0xcfc40b84cd039a 0x49c08a81550846 0x127423a83f10c72 0x1b1c35f806908be) (w 0x15142a88a4f0d92 0x1aac09280830a76 0x103c1ed84d103e2 0xbe4037408392de)) (q (w 0x1be0b18919090a 0x116c15982b50629 0x197c037808d935a 0x196434387751062) (w 0x13841c989c505c2 0x92412586c50d92 0x32c0fd85530a7e 0x117c363808312de))) (q (q (w 0x1be20783db00d2 0x65a092c4550571 0x147c12e81d50012 0x49415a833f0fea) (w 0x148c28d83db02ca 0x13442ab847f011a 0xf6c034808312de 0x1bc33a81f7081e)) (q (w 0x1b22046c6bd0d7e 0x23429d8125805a 0x1bc33a81f70d72 0x1aac35e896f0d7e) (w 0x7ec05586b880df 0x25bc03783bd0aaa 0x7ac1a8406f8106 0x1b22046c41104ba)))))) (q (q (q (q (q (w 0x54429e85b50fce 0x1f344b782f10d7e 0x7bc35c81b103ae 0x23435d80830d2e) (w 0x18e2046c06f0d8a 0xfc40f5834b067e 0x1afc034849d08ea 0xf6c037808d0aa2)) (q (w 0x1f5a037c96f081e 0x63a01ec289007a 0x136415c87c10d4a 0xcf401e82870016) (w 0x13441ed840f0106 0xf41a6869a807b 0xf6037840f07b6 0x2a1c04183a50d2d))) (q (q (w 0x152435c85450d8a 0x1b244b785470d7e 0xf6207803d122e 0x286a037c2df0481) (w 0xb435c4083813a 0x2ae0168684811b 0x83a042c0850785 0x12cc32741278a8e)) (q (w 0x13f209ec81d0b66 0x7c402241518966 0x17e41eb8906808b 0xd241e38643049a) (w 0x20ac19e83890a42 0x2440cf4155902a 0x1af4185815b8696 0x24455780d082bb)))) (q (q (q (w 0x68c1a8857f0ade 0x124c037824d0c66 0x131c034845f109e 0x10cc0aa86bd02ba) (w 0x1ae440a86c70aae 0x19d40f886ab03ea 0xf4360841b03f2 0x55635f86c50616)) (q (w 0xf414887e91055 0x15fc41f415d867a 0x1140ae86bc831f 0x106c0fc8155122e) (w 0xaac033865e808b 0x492033c2fd0622 0x1ae435f841b122e 0x5560f886ab03ea))) (q (q (w 0x56448f82a90571 0x176c140833d1152 0x56a0aec41b102a 0x2544023800b083a) (w 0x19c40583810d0e 0x841c4858080cf 0x21cc1a584f10122 0x197c0da806e82b7)) (q (w 0x37c031845f05fa 0xcfc00580690572 0x9f40ad84c70682 0x57435e8067050a) (w 0x55436385570866 0x7c435580450d76 0x1afc0fc88150cea 0x1b1401e86c10836))))) (q (q (q (q (w 0x8b2022c1f50d72 0x1b2436384e10866 0x106c40a89710a8e 0x1ae4362803d0d82) (w 0xc72022c04503ea 0xf54005894d067e 0x210c35f8555008e 0x1a1c52180250066)) (q (w 0x101450e865f1146 0x15bc2e888351472 0xf94307860d0b2a 0x32c35581fb023a) (w 0x18e34b80570866 0x1a5c02b857f13e9 0xd44048886280cf 0x19c30783e3049a))) (q (q (w 0x1a5c0d886c10866 0x20ac1d6827e80cf 0x1b0421980670d7a 0x18b42e6800280cf) (w 0x8c408f8a470af6 0x15c21980dd0616 0x19c35f400383ae 0x18c0f786b90006)) (q (w 0x1ae2001c6970d82 0xf436081ef105e 0x18dc35540638d2e 0xfd400184af00c6) (w 0x1b0436280450d2e 0x11c0054003807a 0x18dc34b406392a2 0x1be01e86c100cf)))) (q (q (q (w 0x1bc53c888d0d71 0x1b0436280450d2e 0x1384416406f807a 0x25c435c86c90362) (w 0x25a403786bf0aaa 0x1b0400186bb0832 0x11434b86c5007a 0x176400088608007)) (q (w 0xdec1bf87270af2 0x23a42d885b50776 0x2182000c3930482 0x4343406f93c6) (w 0x7ec0d8821701ba 0x1afc2a486c90d72 0x106452d8969122e 0x11434b83f50522))) (q (q (w 0x1b1c065803d0d8a 0x7a446140018006 0x151c1a182791036 0x37e35e80dd0d7e) (w 0x37c35588711529 0x7402b86bd067a 0x11434b80010d76 0xc363803d0d82)) (q (w 0xe3f386b88003 0x16c43a187350339 0x1ae408e85b30c0e 0x1b241c980030d92) (w 0x106452d89170d7e 0x180436381b1003a 0x11434b86c50d72 0x1eb2001c03d0d82)))))))))) (q (q (q (q (w 0x1b1435c833d10e2 0x7dc00186bd0d82 0xf400086750f9a 0xf52000c0450d2e) (w 0x5440ee40038652 0x4743d285d2803b 0x1cbc1bc8466808b 0xe4c27086b5031a)) (q (w 0x47e2b385fe81bf 0x1d820a8c5b3113d 0x56e185815580ae 0x5c20aec0dd0d55) (w 0x1cac3ff4171817e 0x1afa0cbc4330c0e 0x420a84d112f2 0x7cc06e8674833b))) (q (q (w 0x404c86c881bb 0x1744128817c833f 0x181c39581330e86 0x20d42c6858b0b26) (w 0x9ac13884090262 0x15c27083f504d2 0x248c1e581b88267 0x17dc0c18a0b143a)) (q (w 0x1c9c2ca856f0c0e 0x4cc40085ef0bce 0x1054244806907ae 0xf4360811d0002) (w 0x1a60ce819f0726 0x287401588d11355 0x1cac2f48183106a 0x194c32a85950ade)))) (q (q (q (w 0xae02b811d0cb6 0x117c034844d01bd 0xfd402b802b138a 0x67401e86c1023a) (w 0x2012015c19f09c2 0x100c41d8131034a 0x16342f38653146a 0x19d40fb86b9008a)) (q (w 0x67c27083930056 0x420a848907ea 0xae01e86c1033a 0x2642a9808d0d91) (w 0x105401586bd0a5e 0x1aaa015c19d0002 0x1ed4419406981ba 0x23b4104819b03da))) (q (q (w 0x9a420481310326 0x11cc02b80b10e42 0x125c34340dd8442 0xe24264822101ba) (w 0x1b2407c89cf0a86 0x1b040f9867505ae 0x1ae401e806909f2 0x105401586ab03de)) (w 0x6fc19d0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1966311),(1,1153045213423599761),(7,153933305790469),(9,34155733401252737667211269),(10,3320765255824928448533),(14,14020912673431214268436),(15,12952928328),(16,9224371956382669381766),(21,8522958757092110278697),(22,69825498456117),(23,1010270297401675909507230244912),(24,1612345298024325127),(30,1892581),(31,9076811512392852275335),(34,229254952820777),(35,1286291),(47,140202833797270),(49,13490167942),(51,756673464459108405),(52,1026874047126208553),(53,126035128835731822978768913),(54,623994324093630017333208785044),(55,983027764680769056538171252761),(56,62871706577752443885592712),(57,108313439338637),(59,3579091736498750930966),(60,2951807853050911178760),(61,62569032400989367489888392),(62,38388006967749042118574128),(64,15369216133),(65,27203708975707365537128454),(66,4612122919274463797284),(67,77077101642721328830324868),(69,1761413),(70,105561639886901),(76,17114734823),(80,13209309965288424874031),(85,9371630589918488993816),(86,125907571744921),(87,115462211084421),(94,218254736023556),(99,14362542231),(100,3449191),(102,1153045214564720797),(108,1153045214095073433),(110,105325098501033239523875544429970791183187492652943470091345141785),(111,9445773365978193272873),(112,2878034374362090676251),(113,8560226112736668975239),(114,1139537164662710374),(115,2535603291982257610035363467460649),(117,13208332681418627137543),(119,3579082725447514112020),(120,423386195406520339),(123,812118891610239722694845186052),(124,1148550411634589793),(125,31133566403653505653219348),(127,508966136890007600),(128,2271852729299684337516471925555249),(129,1540282755714834454),(143,871547570758171728342870441988),(146,139644486819893),(147,139103322202327),(148,8560320698772861632646),(150,127558718603397),(156,1153060608398885064),(158,97020909196516916099153940),(160,1157563653169553473),(164,38388006967746293205286953),(166,8892375589155761168519),(167,1135037413527748783),(168,228706002411561),(170,609131486839280785675740586009),(171,11879637126),(173,609131486839352852615627350041),(174,8412152194057900466201),(176,33853944789819433645621292),(181,13134568224772871036973),(183,1387168612170965012),(184,3579060207452598640665),(185,77380587593335930254500013),(187,779213455983091860),(191,3542193739803633352731),(195,13209454080476299665487),(196,1153061707440529568),(197,59485508672314747789346716269643661385),(198,38388006895679900658032681),(199,238054401056788),(200,314463973687462303789534789676),(202,92370185085062),(203,1878069771674361892),(204,1153061709319946462),(206,1892448),(207,1892478),(208,208915598663771),(211,2211030262009598127979195036737580),(212,13577366650331427348521),(219,132506252460239),(223,9408947495606993559729),(225,4612194980717195395140),(226,132503634845841),(239,4169401057655868563476),(241,4612235510912603635741),(243,1927609366165757972),(254,15385134030717125541914),(255,1139542662422372509),(256,1153060609002578093),(258,279805582297442758076450619465),(259,3726548583401675685929),(262,119696643221686665119080477),(263,1153060607929049303),(265,4612140932571649646633),(266,1153060609002479789),(268,1153060609002422429),(269,7084410015749225414812),(270,175926222856209),(271,4169356013962476724249),(280,4612194980717128130589),(281,1585320401323032655),(283,2693517402824985837585),(284,1441214007528112169),(286,4685968442362645954608),(287,38387564232377725293699113),(291,9445818456959243444425),(295,8560320682280120287385),(297,1459208065542299657),(298,626470203840308022588076359832),(301,563012082002829357),(303,114362699792517),(304,8560320698774204096645),(306,125908510998661),(317,981902929958609095),(326,77380513756812893629374669),(327,1035950524204638342),(329,115154243088435036375621705),(330,119997989111268247358480454),(332,132506252402889),(333,1153045214564925641),(334,8302039253547704647825),(339,10920927384338698674184),(343,34155364466383357030309896),(344,224306412503116),(360,69827377684545),(363,314474552637028746873530753065),(365,2140029502325107515398),(366,1459210814321369092),(368,563017030140936221),(369,1603340847884836932),(370,968384434159108228),(371,1139548159779520705),(372,1153061706769506511),(374,56826586148181901351099326660969087020),(375,34156213124698790678741033),(378,436896997912944662),(387,1139536065151434945),(397,15369724105),(398,123709689569425),(406,1153054010859307209),(407,1013431975439212689),(409,1153054010858741905),(417,139104328884372),(418,1108009218089869462),(419,38388006967746290789105712),(423,1819630179841482793),(426,34155733464316877956522009),(429,119860794851527),(432,1135042911891398857),(433,74357276821027540949966995),(435,1013428127551529110),(436,3468379728163981434902),(439,864795044384989340),(440,20937876512142583823452369075241664520),(441,1265581320789745743),(451,4575211414528572620828),(459,14093884496543895789647),(462,14020097521898996146268),(463,139104731668681),(464,93394205601235258372005932),(475,123160269340877),(476,76775202269755489650253956),(477,1445725305884565583),(487,1013431975908974737),(489,9445818456958974943392),(496,1581096),(500,13134568224770857803817),(508,140754468503740),(509,13208377720165357707305),(510,140204713033950),(511,1212485),(512,83573018345605),(514,1387137824704405529),(516,1071984270166769830),(517,29319919473868719998050326),(518,1482899),(521,140204712927451),(523,1085494517682479270),(542,31133049917337438513209366),(544,2398360480549699772420),(545,4685936913317500362777),(548,124832438024648248009474088),(553,1153060608197116061),(556,76473413554713552789799069),(563,172879561192054989791622458052366028865544),(564,15238595941778422685775),(565,19647184611749197334495236),(567,1139543212715417788),(568,1842001386330562566),(571,1384472),(572,1148557009375387855),(573,77078356138428974425825425),(576,240188478467435059386320781341),(577,633902378470275652120437309614),(581,4169401061504159588393),(582,15053106167432971141196),(583,1819630179841876033),(584,6653432572926306143524798847303729),(591,9445881522749001294014),(597,1585320400316342301),(602,1153045213155139729),(605,1878068121400131634),(613,15090697708021584437268),(618,940872212958207072434334842909),(628,3468379728163712974868),(634,77380661402831324217852123),(637,1540282755446259737),(639,132506520920279),(643,15680241429890661425200),(645,1148540514956067020),(649,13154623641),(650,1769943792292634630),(651,140204713058509),(652,15237582624166085640230),(654,1771072098453726347272),(659,9445881516150522241184),(662,1153061708313116862),(663,17181769943),(664,9335160511064878801074),(667,139103590686868),(668,140202699579596),(672,9408979020254294057170),(673,9408924972660920139873),(679,106691504051670805972721673),(684,1085491219885859022),(686,216055242866692),(687,218254266122244),(688,34155954870293305093595158),(689,1783478785128718412),(690,222652312633348),(691,224851335888900),(692,126034243279441138448408582),(693,38387195225429859092668478),(694,255046176679795866753950859272),(695,3547445),(696,15385147562958699012137),(697,1585336894333083677),(700,3449113),(702,3514649),(703,3547417),(705,1143998427991883804),(707,1139523418888609949),(708,4685981958111477899312),(711,3449129),(712,292760365736050708),(714,3547433),(715,15385071001762416197637),(716,217707194990636),(717,572008834085068820),(718,1842034374364053553),(719,191870819483724),(720,34154552665510234036535304),(722,623991300413729154540505931863),(726,2140029502323630850052),(727,222657145061452),(733,3547457),(734,4686036006804967432240),(735,572025879401078832),(736,3252549),(738,14093884498193834369086),(739,1026935627428962436),(740,139104395993248),(742,3449161),(743,175929444278289),(746,1153060609002791112),(747,9372081021902459297862),(748,217709342736460),(750,69827377725505),(751,140202833862860),(752,125358420099272),(753,17114833084),(754,292768064196722724),(756,3449175),(758,3514711),(760,13490135173),(761,4575211414528773963804),(762,93089243672388033121927172),(767,15054128499942889365591),(768,4612194980714980483113),(771,3416421),(772,34155733495824480477560849),(773,3481957),(776,1711436586065731685),(778,732933046185684404675587416102),(779,3481959),(783,9334863232799689334808),(784,175926222888977),(785,16576921702),(786,76171182117838041390915780),(787,37783101313559910500605981),(791,3481969),(792,1603362837983027236),(795,563012082606710825),(797,1720444885033214017),(798,9445872513900076630220),(799,140754468864148),(802,163281033789460),(803,4612235513111626752041),(805,14094180505),(808,1261055727171215367),(821,1085495067304075400),(824,140202833682592),(825,4612194984565083217961),(842,1878069770264682532),(844,4612122911576070422557),(846,14899929220),(847,391842307055493139),(848,4612194981816908029988),(849,436899747228860438),(850,13154820243),(851,138546786926616),(852,125907571605652),(854,11807303351597028188180),(855,139104395911369),(857,194072191664211),(858,572025878663102551),(904,12618036868861838114889),(905,1035951624051941576),(906,2892057),(907,1720444885033271358),(908,1794196),(909,34156213174253781957345348),(910,3468379737509561810964),(911,3468379737509561810952),(913,1878069770264682516),(914,1148536116574019782),(915,3383639),(916,30528845324997551448104985),(917,3416445),(918,3121505),(919,4612235513113774637133),(920,1035949974515990728),(921,1153061708313116883),(922,17046183999),(924,10537312390),(925,3579091736498683846664),(926,140754468380829),(927,140754468831380),(928,14899929286),(929,3383679),(930,3137917),(932,115462211281029),(933,436899747497435206),(934,38388006967749042118557776),(935,1387154318519672857),(936,17114833132),(937,1585335794821365789),(938,141295566454848),(939,140754468921580),(940,1612349146651205702),(941,140204712665245),(942,3121473),(943,141304357945408),(945,10920801290145732263953),(948,4686022494356415168604),(949,210562987049040),(950,140204713099496),(951,13134644792563942072388),(952,1049444273005002792),(953,3579091739247999860806),(954,3514721),(955,436900847075991614),(956,633901773896658352168356274390),(957,810733705035423879),(958,77380587633869428358938834),(959,1724931989905834064),(960,115465033918161135642271766),(961,1761428),(962,14094541001),(963,17114734821),(964,3137857),(965,140204712927420),(966,4686036006804967432230),(967,13758963860),(969,2693440830086247030804),(970,9335079440222996930717),(971,3514653),(972,226505905651792),(973,3320765255823988736044),(974,12147925126),(975,13134545706772720951337),(976,900803498021822473),(977,132506252427473),(978,3416373),(979,125907571548307),(980,112713432014995),(981,4686036006804967137321),(983,3383655),(984,140203907653857),(985,123155570753576),(987,10920801280799883444249),(988,572025878327337022),(989,37783433305389451108974621),(990,4612235508163019046932),(991,1711437685778554909),(992,125908712800453),(993,1612349146651058246),(994,1261037034399662085),(995,14093884496544566927454),(996,1253428),(997,135256105328833),(998,426008),(999,631423777459952433327421112520),(1000,9445872508951535780027),(1002,1787969185918369801),(1005,14161658060),(1006,122060220309636),(1007,14429692038),(1008,13245334269153927553118),(1009,1387164214124494889),(1010,29319956358351318570876972),(1013,3579082725450735730696),(1014,3579091732649990471688),(1015,9445881522749001547998),(1016,3320765255824928448516),(1017,4169401060404648001544),(1019,139100905971886),(1021,563017030140936284),(1022,563017030140919888),(1025,1823973793681547270),(1027,940931148534558578333876600897),(1028,208915733127260),(1029,563009333559525456),(1030,131956697178221),(1031,563017030878896190),(1032,292768064196722708),(1033,1585329197751697481),(1037,1761476),(1038,563017030878896176),(1039,135254360244374),(1040,69827176415297),(1041,34155733464316878292066329),(1043,1711436586065731629),(1044,34156250045217882449068076),(1045,1818839),(1052,99135717629532080812924953),(1054,193520556695625),(1056,34155733401264832295149588),(1058,12101573072442572193860),(1059,1878069771338817604),(1060,4169459609949992255536),(1061,4169401061504159629380),(1062,1148557009711145182),(1064,140753999110345),(1065,1794244),(1066,89464680070542517336350758),(1067,1144037465621446861),(1069,15237474527328594370598),(1070,4685896368825488023572),(1071,3481897),(1074,34156213174254881670037540),(1075,9445881522749001547966),(1076,871547570167862399491385966636),(1077,30527332525343722908581896),(1078,122414069741441198682423302),(1079,1261048031395127301),(1080,1720341),(1081,119860861976777),(1082,21475876929),(1084,1153045214363574432),(1085,139103590686908),(1086,423386198627786759),(1087,138004011778248),(1088,1013430327111630998),(1089,9335137996365948010660),(1090,38387564200847577683836969),(1091,1612349146651205670),(1097,31131979875570177766735876),(1099,679957),(1101,1261030437598470149),(1103,175929444278313),(1104,3023129),(1106,14094344349),(1107,7674777890300112208007),(1108,1148536116574019785),(1109,10920936384940078211079),(1110,13208440776058035019846),(1111,1761301),(1112,3137817),(1113,1720389),(1114,1711437685778686053),(1115,14429888540),(1116,208915598639163),(1118,2804229396311381688324),(1121,1153060606586691772),(1122,8486403073003550941265),(1125,21475369019),(1126,1261037035473543173),(1127,175926222889001),(1132,14094897809208564785231),(1136,9408979023553701355727),(1138,572024229194113086),(1140,436900847075991600),(1144,3320765255821304053764),(1145,292768062317445140),(1146,12101519029247312207942),(1147,29319919473868719998050324),(1148,9076798001593969737874),(1149,1040451374180524229),(1151,69827377766492),(1152,702630269534609502),(1153,140203907678423),(1154,9371454952833704009769),(1159,77380587633869427754811593),(1160,77380661420845722727334094),(1162,17114734824),(1163,17114833128),(1165,1067478469435760772),(1167,140202431144134),(1168,1076486768202145926),(1169,1585320401457192977),(1170,1139548160853377249),(1171,1153060609606951141),(1172,31133418946813199999639560),(1174,3579091739247999860758),(1175,572025878663118877),(1176,563003286044246099),(1177,15237474527328594444361),(1178,74357424376962982666748038),(1179,14093884491596093440065),(1181,1842020078028251140),(1182,196266382622740),(1183,140204712902846),(1184,15369650377),(1187,3579091739248268337174),(1188,563012082338472009),(1190,1720453),(1192,13490167941),(1195,15369576596),(1196,1153060608667033757),(1197,1153060609606557853),(1198,125908175888532),(1199,238047824592916),(1200,2924853),(1201,1108003719927685270),(1202,14899929238),(1203,17114734793),(1208,17114661089),(1210,1080994217999245484),(1213,132506722246871),(1214,29319919473868721944338457),(1216,9335137999112780685444),(1217,1261048029516054545),(1218,14430085321),(1219,14094147737),(1220,14429692057),(1221,8892375592454497796232),(1222,9445881516150320914622),(1223,138003609215111),(1224,9445872500153832145056),(1226,140754468610253),(1228,108211479504872670568833097),(1231,37783101318059662709833774),(1232,15369691337),(1233,1108007568822427798),(1234,70126147096801536703266948),(1235,140204713058533),(1240,1153045214564835529),(1242,123709689569481),(1244,122106193677446371529293844),(1245,107599010140683813456879657),(1246,3800466176181677662233),(1247,6641530511650326749316),(1248,1261030437329993745),(1251,594280739471172763566899650624),(1252,17114661057),(1254,1581080),(1255,140203907670242),(1256,131957302001805),(1258,524312),(1259,140752589545632),(1262,12618036865012607426579),(1265,1540282755445891091),(1268,139652338819167),(1269,12101528030949210136644),(1270,1044961022799651021),(1271,4685981958111478079561),(1272,238710573137821704),(1273,1720444884026613847),(1275,193520556818509),(1276,139104396050647),(1281,124826276812127629019258942),(1283,4169450593402942373936),(1284,423386198426460168),(1286,911158024868833601791323349031),(1291,32644723813294625893433412),(1299,208915598770235),(1300,940872212773654052858824605740),(1301,14093884498193834369118),(1302,9445872508401713029320),(1303,1819524072808636460),(1304,436899747228958745),(1305,12987016787982040137801),(1308,10920981420936351916049),(1309,16980517095),(1312,139100905013276),(1314,217707664891948),(1316,1153060609002873057),(1320,12618036865012607639574),(1324,4169428084752130891798),(1327,27204041026120535947534340),(1328,1441221704109383721),(1330,4169292959166962499601),(1331,1153054010859167904),(1334,153937466564628),(1335,1153060609606402205),(1336,13209454080476500992079),(1338,15637282916),(1339,15637184584),(1340,1581108),(1341,140753999012041),(1343,1860056473280561246),(1344,279807698323486957053413761044),(1346,1153060609606852813),(1347,1031394141240418401),(1348,15054128493344745832477),(1349,14093884491596093415511),(1350,34155733495842073737371668),(1352,1253440),(1353,1878056573507805204),(1355,3726571094801937276948),(1356,11363649242107593523206),(1358,1819630179841482796),(1359,139104731594977),(1360,9445872508401713111244),(1361,572019281995948105),(1363,1044949476249731207),(1364,12618036868861837647879),(1365,72543813890236556329541705),(1366,89168609702038896378003462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743075,get4 s2743075 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743075 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec36482d70d71 0x1aac03481ef01be 0x1b040ce80010056 0x1cbc233402b807a) (w 0x37e3238393031a 0x132417080dd0d0d 0x14ec4e785430712 0x15c06f86c901f2)) (q (w 0x7bc19c86b90f9a 0x420a86ab00d2 0xf436084f9033a 0x23c2034c02b0962) (w 0x1cbc43e873b013a 0xce41c9805710d6 0x12e40ce819f0676 0xf4360802b0962))) (q (q (w 0x154c0fd40dd80d2 0x32c06e86bd0a5e 0x75c0a38001082a 0x182c31840dd80d2) (w 0x1f8c34385a90152 0x47406e86750f76 0xac25c84b100d2 0xae01e86c1033a)) (q (w 0x294480406987c2 0x1aac04c812481bb 0x1a5c03486b903e2 0xae0ce80010056) (w 0x1a618b83230571 0xb40f188b70d55 0x7c35c819d0e6a 0x26436484e10912)))) (q (q (q (w 0x266000802b0d7a 0x37e15688fb0555 0xbec0ac80370329 0x95c15c8475082e) (w 0x1aec03480df054a 0x4c600084150056 0xd4400c80dd0015 0x37c09880390542)) (q (w 0x1b241c984e1082a 0x1a40ce809901f2 0x376000802b0d76 0x4fc15584a10811) (w 0x2a414281fb00ba 0x11c1a5800b0162 0x1054244801f015e 0x1aec00084d110a2))) (q (q (w 0x374057c901067e 0x3e436484e10726 0x2640ce80010056 0xe24057819c81bb) (w 0x14ec36484e101ba 0xac35d84d110a2 0x53c25340af8002 0xdc0ac81570286)) (q (w 0x1a423a841701be 0x14ec42b80af076a 0x105401e84d110a2 0x1aec27c819d077a) (w 0x2641a980010056 0x28ec363402b81ba 0x1c5a000c0010056 0xde11d802b8f12))))) (q (q (q (q (w 0x19b201ec091152d 0xe2c081406994ca 0x2be0f886aa8133 0xd0a06ec8271451) (w 0x28b41ea40df81b6 0x7ea06fc0df01f3 0xffc423410383ae 0x14cc0cc41318866)) (q (w 0x4fe1d6869c8267 0xa0a1c7330695 0x2c435540038212 0xe2c1bd89468163) (w 0x55e1c48964829f 0x5661f482bd0935 0x1f520bec01f0d95 0xae206ac0d5012a))) (q (q (w 0xc1e889d70752 0x60e3a288b48007 0x125424d82bf1051 0x13044a0890e831b) (w 0x17120c9c4dd097a 0x65611588750f12 0x97418d89b50559 0x10dc09088648337)) (q (w 0x139c3b4419d835a 0x1e0038400833f 0x13d20d1c2b51541 0x6e600084cf0752) (w 0x1fba0e9c7c11035 0x135c1d9872505e6 0x41c0e4807083b7 0x41e1d483d080e3)))) (q (q (q (w 0x142a0d0c1a1100d 0x135c23c884d0a2e 0x79613784488393 0x21ca0f5c25d049d) (w 0x7b648f833d1152 0x6da0f7ca670571 0xde43a541f18756 0x7d63ea87c483e7)) (q (w 0x12e40e7818505d9 0x1ab41bc823b0482 0x1c8c39385b903ba 0x15dc2ba857d0f4a) (w 0x8ac1cd802a83f7 0xdf4391402b90ea 0x202a101c57703f6 0x1f3a104c3090872))) (q (q (w 0x1dca10bc2b70762 0x7ec06b422d9262 0x138c1bc87fa83f7 0x9264988a30845f) (w 0x78e0f184b31021 0x802125c44b08dd 0x75c0ea42018a9a 0x2d60eb80b483ab)) (q (w 0x1aaa053c0a70d55 0x2cc35541e983d2 0x82e10586aa8167 0x4ba095c1d70255) (w 0x1fdc355412f83ae 0x94645286aa849f 0x1aaa135c40d0d55 0x1e7435542718e92)))))) (q (q (q (q (q (w 0x2b605686aa84f3 0x1aaa13ec1d71349 0x1cf43554215842a 0xa060eb836e84ff) (w 0x86a130c2610d55 0x75c30f421b83ae 0xa1e0eb89be850b 0x1aaa0ffc1ff0d55)) (q (w 0x75c12a42898d4a 0x4a609486aa84ab 0x1b2145c1d70ef5 0x75c0f5406d83ae) (w 0x7ae1d789b083af 0x16ca150c1310b65 0x1012154c89f0e46 0x7ac15c42b392c2))) (q (q (w 0x7ae3c7853d0372 0x4f60da813d0b9d 0x9e409484c712b9 0xa2415282ad0072) (w 0x6d61c985188253 0x822090c1210d41 0x15e4037420986fa 0xd3c2d885b50e4e)) (q (w 0xdec1c985af0bb2 0x200c078406f86fe 0x28bc2cc86510abe 0x233c530889b044a) (w 0x1bc1dd83730476 0x24c078406f8726 0x9e625882e08127 0x763d2872b0039)))) (q (q (q (w 0xd0414580190015 0x664a0819b12ae 0xa1c1b380210571 0x261419e84bd129a) (w 0xd1413d83648043 0xae201fc03f018a 0x31614183671102 0xcf401fc4d3007d)) (q (w 0x844d1419b930a 0x2241b382b9074e 0x66c4c2800904d6 0x2c06180c48013) (w 0x864c285f10146 0x8400480a5007d 0xcf41a58985067a 0x8600f86d48013))) (q (q (w 0x206a01fc16d02d5 0x24237808b1302 0x111c21083ee8113 0x60c2e240a384b2) (w 0x30e0d98848814b 0x642062c3890915 0x5ae11d8a61119e 0x60e0fc842503ad)) (q (w 0x46c25b83fb0be9 0x6460f081dd022e 0x12020cdc3810e45 0x60c05641d786f6) (w 0x60e18c88a6815b 0x131c1a0812d0169 0x2b412e834906a2 0x262c15c412d8842))))) (q (q (q (q (w 0x9f400580a300ba 0x20402384c7067e 0x4b4210825d0692 0xae418b80e28147) (w 0x28c144800a81c7 0xc8c553412d84ba 0x131c13840e381c6 0x38c096425984c2)) (q (w 0x1084051825904ba 0x2fc35e40a38636 0x406080824081c7 0x60a096c8b101a1) (w 0x1d0c3c0405b80b6 0x22844e041838e4e 0x9660d983110936 0x986265865108e1))) (q (q (w 0x1f0c1ab42718bfe 0x118c13a87270f5e 0x3c08f427d8722 0x17b4554857d0eea) (w 0x19644f98386801f 0x24b42fb85ed13ee 0xe4c230818306b2 0x11840c1411f94b2)) (q (w 0x1dfc49b41838726 0x76e0ed81d28513 0x14cc13d8a7b0345 0x1e14269839f03da) (w 0x193441341ed867a 0xa96270856f0742 0x1722099c4cf0265 0x2fc38e42b58c96)))) (q (q (q (w 0xce01982da856f 0xd6a15ec3010925 0x13141af83cd051a 0xb060008712851b) (w 0xa6a0d0c2d90341 0x21fa14dc53d0372 0xb161fc85091186 0x13ac24182810a11)) (q (w 0x4421a88bc8597 0x22b2166c3e707ca 0x20f43f242d78fc2 0x224c07542d990d2) (w 0x73c0e8811b0322 0x3ae0ee81e1096e 0x64604e804d13e1 0x15ea057c0af0d2d))) (q (q (w 0x1e4c06b83f70a0e 0x7460d880571082 0x1412169c43105a5 0x24407542df8efa) (w 0x1b0405686ba85c3 0x19e23b806685db 0xa9e08e8645054d 0x1ff2178c3810a01)) (q (w 0x1dbc38442f98702 0xbee387870d0e06 0x1cc20dcc53d0371 0x436143018002) (w 0x85e26b82168623 0x2442038c32b00e1 0x28c1b043138002 0xc5e0478362862b))))))) (q (q (q (q (q (q (w 0xa190c3910e75 0xa741db40038212 0xc8e21c8490853b 0x69a12ac00904a9) (w 0x10d40ac416d82da 0x69e25e828c82b3 0x1a5a11fc461047d 0x10ac34b41f983f2)) (q (w 0xca62138696851b 0x1a5a19cc42d0d2d 0x6f434b41c7838e 0x6ee0dd8696837b) (w 0x1a5a030c0610d2d 0x17434b405980b2 0x4ee09d869680bb 0x1a5a032c0650d2d))) (q (q (w 0x51c0a2415f82be 0x4ae0a3812a828b 0x10ba0e5c1470395 0x51c081433f828e) (w 0xfcc0bd812a8207 0x2b4365414787de 0x188454e417b8da2 0x1b3435786ca868b)) (q (w 0xd36010801f0dae 0x1b4a1a7c4ed12b5 0xd5e000867f03ee 0x33a119c3030465) (w 0x61454c80490062 0x203c40e85770c26 0x77425983d9003a 0x4d400b80f68063)))) (q (q (q (w 0x163c4ee87b702a6 0x20e402b826f0bd2 0x118c15e40178b9a 0x3de05f86788093) (w 0x21e4a88087123d 0x426e833f03f1 0x19402e800a830b 0x17341ff829680bb)) (q (w 0xcf40ed406580aa 0xa5e07080ec83b7 0x289c27181190319 0x10cc30881970ce6) (w 0x18bc2d9872b0362 0x51a08cc89f0b6e 0x5e40974147898e 0xec020815f00fe))) (q (q (w 0x14198814d038e 0xee081828c800b 0xcf449a404193f2 0xd401c881e829b) (w 0xe655586f4806b 0x5820bcc4610549 0x51c1a44161858e 0x12a20a3c42504ba)) (q (w 0x5ce24381730396 0x12a2011c0230255 0x7ba0c6c327089e 0xac20cbc3d310f2) (w 0x24841af41c78b3a 0x14ac29684c5131e 0x26d41ea41cb89ae 0xa9611182d883df))))) (q (q (q (q (w 0x16602c80610015 0x21c17287a904f5 0x6a4075406192a2 0x8cc14b40878616) (w 0x79c11385f90f2e 0x3ae1c081e30e46 0x1b2426983390ed9 0x7e433a42338d76)) (q (w 0x16ec2b786ac84f7 0x196c46c8186852f 0xae20c3c6030c32 0x1294261847d13da) (w 0xa3429742bd895a 0x207a172c54505b3 0xf1c1348603031e 0x1aec0c7c30b1096))) (q (q (w 0x9341c484d30663 0x11621acc9890cea 0x14c40ea816502ce 0xf7415582eb0572) (w 0x26144d083390506 0x24401a86c506b2 0x206c3c187df008e 0xb9426980011056)) (q (w 0xb2c22b821a82cb 0x4cc2f185330a72 0x72426980010ea2 0xae41ee831682cf) (w 0x5344b189851342 0xcf4143828b016a 0x1e0c4a681f9029b 0x59400084d3067a)))) (q (q (q (w 0x35606a88f282cb 0x35405c81f50179 0x15e43ba883d0bb2 0x2e611d85b50b72) (w 0x9b402485c10645 0x9040d681c7148a 0x17f42dd85cd0c5e 0x12611186030bf6)) (q (w 0xe2426983310d89 0x24440d882b049a 0x1e0c05486750f06 0x14e42ab40bd8d0e) (w 0x134c19c84dd04ae 0x3541c080bc81ab 0x8d41de882b1036 0x1c2c0c786a6817b))) (q (q (w 0x24406a80bd0dca 0x206c3c18389049a 0x8d426983bd1056 0x2e402483c6817b) (w 0x267c07f40498616 0xe641138223038e 0x12618580490172 0x1b2205ec1650179)) (q (w 0xb405e828d1206 0x102c4668440817b 0x180c17f83990afe 0x88c11382a50f36) (w 0x15c4f881170172 0x47449e879e8173 0xecc3e086df02cb 0x2e437086e7042e)))))) (q (q (q (q (q (w 0x2441268001005a 0xde4415881b0f06 0x49205cc0bd06fa 0x20ac40d82570a72) (w 0x2a433f40b98172 0x2a434641ad8d1e 0x160c34241c78cfa 0x98c29c802d03ab)) (q (w 0x2440d68165038e 0x20ac40d8783049a 0x2f41c080b90002 0x6b60d882068173) (w 0x26240b3802d0e11 0xe2404888f70cfe 0x411a882b0f06 0x2a1429c41c78616))) (q (q (w 0x7d627581330a66 0x1c1c05e81c70dc1 0x71e00087050172 0x268412682070df9) (w 0x438281b11036 0xee20e3c0bd038e 0x206c4a6852f083e 0x1abc2a2833d1056)) (q (w 0xef438381c70392 0xb7a0e3c0010172 0xcf4275853303ea 0x6c42c441c98d92) (w 0x1b1c01681c8840f 0x2a408141c98172 0xfba141c7830437 0x249c26188830046)))) (q (q (q (w 0x8d414180bc8047 0xa1e20f89f88507 0xcf43c1894d0299 0x27e20a6c4d30002) (w 0x14ba152c48914ea 0x1c0420f81418282 0x592152c14d054a 0x206c3c1824d0122)) (q (w 0x2f414182a50557 0x2e60e481c70172 0x151420f84450045 0x65c07a80888047) (w 0x8c15586f30f06 0x2f62a2821902c6 0xb62072c0e50de9 0x40728545017a))) (q (q (w 0x39600486be817b 0x26240e3c2350205 0xa0e12a86f28393 0x134c1948a9f0d7d) (w 0xa9412a86be854b 0x2f40e48989054b 0xe242cd40bd8172 0x1bec3c386f28393)) (q (w 0x13fc1d687028557 0x19a2155c1c90556 0x217c37081090ec6 0x16a414c8551032e) (w 0x4740b281e10dea 0x1e0c12680910556 0xa66000882b1036 0x91e2a882470581))))) (q (q (q (q (w 0x25ec35f42ab8ab2 0xa6614c82c1851a 0xc2165c1650e05 0xbec219860f0ade) (w 0x1c3438181d50dce 0xeb43e081c90e12 0x1afc00483ab074e 0x206c3c1824d0122)) (q (w 0x1b1c07480011056 0xba40d383128063 0x14f40dc83ad079a 0xc614c803083ab) (w 0x1a0205ec0b9017a 0x40ea42998f56 0x121c0e2818c83ab 0xa040b984ef02d2))) (q (q (w 0x112c193824b124a 0x59c00081f10572 0xaaa0b3c1270a8e 0xeb40ea83cd036e) (w 0x2f40a641698a7a 0x107c4fc814082e7 0x1bec11588850dee 0x59437982630a72)) (q (w 0x9341c480010dea 0x206c3c180910f66 0x1f0406f41419056 0x364093881b0012) (w 0x8d40b380d98a8e 0x8ac457885c81bf 0xae419383cd0712 0x59e0f88551048e)))) (q (q (q (w 0x2443e081650dfd 0x1e0c1d583a7049a 0x59c3d5882b1036 0xe9c3e086fc82cb) (w 0x20ac40d86010756 0x1b1c0b381650e0a 0x37e0a0800101be 0x93404887c10595)) (q (w 0x206c3c183ab074e 0x406f87091056 0x5cc0fc814102d2 0x65a05cc0b9017a) (w 0x1e0c044854b01ea 0x199c1868154817b 0x23140aa40df8cfa 0x406f80fb06ae))) (q (q (w 0xee206fc29109a6 0x1ae43e5801f0522 0x134c19e881b129a 0x50605c84890a1e) (w 0x55649384450579 0x1f1a0a0c1411055 0xd3433a86c3025a 0x1e544b18291016e)) (q (w 0xd3c26f83eb0572 0x25644ad85870a5e 0xe2404886b90a92 0x20ac40d8783029a) (w 0x405c8353067a 0x2a32096c4f909a6 0x21c36541658736 0x1dbc36887711342)))))))) (q (q (q (q (q (q (q (w 0x15bc30380c90c5e 0x196c32986550cae 0xe2412680910f8e 0x20ac40d87830a5e) (w 0x1b54369855709c2 0x405c86cf0dae 0x59435d41678a1e 0x1b020b2c9a10d8a)) (q (w 0x1b1436186c70292 0x20ac1c4800102ca 0x19e20b2c7830122 0x15bc064862f010e) (w 0x196c32a86571342 0x1a040a48a2b0cfa 0x40b2867f0d06 0x20ac1c48141025a))) (q (q (w 0xf8435f87830122 0x21e0a0812d02ce 0x4b6364875b0d0d 0x149426681cd01bd) (w 0x1c436481bf0952 0x214448d82670b8e 0x154c00f83dd0a5e 0x93400084890f96)) (q (w 0x2c26980351036 0x2440a68047129a 0x1c619e882b0f06 0x14e4386818f0dcd) (w 0xe2426989a104c6 0x24440d824d1056 0x95c19f40df8f06 0x1b2429f85390a5e)))) (q (q (q (w 0x20ac40d807101be 0x9cc04140718002 0x1c41f0408384da 0x21c05c86750d72) (w 0x13b40aa40718d7e 0xbfc3b58396810f 0xe9c1d581d281bf 0x5561f086b88283)) (q (w 0x26420b2c1a705cd 0xae40a6810b0422 0x409381650756 0xb2440d41278aaa) (w 0x275c1ea88790572 0x1c42aa814d0216 0x5960a0882a80e3 0x1c605c80710d71))) (q (q (w 0x1c40fb80b90d71 0xf0c0d083c880e3 0x15fc39585b90c06 0x263205cc5770afa) (w 0x14406741678766 0x4c60488130819f 0xf1446782ff01c1 0x1dd42d9822701da)) (q (w 0x79c0cd81e30f2e 0x5ce1cd828881c3 0x8ac404875d0471 0x63e19484dc831b) (w 0x207c13488b31089 0x3bc2fd80b70b9a 0x1c419e830b1026 0x19d436288af09a6))))) (q (q (q (q (w 0x2dc0ab83c281df 0x2de39180d10bf2 0x1aea0abc53303b5 0xf842ab40ef81de) (w 0x69e07782a48343 0x1b0c36481950d71 0x1d320dbc00107c2 0x1184219839d0526)) (q (w 0x1b4436c86d3037f 0x6de0db86c6839b 0xf840e9c5dd0da9 0x6de36381b70e1a) (w 0x1afa003c007027d 0x3bc0d381b702d2 0x1c02f413f80e2 0x22c0a087dc800f))) (q (q (w 0x17e19e86bf0696 0x5a6369818d0e11 0x16820d3c0ef00bd 0x4740df8755115e) (w 0x1bd437b86fb0de6 0x1c0a0dbc0570002 0x5a40e68601032a 0x5a40e9870c82d3)) (q (w 0x6dc54f85550d8e 0x1c40d3833f09ba 0x409f80ef09a6 0x5960b2867a82d3) (w 0x19f412a81bf0d8d 0x1a0433d868502ca 0x3bc03881690cfe 0x1afa0b4c6bb0002)))) (q (q (q (w 0x90c1e840ef81de 0xeb429e81cb0206 0x4fc0b480ef0002 0x1b0a09fc1f901df) (w 0xc2c00086c902e6 0x1b1a0b4c6bf1522 0x1b2406c8173831a 0x3bc09f81691522)) (q (w 0x61206cc6c500e2 0x85c269853302ae 0x21c415441578002 0x2a440ab833d0d8e) (w 0x3bc03880d90d8a 0x14ba06cc6bb027e 0x1afa077c3390342 0x3641488233005a))) (q (q (w 0x2406c815501de 0x3541a440ef81b2 0x245c4b880610e82 0x18619e83e10672) (w 0x35619c89170d8d 0x3ac07e83090789 0x79c2fc879701da 0x1a1c04d81e30336)) (q (w 0x1afc06a825b00c2 0x55433a833912e2 0x1b1406c80ef00e2 0x29ec2aa810280c3) (w 0x29fc30240d589a6 0x93407d879f0966 0x84230839b1036 0x22bc4d086c10522)))))) (q (q (q (q (q (w 0x1afa075c6c90622 0x3ac36386b9024e 0x400486f481db 0x203407386c081df) (w 0x3bc23086bf01aa 0x35627082910042 0x354073c0090df5 0x36403880eb01da)) (q (w 0x1b2401680d580c2 0xa0c11f86f481d7 0x3ac4d080010012 0x5cc06c806101aa) (w 0x35606a806100e2 0x1bda076c0090cf5 0x3ac06c80d50012 0x35606c80eb01ce))) (q (q (w 0x8436386370d81 0x71c4d081ed0522 0x18606c806101aa 0xc4206ac0d9015a) (w 0x39454881f9120a 0x39e36280d900c2 0x1b0430081ed0d8d 0x39c36281f91522)) (q (w 0x18606c806101aa 0x1b1a06ac7950299 0x1c436480d511fe 0x154c2978061083e) (w 0x42c0a640d580c2 0x35435f8553032e 0x3560aa810300c2 0x36623c85170571)))) (q (q (q (w 0x24433a8a970d81 0x55426987cb0f06 0x39e0308489003e 0xcf401ec03d0695) (w 0x1b2c33b87870da2 0x1840aa80d501ce 0x13fc09286be81ab 0x3ae2ee86c681cf)) (q (w 0x14443d780830eb1 0x190418280b7071a 0x1ee405c87fb0d82 0x1b1c27088090ffa) (w 0x1b24041c0010d86 0xb0407382e50d76 0x8d402040ef8cea 0x3ee06a804180c2))) (q (q (w 0x1592041c0710105 0x254517858d1156 0x1ef43dc8695013a 0x1b9408e821309c2) (w 0x3ec04186e10dbe 0x18407780e70002 0x1c0a041c0d500e2 0xcf404186e7007a)) (q (w 0x1c403080ef01ce 0x2f40a6403d81aa 0x1c402080ea8107 0xc40a6404181aa) (w 0x18402086fb0106 0x2ac018c03d01aa 0x1774341403d81aa 0x1a1401e867b0106))))) (q (q (q (q (w 0x1c403080d50062 0x8d401d89028063 0xc6030803101aa 0xa4401dc01f0d71) (w 0x1060308489007b 0xc2041c01f0205 0x49416040418082 0x356016870e8157)) (q (w 0x90446588ab08d5 0x2dc2d9858d012a 0x2e4466811d0ae2 0x35401687090e06) (w 0x2ac35780010146 0x242ee86fa8157 0x10405586af0d8e 0x106030803100e2))) (q (q (w 0xa4400f802d0ced 0x10407686850912 0x10a448180610062 0x2a4200fc0610062) (w 0x192c0cb4031824a 0x10635f833d0aa2 0x38434340ab8062 0xe2415d80910152)) (q (w 0x59c0e582b90696 0x1142d9823b0442 0x2a4436386bb0d82 0xcf448180d9051a) (w 0x2ac10b87870a76 0x392020c0410002 0x10a448180410062 0x1c4030801f0082)))) (q (q (q (w 0xb1c161871a803f 0x1c6a018c3870be6 0xe0a020c2c3057e 0xb1c02040618b3e) (w 0xdac1c980608083 0x16bc04d89b880c3 0xb6a018c0410062 0x3240e788870142)) (q (w 0x195413b85bb0976 0x2a2c16b865b0ca6 0x18401884e706da 0x11841ec8041033a) (w 0x165c3f8876e8063 0x10cc06885770c0e 0x192427280dc8083 0x1c6c30584651052))) (q (q (w 0x1861ec843305c6 0x94c2cb85770f89 0x48403080150fe2 0x296402040618866) (w 0x3c30682e28083 0x10cc0208095002a 0x11c4274400f94b2 0x5643e82f50562)) (q (w 0x10613e83030f31 0x1c64c187151245 0x1c42055c3950e51 0x15d43d287270e9e) (w 0x28bc50140b78aee 0x83430185f7052e 0x2dc06b886d0faa 0x2ec060809b0726))))))) (q (q (q (q (q (q (w 0x80c3e240b7887a 0x5449d8471009e 0x37c43e837d0562 0x13e27083930d6a) (w 0x1e943938a5103b9 0x32606985770aea 0x16e43568a9902c1 0x15f43d28723003a)) (q (w 0x402069c0d70aee 0xf1c4fb84690ae6 0x16ac3d287750b66 0x8a41128a990b46) (w 0x1e940b740d590ba 0xd140d585b30b7e 0x12c2af85650b32 0x1efc3968a328097))) (q (q (w 0x1acc10240d98702 0x24a206ec30b0782 0x1dca06fc055061a 0x15a2070c38104f2) (w 0x56442a81530052 0x16dc303858f0c5e 0x6c444f85b30b6a 0xea418e4029823a)) (q (w 0x542072c3d107aa 0x2a1c36240e7808a 0x1a4c4f7868881d7 0x1b6a076c6910d1e) (w 0x1bb4378868b01b2 0x40ef870481b3 0x9bc15b40ef8136 0x158207dc09b01de)))) (q (q (q (w 0x2a8c37a40fd817e 0x1bdc36e86fb0203 0x1c3406e86e6824b 0x3b41c0892f0e12) (w 0x49e000801f01b2 0x1a2c36d830b05f1 0x3641c984e10dda 0x1c2a06cc6f10dde)) (q (w 0x41c981270b4a 0x366364801f01b2 0x1af44f780ef0509 0x3ec34040ef803e) (w 0x7c35e839301de 0x400f86bd01da 0x27a407e40ed8d76 0x1a14384870d0dce))) (q (q (w 0x7c35e800101da 0x400f86bd024a 0x1fcc257854e81db 0x36607680d881df) (w 0x1bec37480010201 0x7c06c86f70dba 0x401689c681b3 0x1b2400f86bd03ee)) (q (w 0x2ab206cc0d90d7e 0x180c2fb84490afe 0xf1c4be80bb0182 0x1b0c1ca826f0ac2) (w 0x1b1418580010cea 0x4ca05dc01f0d7a 0x2fc21e40ed8712 0x3b6076856081f7))))) (q (q (q (q (w 0x1a3c3378691017e 0x2ec00f86bd0002 0x3dc1b440bb81b2 0x2ec33c8689072a) (w 0x7e205dc01f0d7a 0xff4110845f05de 0x122c0fc40fd927e 0x7dc35c80fd0712)) (q (w 0x1aec36280d90176 0x7c35e40bb8d7e 0x1d4c07782f881b3 0x3be1c0826f0616) (w 0x5b431788290931 0x17f4272843b0872 0x8c41e482f91016 0x3bc33a81f70d72))) (q (q (w 0xe0406e838b0722 0x1b1436186c70616 0x1a1c05d800101b2 0x19e41ca824881bb) (w 0x3be1c0801f0db6 0xbc426a83fb03f1 0x12bc13a872b0f5e 0x1fec07085f90bee)) (q (w 0x1b6c00086e10786 0xe543718381003e 0x1a24077801f0db6 0x1afc05d80dd0dca) (w 0x3761c986c88177 0x782077c11b0321 0x15bc0da80d70296 0x2a2430185f70afe)))) (q (q (q (w 0x26c27480ef1276 0x3440c1857481df 0x1ae407783e081a3 0x257a07ec0010d86) (w 0xf0c3b486030966 0xd441a080b48203 0x157c12e800d0692 0x10401885d90d82)) (q (w 0xdec00086c30196 0x24c060810106fe 0x118407e836901de 0x404d86c90d86) (w 0x19d40fb808c801b 0x36406e800d0d92 0x29da006c6c50176 0x1ae426e83e10156))) (q (q (w 0xc626782910ebe 0x14cc26e81030671 0x8d4046c4cf0d8e 0x1a9a018c0cb0062) (w 0x1ae2055c339122e 0x19d40fb82ed0052 0xa4401880ab0d8a 0x3606c80bb001a)) (q (w 0xa61c086b50d91 0xf8431b8a771391 0xa4401080290d72 0x26c05c8a6c8063) (w 0x2ae018827b0702 0x1a5408a86a91019 0x19cc44f80910b66 0xc405586c50552)))))) (q (q (q (q (q (w 0x36400683810176 0xc63ba8270801b 0x3635f800d0d0d 0x1b0c02b80e30191) (w 0x36404d801f0d76 0x1ae44e681550002 0x1b0c07d86ba8157 0x3fa05cc00101b2)) (q (w 0xae41ba85050862 0xf444eb82fd132a 0xd0c08180db07aa 0x9ec0d88547046a) (w 0x6a417040bb8d8e 0x1ebc2da830f00ca 0x18bc2d987a50b62 0x43407240658b6e))) (q (q (w 0x19410e40c98a7a 0x1b24064865f01bb 0xc4413787ab0cea 0x2ac00680bb04f6) (w 0x1aec00f80b90d7a 0x6cc54040ab8d8a 0x143432f84610862 0x91408786c314ee)) (q (w 0x151c00081030d92 0x97c05a808f0a82 0xf3406d828b051e 0xce40d189b507aa) (w 0xd0c0c98091084a 0x7c14880010042 0x23e00686c70a8e 0x151c05ac3390325)))) (q (q (q (w 0x36c0d181ee8173 0xd0c0c98103084a 0x3436380b90a8e 0x23e055808f046a) (w 0x1bf205cc31514f5 0x1b4c2aa80b90c6e 0x137205cc4f90002 0xa4453b86c1062a)) (q (w 0x47415989ba8177 0x2e435c85550176 0x18dc0bd40b989f2 0xa4405c867503ee) (w 0x2ac148802102aa 0x62010c08f001a 0x9dc2fa40198196 0x28436485d702f2))) (q (q (w 0x7409185b30c26 0x1b0421986a10242 0x13e404d86c30032 0x1b0405686748033) (w 0x25c406c801900ce 0x2ac19c800d0002 0x363628021011e 0x1b0200cc0ad0205)) (q (w 0x2ac00c86c50c02 0x340108235011e 0x5c2da889e801b 0x360068686802f) (w 0x66429805b0571 0xd5c00ec30b02e1 0x1af400086f50dc2 0x4b2010c155003e))))) (q (q (q (q (w 0x3a435d86bf13de 0x23e4de86e480b7 0x1af4006805b0d8d 0x8635c8021003e) (w 0x1ec35f82590cbd 0x2444e882b902ea 0x10c42c382a312ea 0xfe431f8193028e)) (q (w 0x15241a789510a1a 0x84363800d0422 0x860fb867502aa 0x1ae202dc7790265) (w 0x1592010c6c50042 0x1c9c24789e310de 0x180c2fb85bb0afe 0xc2c1c9887d078e))) (q (q (w 0x1afc4f786ba80f7 0x6ec0af40a18622 0x3b2055c32908a6 0x28418886c901c6) (w 0x1afc35d801f0d7a 0x225c08f40a18d8e 0x1b2405f80e901a2 0xae2056c339122e)) (q (w 0x2b435f40b98632 0x1892056c01f0d7a 0x9741568349098e 0x28405686c68193) (w 0x1572050c00d0622 0x16144f5833b0022 0x1c9c0f285cd0e22 0xf1c01385f70bf6)))) (q (q (q (w 0x46185826f0fda 0x4ca013c0a104f5 0x403d8709018a 0x51c07386fc80f7) (w 0x403d86e112a2 0x60c2d8889e80f7 0x17cc39380988143 0x227c47480ff0b62)) (q (w 0x4cc3a883890862 0x62056c1b10dce 0x170c12682530576 0x1343368567035a) (w 0x47434f851d00a2 0x941aa81b10e06 0x18fc04885908033 0x18c0a380190a66))) (q (q (w 0x296405080ad12a2 0x1ec1aa81b101d2 0x13ac299805a8033 0x3405f801880a3) (w 0x84013801f0d7a 0x18ac04c802e8033 0x6b430286070e4e 0x147402682cd0ace)) (q (w 0x1c041ec811d0d3e 0x18c4a88025028e 0x29641aa86e50362 0x1af400680010e0e) (w 0x25440a3402f803e 0x6405f802e809b 0x84013801f0d7a 0x81c35f40198d7e))))))))) (q (q (q (q (q (q (q (w 0xbe01080270622 0x1b9c05485330c7d 0x144364405b8cf2 0x34017805b009a) (w 0x6600f80270032 0x1c9c3d7899910cd 0x126c50386290442 0x4cc3a883890862)) (q (w 0xc2c36484cf0a66 0x1af4188801913de 0x7c35f80270362 0x6636286c70042) (w 0x1ae4520887b060d 0x42c33040218d8e 0x26d42c683d51472 0x1b040d1811d1526))) (q (q (w 0x55401084b5009a 0x2442a3800d01d2 0x8600c86c70686 0x9e16280f501f1) (w 0xcd41f680590155 0x275c1ea8a850692 0x4ec25e84c10eae 0x21ec229818f01ea)) (q (w 0x11c2a380b5004e 0x82013c3430e72 0x1b1c01380cb038e 0x86362800d0032) (w 0xd0c01389cd0435 0x3400c80210d8e 0x4600885608033 0xce43d3805d0191)))) (q (q (q (w 0x1bac1c780488043 0x7c36d89490002 0x122013c1550032 0x1b6c4a48027045e) (w 0x55400c80010dd6 0xbe1ca8027803e 0x437080bf0029 0xbc1178209004e)) (q (w 0x4435d40498032 0x46013802f0092 0x48c1df82dd0385 0x1b041ec86a100c2) (w 0xe2c10485630b82 0x48c52f40278722 0x1b043508041001e 0x8243618027045e))) (q (q (w 0x44148802101b2 0x6427c800d0002 0xe54376400f8d7e 0x3c3624011803e) (w 0x36400e86ba801f 0x17e41384027801e 0x2724364402f8aee 0xc2024c29114ee)) (q (w 0x13436840518afa 0x11432c8a2b0092 0xe54188802f00a2 0x6400780d9004e) (w 0x15e40184027801a 0x9c44f85b50b72 0x1afc007801901b2 0x1c144de86e2804f))))) (q (q (q (q (w 0x7c376802f8002 0x98453882b08063 0x1142bb85f90c26 0x1bfc08e808506fa) (w 0xc4008822f009a 0x9c38286ed0dee 0x34000801f001e 0x4613d800f8032)) (q (w 0x16d42b185cd0529 0x9bc185889f0412 0x3c33a40278c02 0x9c24540319522) (w 0xc400c86bd0622 0x1aec00f86bf0022 0x1261768674804f 0x9c14880310c02))) (q (q (w 0x1b1400780190022 0x8a41128032801f 0x14f40c786c08023 0x1a2013c6c9099e) (w 0x214c1a8831d0122 0xc617e8a17049a 0xc3c02980bf00f1 0x1461e7866d0067)) (q (w 0x13ec38e81310bcd 0xc40288389017e 0x9c21983d904de 0x55406c8311032a) (w 0x9e00c800f001a 0x14f400180330cbd 0x364188826f004e 0x9ec35d800d001e)))) (q (q (q (w 0xc65518310804f 0x155406683891411 0xc15786608067 0xc401986d90a7a) (w 0x1aec188805704de 0x3c006801f0d7a 0x28343db4031804e 0x16dc032858f0c5e)) (q (w 0x199418785cf0b6a 0x654378853d0006 0x3400f86eb0db6 0xc40d88001001e) (w 0x1b82019c0270032 0x9c0188001043e 0x10e40bf40518066 0x22e451381fd05aa))) (q (q (w 0x224c3e08a4509ca 0x24404a83510abe 0x33c08b811b03b2 0x163c2bc861502a6) (w 0x173c2d985b50e56 0xc07b86630f42 0x654373853d0372 0x1b7c040800b004a)) (q (w 0x18040198051043e 0x32c01882350362 0x11c1de801901d2 0xc6013800f001a) (w 0x136c1f881770255 0x1c6404087c113ae 0x1972019c34b098e 0x1a1429e800301ba)))))) (q (q (q (q (q (w 0xe13789d50532 0x144c360806d0065 0x19e2019c0a9020a 0x180418880330006) (w 0xc435e89d5046a 0x6427c801f004e 0x42001c00d001e 0x175c052878d0242)) (q (w 0x1ae436186c10d92 0xce401083e112e2 0x6427c800d0002 0x1b22008c003001e) (w 0x62405d83890292 0x13e40858555019a 0xe240a486d88043 0x1984084832f0ce2))) (q (q (w 0x26ec30785951472 0xc4401086d1023a 0xc008804d0032 0x4f2010c00d001e) (w 0x3cc333825705a6 0x12d44da85df0122 0x6e414d818903d6 0x1bf40ca87030a7a)) (q (w 0x4402680210c02 0x3c00180190002 0x134360400f801a 0xc00780670022) (w 0xe362800d0032 0xe4c00f80e30e39 0x1afc00086c304de 0xfc120400d81b2)))) (q (q (q (w 0xf6442d85b10c0a 0x1b040438926801f 0x4dc2b58a2f001e 0x25428a85650b0a) (w 0x6040de800d013a 0x21f405b86870432 0x43618003051a 0x36435f839302aa)) (q (w 0x4ec097815e801b 0x1740058163037a 0x28c4a8804714de 0xda406080d4801f) (w 0x12f400786870136 0x1aec05188510d82 0xa342448393001a 0x55435f80d90006))) (q (q (w 0x3e2678198801b 0x197c17e847b14dd 0xda403880770d0e 0x9bc0078389017e) (w 0x1b2404684eb0d76 0xa3406586c7001a 0x436182350006 0x360aa80d90d7e)) (q (w 0x34c008c0f10095 0x9400280910cbe 0x130402e800b0696 0x28c4288951008e) (w 0x8a4112804f0d76 0x24bc01b822f0d0e 0xc14684890726 0x55400086c301b2))))) (q (q (q (q (w 0x861ca80d88033 0x8b41be80e30029 0x1aec13781f30042 0x6436484cf10a2) (w 0x7c35f86c3001a 0x3600080d90006 0x24409c81c90659 0x12f40aa834b124e)) (q (w 0x245436484dd0982 0x1b1a00ac003051a 0x1b2400a801985a2 0xa3406c800d122a) (w 0x13a006c1550006 0x7ea00ac26f03e6 0x8a435a837d0022 0x461c98037044a))) (q (q (w 0xd2c15882d50fb5 0x197c008809108e2 0x2c3358025000a 0x28c4a8804700ba) (w 0x1a1c117837d0d76 0xa41c986b5002a 0x1b1c29d828d0d7e 0xc00685450aa2)) (q (w 0x1b24188815501b2 0x16001800d0a76 0xc42006c2010045 0x4606c8005137a) (w 0x1ae435f800d060d 0x3614880050006 0x9bc02b83a30e3d 0x364002801f01c6)))) (q (q (q (w 0xc24480830622 0xdc200ac0050196 0x1ec4360802181c6 0xc4436486bf0912) (w 0x7c008800d0d8e 0x15c00a80d90006 0x1406581c7000a 0x1400184890106)) (q (w 0xcac15c40058196 0x46002827a801b 0xb400ac00513a9 0x185c0c540238d92) (w 0x53c17a85eb06fe 0x96137835d0d46 0x1b02013c0050ce9 0xa600180230f0e))) (q (q (w 0xb61c583910315 0x1c443438337130d 0x184c47a802d01c2 0x122402285cb0bce) (w 0x7c35e826f0006 0x12e449985b0805b 0x127c11085e50476 0x3c2ea82b90712)) (q (w 0x47401686c70a2e 0x7c35e80270052 0xc29d850f0522 0x4400a8023099e) (w 0x122401d40158622 0x8c4b386ba8053 0x292200ac0150006 0x16cc43a40238aa2))))))) (q (q (q (q (q (q (w 0x8c002867d008a 0x47411b402d8006 0xccc32f86c10456 0x8c35c86c9005a) (w 0xc2a886c7139a 0x1b22011c0050d7e 0x8c4e686b905a2 0x1400a80110d7a)) (q (w 0x104c15c4023803e 0xae2016c51711c2 0xc65338527020e 0x25c04f806b0b59) (w 0x16341138223026a 0x1d8c11b856d054e 0x1a1c32f8055035e 0x7c35e8105021a))) (q (q (w 0x436186c1023a 0xb436380270062 0x133c3c389cd0d72 0xc2a880110046) (w 0x4600280150d7e 0x8e31d80450ca5 0x1b1c01189670d91 0x1aec42884c1056a)) (q (w 0xa413d86750092 0x1afc2a886bd0022 0xc00f8005002a 0x1600486e28007) (w 0x1232008c3250171 0xc3e4401586fa 0x8e00180ae803f 0x19fa013c0b304c9)))) (q (q (q (w 0x5940d880010b12 0xa1c34081f50d0a 0x8c363801f0cee 0x15cc255816a803f) (w 0x15fc2dc8603030e 0x81c37040298afa 0x437386cb0dc6 0xb614381f51342)) (q (w 0x1b5401488af01ad 0x56c348870d0e0a 0x944269802d00ae 0x414381f5067a) (w 0x1b1c00f805f0006 0x7e0018a790046 0x21ea016c0030f99 0xc6001853703d2))) (q (q (w 0xce001820b0fa1 0x197c17e81c50959 0x1b0c02b80df1252 0x1aec01986bf0726) (w 0x11140518545083e 0x197a019c0310002 0x214c17e80110186 0x3ac362825d0252)) (q (w 0x29dc1c980030d76 0x4601886bf07be 0x44de801d0e09 0x8c01980110072) (w 0x7c35e802d0002 0x1b22008c6c70062 0x245c364401d934e 0x1b12019c6bb084a))))) (q (q (q (q (w 0x9bc00e80231046 0x1b1c01680110066 0xc435f801f0d7a 0x5c40c740378d8e) (w 0x1bd438285330616 0xcc01b87090c46 0xc40168011003a 0x7c00086bd0d8e)) (q (w 0x1600286ec8023 0x208200ec003004d 0x4427086bf0736 0x1b0c3d586c4803f) (w 0x4008801f09fe 0x1e1c364401f8046 0x56c3624027803e 0x134c19e86bb0d7e))) (q (q (w 0xbcc29e81428063 0x1f7436483010e82 0x7c01380310282 0x1af44d08023003a) (w 0x29e435c401d805a 0x76001801d003f 0x1094094831b1369 0x1b0a013c00304ba)) (q (w 0xce00080318886 0x1b243d889bd0d7d 0x7405186bb0066 0xb400086c30046) (w 0x1a1c058895c8067 0xbf43128699098e 0x1aec53b825d0252 0x6c400884f907be)))) (q (q (q (w 0xc01180330d8a 0x1e449d8014806f 0xc2c19087eb0026 0x6c402b826f03a2) (w 0x7400880370027 0xb400086c30046 0x1aea008c0330d8a 0x4435f8027002e)) (q (w 0xb401986c50362 0x41ef80230d86 0x46001801f003a 0x2c200ac00314f1) (w 0xc05340178006 0x7e00181e8803b 0x93a013c0030165 0xc13540338006))) (q (q (w 0xe6001815c806f 0x9fa01dc0030429 0xc0ff403f8006 0x1fc18f800c8007) (w 0x74013800a801b 0x4401c802c8017 0x23a200ec6bf0046 0x9e1c981a500de)) (q (w 0x1161c9806f0eed 0x11e1a5801f0a11 0x15141cf84bd0982 0x1c1a024c6c50d8e) (w 0x112025c001011e 0x9c014886d145e 0x1b0c343887d0126 0x151401f83930d76)))))) (q (q (q (q (q (w 0x124025802f0002 0x1ae4011801d005a 0xa600a86b90056 0x1e6a015c0110d81) (w 0xe4c01381d7033e 0xc2411482250d0e 0xe4c0d88849047a 0x1ae400884890006)) (q (w 0x1b0c1c984610082 0x1b1c011802d0002 0x1f2013c029003a 0x8c0d886c3101a) (w 0x424483930d72 0x7401480270022 0xcfa00ec6bf002a 0xdc47c40278012))) (q (q (w 0xa440024029867a 0x1d40e0800c800b 0x2c0888757006a 0x1784019891b059e) (w 0x22c40d8783032e 0x152c107833d0112 0x2436380bd0022 0x2600e80cb046a)) (q (w 0x24017c0150d71 0xa2004c6bd005a 0x1ae411588e50712 0xb406584d3002a) (w 0x2635e800909c2 0x134c54f8005067d 0x1600880010dda 0x138447283891055)))) (q (q (q (w 0x8ac01180050d8e 0x1bb400e80150daa 0x11c00c40058012 0x1442884bd0982) (w 0x442004c01d0aa2 0x1cc17b801b001a 0x112c25187db04ce 0xf3439f834b06a2)) (q (w 0xec3d1801f07aa 0xfc2ea82c50272 0x1aea006c0110aa2 0x400280090062) (w 0xf4004c02d0046 0x64018817c8033 0xb40118001000a 0x2a7a002c6c50012))) (q (q (w 0x12243638023004e 0x742698001000a 0xd1c36140098022 0x8c00281b10456) (w 0xbc35e80090002 0x51406380428013 0xa7c151816305ee 0x64c4ba83cd0572)) (q (w 0x14341fc89b504ae 0x7c00581a3058a 0x122400083430a8e 0x740048353000a) (w 0xb406580230022 0x42de86c28013 0x6c400486c70056 0x160178023000a))))) (q (q (q (q (w 0x1b144b380098d92 0x14d401f400b8d76 0x1b041b886c28033 0xe405f80010d8e) (w 0x44002800b00ae 0x6400dc6bf0046 0x1b0a00cc009005a 0xe243608687004a)) (q (w 0xe405f8001001e 0x4400285350016 0x2400d86bf0046 0x3e362802d0032) (w 0x6606580070d79 0x3436380210d85 0x1c00c86c10002 0x8d402b80cb0522))) (q (q (w 0x2c00880050046 0xbc0078009005a 0x14f419f84dc800f 0x8c0088001099e) (w 0x3c003870d001b 0x1e002800b0522 0x1b7437481ed0df1 0x2e01180110072)) (q (w 0x197c31e829d0331 0xe5405f81130c12 0xd4c06582350912 0x4429984cf09d6) (w 0x2c36380030046 0x1c244802d0012 0x227a001c6bf0022 0x189c34380170542)))) (q (q (q (w 0xc24486c1101a 0x1afc0088023000e 0x7c3c586c88007 0x1424486c70686) (w 0x1b0a001c003000e 0x4401186c10232 0xe00380030002 0x419f89170011)) (q (w 0xa4400384890d8e 0x2601180110006 0x8c01c80130d85 0xb400086bf0022) (w 0x600180070012 0x4002800d0d91 0x1c24480030522 0x150d72))) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h44 h52 h58 h59 h64 h79 h91 h92 h106 h108 h110 h122 h124 h188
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2743075 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1481 85),Z2636,Z3763⟩,⟨Z403,Z1799,Z2850,Z3936⟩,⟨(R (R u15 Z748 15) u16 16),Z2017,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4146⟩,⟨Z1129,Z2345,Z3456,Z1129⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z2685,Z3820⟩,⟨(R Z484 u42 42),Z1848,Z2893,Z4026⟩,⟨Z901,Z2048,Z3245,Z901⟩,⟨Z1190,Z2399,Z3545,Z1190⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z2776 u53 53),Z3873⟩,⟨Z521,(R u37 Z1908 37),(R u121 Z2937 121),(R (R Z4057 u27 27) u91 91)⟩,⟨Z981,(R u121 (R u106 Z2100 106) 121),Z3298,Z981⟩,⟨Z1218,(R (R Z2456 u44 44) u64 64),Z3635,Z1218⟩⟩,⟨⟨Z179,Z1754,Z2811,Z3903⟩,⟨(R u15 Z622 15),(R u37 Z1971 37),(R u57 Z3106 57),Z4107⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2218 u108 108),Z3322,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2560,Z3680,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1532,Z2643,Z3778⟩,⟨(R u65 Z434 65),Z1811,Z2859,Z3949⟩,⟨Z818,Z2025,(R (R Z3207 u110 110) u122 122),Z4153⟩,⟨(R u21 Z1140 21),Z2382,Z3505,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1562,(R u124 Z2690 124),Z3826⟩,⟨(R u106 Z498 106),(R Z1868 u108 108),Z2909,Z4033⟩,⟨Z929,Z2052,Z3259,Z929⟩,⟨Z1195,Z2411,Z3568,Z1195⟩⟩,⟨⟨Z150,(R u92 Z1650 92),Z2792,Z3877⟩,⟨(R (R Z563 u79 79) u91 91),(R u101 Z1932 101),(R u121 Z2943 121),(R (R Z4064 u27 27) u91 91)⟩,⟨Z990,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u124 Z3303 124),Z990⟩,⟨Z1228,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3652,Z1228⟩⟩,⟨⟨Z247,Z1765,Z2815,Z3911⟩,⟨Z671,(R u101 Z1985 101),(R u57 Z3118 57),Z4124⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2276,Z3328,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u92 Z1326 92),(R (R Z2567 u52 52) u58 58),Z3719,(R u92 Z1326 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1542,Z2676,Z3784⟩,⟨Z459,Z1818,Z2875,Z3957⟩,⟨(R Z824 u79 79),Z2031,Z3231,(R Z824 u79 79)⟩,⟨(R u85 Z1157 85),Z2387,Z3512,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1588,Z2753,Z3830⟩,⟨(R u106 Z504 106),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2924 57),Z4041⟩,⟨Z936,Z2056,Z3263,Z936⟩,⟨Z1200,Z2420,Z3614,Z1200⟩⟩,⟨⟨Z158,Z1728,Z2796,Z3881⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1941 101),(R u124 (R u121 Z3027 121) 124),Z4071⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u124 Z3307 124),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),(R (R Z2484 u108 108) u110 110),Z3658,(R u57 Z1245 57)⟩⟩,⟨⟨Z288,Z1774,(R Z2830 u53 53),Z3922⟩,⟨Z698,(R u101 Z1995 101),(R u121 Z3143 121),Z4132⟩,⟨(R Z1102 u30 30),(R u37 Z2287 37),Z3341,(R Z1102 u30 30)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R Z2589 u122 122),Z3742,(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1546,(R u124 Z2681 124),Z3792⟩,⟨Z470,(R (R Z1842 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z4019⟩,⟨Z896,Z2044,(R (R Z3236 u59 59) u64 64),Z896⟩,⟨(R u85 Z1170 85),(R u15 Z2391 15),Z3521,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2767,Z3854⟩,⟨(R u15 Z513 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2928 57),(R (R Z4050 u27 27) u91 91)⟩,⟨(R (R Z962 u17 17) u27 27),(R u57 Z2076 57),Z3294,(R (R Z962 u17 17) u27 27)⟩,⟨Z1206,(R Z2432 u79 79),Z3618,Z1206⟩⟩,⟨⟨Z173,Z1750,(R Z2802 u117 117),Z3885⟩,⟨(R u92 Z597 92),(R u37 Z1960 37),(R u121 Z3039 121),Z4078⟩,⟨(R u92 Z1023 92),(R (R Z2193 u44 44) u59 59),Z3317,(R u92 Z1023 92)⟩,⟨Z1296,(R u57 Z2490 57),Z3665,Z1296⟩⟩,⟨⟨Z372,(R Z1788 u33 33),Z2840,Z3928⟩,⟨(R Z722 u110 110),(R u101 Z2000 101),Z3158,Z4139⟩,⟨(R u85 Z1108 85),Z2332,Z3434,(R u85 Z1108 85)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R (R Z2615 u52 52) u59 59),Z3759,(R u124 (R u92 Z1440 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1490 85),Z2639,Z3764⟩,⟨Z404,Z1800,(R Z2855 u117 117),Z3938⟩,⟨Z814,Z2019,Z3186,Z4147⟩,⟨(R u21 Z1130 21),(R Z2350 u42 42),Z3460,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u15 Z1556 15),Z2686,Z3821⟩,⟨(R u106 Z489 106),Z1860,Z2898,Z4027⟩,⟨Z903,Z2049,Z3246,Z903⟩,⟨Z1191,(R u15 Z2401 15),Z3563,Z1191⟩⟩,⟨⟨Z139,(R u92 Z1638 92),(R Z2777 u53 53),Z3874⟩,⟨Z547,(R u37 Z1910 37),(R u121 Z2939 121),(R (R Z4058 u27 27) u91 91)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z2102 121),Z3299,(R (R Z983 u81 81) u91 91)⟩,⟨Z1223,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3641,Z1223⟩⟩,⟨⟨Z180,(R u106 Z1755 106),Z2812,Z3906⟩,⟨Z651,(R u37 Z1972 37),(R u57 Z3111 57),Z4110⟩,⟨(R u85 Z1060 85),(R Z2219 u108 108),Z3323,(R u85 Z1060 85)⟩,⟨(R u92 Z1315 92),(R (R Z2562 u52 52) u58 58),Z3689,(R u92 Z1315 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1533,Z2644,Z3780⟩,⟨(R u65 Z437 65),(R Z1813 u97 97),Z2862,Z3951⟩,⟨Z819,Z2028,(R (R Z3209 u110 110) u122 122),Z4163⟩,⟨(R u21 Z1142 21),Z2383,Z3508,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u15 Z1563 15),(R u124 Z2691 124),Z3827⟩,⟨(R u106 Z500 106),(R Z1869 u108 108),Z2910,(R (R Z4034 u27 27) u91 91)⟩,⟨(R Z930 u81 81),Z2053,Z3260,(R Z930 u81 81)⟩,⟨Z1196,Z2413,Z3569,Z1196⟩⟩,⟨⟨Z152,(R u92 Z1651 92),Z2793,Z3878⟩,⟨Z565,(R u101 Z1934 101),(R u121 Z2944 121),Z4067⟩,⟨Z992,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3304,Z992⟩,⟨Z1229,Z2470,Z3653,Z1229⟩⟩,⟨⟨Z261,Z1770,Z2823,Z3914⟩,⟨Z678,(R u101 Z1986 101),(R u121 Z3132 121),Z4126⟩,⟨(R u21 Z1077 21),(R u37 Z2278 37),Z3331,(R u21 Z1077 21)⟩,⟨(R u92 Z1328 92),Z2579,Z3721,(R u92 Z1328 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1543,Z2677,Z3786⟩,⟨Z460,Z1819,(R (R Z2880 u52 52) u64 64),Z3960⟩,⟨(R Z826 u79 79),Z2034,(R (R Z3232 u59 59) u64 64),(R Z826 u79 79)⟩,⟨(R u85 Z1166 85),Z2388,Z3514,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1600 u79 79) u91 91),Z2764,Z3832⟩,⟨(R u106 Z505 106),(R u101 Z1889 101),(R u57 Z2925 57),Z4043⟩,⟨Z943,Z2057,(R u124 Z3291 124),Z943⟩,⟨Z1201,Z2425,Z3615,Z1201⟩⟩,⟨⟨Z159,(R (R Z1734 u33 33) u42 42),Z2797,Z3882⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1957 u110 110),(R u124 (R u121 Z3028 121) 124),Z4072⟩,⟨(R (R Z1015 u28 28) u52 52),Z2170,(R u124 Z3308 124),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u121 Z1280 121),(R Z2486 u108 108),Z3660,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z298 u69 69),Z1775,Z2837,Z3923⟩,⟨Z708,(R u101 Z1996 101),(R u121 Z3144 121),Z4133⟩,⟨(R u85 Z1104 85),(R u101 Z2313 101),Z3417,(R u85 Z1104 85)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R Z2591 u122 122),Z3746,(R u124 (R u92 Z1436 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1547,(R u124 Z2682 124),Z3810⟩,⟨Z471,(R (R Z1843 u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z4022⟩,⟨Z897,Z2045,Z3239,Z897⟩,⟨Z1182,(R u15 Z2392 15),Z3524,Z1182⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2768,Z3861⟩,⟨Z516,Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4053 u27 27) u91 91)⟩,⟨Z968,(R u57 Z2080 57),(R u124 Z3295 124),Z968⟩,⟨Z1214,(R Z2434 u79 79),Z3619,Z1214⟩⟩,⟨⟨Z174,Z1751,(R Z2803 u117 117),Z3886⟩,⟨(R u92 Z603 92),(R u37 Z1961 37),(R u124 (R u92 Z3096 92) 124),Z4104⟩,⟨(R u92 Z1026 92),(R (R Z2194 u44 44) u59 59),Z3318,(R u92 Z1026 92)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3666,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z400,Z1796,Z2841,Z3931⟩,⟨(R Z723 u110 110),Z2009,(R (R Z3179 u58 58) u64 64),Z4140⟩,⟨(R u85 Z1109 85),Z2333,Z3436,(R u85 Z1109 85)⟩,⟨(R u92 (R Z1441 u91 91) 92),(R (R Z2616 u52 52) u59 59),Z3760,(R u92 (R Z1441 u91 91) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1493 85),Z2641,Z3775⟩,⟨Z405,Z1801,(R Z2856 u117 117),Z3939⟩,⟨Z816,Z2022,(R (R Z3205 u110 110) u122 122),Z4150⟩,⟨(R u21 Z1131 21),(R Z2351 u42 42),Z3500,(R u21 Z1131 21)⟩⟩,⟨⟨Z88,Z1557,(R u124 Z2687 124),Z3823⟩,⟨(R u106 Z492 106),(R Z1865 u108 108),Z2907,Z4030⟩,⟨Z922,Z2050,Z3251,Z922⟩,⟨Z1193,(R u15 Z2402 15),Z3564,Z1193⟩⟩,⟨⟨Z141,(R u92 Z1644 92),Z2790,Z3875⟩,⟨(R (R Z559 u79 79) u91 91),(R u37 Z1911 37),(R u121 Z2940 121),(R (R Z4061 u27 27) u91 91)⟩,⟨(R (R Z984 u81 81) u91 91),(R u121 Z2106 121),(R u124 Z3301 124),(R (R Z984 u81 81) u91 91)⟩,⟨Z1224,(R (R Z2459 u16 16) u64 64),Z3645,Z1224⟩⟩,⟨⟨Z183,(R u106 Z1758 106),Z2813,Z3908⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1974 37),(R u57 Z3112 57),Z4112⟩,⟨(R u85 Z1062 85),(R Z2220 u108 108),Z3325,(R u85 Z1062 85)⟩,⟨(R u92 Z1317 92),(R (R Z2563 u52 52) u58 58),Z3716,(R u92 Z1317 92)⟩⟩⟩,⟨⟨⟨Z35,Z1536,Z2645,Z3782⟩,⟨(R u65 Z440 65),(R Z1814 u97 97),Z2863,Z3953⟩,⟨Z821,Z2029,(R (R Z3210 u110 110) u122 122),Z4164⟩,⟨(R u21 Z1144 21),Z2385,Z3509,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u15 Z1569 15),(R u124 Z2693 124),Z3828⟩,⟨(R u106 Z501 106),(R Z1870 u108 108),Z2911,Z4035⟩,⟨(R Z932 u81 81),Z2054,Z3261,(R Z932 u81 81)⟩,⟨Z1197,Z2414,Z3570,Z1197⟩⟩,⟨⟨Z155,Z1712,Z2794,Z3879⟩,⟨Z567,(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122),Z4069⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3305,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1235,(R (R Z2482 u108 108) u110 110),Z3654,Z1235⟩⟩,⟨⟨Z284,Z1771,Z2824,Z3917⟩,⟨(R (R Z694 u16 16) u30 30),(R u101 Z1987 101),(R u121 Z3137 121),Z4129⟩,⟨(R u21 Z1080 21),(R u37 Z2281 37),Z3337,(R u21 Z1080 21)⟩,⟨(R Z1339 u122 122),Z2586,Z3722,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1544,(R u124 Z2678 124),Z3787⟩,⟨Z462,(R (R Z1839 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z4017⟩,⟨Z883,Z2042,(R (R Z3233 u59 59) u64 64),Z883⟩,⟨(R u85 Z1167 85),(R u15 Z2389 15),Z3515,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1606,Z2765,Z3833⟩,⟨Z506,(R u101 Z1891 101),(R u57 Z2926 57),Z4046⟩,⟨Z946,Z2060,Z3292,Z946⟩,⟨Z1202,Z2429,Z3616,Z1202⟩⟩,⟨⟨Z160,(R (R Z1737 u33 33) u42 42),Z2798,Z3883⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1958,(R u121 Z3036 121),Z4075⟩,⟨(R u92 Z1017 92),Z2188,(R u124 Z3309 124),(R u92 Z1017 92)⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R Z2487 u108 108) u110 110),Z3661,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z332,Z1782,Z2838,(R (R Z3924 u27 27) u91 91)⟩,⟨Z709,(R u101 Z1998 101),(R u121 Z3150 121),Z4134⟩,⟨(R u85 Z1106 85),(R u101 Z2316 101),Z3432,(R u85 Z1106 85)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z2594,Z3756,(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1548,Z2683,Z3816⟩,⟨Z473,(R (R Z1844 u44 44) u52 52),Z2887,Z4024⟩,⟨Z898,Z2046,Z3240,Z898⟩,⟨Z1187,Z2394,Z3525,Z1187⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1630 u16 16) u30 30) u64 64),Z2770,Z3866⟩,⟨(R u15 Z517 15),(R u37 Z1906 37),(R u121 Z2935 121),(R (R Z4055 u27 27) u91 91)⟩,⟨Z969,(R u121 (R u106 Z2093 106) 121),(R u124 Z3296 124),Z969⟩,⟨Z1215,Z2435,Z3620,Z1215⟩⟩,⟨⟨Z177,(R u106 Z1752 106),(R Z2804 u117 117),Z3895⟩,⟨(R u15 Z619 15),(R u37 Z1969 37),(R u124 (R (R Z3099 u108 108) u122 122) 124),Z4105⟩,⟨(R u92 Z1029 92),(R (R Z2195 u44 44) u59 59),Z3319,(R u92 Z1029 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3668,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z401,Z1797,Z2842,Z3932⟩,⟨(R u15 Z740 15),Z2011,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4141⟩,⟨(R u85 Z1111 85),Z2343,Z3437,(R u85 Z1111 85)⟩,⟨(R Z1470 u30 30),(R (R Z2618 u52 52) u59 59),Z3761,(R Z1470 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1530,Z2642,Z3776⟩,⟨(R u1 Z408 1),Z1808,(R Z2858 u117 117),(R (R Z3945 u27 27) u91 91)⟩,⟨Z817,Z2023,(R Z3206 u122 122),Z4152⟩,⟨(R u21 Z1133 21),(R Z2354 u42 42),Z3501,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u15 Z1561 15),(R u124 Z2688 124),Z3825⟩,⟨(R u106 Z495 106),(R Z1866 u108 108),Z2908,Z4032⟩,⟨Z925,Z2051,Z3258,Z925⟩,⟨Z1194,Z2409,Z3566,Z1194⟩⟩,⟨⟨Z149,(R u92 Z1649 92),Z2791,Z3876⟩,⟨(R (R Z561 u79 79) u91 91),(R u37 Z1913 37),(R u121 Z2942 121),(R (R Z4063 u27 27) u91 91)⟩,⟨Z989,(R u121 Z2109 121),(R u124 Z3302 124),Z989⟩,⟨Z1227,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3649,Z1227⟩⟩,⟨⟨Z186,(R Z1761 u97 97),Z2814,Z3910⟩,⟨(R (R Z670 u69 69) u79 79),Z1983,(R u57 Z3117 57),Z4113⟩,⟨(R u85 Z1066 85),(R Z2221 u108 108),Z3327,(R u85 Z1066 85)⟩,⟨(R u92 Z1325 92),(R (R Z2565 u52 52) u58 58),Z3718,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1541,(R u124 Z2675 124),Z3783⟩,⟨(R u65 Z441 65),(R Z1817 u97 97),Z2869,Z3954⟩,⟨Z823,Z2030,Z3211,Z4167⟩,⟨(R u85 Z1156 85),(R u15 Z2386 15),Z3510,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1583,Z2696,Z3829⟩,⟨(R u106 Z503 106),(R u37 Z1875 37),(R u57 Z2923 57),Z4038⟩,⟨(R Z934 u81 81),Z2055,Z3262,(R Z934 u81 81)⟩,⟨Z1199,Z2416,Z3591,Z1199⟩⟩,⟨⟨Z156,Z1724,Z2795,Z3880⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1938 101),(R u124 (R u121 Z3026 121) 124),Z4070⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3306,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),(R (R Z2483 u108 108) u110 110),Z3656,(R u57 Z1242 57)⟩⟩,⟨⟨Z287,Z1773,(R Z2829 u53 53),Z3918⟩,⟨(R (R Z697 u16 16) u30 30),(R u101 Z1988 101),(R u121 Z3138 121),Z4131⟩,⟨(R u21 Z1083 21),(R u37 Z2285 37),Z3339,(R u21 Z1083 21)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R Z2588 u122 122),Z3724,(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1545,Z2679,Z3789⟩,⟨Z465,(R Z1841 u52 52),(R Z2883 u64 64),(R (R Z4018 u27 27) u91 91)⟩,⟨Z894,Z2043,(R (R Z3234 u59 59) u64 64),Z894⟩,⟨(R u85 Z1168 85),Z2390,Z3517,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1627 u16 16) u28 28) u30 30),Z2766,Z3835⟩,⟨Z512,(R u101 Z1895 101),(R u57 Z2927 57),Z4049⟩,⟨(R (R Z957 u17 17) u27 27),Z2064,Z3293,(R (R Z957 u17 17) u27 27)⟩,⟨Z1205,(R Z2430 u79 79),Z3617,Z1205⟩⟩,⟨⟨Z161,(R u106 Z1749 106),Z2799,Z3884⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1959 37),(R u121 Z3037 121),Z4077⟩,⟨(R u92 Z1020 92),(R (R Z2191 u44 44) u59 59),Z3314,(R u92 Z1020 92)⟩,⟨Z1288,Z2488,Z3663,Z1288⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1785,Z2839,Z3925⟩,⟨(R Z719 u110 110),(R u101 Z1999 101),(R Z3155 u117 117),Z4137⟩,⟨(R u85 Z1107 85),(R Z2325 u110 110),Z3433,(R u85 Z1107 85)⟩,⟨(R u124 (R u92 Z1439 92) 124),Z2613,Z3758,(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1550,(R u124 Z2684 124),Z3817⟩,⟨Z476,Z1847,Z2892,Z4025⟩,⟨Z899,Z2047,Z3242,Z899⟩,⟨Z1189,(R u15 Z2398 15),Z3528,Z1189⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2771,Z3868⟩,⟨(R u15 Z519 15),(R u37 Z1907 37),(R u121 Z2936 121),(R (R Z4056 u27 27) u91 91)⟩,⟨Z972,(R u121 (R u106 Z2096 106) 121),(R u124 Z3297 124),Z972⟩,⟨Z1217,Z2437,Z3632,Z1217⟩⟩,⟨⟨Z178,(R u106 Z1753 106),Z2806,(R (R Z3902 u27 27) u91 91)⟩,⟨(R u15 Z621 15),(R u37 Z1970 37),Z3105,Z4106⟩,⟨Z1038,(R Z2217 u108 108),Z3321,Z1038⟩,⟨(R (R Z1312 u28 28) u58 58),Z2541,Z3670,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z402,Z1798,Z2849,Z3933⟩,⟨(R (R u15 Z747 15) u16 16),Z2016,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4144⟩,⟨(R u85 Z1112 85),Z2344,Z3439,(R u85 Z1112 85)⟩,⟨(R u85 Z1475 85),Z2630,Z3762,(R u85 Z1475 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
