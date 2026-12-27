import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2755824 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 46734412161093) (lf 1666398938913718322) (lf 141838207991812)) (node (lf 14698127515) (lf 6375989319) (lf 3408153) (lf 14698127515)) (node (lf 163831125229612) (lf 53332555817045) (lf 3424599) (lf 163831125229612)) (node (lf 12685058227) (lf 13134568226422339960868) (lf 139649252048936) (lf 12685058227))) (node (node (lf 4765048839) (lf 56630151028807) (lf 16980598971) (lf 4765048839)) (node (lf 15100813469) (lf 14027448465) (lf 3457321) (lf 15100813469)) (node (lf 15906349229) (lf 139103053766869) (lf 3539301) (lf 15906349229)) (node (lf 35738222026805) (lf 127008761233574) (lf 123158187999296) (lf 35738222026805))) (node (node (lf 92918464454789) (lf 44535120453641) (lf 2089087) (lf 92918464454789)) (node (lf 10773348923201055662084) (lf 186923151433810) (lf 3522869) (lf 10773348923201055662084)) (node (lf 12819226767) (lf 69825364451415) (lf 3391859) (lf 12819226767)) (node (lf 139100906021045) (lf 16980484269) (lf 126459138850916) (lf 139100906021045))) (node (node (lf 99516339626131) (lf 7315529805) (lf 3252619) (lf 99516339626131)) (node (lf 95668787273862) (lf 999917328870719638) (lf 3539273) (lf 95668787273862)) (node (lf 11879686289) (lf 193520556818524) (lf 3506559) (lf 11879686289)) (node (lf 12953575611) (lf 17114718383) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 9798992004) (lf 55530236715013) (lf 1859795) (lf 9798992004)) (node (lf 1279072875734867994) (lf 14966989007) (lf 3522841) (lf 1279072875734867994)) (node (lf 12483674284) (lf 51133398294557) (lf 3318163) (lf 12483674284)) (node (lf 846776247694688404) (lf 125909249589412) (lf 1572928) (lf 846776247694688404))) (node (node (lf 13356032135) (lf 56630687948871) (lf 1144052860663316666) (lf 13356032135)) (node (lf 123708011454621) (lf 14027399313) (lf 3244331) (lf 123708011454621)) (node (lf 3288719399) (lf 123709890863261) (lf 3457383) (lf 3288719399)) (node (lf 35738221977645) (lf 57731273269289) (lf 123158724870216) (lf 35738221977645))) (node (node (lf 9887797121271134814221) (lf 12101532530700077023240) (lf 1720444884026638398) (lf 9887797121271134814221)) (node (lf 125905692565637) (lf 14832804037) (lf 3375425) (lf 125905692565637)) (node (lf 35737416622121) (lf 140202699612375) (lf 3219847) (lf 35737416622121)) (node (lf 139101174472861) (lf 130307497500845) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 1237015) (lf 14027432133) (lf 3350935) (lf 1237015)) (node (lf 22542605918217) (lf 1843413) (lf 3293515) (lf 22542605918217)) (node (lf 3557187603) (lf 15101206689) (lf 109960827043856) (lf 3557187603)) (node (lf 17114341567) (lf 16040960177) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 11074183301) (lf 125907840344261) (lf 8523849851) (lf 11074183301)) (node (lf 8117414157133615890572) (lf 16040845519) (lf 3227941) (lf 8117414157133615890572)) (node (lf 7315234853) (lf 68725987057741) (lf 3490145) (lf 7315234853)) (node (lf 12886376616) (lf 13208364209916567371846) (lf 1835104) (lf 12886376616))) (node (node (lf 2751537157) (lf 127008023060679) (lf 1711436586065690684) (lf 2751537157)) (node (lf 24741763391493) (lf 6107603027) (lf 3178801) (lf 24741763391493)) (node (lf 7449468967) (lf 139103053652125) (lf 3178861) (lf 7449468967)) (node (lf 68723839311917) (lf 68726792429645) (lf 139651399532616) (lf 68723839311917))) (node (node (lf 13892722831) (lf 14027399365) (lf 140204511707326) (lf 13892722831)) (node (lf 1026915284316102788) (lf 52232641372183) (lf 3522881) (lf 1026915284316102788)) (node (lf 35737416572945) (lf 14967038159) (lf 3416479) (lf 35737416572945)) (node (lf 139100905906333) (lf 69826438291535) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 14429642899) (lf 15906480325) (lf 3514795) (lf 14429642899)) (node (lf 10920940892388331913224) (lf 1794139) (lf 3375445) (lf 10920940892388331913224)) (node (lf 102266662445202) (lf 15504023779) (lf 109961632350236) (lf 102266662445202)) (node (lf 1581121) (lf 15973613744) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1543577607) (lf 954875284611965060) (lf 8523833403) (lf 1543577607)) (node (lf 999903581619536014) (lf 53331750363153) (lf 3326247) (lf 999903581619536014)) (node (lf 15906250925) (lf 51132995575837) (lf 3391845) (lf 15906250925)) (node (lf 12819325107) (lf 127008828350631) (lf 2080894) (lf 12819325107))) (node (node (lf 40134926016521) (lf 1035945575865442438) (lf 139105000063196) (lf 40134926016521)) (node (lf 55528088969221) (lf 14698586323) (lf 3391797) (lf 55528088969221)) (node (lf 16040468655) (lf 69825498701915) (lf 3244399) (lf 16040468655)) (node (lf 68723570810909) (lf 16980484325) (lf 139652204838996) (lf 68723570810909))) (node (node (lf 7674638256168252833928) (lf 14631420108) (lf 3162371) (lf 7674638256168252833928)) (node (lf 1324083581899038726) (lf 1540282755446259734) (lf 3408201) (lf 1324083581899038726)) (node (lf 12953460911) (lf 1843297) (lf 3359103) (lf 12953460911)) (node (lf 1564735) (lf 17114718439) (lf 1564735) (lf 1564735))) (node (node (lf 2293768) (lf 1695823) (lf 3195149) (lf 2293768)) (node (lf 11879653541) (lf 14967070875) (lf 3490133) (lf 11879653541)) (node (lf 169328817643570) (lf 57731139018789) (lf 109962437656616) (lf 169328817643570)) (node (lf 175926223011888) (lf 1007667) (lf 175926223011888) (lf 175926223011888))))) (node (node (node (node (lf 1106053) (lf 55530505183301) (lf 2056419) (lf 1106053)) (node (lf 120409073885339) (lf 7449731143) (lf 3424537) (lf 120409073885339)) (node (lf 1433773) (lf 68725987057755) (lf 3473751) (lf 1433773)) (node (lf 12148170917) (lf 130307497435301) (lf 1474612) (lf 12148170917))) (node (node (lf 13355835527) (lf 56630687899719) (lf 17114816731) (lf 13355835527)) (node (lf 12953329809) (lf 14027432137) (lf 3506473) (lf 12953329809)) (node (lf 15906218125) (lf 121510733455517) (lf 3359079) (lf 15906218125)) (node (lf 35738222026781) (lf 130857387475110) (lf 126456722931776) (lf 35738222026781))) (node (node (lf 110510650499205) (lf 12101532530700077023300) (lf 1720444884832075870) (lf 110510650499205)) (node (lf 125905692598437) (lf 186922681647172) (lf 3244351) (lf 125905692598437)) (node (lf 16040583343) (lf 69825364418639) (lf 3252619) (lf 16040583343)) (node (lf 139100906021021) (lf 15906480301) (lf 138553766936676) (lf 139100906021021))) (node (node (lf 117110136348821) (lf 6241755205) (lf 3260675) (lf 117110136348821)) (node (lf 126455515504774) (lf 1761493) (lf 3162443) (lf 126455515504774)) (node (lf 11879653521) (lf 193520556818512) (lf 3539327) (lf 11879653521)) (node (lf 140200686117051) (lf 16040714415) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 4630814725) (lf 55531042086981) (lf 1859763) (lf 4630814725)) (node (lf 1279072875734867980) (lf 16040730831) (lf 3277083) (lf 1279072875734867980)) (node (lf 3288703013) (lf 53332555767885) (lf 3375457) (lf 3288703013)) (node (lf 1581237) (lf 1062975421309026468) (lf 1638472) (lf 1581237))) (node (node (lf 1122313) (lf 56630687883271) (lf 2072701) (lf 1122313)) (node (lf 1008911880453062800) (lf 15101206673) (lf 3260715) (lf 1008911880453062800)) (node (lf 4228259887) (lf 139103322218653) (lf 3506535) (lf 4228259887)) (node (lf 35738221977629) (lf 57731139051561) (lf 125357748158536) (lf 35738221977629))) (node (node (lf 95118293082253) (lf 12101532530700077006856) (lf 140204578693311) (lf 95118293082253)) (node (lf 125906229436549) (lf 14295802005) (lf 3408193) (lf 125906229436549)) (node (lf 26941189333009) (lf 14967070935) (lf 3309947) (lf 26941189333009)) (node (lf 103915996946589) (lf 139104127393965) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 5838659603) (lf 14832771277) (lf 3416479) (lf 5838659603)) (node (lf 10920688686960707141640) (lf 1745097) (lf 3342667) (lf 10920688686960707141640)) (node (lf 1378133375302656018) (lf 1013431976714698912) (lf 139647641436176) (lf 1378133375302656018)) (node (lf 17114325179) (lf 16040730801) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 13221666949) (lf 125908377247941) (lf 8389615707) (lf 13221666949)) (node (lf 855771900466610318) (lf 1712209) (lf 3309861) (lf 855771900466610318)) (node (lf 7315365933) (lf 53332555702301) (lf 3514795) (lf 7315365933)) (node (lf 4228341811) (lf 13208364209916567371814) (lf 1867876) (lf 4228341811))) (node (node (lf 4899020805) (lf 127008023109831) (lf 1711436586065559612) (lf 4899020805)) (node (lf 55528357437477) (lf 5704933395) (lf 3244337) (lf 55528357437477)) (node (lf 7449600047) (lf 8265136760400524181660) (lf 3244397) (lf 7449600047)) (node (lf 68723839311901) (lf 68726792429613) (lf 117661971955796) (lf 68723839311901))) (node (node (lf 927837190414786694) (lf 936859236700815496) (lf 140204511576254) (lf 927837190414786694)) (node (lf 1368103) (lf 1540282755446358086) (lf 3547567) (lf 1368103)) (node (lf 11215841098488869093392) (lf 17114587351) (lf 3441021) (lf 11215841098488869093392)) (node (lf 7084401006900703232156) (lf 69826438291503) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 2293782) (lf 13758931085) (lf 3522821) (lf 2293782)) (node (lf 11342766245) (lf 8255152219) (lf 3391829) (lf 11342766245)) (node (lf 1482805) (lf 15436906723) (lf 125354795368476) (lf 1482805)) (node (lf 1441187619047702576) (lf 15839396016) (lf 1441187619047702576) (lf 1441187619047702576)))) (node (node (node (lf 4764803079) (lf 1026932878649892996) (lf 13946306041455445753914) (lf 4764803079)) (node (lf 999903581216882830) (lf 12396644407632502292496) (lf 3375401) (lf 999903581216882830)) (node (lf 12684992677) (lf 68725718556701) (lf 3424613) (lf 12684992677)) (node (lf 12819325083) (lf 131407143297191) (lf 109964048269376) (lf 12819325083))) (node (node (lf 4899282953) (lf 1646665) (lf 139105000063164) (lf 4899282953)) (node (lf 55528894341157) (lf 14698602707) (lf 3424565) (lf 55528894341157)) (node (lf 12819226791) (lf 53332690001999) (lf 3285391) (lf 12819226791)) (node (lf 106115557187741) (lf 15906676941) (lf 125358687682646) (lf 106115557187741))) (node (node (lf 1812127763) (lf 1679437) (lf 3187075) (lf 1812127763)) (node (lf 1324114368627269638) (lf 14430134471) (lf 3424585) (lf 1324114368627269638)) (node (lf 11879702673) (lf 53332690051153) (lf 3383707) (lf 11879702673)) (node (lf 69823350956091) (lf 16040911055) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1270064576834265106) (lf 5436465223) (lf 3227927) (lf 1270064576834265106)) (node (lf 11879653513) (lf 16846119067) (lf 3539285) (lf 11879653513)) (node (lf 169328347856932) (lf 13134568226422340206660) (lf 117659019165736) (lf 169328347856932)) (node (lf 12953559217) (lf 811091) (lf 12953559217) (lf 12953559217))))) (node (node (node (node (lf 1204357) (lf 55531042054213) (lf 2056403) (lf 1204357)) (node (lf 14698373275) (lf 7449862223) (lf 3473689) (lf 14698373275)) (node (lf 1532077) (lf 53332555816989) (lf 3490135) (lf 1532077)) (node (lf 12685058213) (lf 129757741859012) (lf 117659824472116) (lf 12685058213))) (node (node (lf 11208417415) (lf 47833655336967) (lf 17114816699) (lf 11208417415)) (node (lf 15100813457) (lf 15101206733) (lf 3522857) (lf 15100813457)) (node (lf 8707709976289488437388) (lf 139103053766813) (lf 3408231) (lf 8707709976289488437388)) (node (lf 68723839311931) (lf 57731273498697) (lf 139650862661696) (lf 68723839311931))) (node (node (lf 1155085) (lf 12101424440460528091144) (lf 1720444884832075838) (lf 1155085)) (node (lf 125905424130181) (lf 1531274456545771588) (lf 3277119) (lf 125905424130181)) (node (lf 16040452239) (lf 140202833862863) (lf 3449251) (lf 16040452239)) (node (lf 106115557073053) (lf 139104127590605) (lf 139653278580836) (lf 106115557073053))) (node (node (lf 954862087519248530) (lf 7315497029) (lf 3293443) (lf 954862087519248530)) (node (lf 1384489) (lf 1843415) (lf 3195211) (lf 1384489)) (node (lf 12953460881) (lf 193520556802128) (lf 92368640737296) (lf 12953460881)) (node (lf 12953575599) (lf 140203773452495) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 9592613182895642705925) (lf 55531042021381) (lf 137454121795762) (lf 9592613182895642705925)) (node (lf 6936696433977169445004) (lf 14966972615) (lf 3440925) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 68725987057749) (lf 3408225) (lf 4094042157)) (node (lf 1482921) (lf 129757741613220) (lf 1736788) (lf 1482921))) (node (node (lf 2751537159) (lf 12027736546106405347334) (lf 68726792364093) (lf 2751537159)) (node (lf 1351717) (lf 8265082710607389065360) (lf 3309867) (lf 1351717)) (node (lf 7449485359) (lf 139103053717709) (lf 3539303) (lf 7449485359)) (node (lf 68723839311925) (lf 1621353597059760168) (lf 126457259802696) (lf 68723839311925))) (node (node (lf 112710479126669) (lf 13490512069) (lf 140203773386943) (lf 112710479126669)) (node (lf 810742502202318980) (lf 990909030104334484) (lf 3440961) (lf 810742502202318980)) (node (lf 35737416605737) (lf 17114587355) (lf 3375485) (lf 35737416605737)) (node (lf 139100905971885) (lf 1135037413527748780) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 5838659591) (lf 15906513101) (lf 3449251) (lf 5838659591)) (node (lf 10920940888539839889416) (lf 1843401) (lf 3178833) (lf 10920940888539839889416)) (node (lf 12550840499) (lf 1859683) (lf 92369446043676) (lf 12550840499)) (node (lf 17114325167) (lf 15973843152) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 13221798021) (lf 125907840311429) (lf 8389615675) (lf 13221798021)) (node (lf 999887088542466190) (lf 53331750412361) (lf 3227943) (lf 999887088542466190)) (node (lf 11879686309) (lf 68725987057693) (lf 3539297) (lf 11879686309)) (node (lf 12819341499) (lf 13208337187768711561254) (lf 1884262) (lf 12819341499))) (node (node (lf 2751602697) (lf 963883583378350214) (lf 14020088513050138345532) (lf 2751602697)) (node (lf 29139809902597) (lf 6107619411) (lf 3227955) (lf 29139809902597)) (node (lf 11879702695) (lf 1826911) (lf 3342701) (lf 11879702695)) (node (lf 33538661785629) (lf 1639370194458083372) (lf 125358553464916) (lf 33538661785629))) (node (node (lf 88520417992845) (lf 745549) (lf 140203706269886) (lf 88520417992845)) (node (lf 56628003282983) (lf 1540282755446358038) (lf 3178821) (lf 56628003282983)) (node (lf 11215908654132681342992) (lf 17114587343) (lf 3506557) (lf 11215908654132681342992)) (node (lf 9298023808194401697948) (lf 1648378493358686254) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 18790662152) (lf 15906611405) (lf 3547567) (lf 18790662152)) (node (lf 11879653543) (lf 6376087635) (lf 3424597) (lf 11879653543)) (node (lf 33538661834789) (lf 1876069) (lf 1376296) (lf 33538661834789)) (node (lf 175926223028284) (lf 1007715) (lf 175926223028284) (lf 175926223028284)))) (node (node (node (lf 2617434119) (lf 1630279) (lf 17114833147) (lf 2617434119)) (node (lf 10805813393) (lf 14027448521) (lf 3408169) (lf 10805813393)) (node (lf 11611185293) (lf 139103322218715) (lf 3457381) (lf 11611185293)) (node (lf 9224227824150620029082) (lf 130857387704518) (lf 116561118134336) (lf 9224227824150620029082))) (node (node (lf 92918464454791) (lf 44535120453701) (lf 139104999932092) (lf 92918464454791)) (node (lf 55528357404677) (lf 1744981) (lf 3473717) (lf 55528357404677)) (node (lf 11745419407) (lf 69825498701911) (lf 3342703) (lf 11745419407)) (node (lf 139101174472891) (lf 15906676909) (lf 139652339056726) (lf 139101174472891))) (node (node (lf 12013756563) (lf 5436448837) (lf 3195139) (lf 12013756563)) (node (lf 127005338443943) (lf 14967038151) (lf 3457353) (lf 127005338443943)) (node (lf 11879686313) (lf 1585320401457348688) (lf 3408255) (lf 11879686313)) (node (lf 69823350956079) (lf 16040911023) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 10537361555) (lf 6376005711) (lf 3277079) (lf 10537361555)) (node (lf 792726454291169416) (lf 9224371956933029675162) (lf 3359063) (lf 792726454291169416)) (node (lf 1387141674136125476) (lf 13134568226422340206628) (lf 125355600674856) (lf 1387141674136125476)) (node (lf 869299194305052832) (lf 811059) (lf 869299194305052832) (lf 869299194305052832))))) (node (node (node (node (lf 1204359) (lf 46734143692805) (lf 2056371) (lf 1204359)) (node (lf 1286173) (lf 14027448519) (lf 3490073) (lf 1286173)) (node (lf 1532079) (lf 68725718605909) (lf 3539287) (lf 1532079)) (node (lf 12148056213) (lf 129757741858980) (lf 139650057355316) (lf 12148056213))) (node (node (lf 13355901063) (lf 56629748359175) (lf 16846119099) (lf 13355901063)) (node (lf 106113677893777) (lf 14027432081) (lf 3162411) (lf 106113677893777)) (node (lf 1433647) (lf 139103322218701) (lf 3424615) (lf 1433647)) (node (lf 68723570860085) (lf 57731273498665) (lf 116561655005256) (lf 68723570860085))) (node (node (lf 42333143965709) (lf 12101532526851584983048) (lf 1720444884831944766) (lf 42333143965709)) (node (lf 125906229502117) (lf 186923151433796) (lf 3350935) (lf 125906229502117)) (node (lf 1450033) (lf 17114603743) (lf 3187075) (lf 1450033)) (node (lf 139101174472877) (lf 139104127590573) (lf 139654889193596) (lf 139101174472877))) (node (node (lf 954862087049461892) (lf 7315628109) (lf 3326211) (lf 954862087049461892)) (node (lf 26940786663461) (lf 1761481) (lf 3244363) (lf 26940786663461)) (node (lf 3959857203) (lf 15101305041) (lf 1179664) (lf 3959857203)) (node (lf 140200686117039) (lf 140203773452463) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 13221601413) (lf 11953940565911115702276) (lf 2056315) (lf 13221601413)) (node (lf 8117414157133615939732) (lf 16040714439) (lf 3522845) (lf 8117414157133615939732)) (node (lf 7315267629) (lf 53332555767837) (lf 3440993) (lf 7315267629)) (node (lf 1581225) (lf 1892455) (lf 1753174) (lf 1581225))) (node (node (lf 4899020807) (lf 127007486189767) (lf 1711436586065690716) (lf 4899020807)) (node (lf 29140078370853) (lf 5839167571) (lf 3326251) (lf 29140078370853)) (node (lf 4228243495) (lf 139103053717661) (lf 3211625) (lf 4228243495)) (node (lf 35738221912093) (lf 1941613) (lf 138551887888456) (lf 35738221912093))) (node (node (lf 11745239183) (lf 14027399367) (lf 140204511707358) (lf 11745239183)) (node (lf 1026919682631073957) (lf 1761367) (lf 3506497) (lf 1026919682631073957)) (node (lf 26941055115281) (lf 140202699579599) (lf 3391869) (lf 26941055115281)) (node (lf 139100905971869) (lf 1957999) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1252047976952643590) (lf 14832738501) (lf 3482023) (lf 1252047976952643590)) (node (lf 10920940892388331929608) (lf 123159665344712) (lf 3211601) (lf 10920940892388331929608)) (node (lf 12550824083) (lf 6913040483) (lf 1277980) (lf 12550824083)) (node (lf 1144019871287689390) (lf 15973843120) (lf 1144019871287689390) (lf 1144019871287689390)))) (node (node (node (lf 7231862348606289805445) (lf 1026937276964864197) (lf 8523833435) (lf 7231862348606289805445)) (node (lf 999903581619568790) (lf 53331750395977) (lf 3309863) (lf 999903581619568790)) (node (lf 12685025453) (lf 68725718556749) (lf 3375461) (lf 12685025453)) (node (lf 12685107355) (lf 13208364209916567142438) (lf 2064508) (lf 12685107355))) (node (node (lf 4899086345) (lf 1035941177416278150) (lf 1711436585126035516) (lf 4899086345)) (node (lf 55528894308389) (lf 5839151123) (lf 3375413) (lf 55528894308389)) (node (lf 12819243183) (lf 53332690034775) (lf 3211631) (lf 12819243183)) (node (lf 68723570810925) (lf 1639378441399271468) (lf 138552693194836) (lf 68723570810925))) (node (node (lf 7674638256168252850312) (lf 181425459019852) (lf 1148555359906676926) (lf 7674638256168252850312)) (node (lf 56627600613383) (lf 1540278906820018198) (lf 3342663) (lf 56627600613383)) (node (lf 11879702697) (lf 9371954918371161194702) (lf 3539325) (lf 11879702697)) (node (lf 9298023808193998979228) (lf 1648386740299874350) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 18790662152) (lf 15906480269) (lf 3383707) (lf 18790662152)) (node (lf 11342766217) (lf 14967087323) (lf 3473749) (lf 11342766217)) (node (lf 1387141674136125476) (lf 59930430971941) (lf 105564391079976) (lf 1387141674136125476)) (node (lf 175926223028272) (lf 1007699) (lf 175926223028272) (lf 175926223028272)))) (node (node (node (lf 4764917767) (lf 47834058006599) (lf 16980599003) (lf 4764917767)) (node (lf 12953329821) (lf 15101206735) (lf 3424553) (lf 12953329821)) (node (lf 15906218149) (lf 123709890977949) (lf 3506533) (lf 15906218149)) (node (lf 1548349) (lf 130857387704486) (lf 117660629778496) (lf 1548349))) (node (node (lf 110510650499207) (lf 40136939708425) (lf 139104060407996) (lf 110510650499207)) (node (lf 55528894275589) (lf 1531274456545771588) (lf 3506485) (lf 55528894275589)) (node (lf 16040452263) (lf 69825498701903) (lf 3482023) (lf 16040452263)) (node (lf 103916399665309) (lf 16980484301) (lf 125359358771296) (lf 103916399665309))) (node (node (lf 7748434236364146507923) (lf 6241787981) (lf 3227907) (lf 7748434236364146507923)) (node (lf 127004935774343) (lf 14430036119) (lf 3490121) (lf 127004935774343)) (node (lf 12953460909) (lf 1585320401457348688) (lf 3441023) (lf 12953460909)) (node (lf 1432213954964701230) (lf 17114718415) (lf 1432213954964701230) (lf 1432213954964701230))) (node (node (lf 12550643867) (lf 7449747535) (lf 3375385) (lf 12550643867)) (node (lf 483373) (lf 1810525) (lf 3408215) (lf 483373)) (node (lf 169328817643556) (lf 13134550210374361710628) (lf 126455112319016) (lf 169328817643556)) (node (lf 1613893) (lf 679987) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a2e4c22305a5 0x143a2e5c2290676 0xd842e6c4830a8a 0x174620884468b9f) (w 0x4222e9c2af05a9 0x111a0f1c1e303ce 0x154428c41e787ee 0x11dc27e82d88a33)) (q (w 0x175e03b85d588fe 0x153a2ecc55b09f9 0x177628685db8aa2 0xec41888361085e) (w 0x17862ec847e8bbf 0xffc16a45e385aa 0x179e20e84388bcb 0x15622f4c2af0581))) (q (q (w 0x17b62a685eb8ab6 0x18603e80610119 0xffc046c1ab02f1 0x38e09d80e28bdf) (w 0x7860f081e50211 0x10f20f2c36f0721 0x156c27845f1883a 0x151424645f389fa)) (q (w 0x154426545f58976 0x17e62a484e48bef 0x15642fdc55b0a15 0xb0a2ffc3630bfb) (w 0x7b408446018be6 0x18160f484528c07 0x1544279460786a6 0x13f2305c50d0c13)))) (q (q (q (w 0x144c28845fb8bf6 0x12e2306c4cf0a23 0x151427a460f8bee 0x22c162848d0c23) (w 0x12362a8850c8117 0x10ea309c60b06bd 0x156c2644615883a 0x18661dc843e8c2f)) (q (w 0x95c256850909d1 0x11a4257461b8202 0x73c21e44af8202 0x11ee2a1847a8c3b) (w 0x10fa30fc5510971 0x12fa310c331077e 0x5ec311c4f90a26 0x14fc27b46258586))) (q (q (w 0xdfc16186278a3a 0x18ae30583648c53 0x7e22acc6170ab1 0xffc16246178c1e) (w 0x18ac163417d82fa 0x18ae28984f8858b 0x148a316c3af087d 0x105c223462f8ab6)) (q (w 0x18ce19282588c63 0x40231ac3ff0585 0x148c1c844ad895a 0x5741f9463788ee) (w 0x47c1f746398782 0x38408381708c77 0x154a31ec18f0316 0xc54219463f8a8a))))) (q (q (q (q (w 0x17de2fb854e8c83 0x154424e464383ea 0x127c2a284cc8c8b 0xbe617c83568c8f) (w 0x5e21abc4270819 0x17e429b442787fe 0x7742fcc3d504ae 0x14062a285008c93)) (q (w 0x136a325c2d30abe 0x143e28784db8a8a 0x193e1b1864d8492 0xfc2328c41d089d) (w 0x19560708653826a 0x12a432bc54308bd 0x73408446598002 0x127e2a2849e8cb7))) (q (q (w 0x139a32dc1c10cb5 0x195e12b80010cae 0xd942eec5dd0865 0x197e19e82d28cbb) (w 0x1986279855109b1 0xc96040832505f9 0x7460e181d10211 0xdfa198c3310c65)) (q (w 0x17f42234633816e 0x2540cd81ee8cc7 0x11a423341ef8132 0x11a616f809888cf) (w 0x1412332c5d90a99 0x60c0c845058a26 0x11dc28583608ccf 0xabc334c2d309fa)))) (q (q (q (w 0x1032336c30d0cd7 0xc3c160466f883e 0x9641e581088ce3 0x10fc21e841f0842) (w 0xfba1e5c33103a2 0xefc12c4673875e 0x10ca33bc41f0ceb 0x27c23446798822)) (q (w 0x123624684b888d3 0x19ee05b83ab06fd 0xbbc33ec24f07e1 0x1a0633e82348cff) (w 0x1a0e1b0860d03e9 0xb740c6866b0b09 0x161619a830d043a 0xe12335c60b06c1))) (q (q (w 0xb4c2c746858776 0x1a260c785748d0f 0x13c423b84fd0d0d 0x12340bc46878582) (w 0x1a2e18681ad06c2 0x1a2c2cf818f0ca9 0xc3434383ff055e 0x167c2c286548b3f)) (q (w 0xcd416e82ef049e 0xe6c0148359043a 0x183c0fa4585857a 0x962307c1790b3f) (w 0xfc41f782870786 0x1a1e08480f50cab 0x108c212813b01c2 0xa42c2844f08aa)))))) (q (q (q (q (q (w 0x17741b045858736 0xfc408c83ec8bbb 0x1a2e16e84548233 0xa407084230d0d) (w 0x8d407a867c8d1b 0x7ac346844f051a 0xb3c014813b01c2 0x1a3e07a80e08d1b)) (q (w 0x8d433e8691826a 0xa43468455051a 0x1a1a346c39b059e 0x113c0708423084a) (w 0xa434582dd0276 0x1a4e21281088d0f 0xfc408c844f026a 0xbac11a8287051a))) (q (q (w 0x161434686870b66 0x10c22c2c39b0052 0x1a3c1f846878bee 0xa1c1f846538ca6) (w 0x1a3e33e82350d1b 0xe6c01480e1026a 0x137e28984de8d2b 0x1a3a34bc13501c1)) (q (w 0xe6c014869501ea 0x1a6624080788d2b 0x1a762a7869b88d6 0x1e4244c4750911) (w 0x1a86171858c8d3f 0x8c42c546958d2a 0xabc102858f0d47 0xafa352c2c1058e)))) (q (q (q (w 0xa4c1b246a7840a 0x153c23583f10a1a 0x161c3398411085e 0xc341cd818d01ea) (w 0x184630885528ce7 0xebc0ff842f058e 0xb02354c3870712 0x154c27c843307ee)) (q (w 0x12ec25f846d08e2 0x155431586a48d57 0x6b435484330b26 0x3cc2cc85890822) (w 0x19cc1868399031e 0x118422f80008ce7 0x2dc35485c488bf 0x5fc1fc8461815a))) (q (q (w 0xc340d686ab02f2 0x11b427a82c08d4b 0x10cc0bc855307fe 0xd42b546ad8d56) (w 0xfbc0a3816501d6 0x12742a9842f075e 0x13cc27a846b08da 0x1ab41ff81750582)) (q (w 0x8141c285c481d7 0xabc2de82310b62 0xb1c16083af03fe 0x11c42a984f9085e) (w 0x5ec25d84bf08da 0x1032075c0eb08c2 0xbbc00282db0c7a 0xe2412682710432))))) (q (q (q (q (w 0x2b405b85c5070e 0x13e423884bf02f6 0xfdc1fc840f0582 0x9120bac2bd0052) (w 0x3aa122c2c70cc2 0x160435285a502ea 0xe641cd80d306b2 0x1a542c28673061a)) (q (w 0xa434b83ee81d7 0x11b42a9842f075e 0xffc16084f502eb 0x16ea230c411061a) (w 0x11b605680b70d52 0xabc16085f30cbd 0x5ec0ba84ba88e3 0xe6c118846108da))) (q (q (w 0x104410e84710732 0x19142794175861a 0x8141d582c701da 0xebc34e842e88c3) (w 0x382236c13507de 0x59405381fd0276 0xec2b4859b0ae2 0x11b407044bb806a)) (q (w 0x67c1cd80290976 0x104435681b9035a 0x19cc0758175061a 0x1e20bac6950b0a) (w 0xa4c1f6446d8b9e 0x4f409d84688977 0x6e42bb856d01c2 0x15ec16e86ad035a)))) (q (q (q (w 0x3ac208847102ea 0x19cc1868029043a 0x17a075c5850d2a 0x1034004842905f6) (w 0x41c0c181870196 0x10a417d809a80bf 0x334002863d081a 0x4f409d805f0322)) (q (w 0x10ac0708103020e 0xbbc16d82dd05be 0xe6401483590d52 0x1a54339830d057a) (w 0x32e208823b0b0a 0xfbc1f8826d0799 0x384081813502eb 0xe6c01480cb05f7))) (q (q (w 0x161434a86730856 0x7fc14982448197 0x4d402f838907e2 0xb7c23080e10b8a) (w 0x161c01d82ef05b6 0xd6410e80cb0b02 0xe641cd802901a6 0x19cc18682bd0856)) (q (w 0x8ec07585850d2a 0x160401d807880bf 0x32c20886a88197 0xb1c279846b0902) (w 0x32e186838903fe 0xbea075c3ab048d 0xa402f80ad0196 0x19cc21583990736))))))) (q (q (q (q (q (q (w 0x19b202fc5850d2a 0xd6433f40cb867a 0x38409a86a3057a 0x161434a867300be) (w 0xd5a02fc39b0052 0xec07542fb8576 0xd5e0d686ac81d7 0x162a214c4af0a79)) (q (w 0x10ba230c593040a 0x11d4252426584ca 0x11c606e810888d3 0x40223ac4750981) (w 0x143c1b244a58cb2 0x13d635581788983 0xd5e1ab81ad07f2 0xb02254c4a90201))) (q (q (w 0xfe41ff842f0c22 0x154e1fa837a89f3 0x95a2b4c03b048d 0x6fc08444e789ce) (w 0xfdc21941bf8396 0xd9428782428ad7 0x11bc24280788adb 0x20417e446f89ba)) (q (w 0xe1a17ec423069a 0x154424045778772 0x46c06645858972 0x864137843f030a) (w 0x199a2c3c385002a 0x146426c45bb81e6 0x171613583ec8b7b 0x33e0c2811b019d)))) (q (q (q (w 0x16ec06680050c79 0x1032002c0f30306 0x1608f80050cee 0x107c19885c50665) (w 0x161c067843b087e 0xd6416d80f3000a 0xaf41cc839b0052 0x5a002c2330462)) (q (w 0x19404d809700aa 0x10340b781990012 0x964084841f010a 0xab41e083b9042e) (w 0x3dc32983ef04da 0xb7416f82db01ea 0xaf401483590796 0x8c411980dd000a))) (q (q (w 0x160c6839b0732 0x121400bc53f09b9 0x17602e817080ab 0xd92032c6610585) (w 0xf1c1c340858b9a 0x62c02e809a819f 0x38409d813d020e 0x1184122405d8052)) (q (w 0x26c01d85748137 0x6440c0843d05fe 0x96420f840d00ba 0xfbc14983bf0772) (w 0x87416e82df0ca6 0x4d411982310736 0x14351802901c2 0xfe422340058732))))) (q (q (q (q (w 0x1616d800480bb 0x204dc6090901 0x165a07bc45b08b2 0x1ca002c05f000a) (w 0x13f423b805f88fe 0x1da09ec2d7020f 0x5be27e847708fe 0x12820c0c5d9096d)) (q (w 0x66624281838a7e 0xd8210bc5e105ad 0x11d40bd4231861e 0x10bc27c8557048b) (w 0xb0404d8072855b 0xb762a2848285b7 0x114216fc073099a 0xa43294331883a))) (q (q (w 0x14177824f0736 0x197a002c359057a 0xc3c2b7424f855e 0xf2e2f786708733) (w 0x1a842d982eb0469 0x141cd80290d1a 0x1034167868e881b 0x4d61cd8029026a)) (q (w 0x4cc1ea81db0851 0x5ea206c443088e 0x1e2214c0790b0a 0xa407044598066) (w 0x3d4350868e88b7 0x384002839b0052 0x3b2002c029026a 0x10ca07ac0b70756)))) (q (q (q (w 0x153c09ac17907f2 0x1da235c46b0972 0xec07a405580aa 0x15ec19e858088ef) (w 0x115e0f584568907 0x5e2250c69f0a29 0x12fc09a44b987f2 0x156c24d41358aaa)) (q (w 0x13d60dc84f489bb 0x115a27cc59f02ed 0x5440fc4425884a 0x75408281d688af) (w 0x1154146868083ab 0x1a44070813b0d16 0x195434941d78052 0xd1c22744fd8846))) (q (q (w 0x1a440eb80dd09fa 0x142c880290736 0x1a6c27941d78b32 0xb7e16f81f88737) (w 0x13d2279c1b303f1 0xff41be44f58636 0x9b41f744fd82f6 0xec077454f87e2)) (q (w 0xb5c1fd83908ab7 0x161e18d85e88af7 0xb022cfc04f00ad 0xdc41d045b38636) (w 0x171626c824a8b77 0x146e218863f0a35 0x17360dd81c50211 0x91a2e7c34708a5)))))) (q (q (q (q (q (w 0xf4c30d45e18b7a 0xc6c0be45f387a2 0x184421a417d8372 0x18f6289851e886b) (w 0x14a2313c62706f5 0x137429145298a7e 0x13dc25e817c89bb 0x12f629f851c82fb)) (q (w 0x10ea03fc07f0339 0x100c228419d8772 0x119e23380008a3b 0xe4a291c0390495) (w 0x194123453f86de 0x134626984d08c7f 0x1916111836f0729 0x121a329c69308a1))) (q (q (w 0x1514293463d8c7a 0xeec10883848a4f 0x71c0de81088a8b 0x19561b8839c837b) (w 0x19662cb81b30add 0x115422983e10d25 0xf6421286030cc3 0xe2e201838a884b)) (q (w 0x7ac22946678872 0x1912336c6930212 0x11940004645874a 0x117622e800088cb) (w 0x32000c4630001 0x129c080400d88e6 0x406255810088c7 0x95a0b5c4b502d5)))) (q (q (q (w 0x139412b447389c6 0x12ae2748256894f 0x100212bc4eb04ad 0x152c20d44018a82) (w 0x10062a884008837 0x123a243c513090d 0x134c006448f89a6 0x118e2a38462801b)) (q (w 0x11e2239c54708e5 0x152422e44798a92 0x129e2a484a688bb 0x1252248c5430921) (w 0x150c0b544958a86 0x629d800082d7 0x1192080c53b0201 0x142425544658a12))) (q (q (w 0x126626384988957 0x129225ac0b709f9 0x2d4263c16902ce 0x74a269c17f02f2) (w 0x10e41f9842102ba 0x117a271c3b9087e 0xb5416c82b7044a 0xacc158865689cb)) (q (w 0x13ae18782c489d3 0x1e404dc09b058d 0x92a284c30f09fb 0x182416344c18982) (w 0x182431a81788a27 0x35c252453b8c3e 0x107422944a581aa 0x150e19c86308a83))))) (q (q (q (q (w 0xc9203fc16d00fd 0xc9620f834b0576 0xd2e037800108f9 0x11f62b380a70add) (w 0xc042a3c33906c1 0x152e1a985408a93 0x15022a8c1e90b31 0x151a318c35303d2)) (q (w 0x8141254547860a 0x105421946738076 0x4ac09684448cef 0x4ac0968448888b) (w 0x11cc29883b68cff 0x118e23184b08a63 0x11cc276415582aa 0xede08783b688e7))) (q (q (w 0x5ae0c9816b0951 0x10da0c9c36f0801 0x69433b44b1821a 0x9742a9842e89db) (w 0x7c1ca45538762 0x4b4094853e803f 0x19de01880788a7f 0xb04163820b09d1)) (q (w 0xa16142839089d3 0x7400f42818502 0x12ce22f84b2803f 0x139a340c36f06f5) (w 0xf040f0468b852a 0x624203843c8d1b 0xedc2578534880f 0x76c20c8446876f)))) (q (q (q (w 0x1a3e133837a8833 0x110a34ac03b0491 0x1a5e19f836304fe 0x1a6e1d9810d0861) (w 0x166234ec1db03e9 0xa5412446a386a6 0x12c608784b08d4b 0x3c2355c48700e5)) (q (w 0xe8a0ccc0790332 0xfd434b46ad87b2 0x1ac60b285668d5f 0x1852359c3df0ca1) (w 0x7360e686b58782 0x27c330815f03f9 0x14f41ea46b783d2 0x7f434683f28d73))) (q (q (w 0x1a760d2869c8d1b 0x143e1b1850f0495 0x111a35dc4d10d39 0x77a35ec4c90bd6) (w 0x191c07744c5898a 0x1ec04446bf83ee 0x1b0634f856280f7 0xd92361c6090585)) (q (w 0x35c1ca464d8c9a 0x1af635e81f48d8b 0x11b2250c4a106c5 0x106430d446d8076) (w 0x1b1e15882be8833 0x1b2616e84cd03e9 0x1122237c46f0ce5 0x156422446cb8bd6)))))))) (q (q (q (q (q (q (q (w 0x137407746cd83ee 0x5640f1865289bb 0x28c346465382be 0xdf2346c1650552) (w 0xf3c22146cf821e 0xe7409f81088da3 0xf0420184210742 0x19e2369c43f087a)) (q (w 0x108421d46438c86 0x1b5613e83608cf3 0x150432881430cd9 0xec2c546d7839a) (w 0x18f631e80788db3 0x13f236dc3dd0745 0x1b5c2cb86dd861a 0x11be1d5846e8daf))) (q (q (w 0x14841d780b30701 0xc0434f843f0c36 0x10621c0c4fd05fe 0xe0434f80ff0ac6) (w 0x49c237835b052a 0x10fc21083c10212 0xbfc180830b0c3a 0x165c27e81cf0756)) (q (w 0x1b5c2cc80ff8dba 0x163423085090ade 0x1b642c5859305c6 0xe0620885dc86b7) (w 0x1a8a1adc35b0b11 0x1184284856f01fe 0x164c2c482e30b1a 0x3fe36c858b06b6)))) (q (q (q (w 0xf642278403073d 0x113c201839c86b7 0xd6e1ad83d9000a 0x7d2237c1ed0cc1) (w 0xce425545098d0e 0xce42734687867e 0x1b2c285469f867e 0x183630683608d97)) (q (w 0xd8236bc2ff06c1 0xc541b046d9861a 0x57c0ac81088dbb 0x3fe0c580fe82b3) (w 0x7e236fc30d0b2d 0x4fc07045f78bee 0xb02070c3a1073a 0x182e1b0813f8c16))) (q (q (w 0x15ba370c51106c1 0x1b8e17f830f0c3a 0x110a07fc2e701fd 0x110a372c3610bfa) (w 0x7ac22846e78822 0x5840ad86930212 0xefc19685e68dd3 0xf840f684508dd7)) (q (w 0x3fe07f858e8ddb 0x7da374c6e907e1 0xec41bd453f8a7e 0xa041b143b18406) (w 0x1bbe31582be8503 0xe4236ac6d506c9 0xa0413fc27f04f6 0xf5e29b83d68503))))) (q (q (q (q (w 0xe7a29bc20d058d 0x11041ce81d783ae 0x1bce0d684308de3 0x14a37ac29906c5) (w 0x14e04b80950282 0x10e204ac33505a5 0x50620f80978772 0xe32329c3d90ca5)) (q (w 0x17ec16a46f7875e 0xf0421f45fb86c2 0x1bee02580588df3 0x1bf61de80c7070d) (w 0x1bfe1ce8005073d 0xe12380c371070d 0x814163470386e2 0x198e33183608e0b))) (q (q (w 0x119a383c3710dfd 0x1394384c06b00da 0x1362272c4e704ae 0x81431445138a26) (w 0x1764317857a8e17 0x189e31382c28af7 0x12c60d884b103f1 0x1ca355c6ab097d)) (q (w 0x1c36187809b8136 0x8c2387c30f058d 0x188c0bc4231867a 0x1c4e1f084548e23) (w 0x51622a81450131 0x115238ac2ab06d5 0x130238bc3df068a 0xe0c16647198532)))) (q (q (q (w 0xf7c1aa84548707 0x10740e3843a88ab 0xefc21c471b878e 0x1c7e20e86ec8e3b) (w 0x1c8620e81ed0b9d 0x222391c4750a41 0x7da044c1790bea 0x137c07545f582a2)) (q (w 0xd6417747258a56 0x1bc61ec86f08e4f 0xfb233cc3b90cf1 0xdc41c4472987b2) (w 0x1cb638882c28e57 0x672397c5ff0891 0x13402c4731883a 0xa741f8404d854e))) (q (q (w 0xfcc14583ee8e67 0x1cde1f183ee8e6b 0x25a39cc3bd0719 0xd14359473b883a) (w 0x1cf624a80da8d67 0x1fa39fc1ad03e9 0x42434981bf03d6 0x1d060b0815b00ff)) (q (w 0xfba3a1c229049d 0x10fc0e883dd02ae 0x88c07482468e8b 0x5406640e98c8a) (w 0x1d261c2811b0e8f 0x186421c8403070e 0x4c406c474b8772 0x1b9206cc391072a)))))) (q (q (q (q (q (w 0x4223a6c30d0822 0x10f421c8121032a 0x131e26381788e9f 0x190620881b90c81) (w 0x12fa20dc4ab0835 0x6cc2ee46e18dc2 0x1b240394751862a 0x1d4e01a80788d93)) (q (w 0x1c023aac3bf0c29 0xf6419847578772 0x1d6e13882188eb3 0x1d76208833d0885) (w 0x1b6a3afc30d0bd1 0xa3c11a46db81ba 0xf7c3994761873e 0x1d8e1b886f08e67))) (q (q (w 0x1c0a316c19f0c59 0xfdc32f47658592 0x8623b3c69704f6 0xa941f94769802a) (w 0xeac339476b877e 0x154e12f85528ce7 0x1db6180830b04ad 0xe0a319c36f0c65)) (q (w 0x10f421f8407080a 0xe0e03181cf065e 0x9441f883e304b1 0x9c4068821b01f2) (w 0x47c1668109002a 0x10fc2028421083e 0x18c0e7861d080e 0x2fc0bd40d1865e)))) (q (q (q (w 0x86e0b083f281f3 0x188c0bf42cd8782 0xbfc0cf82c1080b 0x174a203c4390876) (w 0x3a41bf461d820e 0x13dc3178017097a 0xdbc15786a709e2 0x9c6138843e81d3)) (q (w 0x1da2311c1ff09f9 0x1dbe1c386a784de 0x88c15b806b05ad 0x5ec391837e8ee3) (w 0x10cc30885b28e47 0x54a3b9c3f907fe 0x88c1c847758966 0xb523bbc36f0723))) (q (q (w 0x8a432b477980d6 0x1dee2e982d300d6 0xb823bec22305ad 0x99415f477f8576) (w 0x9962ed8609062e 0xca6152832906d5 0x110a3c0c1e90b9d 0x8b23c1c4170682)) (q (w 0xd0c30d422d89ae 0x97c1b044d78682 0xa5430d425f86c6 0xf5422f85388f0b) (w 0x172432f8283044a 0x166432885968a73 0x13a4179841a8f0f 0x182a179c6090802))))) (q (q (q (q (w 0x1c2a20dc3370602 0xa8c1f6470b86de 0x29c0fe43ed877e 0x9c61378270814f) (w 0xdea3c4c0b702f5 0x40426245e18bc2 0xcec19b84e68203 0x1e2e1008656898b)) (q (w 0x1ae2116c4670459 0x4c10c46b9895e 0xe1c3a383848f1b 0x100615b84008f1f) (w 0x9e013802303dd 0x17220f7c2b505a5 0x1e462ec85eb03ce 0x12960b381690949))) (q (q (w 0x1a7a3c9c30d06ad 0xec35f479588be 0x1e5e1e984a88d7f 0x8da3ccc03b01e1) (w 0xea4074479b8052 0x1e76106877a81d3 0x119424b479f8586 0x2b40bf47a181b2)) (q (w 0x17241fd83908f47 0x1d742af85010a4e 0xcf41ae47a5867a 0xdec2de82428f4f) (w 0x16f630681f886f7 0x18360fc864701e1 0x5da323c2050585 0xf4422147a982ce)))) (q (q (q (w 0x81429d47ab867e 0x81418386c68f5b 0xad41a082d28d8f 0x53407847af8446) (w 0x11cc14d47b18166 0x92c131836488e7 0xbc2594263852e 0xd92259c1530066)) (q (w 0x76c25647b38616 0xabc13247b583ba 0x1ede17f843884cb 0xe4a2a4c5490a61) (w 0x4cc1c943f587ea 0x18241e54393825e 0x1b403a43cb88ea 0x1a3c15f47b9805a))) (q (q (w 0x8a4142468f8416 0xa0c37342858ef6 0x139a3ddc34305a6 0x1764157845f050a) (w 0xf6432842858c5e 0x1efe1a387148f7b 0x36a3e0c3b30861 0x36e07680f10252)) (q (w 0x3b23e1c7090ed9 0x105421840218042 0x1f160d5817e882b 0x71635b81c50cc1) (w 0x19860d480bb02fd 0xcc235bc1b10f81 0x10523e0c3e703da 0x87c32b4415834a))))))) (q (q (q (q (q (q (w 0x1cf425447c7840e 0x52e0a584a88e7b 0x1f2605781a902fd 0x1f2e057810d02fd) (w 0x19523e6c41704ad 0x7242c447cf87b2 0xc1c27347d18ade 0x53c0a547d3862e)) (q (w 0x53e1dc838c8297 0x199a0d3c1a70f51 0xee430c819f0f46 0x80411287c68ccf) (w 0x8600d80208f53 0xb5c00e801901d9 0x6d40bf401d8042 0x100c1c24021815e))) (q (q (w 0x6d61f38650815f 0x1ce2089c1130769 0x1bb433643e78186 0x1c4e0f687128e73) (w 0xb5a3e3c01f01b1 0x6a4256401b8036 0xdbc1bf47d58342 0x5160f681448faf)) (q (w 0x1f660ab815d0211 0x5a40bc81a105e5 0xb0c106836f08be 0xa3c22742f38c12) (w 0x196a11cc239051a 0xfb421d83f30272 0x96209cc3bf0546 0x10fa21dc34d06aa)))) (q (q (q (w 0x5741f7444f8236 0x1e742c947db87b2 0x1e2e103878a8f3b 0x1a3a1eac13307a9) (w 0x1a3e28c860906de 0x7ca14fc29f06d5 0x5640fe41f3888a 0xc6c0dc843482b3)) (q (w 0x1d841d044358b66 0x8c4187813e8ec3 0x11c0454231855e 0x94a023c3190416) (w 0x82e228823907d6 0xe7a11cc0c3019d 0xc3c16d43eb87ba 0x90c1e784ba8fbb))) (q (q (w 0x1d6a25dc2230eee 0x1d6e1c483870026 0xc34157813f0db1 0x36236cc33d027f) (w 0x1db41298499043a 0xd8c14081ff0526 0x1824294850b0586 0x126627f85030bb2)) (q (w 0x18a431380bd0a61 0x12643a1877b041a 0xabc20d833d0616 0x50c3a740bd86de) (w 0x50e20e85410ca2 0xe1c13480c50431 0x31621c8403070a 0x19b224cc0170491))))) (q (q (q (q (w 0x74435a446f88de 0x1ad60c685828a63 0x1d0e1dd82110719 0x1084084847107d5) (w 0x18043be44718806 0x7ca300c205055e 0x198405f84c703ba 0x157427d847502fe)) (q (w 0x7ce161853b0996 0x1204036802f00e9 0xabc10287ad03e6 0x1bcc0ff86f68edb) (w 0x1e8c0d685db0a76 0x6b428384ff08ea 0x195e11286568def 0xebc16186110de5))) (q (q (w 0x18461c4838703fe 0x11fc30485d90f3d 0x2f401580790902 0xabc20d80e50616) (w 0x182c19e861d00da 0x1f1c1fe8178817b 0x14ec27d852508ea 0xc1c30d479f8586)) (q (w 0xc3c33547a3862e 0xa9410c466b8ce2 0x1f3e10e87ce854b 0x1c42309c6130581) (w 0xfca388c5b30372 0x12543cf47df8546 0x1b41a1878b0fa6 0x88c3be877105a6)))) (q (q (q (w 0xc1c35a80e5055e 0x9c10e80948f3f 0xb3c1f587610742 0x16541b8861101e6) (w 0x1db42c986f70f3e 0x104415781ad06ae 0x9e2c4823b0d6a 0x9c04ac2ed0b15)) (q (w 0x1f6c21240278b32 0x189c1d784bb0b2a 0x1cb426c852507fa 0xabc2c984610f5a) (w 0x1f3c2ca43a18476 0xabc083877d05ae 0xdb4292839085af 0xe1c2ca83cf0a76))) (q (q (w 0xef43ed83ef03fe 0x19b40ae83e70186 0xe8416b8069028a 0x6b42c586b5068e) (w 0x9c2c482ed0d6a 0x16cc01b839a804f 0x254157856f0ace 0x9e01380a1014a)) (q (w 0x165a0a2c21d04a5 0x1e4c2c84027804e 0x162401386b505af 0xabc19e80bc804f) (w 0x63c0138596817b 0x1a3c17984c4804f 0x10ac35a82af0c3e 0x302179c33b004e)))))) (q (q (q (q (q (w 0xe860bc817b0352 0x120427f801b00e9 0x8343e1401b80da 0xf9e15782c30582) (w 0x143407c87c306c1 0xf9c27d860908ea 0xfae1e0810881f3 0x109604b84030aed)) (q (w 0x1cda25dc3c70c29 0x70e0e181d10fb2 0x70c33c87d90e69 0x2bc21c41c38772) (w 0xe32057c3c50422 0x1b4a108c0ad04de 0x184636d85b383a2 0x7fc23082ff0ccd))) (q (q (w 0x187c30482c30582 0xc741ed82588c4f 0x58c38a83f10ed6 0xdc2b380a50ccf) (w 0x1e2c12182470526 0x6c039806b05a2 0x1644313848109b2 0xcd401382af0b2a)) (q (w 0x1ad411d83410686 0xabc083877c8487 0xff41b783a0820f 0x1194249849701b2) (w 0x18bc00b82470066 0x13ec27884f708ea 0x1ac036878b0586 0xabc1218223020e)))) (q (q (q (w 0xd041a186b501ca 0x15bc19586d281b3 0x11d4396808d033e 0x16ca083c2c309f6) (w 0xc6403d42438656 0x123c083816709ca 0x8743d482c309f6 0x122c0d582d3043e)) (q (w 0x120403c80330002 0x13fc2e9806b0036 0x6157823b0c4e 0xc2411f80450115) (w 0x58c15580590002 0xac01b8567014a 0x90c2b781ab00f2 0x13fc169821d0db6))) (q (q (w 0x16542c886270902 0x13fa000c23b055e 0x88c00dc2d30c4e 0xabc11d80d90002) (w 0x1642022c0270d6a 0x1160228059812a 0x1ee16782bd05dd 0x22e11d804506b2)) (q (w 0xf9c34b819f0971 0x18242858561087a 0x1764282841f08ea 0x197c12c850709fe) (w 0x164c308821d045e 0x18743a283b9077e 0xabc19e860b05fe 0x41e20f825881b3))))) (q (q (q (q (w 0x70c117c0af012e 0x3642ca80bd0b26 0x8c4215858b0ade 0x9c045860b05fe) (w 0xabc35a8045067a 0x8ac2bd805e808b 0x1ef42cc405f80da 0xc9c12c408b8b2a)) (q (w 0x6d43a780bd863a 0x165420e854107ca 0x10ac2cc85910f0e 0x70e19a808a836b) (w 0x119429284970f8d 0x2fc361806b00da 0x1c2c102836f0c02 0x2f211fc223055e))) (q (q (w 0x164405ec73b0d66 0x39411f85930b32 0x1ad401380450386 0x16641a385908387) (w 0x1d3c2e7423f8116 0x16642c8841d0e42 0x13fc30482c105fe 0x70c11f822305a6)) (q (w 0x1c9c0228027055e 0x70e16782bd0476 0x22c1ec83ed0875 0x70c2c585950b32) (w 0x792121c027008a 0xb6c17982d10a4a 0x1d3c1e782ff00be 0xabc19a85410ca2)))) (q (q (q (w 0x90c2cc841d00b2 0x17e01380450386 0x18e417f82930c25 0x1bb42a087390e9e) (w 0x8c04941e5883a 0x82c0cb80ab04a6 0x74c0b180fb04de 0x18e41f98439089a)) (q (w 0xa8c1df83ed03a2 0x1a40f2843b0eaa 0xb3c376805f0c3a 0xd640f88173055e) (w 0x166420e8059071e 0x70c35a82430b16 0x18da011c045004e 0xb0416d84f105a2))) (q (q (w 0x1d3c11c82ff06da 0x7ac0f683cf0212 0xabc19a85410ca2 0x2b43a1405f883a) (w 0xee40f284070876 0x8c2c9805f083a 0x16412185990b16 0x9c35a82af0386)) (q (w 0x1b4437f4023808a 0x1160c78588804f 0x17e05b82050c49 0x2ae25f862b0ce1) (w 0x65e146828706d5 0x148a0e1c2ff0c15 0xd5432841d38532 0xa442a0420b87be))))))))) (q (q (q (q (q (q (q (q (w 0x52a121c41d08a2 0x36c0788167092a 0x121430f818302f6 0x187403c806d0902) (w 0x57c1f940db806a 0xe141c382510e8e 0x159a0a5c3b906e2 0x164c34680b701b6)) (q (w 0xabc2c1866b0fa2 0x15d40a5838f067a 0xaf4177818b008a 0xfca06dc359059e) (w 0xb0a129c2ef0552 0x18242ec874b0f3a 0x11fc17f830b00da 0x106c305861d0902))) (q (q (w 0xabc34685670ea6 0xb3c15e82ef0aea 0x165433587d106b2 0x5cc19e8045055e) (w 0x62c2c140db81b6 0x164206dc0db050f 0xff4314428d85da 0x11842c580b700be)) (q (w 0x1da202fc2af0b26 0x1d2c3818387064e 0x17c168c3710772 0xb3c15e828d05de) (w 0x174a02fc57502e6 0xabc00d42f382de 0x1df200dc58b0446 0xd043c5430982de)))) (q (q (q (w 0x1ac31f801b0686 0x88c01d830900da 0xabc14685950b16 0xc2200dc57500be) (w 0x6c143405f8076 0x12d200dc04501b6 0x13ec27b8475097a 0xbfc3e885f081b7)) (q (w 0xebc06d86710582 0x164c20e80b7080e 0x36e00d82af0b32 0x10f43aa82f704b1) (w 0x8426942f7883a 0x49c03684fb08ea 0x1f440de87dd0ce2 0x150412182f7033e))) (q (q (w 0xabc2cc871b03c6 0x15d400d80db0043 0x1642022c287008a 0x6c2cc841d0f02) (w 0x844203401b808a 0x6e00d8588808b 0x36e0bf862d0969 0x7b432d84bb0cd9)) (q (w 0xbfc36941bd8a82 0x1764160865f043a 0x1d4c240847f0c12 0x846157868d0ace) (w 0x67c3e880ab02fd 0x16542c980b70422 0xbbc0c782af0aea 0x2ae1ac82cf057a))))) (q (q (q (q (w 0x62c055814b0b29 0xb3c15e82ef031e 0x1ac412940ab86b2 0x13ec24487530ace) (w 0xee43a582ff0582 0x2ac2ba83a70b26 0xd6415782cf057a 0xa1c00d818f0316)) (q (w 0x52e1e081e28157 0x107405b84070eb2 0x842cc85950b26 0x164a0f1c0ab055e) (w 0x15d401081e3074e 0xa1c00d818f0156 0x2ae0b981908043 0x162010c0210b11))) (q (q (w 0xb420f1c5750756 0x16442ca859305da 0x63c0c581e3057a 0x1620f1c01b0042) (w 0x63c0f185750752 0x6e2c4801b0042 0xf643ac814b07dd 0x1c07040218ca6)) (q (w 0x5660f081588297 0x5fa0f0c58502fd 0x13fc23a853b06f2 0x58c1f941e38a0e) (w 0x90e1df83f28423 0x108437f83dd0211 0x642168c3c10806 0xc6600d830983e2)))) (q (q (q (w 0xf0418ec1eb0211 0xc9e30a87590f82 0xfba168c2d10879 0x167a195c3c1022e) (w 0x1740bd437982b6 0x140c29482808743 0xa143bd84e70a16 0x18a2142c2af08be)) (q (w 0xc2c14280b9041a 0x106c305806d00d6 0xdbc1d382af0c3a 0x1762ac805c850b) (w 0x9441f3c11507e5 0xdc4381878f070e 0xfb61b887030ede 0xf9e3c783e7070d))) (q (q (w 0x4563c78115070d 0x3e40bc81810b95 0x7ac30140f9855e 0xebc10e837a8303) (w 0xfc41f786ad0526 0x65408481370276 0xf643ac836d0656 0x9c43b441eb8de2)) (q (w 0x6742018385070e 0xb3c39342718772 0x9a195c2bd0476 0xb4a013c403081e) (w 0x11d43e24145828a 0x2bc1e2804486f7 0x2be1a68258808b 0xbce036802d05e5)))))) (q (q (q (q (q (w 0x33a1e2c1670c35 0x183a067c3c7089e 0xd243bf405d80ba 0x11361d38632881f) (w 0xeda227c0a50f7d 0xc6c3b9410f821e 0x106e15a841a876f 0x3420e2c1e90389)) (q (w 0xe943bb40d18706 0x3a610280e88707 0x1ab2245c2af0ef5 0x196c09d81370cfa) (w 0xf643ac82ef064e 0x166404a82cf057a 0x1acc0f582f6864f 0x164c23081b50756))) (q (q (w 0x1ec1ac823b071e 0xc9c2cc87630476 0x1ce203dc3190aea 0x73409c81b58876) (w 0xc642cc858b083a 0x164c17f80e88273 0x1c842e781bd0e9e 0x10741958591068e)) (q (w 0x4e42ba85990b2a 0x8b203dc31900f6 0x19dc127836304f6 0x158424485010a22) (w 0x4e619e85630abe 0x4e401386e30c15 0xcf4179861d00d6 0xabc1c782ed0b22)))) (q (q (q (w 0x70c30c41398b16 0xa142c982af039e 0x19ac2b741bd867a 0x4e42ca82af037a) (w 0xc6403d8059067a 0xe6c323407b8aea 0x1c0209cc03b0b26 0x6f61dc8271030a)) (q (w 0x4e611d82bd0272 0x70e11d84610c7d 0x100c0ff87b709f9 0x9c40c28387071a) (w 0x88c1d481c30772 0xabc15e81390b2a 0x1ec2ba803b0476 0x9bc0a2407b8632))) (q (q (w 0xfcc21c81e301f6 0x1d5415183bf033e 0x107415781e50876 0x95a07dc01b0046) (w 0x159c2b78709008e 0xb6c0cf81d1017e 0xbfc30a840704a6 0x19b43a7815d0782)) (q (w 0xcd419d83370a82 0xb3c15e86ed01f6 0x11e2c8841d055e 0xf1c1c682510c71) (w 0x15040f6866d0186 0x11c2c980450876 0x160c2cc858b083a 0x11603d8095055e))))) (q (q (q (q (w 0x10f421f842107d5 0xf8c1f8404783a2 0x18840834095853a 0x8340f940fb887a) (w 0x78c07c848b07f2 0xabc305830b0836 0x3e619e861d00da 0x67c07c822f0b25)) (q (w 0x11c0ab809501f6 0x15bc17f80d90b2a 0xabc19e82310c16 0x16400d80230b16) (w 0x8641c640958b06 0x11404a807a81b3 0x8fa022c07b031a 0x25600d8023074a))) (q (q (w 0xd6404a80bd0b25 0xb3c15e859905de 0x25603d80450476 0x199a05ec03700f1) (w 0x2f42b380a50556 0xbbc1ac8001066a 0xb3c15e85830b2a 0x6c01183a50476)) (q (w 0xabc32384fb0912 0x3140ab83f28003 0x15bc17f83b9008e 0xaf419e82310c16) (w 0x84200dc23b055e 0x120405e85670556 0x164411d86270772 0xabc2c185930036)))) (q (q (q (w 0x1ec02280950002 0xe82000c07b031a 0x2d40bd401b8c3e 0x132c2f5801a808b) (w 0x1740fa401b8992 0xdc43a4870080bb 0x98c0d0810e80f7 0x5c28a817f096a)) (q (w 0x12240a4861f0a32 0x1e40cc8481090a 0xec05b83ab012b 0x110c34b8648814b) (w 0x14542b1825f03ce 0x2dc21440c587ee 0xec04a40f98076 0x146406d4095816e))) (q (q (w 0x1ca06dc0b70c3e 0x6c0fb40fb8bc6 0x1ac355817a8037 0x185c3e4410782d2) (w 0x11940ee87b50faa 0xb419e81070036 0x1ac07d401b8062 0x175403940fb856e)) (q (w 0x5fc05f84c6821f 0x1ed402e41398cc2 0x1d2c3b282ee828b 0xba41f6417b8772) (w 0x5ee1dc874b02f6 0x1ee1dc807b0c31 0x70e190832d04b1 0x16320bdc2eb02f5))))))) (q (q (q (q (q (q (w 0x1b5a0e7c00105d6 0x122419e80db0a2a 0xeac2cc80790902 0x164c2c580210076) (w 0xc240e785830b12 0x73e17485908043 0x36c34c41e38b1a 0x401081e281b7)) (q (w 0x840bd858c8043 0x8600082cf0aea 0x15a0bdc2830459 0x78e02880990512) (w 0xcf416a82b50189 0x4de09b8108818b 0x17ac0fc867f0271 0x142c0d5859309a2))) (q (q (w 0xd842b7814f0a2a 0x1b4c17f832f0592 0x53c17f86e0829f 0x2fc2c9414f8da6) (w 0xbfc12b84e308ce 0xd842a38293052a 0x15bc2c1825f06c6 0x42c019877483cb)) (q (w 0x7e405e80790cfe 0x142c26884890bd6 0x162407281e50a2a 0xcc14a84e483cb) (w 0x1e412f83630a8e 0x12fc2ec84870a22 0x15bc0f2817f096e 0xcf40a7819f03a2)))) (q (q (q (w 0x1624000858d0b06 0x10ea0a7c06d00d6 0xe3c04583d90a9e 0x70c3a7408b8b32) (w 0x10ac3c3854107ca 0x22a0e8c599083a 0x1434880f3029e 0xbac2c580dd01be)) (q (w 0x1c72002c0010b1a 0x1f040e8843b065a 0xfca045c599083a 0xa4c17f816305a2) (w 0x1bd41b183610ace 0x2b41bd856e81bb 0x10f40b180fd065e 0x1e401385670056))) (q (q (w 0x142c24485eb017a 0xbac2c580dd0a2a 0x49c09c8592804f 0xcbc3a280470772) (w 0x160c2c4817f03ca 0x9040f784e481bb 0x97c1b18033052a 0x1764243851100f2)) (q (w 0x67c06e84b7097e 0x14045833d004e 0x16242c1806b00da 0x42c682eb0b16) (w 0xbfc3a78758800b 0x74420e833506c2 0x3142cc87c10b32 0x11fc24485d90a2a))))) (q (q (q (q (w 0x16341c7800500e6 0x842c885890002 0x9e24c8484800b 0x14045c2e90b19) (w 0x16010818f0002 0x860d181af0959 0x6a40bf810b03f1 0x37e023856e81bb)) (q (w 0x195a085c21304b1 0x53e12582490406 0x74601782250bad 0x1e0c2a181dd0a71) (w 0xcf414a84e5056a 0x74603681d083cb 0x144413181e506c5 0x1a2a0f2c33d09be))) (q (q (w 0x79e12f83630a8e 0x10fc21083c102b1 0x17940bc4159887a 0x120423f861f0bb2) (w 0xc140a741eb80e6 0x9241af8209043e 0xeac01c829903a6 0x7b61fd82d283a7)) (q (w 0x78c04982f90131 0x6ac2b74099809e 0x115405741e38b12 0x1bac20e874f0a82) (w 0x82c0e140af8e3e 0xffc32f40af815e 0x9e013807883df 0x74c0b3812902a9)))) (q (q (q (w 0x14543c487cb01da 0x122430f8183002e 0x1e40cc8481090a 0x162c19e83ab0076) (w 0x7c405b81070b32 0x15d4175856f0b26 0x27c0e4815881db 0x3b6076832f013f)) (q (w 0xfcc1f7828b04b1 0xe14201819d03f6 0xee4190832d0592 0x1e2076c0ed0e96) (w 0x6760d5815983c2 0x9220e4c0370acd 0x504085405580aa 0x1c1c38183db0592))) (q (q (w 0x10740da41418772 0x16220dac6eb039a 0xd5438941cd8316 0x2e4104837e83a7) (w 0x7a422a41e18756 0x67605b819c83d3 0x74e22a81d30639 0x7ce14b831306c9)) (q (w 0x7ee0ee814903ed 0x1c22105c15b0211 0x1d9c1b142118062 0x197a109c5eb0bb2) (w 0x1a5c13d855f0a02 0x6bc0a681f8845b 0x8c61ea8442845f 0xb6207bc0f709a9)))))) (q (q (q (q (q (w 0x172411183fb0f8e 0x93e14b8256847f 0xad424a87ab09cd 0x17642e4823f07ee) (w 0xf5a11fc5eb0c5e 0xe0c32284a70262 0x94e1e783908263 0x98e13682690709)) (q (w 0xbf2136c2230ad1 0xadc3bc426f8572 0x88c3b887a0850b 0xa2e22c84648513) (w 0x1622006c0b90019 0x160c2c880af01da 0x1764317828881db 0xbc019850b0513))) (q (q (w 0xa76111864f06c6 0x76c0ee846302a5 0xdf40fa81f90176 0x10e421e83af033e) (w 0xfcc1f1867482a7 0xb34084815b07e2 0xbfc0a98421083e 0x1324285851706c2)) (q (w 0xa5c14c823f0aca 0xdbc1d2829d0526 0x15fc2be84830b02 0x2542c94153859e) (w 0x170204ac42b0752 0x10ac0a98095014a 0x25607680af0b22 0x6742b8832f01b5)))) (q (q (q (w 0x1f540a240a5874e 0x41c0a4814d08ca 0x2dc05280310036 0x6e2d485b1067a) (w 0x1b4016822b0bad 0x2bc2d8833d0036 0x16ac2bc85ad0b52 0x17ca00dc0ed012a)) (q (w 0xe0c0ed87b10a8e 0x18bc3c881830a2a 0x1e423f84850912 0xba400d8582805b) (w 0x2560da85988037 0x193c14b802d0add 0xec11183a9067a 0x164400d80d1012a))) (q (q (w 0x164c00d81cd0aea 0xb614a84188037 0x186a00dc01b0b29 0x6c2c540a583b6) (w 0x1764062401b85d2 0x31603b847f0912 0x7ec20684170831 0x87c06dc4d10bd6)) (q (w 0x193c28a850b0406 0xcf41d583630a1e 0x145406d850a81db 0x7ec01081f481b7) (w 0x151c0a4802c828b 0x3c43d881f306c6 0x133c2f5849f0a22 0xb61d584c9099a))))) (q (q (q (q (w 0x151c25587b50289 0x3b414a829701b6 0x79206dc22f067a 0xb42ec85eb0172) (w 0xcf41d584c9099e 0x312016c0db0076 0xb42b740b98076 0x2e401d806b0b26)) (q (w 0x3442ba858b071e 0x2542c8801b000a 0x12016c01b000a 0xba400d802d039a) (w 0x1c8c1ff86288037 0xb605b83ab040a 0xb0204ac5ed0de5 0x9f40f640b9884e))) (q (q (w 0x116c1ce40c584fe 0x71c37c40db873e 0x3d409480f081db 0x1a020a2c0b70076) (w 0x4743c74153840a 0xc8c137411d870e 0x5340d8860c82b7 0x6c40d284d6833b)) (q (w 0x1e400c84e8836b 0x16320e3c53700e6 0x1a0a0e6c58f0002 0xbd409841e5862a) (w 0x176431783b10efa 0x120423f827d0a32 0xdbc2eb807700aa 0x1df202ac223074a)))) (q (q (q (w 0x11fc30f85d90bde 0x191a03bc0730902 0x1ed20f6c02d07f6 0x65c11a42038d0e) (w 0x187c31a808c832f 0xe4c29f408d8c12 0x176c21b423f86de 0xbc144426f8996)) (q (w 0xc441b2427d8066 0x6b427c427f852e 0x83e12e820e8513 0x9761fc83ff0869) (w 0xa7628a83cb0a19 0x75e1b881d70ca9 0xe02151c3c30fbd 0x144428f42ab867a))) (q (q (w 0xa861508258856f 0x2f2121c2a70485 0xe52042c299010a 0xa9e1b783a90e4a) (w 0x65a15cc51d0dfd 0xdc432a839f0052 0xa4348419785da 0x1c0a014c39d073e)) (q (w 0xbc22f42c98776 0x172c30d402f8066 0x29e0b280a6859b 0x5961ef834f0ca1) (w 0xd72118c231088d 0x139a168c33f052a 0xdc411c42d3805e 0x3c13982188473)))))))) (q (q (q (q (q (q (q (w 0x31613d80c4801f 0x4da109c33d0425 0x19ba08bc195022e 0xedc27a41378576) (w 0x9ce1578710832b 0x186a15dc15109e5 0x7d421b812b04c2 0xb5625884ed03f2)) (q (w 0xb6633b87b908bd 0xee438186a70ead 0xd8c181878485b7 0x1b9a12fc25f06c2) (w 0xb0a099c5d10266 0xea413642f3880a 0x6560dc819484db 0x1c4213ec03b04f9))) (q (q (w 0x1c2412b425d84ba 0x95c1a0823085eb 0x1eca118c7cd0a7a 0x83c12342f7852e) (w 0xabc323420f8492 0x9261fd86ee848f 0x9b202fc2af00bd 0x912032c2af00ca)) (q (w 0x7b401684fb07fa 0x3dc107402d816e 0x122428a821281ef 0x1c4c06d41ed88fe) (w 0x2cc367420f87b2 0x9161ec82b88167 0xae6211834d08a5 0xb0415882b30f15)))) (q (q (q (w 0xc6c27e42b1858e 0x9ec18b847285f3 0x19cc07582c70d8e 0x122426f862b0ea6) (w 0x9ee10285210a3e 0x11e422e80490019 0x362a9829b09de 0x126039821100f1)) (q (w 0x6c41d9826f03f1 0x9dc1e64211829a 0xcf409941238246 0x9542a9814e8267) (w 0x1a920a7c4670462 0x5841054231843e 0x1ae40b581928417 0x774035850d0506))) (q (q (w 0x17ec1b08669034a 0x1b9410882ab0cc6 0x10620b5c33d0822 0x17ac0fd86b70f76) (w 0x142c26885db0bb2 0x64e20885150a1a 0x106430d86bb0ac5 0xcf4116836284ab)) (q (w 0x5342fb86b6845b 0x1564099426f8362 0x1444109427783f6 0x672141c4c9099e) (w 0x87c32740b18162 0xbf612a829b852a 0x88614a82210ad9 0xc2619b82b50cd1))))) (q (q (q (q (w 0x103210dc3bd0435 0x3c09243198d6e 0x49614a8362801f 0xc540d982d506c9) (w 0x4a4096839685ab 0xd74130842e863b 0xc0c2fc42618622 0x92e019824a8643)) (q (w 0xb0214fc345053d 0x15440fe4323861a 0x15bc2cc83e10b9a 0xebc1e7825d0eba) (w 0x1ac415483f307e2 0x17ac2ba87530ace 0x1d7c27d84f10912 0x7f60c7858f055e))) (q (q (w 0x7f412ec1cd0b2d 0xb9c14382eb0b1a 0xc9e1f4811483fb 0x162a0ebc3d903ad) (w 0x7f62c5828d03fa 0xcae17382eb0399 0x12243a980a30acd 0xbac2c6875f09f6)) (q (w 0x15d42c782ed0b22 0x162c19582e70b2e 0x71a051c18f03fa 0x5a420041c78daa) (w 0x4ac26181de83fb 0x1cfc0fc8415005e 0x132c2ab875d00f2 0x187c23a85eb090e)))) (q (q (q (w 0x41c0bf84b7097e 0x160c0c78589035a 0x61c00883cf019a 0x1bfc1d7811f015a) (w 0x163c2c887030e56 0xb8c17482cb0b16 0x1d82083c37105d6 0x440798067000e)) (q (w 0x1e4c2c882ed0eb6 0x16341b8818f0b12 0x8d20efc583020e 0xe14070828f049a) (w 0x40c08f800701b6 0xdc400880cd00ce 0x9340a5806681b7 0x36c395875b0026))) (q (q (w 0x4e083837103be 0x1b6419a820f0b31 0x1824186850d06c2 0x7fc11d82c300b2) (w 0x6340c3872b0eb6 0xdc416782af0026 0xe12009c1070b1a 0x33401d811f0c46)) (q (w 0x1e4c2c4818f0aea 0x61c008830d0b06 0xb942c5875b0b22 0x1634009858f05ce) (w 0x1ea008c371020e 0x5040c7818b05b6 0x11c416d80968027 0x50400981910472)))))) (q (q (q (q (q (w 0x732009c141037a 0xb940e6406785ce 0xcac009859105d2 0x6d40a682de8027) (w 0xc1c27287a305ea 0x1eec0fd869d040e 0x17ac26782c30582 0x121c30482650bb2)) (q (w 0xabc03c848108fe 0x15d402c84110076 0xdc437885990b12 0xb942c780130b2e) (w 0x1ee2c882e90b1a 0x15ba014c02907e1 0xf6c21a8259063e 0xf9c01483af04ea))) (q (q (w 0x23a06dc37106ce 0x15bc0dd80830152 0xeec21a810904b2 0xa92041c3af077a) (w 0xe141c383f3002a 0xf6c1ee83270106 0xa1c06d801105da 0x1bc42cc84110316)) (q (w 0xb942c782af06e2 0x4c2cb82e90b1a 0x65c1b480288107 0x62c14380db0106) (w 0x1bc42cc841100f6 0xabc009859706e2 0xba42c682e50b1e 0x192c37340298b22)))) (q (q (q (w 0x65c10f8343079e 0xc1c29780a1094e 0xeb42b782ff062e 0x1624011819506ae) (w 0x6340c785990b06 0xabc01480e50de2 0xba4172858d0b1e 0xdd41c7859100b2)) (q (w 0xa6009859706e2 0x63c2c187930b11 0xa40098597031a 0x2543ae407b8b1a) (w 0xebc37885990822 0x20e2c185970b12 0x11d428081ef02ed 0x2563ae85630abe))) (q (q (w 0x254054c1d70b31 0x2b407985bb043a 0x160c0d68083070e 0x163c0c78589031a) (w 0x4c2cb807b05c6 0xdc401486ff079e 0x162c37a847c80f7 0xbac165811b0122)) (q (w 0xe141c3878f023a 0xbfc18683af0b1a 0x20e2b784330862 0x10bc14983af07cd) (w 0x158428884110f4e 0xf3c3ae855d0bb6 0x66c08440958b32 0x29c048808f0096))))) (q (q (q (q (w 0xf7437a856708fa 0x67c04a82ff0146 0xcf4208807b0106 0x19042b785610a22) (w 0xf3c3ae855d0bb6 0x16642c183710dfe 0x165c00880290ec6 0x4603d81910026)) (q (w 0x5410c826907e5 0xab2025c385022a 0x1aa4056804b075e 0xb9c171858d061a) (w 0x166420880110b1e 0x4c2cb85830ec6 0x4603d83710052 0xbec12c86230591))) (q (q (w 0xf7437e810902da 0x162c2c6803b07b6 0xa437f82e705c6 0x4403d857506e2) (w 0x166419e86e48023 0xa437f83cf0de2 0x46008858f06e2 0x165c00884110151)) (q (w 0x1b043ae40118026 0x163c01d87630b32 0x163417582e30b16 0x4c2cb8011061a) (w 0xdc401486ff079e 0x1bca008c07b0aea 0x1184161401387f2 0x12e14282d88053)))) (q (q (q (w 0xcd419e86050b31 0x20e0d884ae80f7 0x1554009c01302f1 0x6b427d862b08ea) (w 0x177c18182fc811f 0xcf420882ab04ee 0x15c401685728123 0x29e01685c2812b)) (q (w 0x19ea054c0ff0b05 0x5fc25e84bf0492 0xc6c05b81b902fa 0x64401680a281b7) (w 0x62c2ba858301ca 0xddc17940e1831e 0x6440d6808f0046 0xabc2c985830052))) (q (q (w 0x7342cb858908c2 0x384172858d0b1e 0x16442c982e90b1a 0x32011c011051a) (w 0x3ac339806b043e 0x1ee405e80750f62 0x122423480170aaa 0x9ec27d84f70c56)) (q (w 0xec17c83ab048e 0x15d42c781cd0b2e 0x62c0c682e50b12 0xa342c584610046) (w 0xba42c680110b26 0xb4054400d8b22 0xb3c17740238b26 0x341ac858d0046))))))) (q (q (q (q (q (q (w 0x642014c23b0022 0x3942cc82450aa2 0x53a03ac00d02e6 0x7f42f584df03c2) (w 0x126c25185190bb6 0xe8c06980f5093a 0xe3c10e821f044a 0x23e01d84110756)) (q (w 0x69c37a80b302a9 0x146428581450f32 0x13fc2ec846908ea 0xdb4047865f0a0e) (w 0x164c05b83ab0dfe 0x3403a833d0022 0x7434d873c811f 0x5143cc80f5034e))) (q (q (w 0x11a423a85db0a02 0xeac2b1855d0abe 0x24200ec03b016e 0xf3c04781ad033a) (w 0xe3c01d801d0eba 0x442c980b70756 0x7603a8411001a 0x7403ac2e30b1d)) (q (w 0x64c116401d8052 0x9bc2ef830304aa 0x104419e816b04ee 0x1bb408c807e811f) (w 0x5d2048c64f0526 0x6fc0a381890c76 0xe8c069813b0d7e 0xeac0318091043a)))) (q (q (q (w 0x7641ec803b0b26 0x15bc32c81e48123 0x112c20581d90122 0xd6c3788245066a) (w 0x10ac2c9808f0b32 0x162400880290152 0x3400e85830316 0x9dc2ef82fc803b)) (q (w 0x23e13783ab067a 0x102c3a880910add 0x1bc412283350896 0xec047859906b6) (w 0x2a40c582b50b12 0x164c215800d0b06 0x741fb80290022 0x741ff80f88053))) (q (q (w 0x7601480110b26 0x123412f40298d12 0x1740ee81db0272 0x23e19e81d1035a) (w 0x84c1b085df0641 0x104419e875d0266 0x1554288854d0bd6 0x1ca2047c08f0d6e)) (q (w 0xebc28883630526 0x76439f8509099e 0x16641ad8245066a 0x442c9838f011e) (w 0x6342c181ad001a 0xa42c4801d0aea 0x144409284e4811f 0x133c18880bf0bb2))))) (q (q (q (q (w 0x1cfc34182890992 0xd6c122833503b2 0xfe420884130b32 0x340088593011e) (w 0x15d40c68583035a 0x1d40148589003a 0x6342c187930b1a 0x742ba80290b12)) (q (w 0xb9c2c7401d801a 0xc62014c01d0b16 0x17642f585550f76 0xabc15f84f10c56) (w 0x23e19e8411061a 0x1d34035806d02f5 0x32c04785fb041a 0xbac2c6830d055e))) (q (q (w 0xcf405185890b16 0x246175858a811f 0xe3c1ad808f0b31 0x3400e80110b26) (w 0x74048408f8052 0xa409f800c803b 0x742c6808f066a 0x6c0c68004803b)) (q (w 0xcac00882cf039a 0x1ed2002c01d0b2e 0x12ac23a81f501ba 0xb4417b84fb0996) (w 0xa74387830f011a 0x1664192856f03c6 0xd6a00dc2f10b12 0x384102801b0692)))) (q (q (q (w 0x15d40c685830b26 0x34195858b0046 0x163c171858d0022 0x6e00e8597000a) (w 0x159c21c82ff0109 0xa60ae816308e2 0xa4c042c0370941 0xa412183f30ace)) (q (w 0xd4412c408d877e 0x37a046c335011a 0x1a404d870d05fe 0x1bfc36d840905c2) (w 0x23410283db0466 0x164c01185750036 0x163c171858d0022 0x165c195858b000a))) (q (q (w 0x37a046c00d003a 0xa4c13583dd09d6 0xefc01483f30a9e 0x15d400d808d04b2) (w 0xb8c2c682050046 0xcac2c580050b1e 0x442c9801d0b2e 0x1d7c2cb4005801a)) (q (w 0x4841e6400d8002 0x6e28881348023 0x71a00ec6cb06c1 0xd4c0a14023861e) (w 0x2360d0860e8053 0x11ba031c0630b05 0x1dc4169408f86a6 0x2ce18183088137)))))) (q (q (q (w 0xffc0b3812b0599 0x374181873f03f2 0x11ac2ec84cf02f2 0x120423f84870c3e) (w 0xc4423540bf835a 0x1e2065c481017e 0xf140bc40bf817e 0x7d40fc812b01ba)) (q (w 0x104c18185dc81a7 0x3860e5858281bf 0x160a079c17302e1 0x1842c140f58312) (w 0x3fe0e0858280c3 0x332063c0c70b05 0x5cc0ea40cd82e6 0x41e0c285828207))) (q (q (w 0x160a084c7410b05 0x1fc2c140d181a2 0x45637e858280ff 0xeec1f982690719) (w 0x20e0d280828233 0x13342ec82dd0095 0x8bc3da404b8992 0x12ac273804b03ea)) (w 0x12e1898305067a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,231),(6,186923486994517),(7,584371778990724007074964283556),(8,1135037413527748797),(9,114859316620748508092661813),(11,3481929),(13,1589839394113028149),(14,4685968444013859799102),(15,13208337187768711176199),(16,1819489987679600669),(17,106398017173120917380440093),(19,468418346611163144),(20,140204712886487),(22,454910296507981865),(23,218257957208073),(34,1387137825644027909),(35,139102986289309),(36,224868919074857),(37,2576106208142118898440094206992413),(38,7563957791726800871560),(41,67102983767830900373586054),(42,311998672632262977016475861000),(44,786504),(46,4685896368825488080949),(47,3800421139085892329494),(48,6936696433976699617332),(49,117108525670452),(50,3800421139085892550697),(51,16980279497),(58,1744982),(59,31133049917344037193621526),(61,1126006016225042519),(63,1148513574035103796),(65,1842040971433844782),(66,436900846270750737),(68,3394471154680613543962),(69,1843284),(70,292768064599400498),(71,17114521772),(72,1744968),(74,68916151118271621449981980),(75,139105000005852),(76,42207532655818064223487422742362464392),(77,846782120031860974053604532233),(79,139102986444957),(81,1581128),(82,314463973687462303789534789676),(83,76170738909512337499529257),(84,1026874047126208553),(85,12886278197),(87,17114833109),(88,37782769078483210838540293),(89,563003285842878534),(92,12545173129390964834357),(94,18791079953),(95,309516143240260350679068352520),(98,108211478896886720404004943),(99,125905692565556),(101,695760084810712847836158328885),(102,774711505958502453),(103,1139536614974521517),(104,139102516387892),(105,792374715751518958206350491701),(108,71335072920924164893999236),(109,309515538334565630801816657949),(110,1441321209911746605),(111,563003286044237884),(112,103915459944500),(113,126456656355462),(116,31133566511758590756855849),(117,12101519016052702871593),(118,139102986444973),(121,102266595065909),(122,846774597487591476),(123,54500457445393728555608038809773588484),(124,454903698096013353),(125,6308945939),(127,139100906020916),(128,567488191557648428),(129,1135012671898484789),(131,12684927028),(132,1148515222295814196),(133,1031444175731146949),(135,51682885550102),(137,1639370194458083389),(138,125909249400884),(139,12819341489),(140,125907840139428),(145,138554371768461),(146,1585320401457242185),(152,7261414630130764430353781572075593),(155,1139534965237276850),(158,47834259308566),(159,563003286044205141),(161,140204712902876),(169,107598382910852910686052425),(172,32988905897992),(173,140202431127709),(178,140204712845519),(183,23018520584),(192,17114325164),(193,3481897),(204,468400752277356552),(225,139103053717710),(226,140202632290461),(228,9664274441),(230,16980295892),(231,1744992),(232,51682885574663),(233,17114456236),(240,13134536697924534214661),(243,119696643221686665119080477),(244,17114456257),(245,423386197755600918),(246,1265581320789745743),(249,1585320400316342301),(253,1441221704109383721),(257,38386973868998526354579500),(261,12483698833),(264,4612140932571649646633),(267,1265559329550417942),(269,125908041441425),(272,31435871776159289402007620),(279,1441187617906696221),(280,99135754568063921825587208),(287,108210667240147478123126831),(289,139101979672721),(293,12101532530700077006853),(295,15052980062794308763721),(297,108207678867607536974618697),(299,224306412503116),(302,14363033724),(304,114860939934234693262360653),(305,125909249695949),(310,12101528030948740333609),(312,1139536614034833596),(313,4612077878327770497053),(318,124825428261902437403140105),(319,1585335794821341257),(320,108211847831768195333365839),(321,1445725305884565583),(323,1581108),(325,1824111785612034054),(333,31435650401716857226207240),(335,1148541614803247264),(336,119860794851473),(337,112713432170669),(339,31133566426180850846867494),(341,4686035998008136097852),(344,12544200348022692454406),(347,2924897),(348,17114554558),(349,11806479192864413949969),(354,436899747094724676),(360,12987079838376689000521),(362,7708187255893969360900892949749789),(363,1008875041712513077),(364,1788082989532782610),(366,3449113),(380,562996687229132808),(398,13208337187766832341039),(401,1531292599292960850),(402,139102919516317),(404,1013431975707672733),(408,140204713033918),(421,387322213545590788),(427,563000536660975669),(444,936844940499099784),(453,1130533264211607716),(460,85768417288277),(472,107599010100150317097787465),(506,13208422760010325221414),(519,1148538315932745878),(530,139103590645924),(546,1720444884831576111),(550,13134545706772720951337),(551,140202833838225),(555,1441187618913329169),(559,218254266122244),(560,125357748035653),(563,224851335888900),(566,436900847076057129),(570,3547445),(571,10920927395334150496294),(573,3252503),(579,3514649),(580,3547417),(584,3252517),(591,3449129),(592,53332622835720),(594,31131795439656287464644612),(596,217707194990636),(597,222657145061452),(601,180754056774254434498985984009),(606,3481957),(608,31435650392705809278074888),(610,1783478785128718412),(616,3547457),(621,3449161),(622,13245230645675735433224),(623,3514697),(626,846779399948766841137961443332),(627,217709342736460),(638,50583239688200),(640,3449175),(642,3514711),(648,3514721),(649,180875837481028),(652,3416421),(653,1607853794636169276),(659,3449191),(664,1148557004878749853),(669,1878047778421571637),(674,125909249663177),(675,1585336894333083677),(676,7139722654736088710976728262606892),(677,140204712845502),(680,12953575550),(685,10920940906132697063462),(693,1711436584052219964),(699,139103590695076),(707,1531292598621872157),(734,3579091739246523285552),(738,15348159487672958091272),(740,12618036868861838114889),(747,423386198426435592),(748,3383639),(749,3416445),(750,4612235510914550038588),(752,267426484283635815526437519368),(755,140204713017564),(756,186923151450197),(757,3383679),(759,1387154319325175837),(761,38387490413869084560539692),(762,1441187619047546897),(766,3137889),(767,210562987049040),(771,140204511518913),(772,3416405),(775,292768064666509362),(781,3320765255823988736044),(783,3416373),(784,139101979771037),(785,108308070047752),(789,3514709),(791,3383655),(792,140204712845505),(798,2924552),(801,4686035995257544884284),(805,1724930340168548422),(806,31435650392705809278091272),(807,31435650401713008532832264),(808,140204713033950),(812,138548934615101),(814,4612235510914415722556),(818,3121495),(820,3579091739247999860806),(822,140202632134828),(826,139104127500494),(827,18790817797),(828,139103590383803),(832,13134568226422474448964),(833,3579091739246523301948),(834,125909249663172),(835,1824027674583752780),(836,1581096),(841,140204578291884),(842,12101532530700077023273),(844,3407880),(847,1783495277937418316),(848,1761364),(849,14967038078),(855,14094897809208564785231),(858,1384500),(862,4686022485558174400572),(866,108202698242201285109817351),(868,35738289143830),(870,4685968442362645954608),(876,572025878663061589),(878,1585335794821480477),(879,138544975421525),(884,140203706155153),(885,140204712829133),(886,17114808495),(889,14020088513050138124341),(893,62870636653085369849487496),(898,1531279404817883209),(900,224855966539780),(905,17114579119),(907,140202833731774),(908,31435650392701960651415560),(911,17114833071),(919,4685968444013859700798),(920,140204712960188),(921,140201625723056),(925,140204712960220),(936,4612235510914549817373),(952,1540287703248609299),(960,140204511600833),(966,954875284611965077),(968,124826276812127629019258942),(969,563003285440045109),(970,38386973868998523199995908),(971,14610393324560448962604),(973,1035941177416278183),(978,314474552969101674194794111049),(981,14093884496543895789647),(982,15385039467770274086965),(983,12618144960200965808201),(986,1819524072808636460),(988,153937466695687),(989,115465033918169381509677135),(1001,1783494178157273166),(1002,1819489987679658030),(1003,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2755824,get4 s2755824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2755824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x12a43dc80fb08bd 0x8bc0fd867703b6 0x12c14181ed03ea 0xfdc3a8404b867a) (w 0x187c2ed80128237 0x47605083288027 0x2e2090c0010b2d 0xed205cc61f0c12)) (q (w 0x6b421986f304ce 0x36e10280da8257 0xfba099c4bd0fad 0x29208bc331022e) (w 0x2960fa81fb045e 0x4d62b781b90b2d 0x4e61de80c70719 0x70a063c0c701e9))) (q (q (w 0x3d6328814307be 0x4a6222812907e9 0x4ee38f8531011d 0x13da0a0c42d058d) (w 0x1c1410283a50266 0x50e1d281528267 0x16320a2c6df0b19 0x7c405541478732)) (q (w 0x2e434c414b81ca 0xc60188158829f 0x9c2055c0e50155 0x1ad42ba4107820e) (w 0x42437d807e82a7 0x161c090410986f2 0x5ae36c812082ab 0xa6a09fc13f0241)))) (q (q (q (w 0x4b4094416d8676 0x4e0d680128253 0x15d2096c15d0ae9 0x55c2ba415d82c6) (w 0x106020857482af 0x15d201ec03d0ae9 0x3f42ba40c38186 0x33607280cc81fb)) (q (w 0x332065c1ad0195 0x3961c28389023e 0x8140a181410f59 0x3f208fc5190c12) (w 0x3da07ec12d0186 0x156c07880d70016 0x88c280849f0ee2 0x2e26d826d0076))) (q (q (w 0x1b411582170f71 0xecc05d837c81af 0x3c60db83b30a36 0x33207bc237081d) (w 0x29c2db4015802a 0x32410a838a814f 0x11427240c98792 0x1162e483ff056a)) (q (w 0x3361e380c3070d 0x30606084910a65 0x4aa0a0c3250ce9 0xae412c40c18182) (w 0x9620a1c7170257 0xef406c405180a2 0x176c2b5832281b3 0x31a0b1c30d0c12))))) (q (q (q (q (w 0x7142b740c781c2 0x38622085890d46 0x11601d82310089 0xb820b8c0370965) (w 0x962012c79b004a 0x14402b417384f2 0x134150809d009a 0x59c046404d82ba)) (q (w 0x1e4120831c80a3 0x157c30d84890a4e 0x1b3422482950ac6 0x1740d485f30e5e) (w 0x5042f3405180a2 0x7c037405782ca 0x13241fe81690c5e 0x11ec0fa860f0d92))) (q (q (w 0x144343869f0faa 0x18840b9861a803f 0x722028c19f0352 0xa5412c84a10486) (w 0x37202ec279067e 0x132037c4d108ea 0x1e42b3802b013a 0x133c069404d817a)) (q (w 0x13424084870c3e 0x76c192805100ba 0x16542c58599003e 0x49c0ab8057059e) (w 0xc2c00282e7008e 0xa0200fc2ff0602 0x145429685630d5e 0x15e131825880a3)))) (q (q (q (w 0xfcc1f7840307c6 0x164c1dc8097064a 0x142c58595074a 0x7c023815705ce) (w 0xb8c0a386a105fe 0x7c1718144803f 0x30c007838c803f 0x22007c12d077a)) (q (w 0x541c2405d80fa 0xee404b84030aee 0x7c4055801e802b 0x5401685be803f) (w 0x236172859080fb 0x81c060401f803e 0x10e420180ce812f 0x1f401683c10b7e))) (q (q (w 0x96203ec2e70b52 0x2f6050829f023a 0x252042c2990109 0x163404f807d061e) (w 0x16240768689002a 0xb9c17f82e3003e 0x7c0a28590803f 0xec31e401f85c6)) (q (w 0x17fc3d5407d889a 0x81c1254095852a 0xe9408f85c4813f 0xb9400f40c1840a) (w 0xd840f98202803f 0x133c28a80dd03ea 0x120424384890c3e 0x16c04440c38356)))))) (q (q (q (q (q (w 0x64019834b02d2 0x6ac061807300f2 0x81c289809e8033 0xa5c2a4868080b7) (w 0xb1411084bd0a1a 0xe9405d84f70c12 0x2260998705040a 0x27e3d585fd05a1)) (q (w 0x2ee06a812901dd 0xd7c15982270f29 0x5c28a82c10d2a 0x120424284890c12) (w 0xec27e80790402 0xfec362405b80b6 0x182431782c10562 0x8f4240847f052a))) (q (q (w 0xec27e807900b6 0x30e0d5814e80b7 0x33e2e387930b71 0x11da069c6890b11) (w 0x43424284a50306 0x66403c80f90412 0xec05b807d02b2 0x16341d4805a80fb)) (q (w 0x28c00285950b32 0x2de069801f05c6 0x232016c02d0b25 0x16c2ce40b7816e) (w 0x34c1d4801f05c6 0x2dc2d185a50b36 0xb942d040d5800a 0xfca05bc0b701aa)))) (q (q (q (w 0xef4201842300ae 0x23c0f4860702be 0x163406d859280af 0xb42c640d581c2) (w 0x15c06a80a6805b 0x34c17186310146 0x15e06980ab016e 0x132053c0050b29)) (q (w 0x15bc19280b78902 0x16342cc80190172 0xb3c1718271033e 0x165c3c9858c8033) (w 0x162c171801901ab 0x660a582e50b22 0x164c2c68089014d 0x64171858b0856))) (q (q (w 0xb5c2cb40db8b32 0xce430d40e18b1a 0x3c40ed81dd052e 0x190c04f865d0bba) (w 0xdbc1d281ad0822 0x170a04fc5b50b6e 0x29c04f87930112 0x169c3c985ae8113)) (q (w 0x27c04480ce813f 0x23400c82e301b6 0x38a00cc057003e 0x33407e8409004a) (w 0x59404783530a96 0x2e424080790056 0x14138819f0b1a 0xb8c1ac80e105c6))))) (q (q (q (q (w 0x1c03880f6804b 0x9ac199813701e6 0x41409683c107e6 0xa40b2808f0276) (w 0x354002837306b2 0x640a582e3004a 0xb9c046801f00ae 0x1a4c06480e4800f)) (q (w 0x7e06580728033 0x96262802f017d 0x5c28a82610089 0x122430f85db0bb2) (w 0xea4240847f090a 0x17642f785c8802f 0xa6240847f0c3e 0x142c03787b50f21))) (q (q (w 0xa2c01781e70a2a 0x1b419e802900f2 0x1e2014c07700d6 0x7ac38480330196) (w 0xaac04a831104ae 0xae0d68411067a 0x1eb40bf8111012d 0x187c2ed80130a76)) (q (w 0x192c2214013835a 0x88c1d4864e805f 0xe601c82990067 0x15e18a811b0cd1) (w 0xc2037c11901b1 0xa5c3264031816a 0x12412740718622 0x12601d80330166)))) (q (q (q (w 0x1332039c0070b1d 0xcfc04a400b8016 0x226051858880ef 0x7dc03c80dd02e1) (w 0x1e44264847f096e 0xf402e4095867a 0x76404c80930082 0x159c04e804f012a)) (q (w 0x43c04280fb00d2 0x88c19e8441000e 0x142ca80290ade 0x49c06980730b22) (w 0x15bc197804702ae 0x34c00285950052 0xa604880730b22 0x165c01480af0b31))) (q (q (w 0xac04840298b1a 0x1654039833d01be 0xae06981ad000a 0x94188801b04fd) (w 0x1cc0d6801f00d6 0x162c06980050b2a 0x32c026401b85d6 0x6c02b856f02b6)) (q (w 0x1664175858b0446 0x16342ca80290056 0x1403980d30b22 0xb5c090401b8116) (w 0x26a00fc07301a6 0x13fc2ae80790f76 0x104415780130902 0x4841ab8307062e))))))) (q (q (q (q (q (q (w 0x1e4c002859500b2 0x6c06980730242 0x9f41d285928027 0x30c1fe84f1001e) (w 0xc6c13981550206 0x415e81f1010e 0x1ba000c23b0242 0x5640018593015a)) (q (w 0xa4c01b80530182 0xa7c1b585670102 0x8ec15e844f017a 0x2da001c0a1068e) (w 0xc17f831f0172 0x19b409680010ade 0x4840d683470e26 0xabc111813d00d2))) (q (q (w 0x142cc8595003e 0x4c03980d30036 0x6c090879300b2 0x52000c07301a6) (w 0x1f417f859301da 0x162400083a908da 0x1cc19e8597014e 0x1dc00b80488007)) (q (w 0xc20880a70446 0x224039833d0002 0x164417481cc8007 0x17c045400f800e) (w 0x3143e940138b22 0x18242ec862f0bd2 0x81c240847f08be 0x16340328079004e)))) (q (q (q (w 0x4c035806d05d2 0x164411183a90076 0x165c05380730002 0x2aa001c003001e) (w 0x4001800f8146 0x972001c0010296 0x62009c5970dd6 0x1ec08587130806)) (q (w 0x1542eb8593066a 0x96400982230076 0x16640f485510572 0x1c03980010006) (w 0x117c09a8030802b 0x5e19a84c5038a 0x41d4807d0b25 0x137c28280448033))) (q (q (w 0xea4296852b08ea 0xdb412984508037 0x42c342401f8806 0x7c00c802584b2) (w 0x1ac03680170036 0x10ac12d83a9002a 0x154415c82590026 0x4001859903d2)) (q (w 0x1624177800700e6 0x8ec0038359014e 0x50c2018684800f 0x1940ff85510f02) (w 0x16640e7858d005a 0x1c05385890b22 0x52c000800300e6 0x6000800f0002))))) (q (q (q (q (w 0xd0c1e88229005d 0x1e19b80de8007 0x151c34381250955 0x84052400f83e6) (w 0x2ec2a381f3001e 0x60c267851500a2 0x121c244862f0bd6 0x3e1d4847f090a)) (q (w 0x70a009c00102a5 0x1cec07a81170522 0x19e200ac3b90e62 0xfca00bc00101fe) (w 0xcc2b382930416 0xcf42ca803b0072 0xbac2c580170b22 0x4c17480050772))) (q (q (w 0x5e2cb82e30b1e 0x165c00b80150b31 0x5e2058114802b 0xea40a8800b0575) (w 0x403180c68017 0x9200bc001002e 0x1fc0e986ed0806 0x5e000815b002e)) (q (w 0x7fc1f982930981 0x41de813902c2 0x1af405887b48033 0x12ac12b87090106) (w 0x2cc03885d707a6 0xec19e87a500ee 0x6e20883a90446 0x7e0028595039e)))) (q (q (q (w 0x159c38980190cd9 0xc5402b800b066a 0xba42c880170ade 0x88c1d4801f0b32) (w 0xdd4175858b0076 0x4c03a8015057a 0x1622005c0050b2a 0x2e000800b050e)) (q (w 0x408a840b018d 0x5e0b1850c802b 0xb5200fc1b30dba 0x13ec31584d10aaa) (w 0x4840d98007001a 0x6cc00f833b002e 0x27408440078242 0x44c21940178002))) (q (q (w 0x74c095401f885e 0x42a281150302 0x2c03385968043 0xbfc01d8622804b) (w 0x41c2128153071a 0x16342c585970772 0x96000800b004a 0x8403f84030dd9)) (q (w 0xd42b340218002 0x7fc12884fd0436 0x5ac2cc80210272 0xb9c2c780070ade) (w 0x16340a285890026 0x10ac005823b0146 0xa1a003c001004a 0x51402d40218002)))))) (q (q (q (q (q (w 0x142ca83a90856 0x159a013c00b0b1a 0x4e400c81ff0e32 0x9c2cc82ef011e) (w 0x514009803b0752 0x10ac00385950b16 0x141ac800b004a 0x4842c740078002)) (q (w 0xfc02180088033 0x9600080608013 0x342013c0010151 0x403f40298002) (w 0x600081388057 0x52015c7130055 0x47401580010f1a 0xbe200ac3470016))) (q (q (w 0x7a000c00103fe 0x7e29a8257060e 0x1dc2015c0070119 0xb6233870902de) (w 0x95c00f86650f5d 0x1941038201005a 0xabc208800301ae 0x142ca80590076)) (q (w 0x7e01085888007 0x163c2cb80030025 0x16341ba802b039a 0x15ba001c0070016) (w 0x1c4c00a866d0002 0xbb402c803b068e 0x166417280190026 0x2c2c685910006)))) (q (q (q (w 0x14440114001800e 0x1334267860905ba 0xadc13f40038996 0x9c00940078762) (w 0x1632005c5910002 0x12c2de401582d6 0x8e19e814d035e 0x1a0c00e81a30f2d)) (q (w 0x12a40a486cc803b 0x12c18281a30be6 0xcf400e833d0626 0xa2c16c87b50046) (w 0x74407d8023001e 0x162c2ca856f0076 0x165c0028029067a 0x1624009800b05d6))) (q (q (w 0x162c00d8594801f 0x14009800b05d6 0x2a007c589001e 0x1644010800f002a) (w 0x3e2c782e50017 0x2a00ac2e90015 0x1184032400b85da 0x2c2c6858b0b2a)) (q (w 0x4c002800f002a 0x8a402b400b8002 0x144416a400f8676 0x149429584d10bb6) (w 0xcdc00381310a5a 0xe941b78057001e 0x5a007c00b0446 0x1632004c2a90012))))) (q (q (q (q (w 0x2c2cc40158122 0x149428c81e0802f 0x1b4273813108be 0x5b400380b300d6) (w 0xeac1b7822300aa 0x142cb85930b2a 0x4c014803b004e 0x542c880010016)) (q (w 0x15bc0078594800f 0x9c00285970b26 0x2bc2c880130002 0x7c00b8015000e) (w 0xaf4003c08b0b1a 0x4bc26e823e801f 0x115c2fa81a50202 0xc34108803502a2))) (q (q (w 0x2e003800b0026 0x2c26586090019 0xb3c01385908017 0x3617280010026) (w 0x2200ac335027d 0x2a004c09d004a 0x2e0038013074e 0x15bc32c800303e9)) (q (w 0x4415c81d90012 0xfcc15182590246 0xaa42c981610e66 0x19b2001c001000e) (w 0x1ba400183e1002a 0x165400585670552 0x142c985910b1e 0x5c00680190856)))) (q (q (w 0xbba001c001000e 0x16240078003001a 0x26006858e8007 0x164a001c2ed0005) (w 0x39c3eb40018002 0x10b4268851903f2 0xa9c2f084e109b2 0x88c102803b01d6)) (q (w 0xe9c006801901d2 0x4c004800106de 0x1654001858b000e 0x108589000a) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h27 h28 h44 h58 h59 h64 h79 h91 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have good : Claims4 f s2755824 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1723,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z648 79),(R u37 Z1969 37),Z3433,(R u79 Z648 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2330,Z3719,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 Z1315 92),(R Z2567 u58 58),Z4033,(R u92 Z1315 92)⟩⟩,⟨⟨(R u1 Z104 1),Z1771,(R u121 Z3138 121),(R u1 Z104 1)⟩,⟨(R u79 Z807 79),(R u120 Z2047 120),Z3512,(R u79 Z807 79)⟩,⟨(R u85 Z1111 85),Z2361,Z3783,(R u85 Z1111 85)⟩,⟨Z1501,(R (R Z2644 u116 116) u123 123),Z4070,Z1501⟩⟩,⟨⟨Z179,Z1825,Z3211,Z179⟩,⟨(R Z906 u17 17),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3570,(R Z906 u17 17)⟩,⟨(R u85 Z1169 85),Z2394,Z3835,(R u85 Z1169 85)⟩,⟨Z1533,(R u120 Z2794 120),Z4141,Z1533⟩⟩,⟨⟨Z491,(R u37 Z1908 37),Z3322,Z491⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2222 u123 123),Z3660,(R (R Z983 u81 81) u91 91)⟩,⟨(R u120 Z1224 120),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3885,(R u120 Z1224 120)⟩,⟨(R u79 Z1582 79),(R u120 Z2841 120),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1728,(R u121 Z2942 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z694 u10 10) u16 16),(R u101 Z1986 101),Z3439,(R (R Z694 u10 10) u16 16)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2336,Z3756,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1339 u122 122),(R (R Z2591 u116 116) u122 122),(R (R Z4050 u27 27) u91 91),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1782,(R Z3155 u117 117),(R u65 Z130 65)⟩,⟨Z819,(R u120 Z2056 120),Z3521,Z819⟩,⟨(R u21 Z1130 21),Z2370,Z3789,(R u21 Z1130 21)⟩,⟨Z1511,Z2657,Z4105,Z1511⟩⟩,⟨⟨(R Z271 u5 5),(R Z1843 u44 44),(R (R Z3236 u59 59) u64 64),(R Z271 u5 5)⟩,⟨Z928,(R u108 Z2154 108),Z3614,Z928⟩,⟨Z1187,Z2420,Z3868,Z1187⟩,⟨Z1542,Z2798,Z1542,Z1542⟩⟩,⟨⟨Z512,(R u101 Z1932 101),Z3328,Z512⟩,⟨Z992,(R u124 (R u108 Z2261 108) 124),Z3668,Z992⟩,⟨(R u57 Z1245 57),(R u108 Z2479 108),Z3906,(R u57 Z1245 57)⟩,⟨(R u79 Z1589 79),(R u120 Z2889 120),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1750,(R u57 Z3106 57),(R u65 Z69 65)⟩,⟨Z723,(R u101 Z1998 101),Z3491,Z723⟩,⟨(R u21 Z1083 21),Z2343,Z3762,(R u21 Z1083 21)⟩,⟨(R u92 (R (R Z1441 u76 76) u91 91) 92),(R Z2615 u59 59),(R (R Z4056 u27 27) u91 91),(R u92 (R (R Z1441 u76 76) u91 91) 92)⟩⟩,⟨⟨(R u12 Z155 12),Z1799,(R (R Z3180 u58 58) u64 64),(R u12 Z155 12)⟩,⟨Z895,(R u57 Z2070 57),Z3545,Z895⟩,⟨(R u21 Z1142 21),Z2375,Z3810,(R u21 Z1142 21)⟩,⟨Z1515,Z2770,Z4113,Z1515⟩⟩,⟨⟨(R u79 Z335 79),(R u108 Z1855 108),(R (R Z3259 u123 123) u128 128),(R u79 Z335 79)⟩,⟨(R Z932 u81 81),Z2188,Z3619,(R Z932 u81 81)⟩,⟨Z1199,(R u79 Z2426 79),Z3875,Z1199⟩,⟨Z1546,Z2823,Z1546,Z1546⟩⟩,⟨⟨(R u79 Z551 79),(R u101 Z1937 101),Z3337,(R u79 Z551 79)⟩,⟨(R Z1015 u28 28),Z2276,Z3707,(R Z1015 u28 28)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u121 Z2516 121),Z3949,(R (R Z1282 u81 81) u91 91)⟩,⟨Z1606,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1760 u97 97),(R u57 Z3118 57),(R u1 Z90 1)⟩,⟨(R u79 Z775 79),Z2029,Z3506,(R u79 Z775 79)⟩,⟨(R u85 Z1106 85),Z2347,Z3776,(R u85 Z1106 85)⟩,⟨(R u85 Z1484 85),Z2636,(R (R Z4064 u27 27) u91 91),(R u85 Z1484 85)⟩⟩,⟨⟨Z160,(R Z1817 u97 97),(R (R Z3205 u122 122) u128 128),Z160⟩,⟨Z899,(R u121 Z2096 121),Z3564,Z899⟩,⟨(R u85 Z1159 85),Z2385,Z3821,(R u85 Z1159 85)⟩,⟨Z1519,(R u120 Z2790 120),Z4123,Z1519⟩⟩,⟨⟨Z405,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3317,Z405⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z2195 u44 44) u59 59),Z3653,(R (R Z957 u17 17) u27 27)⟩,⟨(R u120 Z1217 120),Z2435,Z3880,(R u120 Z1217 120)⟩,⟨Z1553,(R u120 Z2837 120),Z1553,Z1553⟩⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z1958,Z3373,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,⟨(R u92 Z1026 92),(R u101 Z2317 101),Z3713,(R u92 Z1026 92)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),Z2557,Z4022,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R u57 Z2925 57),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1724,(R u121 Z2939 121),(R u65 Z19 65)⟩,⟨Z654,(R u37 Z1970 37),Z3434,Z654⟩,⟨(R u85 Z1060 85),Z2332,Z3721,(R u85 Z1060 85)⟩,⟨(R u92 Z1316 92),Z2586,(R (R Z4034 u27 27) u91 91),(R u92 Z1316 92)⟩⟩,⟨⟨(R u65 Z127 65),Z1773,(R u121 Z3143 121),(R u65 Z127 65)⟩,⟨(R u79 Z811 79),(R u120 Z2049 120),Z3514,(R u79 Z811 79)⟩,⟨(R u85 Z1112 85),Z2362,Z3784,(R u85 Z1112 85)⟩,⟨Z1503,(R (R Z2645 u116 116) u123 123),Z4072,Z1503⟩⟩,⟨⟨Z180,(R Z1839 u44 44),(R (R Z3232 u59 59) u64 64),Z180⟩,⟨Z922,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3609,Z922⟩,⟨(R u85 Z1170 85),Z2399,Z3854,(R u85 Z1170 85)⟩,⟨Z1536,(R u120 Z2795 120),Z4146,Z1536⟩⟩,⟨⟨Z504,(R u37 Z1910 37),Z3323,Z504⟩,⟨(R (R Z988 u81 81) u91 91),(R u124 (R u108 Z2252 108) 124),Z3661,(R (R Z988 u81 81) u91 91)⟩,⟨(R u120 Z1227 120),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3886,(R u120 Z1227 120)⟩,⟨Z1583,(R u120 Z2842 120),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1729,(R u121 Z2943 121),(R u1 Z45 1)⟩,⟨(R (R Z697 u10 10) u16 16),(R u101 Z1987 101),Z3446,(R (R Z697 u10 10) u16 16)⟩,⟨(R u21 Z1077 21),Z2340,Z3758,(R u21 Z1077 21)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R Z2592 u122 122),(R (R Z4053 u27 27) u91 91),(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨Z141,Z1785,Z3158,Z141⟩,⟨(R Z829 u76 76),(R u120 Z2057 120),Z3522,(R Z829 u76 76)⟩,⟨(R u21 Z1131 21),Z2371,Z3791,(R u21 Z1131 21)⟩,⟨Z1512,Z2663,Z4106,Z1512⟩⟩,⟨⟨Z287,(R Z1844 u44 44),Z3253,Z287⟩,⟨Z929,(R u108 Z2158 108),Z3615,Z929⟩,⟨Z1188,(R u79 Z2421 79),Z3871,Z1188⟩,⟨Z1543,Z2799,Z1543,Z1543⟩⟩,⟨⟨(R u12 Z516 12),(R u101 Z1933 101),Z3331,(R u12 Z516 12)⟩,⟨(R Z1010 u28 28),(R u124 (R u108 Z2263 108) 124),Z3670,(R Z1010 u28 28)⟩,⟨(R (R Z1256 u17 17) u27 27),(R Z2485 u128 128),Z3917,(R (R Z1256 u17 17) u27 27)⟩,⟨(R u79 Z1595 79),(R u120 Z2895 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1755,(R u57 Z3111 57),(R u65 Z70 65)⟩,⟨(R u79 Z771 79),Z2011,Z3495,(R u79 Z771 79)⟩,⟨(R u21 Z1085 21),Z2344,Z3763,(R u21 Z1085 21)⟩,⟨(R u21 Z1458 21),(R Z2616 u59 59),(R (R Z4057 u27 27) u91 91),(R u21 Z1458 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1808,(R (R Z3181 u58 58) u64 64),(R u12 Z156 12)⟩,⟨Z896,(R u57 Z2074 57),Z3547,Z896⟩,⟨(R u21 Z1144 21),Z2377,Z3813,(R u21 Z1144 21)⟩,⟨Z1516,Z2771,Z4114,Z1516⟩⟩,⟨⟨(R Z349 u69 69),(R Z1867 u116 116),(R (R Z3260 u123 123) u128 128),(R Z349 u69 69)⟩,⟨Z936,(R (R Z2191 u44 44) u59 59),Z3620,Z936⟩,⟨(R Z1205 u56 56),(R u79 Z2427 79),Z3876,(R Z1205 u56 56)⟩,⟨Z1547,Z2824,Z1547,Z1547⟩⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u101 Z1938 101),Z3338,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,⟨(R u92 Z1017 92),(R u37 Z2284 37),Z3708,(R u92 Z1017 92)⟩,⟨Z1288,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3953,Z1288⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1761 u97 97),(R Z3129 u53 53),(R u1 Z92 1)⟩,⟨(R u79 Z776 79),(R Z2035 u56 56),Z3508,(R u79 Z776 79)⟩,⟨(R u85 Z1107 85),Z2348,Z3778,(R u85 Z1107 85)⟩,⟨(R u85 Z1487 85),Z2639,Z4067,(R u85 Z1487 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1818,(R (R Z3206 u122 122) u128 128),(R u12 Z161 12)⟩,⟨Z901,(R u121 Z2102 121),Z3566,Z901⟩,⟨(R u85 Z1166 85),Z2387,Z3823,(R u85 Z1166 85)⟩,⟨Z1529,(R u120 Z2791 120),Z4125,Z1529⟩⟩,⟨⟨(R u1 Z417 1),Z1905,Z3318,(R u1 Z417 1)⟩,⟨(R (R Z962 u17 17) u27 27),(R u108 Z2198 108),Z3654,(R (R Z962 u17 17) u27 27)⟩,⟨(R u120 Z1218 120),Z2437,Z3881,(R u120 Z1218 120)⟩,⟨Z1557,(R u120 Z2838 120),Z1557,Z1557⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R u37 Z1959 37),Z3425,(R (R Z644 u5 5) u15 15)⟩,⟨(R u92 Z1032 92),(R u101 Z2322 101),Z3715,(R u92 Z1032 92)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2562 u58 58),Z4024,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u92 Z1643 92),(R u57 Z2926 57),(R u92 Z1643 92),(R u92 Z1643 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1726,(R u121 Z2940 121),(R u65 Z21 65)⟩,⟨(R u79 Z660 79),(R u37 Z1972 37),Z3436,(R u79 Z660 79)⟩,⟨(R u85 Z1062 85),Z2333,Z3722,(R u85 Z1062 85)⟩,⟨(R u92 Z1325 92),(R (R Z2588 u116 116) u122 122),Z4040,(R u92 Z1325 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1774,(R u121 Z3144 121),(R u65 Z128 65)⟩,⟨(R u79 Z812 79),(R u120 Z2051 120),Z3515,(R u79 Z812 79)⟩,⟨Z1128,Z2365,Z3786,Z1128⟩,⟨Z1504,Z2650,Z4078,Z1504⟩⟩,⟨⟨Z247,(R Z1840 u44 44),(R (R Z3233 u59 59) u64 64),Z247⟩,⟨Z925,(R (R Z2142 u10 10) u58 58),Z3610,Z925⟩,⟨(R u85 Z1171 85),Z2416,Z3861,(R u85 Z1171 85)⟩,⟨Z1540,Z2796,Z4147,Z1540⟩⟩,⟨⟨(R Z508 u76 76),(R u37 Z1911 37),Z3325,(R Z508 u76 76)⟩,⟨Z989,(R u124 (R u108 Z2255 108) 124),Z3663,Z989⟩,⟨(R u120 Z1228 120),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3900,(R u120 Z1228 120)⟩,⟨(R u79 Z1587 79),Z2849,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z1732,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z61 u10 10)⟩,⟨Z718,(R u101 Z1995 101),Z3454,Z718⟩,⟨(R u21 Z1078 21),Z2341,Z3759,(R u21 Z1078 21)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R (R Z2593 u116 116) u122 122),(R (R Z4054 u27 27) u91 91),(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1788 u33 33),Z3178,(R u12 Z149 12)⟩,⟨Z883,Z2059,Z3524,Z883⟩,⟨(R u21 Z1133 21),Z2372,Z3792,(R u21 Z1133 21)⟩,⟨Z1513,(R (R Z2669 u56 56) u60 60),Z4107,Z1513⟩⟩,⟨⟨Z288,(R u108 Z1846 108),Z3257,Z288⟩,⟨(R Z930 u81 81),(R Z2168 u122 122),Z3616,(R Z930 u81 81)⟩,⟨Z1193,(R u79 Z2424 79),Z3873,Z1193⟩,⟨Z1544,(R Z2804 u117 117),Z1544,Z1544⟩⟩,⟨⟨(R u12 Z521 12),(R u101 Z1934 101),Z3333,(R u12 Z521 12)⟩,⟨(R Z1013 u28 28),(R u124 (R u108 Z2266 108) 124),Z3689,(R Z1013 u28 28)⟩,⟨(R u121 Z1268 121),Z2488,Z3943,(R u121 Z1268 121)⟩,⟨(R u79 Z1599 79),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1757,(R u57 Z3112 57),(R u65 Z71 65)⟩,⟨(R u79 Z772 79),Z2016,Z3501,(R u79 Z772 79)⟩,⟨(R u85 Z1103 85),Z2345,Z3764,(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),(R Z2618 u59 59),(R (R Z4058 u27 27) u91 91),(R u85 Z1475 85)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1813 u97 97),(R Z3183 u58 58),(R u12 Z158 12)⟩,⟨Z897,(R u57 Z2076 57),Z3557,Z897⟩,⟨(R u85 Z1156 85),Z2382,Z3817,(R u85 Z1156 85)⟩,⟨Z1517,(R (R Z2776 u53 53) u56 56),Z4116,Z1517⟩⟩,⟨⟨Z381,(R u37 Z1875 37),(R (R Z3262 u123 123) u128 128),Z381⟩,⟨Z943,(R (R Z2193 u44 44) u59 59),Z3632,Z943⟩,⟨(R Z1206 u56 56),(R u79 Z2428 79),Z3878,(R Z1206 u56 56)⟩,⟨Z1549,(R (R Z2829 u53 53) u56 56),Z1549,Z1549⟩⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u101 Z1939 101),Z3339,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,⟨(R u92 Z1020 92),(R u37 Z2287 37),Z3710,(R u92 Z1020 92)⟩,⟨Z1293,Z2541,(R (R Z4018 u27 27) u91 91),Z1293⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R u57 Z2923 57),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1765,(R u121 Z3132 121),(R u1 Z102 1)⟩,⟨(R u79 Z805 79),(R u120 Z2043 120),Z3509,(R u79 Z805 79)⟩,⟨(R u85 Z1108 85),Z2358,Z3780,(R u85 Z1108 85)⟩,⟨Z1496,(R (R Z2641 u116 116) u123 123),Z4068,Z1496⟩⟩,⟨⟨Z173,Z1819,(R (R Z3207 u122 122) u128 128),Z173⟩,⟨Z902,Z2117,Z3568,Z902⟩,⟨(R u85 Z1167 85),Z2388,Z3825,(R u85 Z1167 85)⟩,⟨Z1530,(R u120 Z2792 120),Z4132,Z1530⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1906 37),Z3319,(R u65 Z449 65)⟩,⟨Z969,(R u108 Z2201 108),Z3656,Z969⟩,⟨(R u120 Z1221 120),(R (R Z2456 u44 44) u64 64),Z3882,(R u120 Z1221 120)⟩,⟨Z1562,(R u120 Z2839 120),Z1562,Z1562⟩⟩,⟨⟨(R u79 Z645 79),(R u37 Z1960 37),Z3427,(R u79 Z645 79)⟩,⟨(R Z1038 u116 116),Z2325,Z3716,(R Z1038 u116 116)⟩,⟨(R (R Z1313 u10 10) u58 58),(R Z2563 u58 58),Z4026,(R (R Z1313 u10 10) u58 58)⟩,⟨(R Z1656 u128 128),(R u57 Z2927 57),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1727,(R u121 Z2941 121),(R u65 Z25 65)⟩,⟨Z671,(R u101 Z1985 101),Z3437,Z671⟩,⟨(R u85 Z1066 85),Z2335,Z3724,(R u85 Z1066 85)⟩,⟨(R u92 Z1328 92),(R (R Z2589 u116 116) u122 122),Z4049,(R u92 Z1328 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1775,(R u121 Z3150 121),(R u65 Z129 65)⟩,⟨Z817,(R u120 Z2053 120),Z3517,Z817⟩,⟨Z1129,Z2369,Z3787,Z1129⟩,⟨Z1507,Z2651,Z4103,Z1507⟩⟩,⟨⟨Z262,(R Z1842 u44 44),(R (R Z3234 u59 59) u64 64),Z262⟩,⟨Z927,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3613,Z927⟩,⟨Z1182,(R u79 Z2418 79),Z3866,Z1182⟩,⟨Z1541,Z2797,Z4167,Z1541⟩⟩,⟨⟨(R Z509 u76 76),(R u37 Z1913 37),Z3327,(R Z509 u76 76)⟩,⟨Z990,(R u124 (R u108 Z2257 108) 124),Z3665,Z990⟩,⟨(R u57 Z1242 57),(R u108 Z2472 108),(R (R Z3902 u27 27) u91 91),(R u57 Z1242 57)⟩,⟨Z1588,Z2850,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1737 u33 33),Z3105,(R u65 Z68 65)⟩,⟨Z720,(R u101 Z1996 101),Z3458,Z720⟩,⟨(R u21 Z1080 21),Z2342,Z3760,(R u21 Z1080 21)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z2594,(R (R Z4055 u27 27) u91 91),(R u124 (R u92 Z1438 92) 124)⟩⟩,⟨⟨(R u12 Z150 12),Z1797,(R (R Z3179 u58 58) u64 64),(R u12 Z150 12)⟩,⟨Z894,(R u57 Z2067 57),Z3525,Z894⟩,⟨(R u21 Z1140 21),Z2374,Z3794,(R u21 Z1140 21)⟩,⟨Z1514,Z2753,Z4112,Z1514⟩⟩,⟨⟨(R u79 Z334 79),(R u108 Z1849 108),(R (R Z3258 u123 123) u128 128),(R u79 Z334 79)⟩,⟨(R Z931 u81 81),Z2170,Z3618,(R Z931 u81 81)⟩,⟨Z1194,Z2425,Z3874,Z1194⟩,⟨Z1545,Z2806,Z1545,Z1545⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),(R u101 Z1936 101),Z3335,(R (R Z538 u15 15) u27 27)⟩,⟨(R Z1014 u28 28),(R u108 (R Z2271 u76 76) 108),Z3690,(R Z1014 u28 28)⟩,⟨(R u121 Z1280 121),(R u57 Z2490 57),(R (R Z3945 u27 27) u91 91),(R u121 Z1280 121)⟩,⟨(R Z1601 u91 91),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z1601 u91 91),(R Z1601 u91 91)⟩⟩⟩,⟨⟨⟨Z87,(R Z1759 u97 97),(R u57 Z3117 57),Z87⟩,⟨(R u79 Z773 79),Z2022,Z3505,(R u79 Z773 79)⟩,⟨(R u85 Z1104 85),Z2346,Z3775,(R u85 Z1104 85)⟩,⟨(R u85 Z1481 85),(R Z2619 u59 59),(R (R Z4063 u27 27) u91 91),(R u85 Z1481 85)⟩⟩,⟨⟨(R u12 Z159 12),(R Z1814 u97 97),(R (R Z3184 u58 58) u64 64),(R u12 Z159 12)⟩,⟨Z898,(R u57 Z2080 57),Z3563,Z898⟩,⟨(R u85 Z1157 85),Z2383,Z3820,(R u85 Z1157 85)⟩,⟨Z1518,(R (R Z2777 u53 53) u56 56),Z4122,Z1518⟩⟩,⟨⟨Z404,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3263 u123 123),Z404⟩,⟨Z946,(R (R Z2194 u44 44) u59 59),Z3651,Z946⟩,⟨(R u120 Z1215 120),Z2429,Z3879,(R u120 Z1215 120)⟩,⟨Z1552,(R (R Z2830 u53 53) u56 56),Z1552,Z1552⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1941 101),Z3341,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u92 Z1023 92),(R u101 Z2304 101),Z3712,(R u92 Z1023 92)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2554,Z4019,(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R u57 Z2924 57),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1770,(R u121 Z3137 121),(R u1 Z103 1)⟩,⟨(R u79 Z806 79),(R u120 Z2045 120),Z3510,(R u79 Z806 79)⟩,⟨(R u85 Z1109 85),Z2359,Z3782,(R u85 Z1109 85)⟩,⟨Z1500,(R (R Z2642 u116 116) u123 123),Z4069,Z1500⟩⟩,⟨⟨Z174,Z1822,(R (R Z3210 u122 122) u128 128),Z174⟩,⟨Z903,(R (R Z2138 u44 44) u58 58),Z3569,Z903⟩,⟨(R u85 Z1168 85),Z2390,Z3830,(R u85 Z1168 85)⟩,⟨Z1532,(R u120 Z2793 120),Z4133,Z1532⟩⟩,⟨⟨Z455,(R u37 Z1907 37),Z3321,Z455⟩,⟨Z972,(R u108 Z2205 108),Z3658,Z972⟩,⟨(R u120 Z1223 120),(R (R Z2457 u16 16) u44 44),Z3883,(R u120 Z1223 120)⟩,⟨(R (R Z1579 u15 15) u27 27),(R u120 Z2840 120),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R u79 Z647 79),(R u37 Z1961 37),Z3432,(R u79 Z647 79)⟩,⟨(R u21 Z1046 21),Z2329,Z3718,(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2565 u58 58),Z4027,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩,⟨Z1712,(R u57 Z2928 57),Z1712,Z1712⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
