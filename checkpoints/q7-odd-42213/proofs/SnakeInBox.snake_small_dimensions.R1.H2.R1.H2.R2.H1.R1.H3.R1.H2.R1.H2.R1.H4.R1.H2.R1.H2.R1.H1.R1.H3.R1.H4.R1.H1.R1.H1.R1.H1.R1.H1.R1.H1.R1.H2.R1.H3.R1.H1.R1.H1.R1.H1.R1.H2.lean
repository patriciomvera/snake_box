import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2443054 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357211287616) (lf 57349) (lf 57349)) (lf 15906218149) (lf 181425459019852) (lf 13282196222757368004648)) (node (lf 95118293082253) (lf 4026941476) (lf 1728595) (lf 8389615707)) (node (lf 14698127515) (lf 864795044787617948) (lf 8255168603) (lf 3293463)) (node (lf 25841275035655) (lf 55531042086981) (lf 6510329888) (lf 3244397))) (node (node (node (lf 10000343173) (lf 136353669906516) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 15906611405) (lf 1135037413527748780)) (node (lf 2951695242168969052172) (lf 855785096552530086) (lf 5704925252) (lf 68727664902204)) (node (lf 8117414157133615890572) (lf 11732696719620923932718) (lf 139103053766813) (lf 3326247)) (node (lf 127005875364007) (lf 1026937276964839556) (lf 6913040483) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 35737416572945) (lf 16040730831) (lf 1144045712428351662)) (node (lf 14161240211) (lf 8254890043) (lf 47834326425623) (lf 69827176546366)) (node (lf 53328528777233) (lf 140200551833775) (lf 9298167940976408625308) (lf 3350935)) (node (lf 468400752277356552) (lf 118210990497927) (lf 125909249589412) (lf 105563585773596))) (node (node (lf 40134926016521) (lf 12953460905) (lf 12396576851988690042896) (lf 67076786634802)) (node (lf 47832446984211) (lf 4362575917) (lf 119311441764553) (lf 3293443)) (node (lf 1351717) (lf 106115557171377) (lf 15101321431) (lf 3178833)) (node (lf 1532079) (lf 468418346611163144) (lf 130857387704518) (lf 136350717116456)))) (node (node (node (node (lf 1106053) (lf 116561655005256) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 14631420108) (lf 68726792429613)) (node (lf 112711552966797) (lf 4026826772) (lf 6107619411) (lf 8255135803)) (node (lf 981886983818403986) (lf 1135012671898615964) (lf 16846135515) (lf 3178785)) (node (lf 56627600613383) (lf 11953940565911115702276) (lf 123710025179345) (lf 3244399))) (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 5436465223) (lf 1648386740300070990)) (node (lf 7674638256168252850316) (lf 855784546461073558) (lf 119311307530437) (lf 139105067180221)) (node (lf 12819112087) (lf 12953575611) (lf 139103322218701) (lf 3260715)) (node (lf 1035927981531652230) (lf 56630687899719) (lf 1876069) (lf 1572928))) (node (node (lf 11208351879) (lf 97318524493969) (lf 16040845519) (lf 15973843152)) (node (lf 46731190509587) (lf 12685107355) (lf 47834259308566) (lf 140204511707358)) (node (lf 1297089471455658000) (lf 35738356260913) (lf 53332690001999) (lf 3293509)) (node (lf 101716168319113) (lf 127007486173319) (lf 61029942616135) (lf 123155772080156))) (node (node (lf 110510650499207) (lf 1466419) (lf 114912858284177) (lf 1859795)) (node (lf 12282159251) (lf 68723839311901) (lf 136903762043081) (lf 3178761)) (node (lf 6778363941) (lf 869299194305118384) (lf 140202699612375) (lf 3227987)) (node (lf 4094042157) (lf 114912455614601) (lf 1071983720075411622) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 126457259802696) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 7315497029) (lf 15906676941)) (node (lf 11745239183) (lf 34088551858214) (lf 14430150867) (lf 16980598971)) (node (lf 270233571774644236) (lf 35738356211759) (lf 14698569883) (lf 3178789)) (node (lf 10847144907794660253702) (lf 117111478853765) (lf 123709622460577) (lf 3252619))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 7449731143) (lf 16040911055)) (node (lf 1543675923) (lf 136902151184553) (lf 121510330671253) (lf 139104999932092)) (node (lf 855771900466610318) (lf 140200686117047) (lf 121510330736797) (lf 3244337)) (node (lf 57727112241189) (lf 56630687883271) (lf 57731139018789) (lf 1835104))) (node (node (lf 13356032135) (lf 11879702673) (lf 1712209) (lf 15973613744)) (node (lf 5704491029) (lf 12550824091) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 15100813469) (lf 35738289143856) (lf 69825364418639) (lf 3260743)) (node (lf 828759099802173576) (lf 1035945575462789254) (lf 61029808136231) (lf 139648446742556))) (node (node (lf 110512261111941) (lf 3959873587) (lf 14027432137) (lf 2039929)) (node (lf 14429642887) (lf 95509714830349899919622172) (lf 136904298930377) (lf 3244303)) (node (lf 125905692598437) (lf 869298094524989600) (lf 14967038159) (lf 3342687)) (node (lf 7315234853) (lf 7969930299079227113608) (lf 66527500755017) (lf 126456051843126)))) (node (node (node (node (lf 2483200005) (lf 117661971955796) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 15906513101) (lf 15906480301)) (node (lf 927837190414786694) (lf 105015777091763) (lf 14430134419) (lf 1144052860663316666)) (node (lf 8117288054694580748428) (lf 69823216672815) (lf 139103322218715) (lf 3326245)) (node (lf 100616656707719) (lf 125907840311429) (lf 1013431976714698912) (lf 1179664))) (node (node (node (lf 4764803079) (lf 126459138850916) (lf 4764803079) (lf 4764803079)) (lf 35737416622097) (lf 7449731087) (lf 16040714415)) (node (lf 10134659219) (lf 136352328261800) (lf 990909030104334484) (lf 69827243663455)) (node (lf 999903581619536014) (lf 12819325111) (lf 8265136760400524181660) (lf 3211583)) (node (lf 216195324652584968) (lf 118211393167559) (lf 468429893160960036) (lf 2064508))) (node (node (lf 40133315338247) (lf 106114751766673) (lf 44535388905489) (lf 1007667)) (node (lf 117108525670533) (lf 4362575931) (lf 972895731106496662) (lf 3219847)) (node (lf 106113677893777) (lf 35738154827808) (lf 140202833862875) (lf 3195211)) (node (lf 483375) (lf 40136939708425) (lf 495453140528185382) (lf 116559507521576))) (node (node (lf 1155085) (lf 102266796662930) (lf 15101206729) (lf 16711876792)) (node (lf 1270046982634954770) (lf 106115557073053) (lf 1117015867454570696) (lf 3293461)) (node (lf 125355601207428) (lf 42336097181701) (lf 1843297) (lf 3342691)) (node (lf 12685025453) (lf 972891882211803272) (lf 66527500738601) (lf 109964048269376))))) (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (lf 12684992653) (lf 1695949) (lf 13282196222757367775272)) (node (lf 112710479126669) (lf 4026941460) (lf 5839167571) (lf 8389615675)) (node (lf 120409073885339) (lf 1135012671898730668) (lf 549490837693284378) (lf 3326231)) (node (lf 56628003282983) (lf 55531042021381) (lf 53332622835744) (lf 3309933))) (node (node (node (lf 11074084997) (lf 139652204838996) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 15906480269) (lf 1957999)) (node (lf 2951695242168969052168) (lf 855785096552530070) (lf 5704925204) (lf 8389607484)) (node (lf 10805797015) (lf 11732696719620923899950) (lf 123709890928845) (lf 3162411)) (node (lf 127005875298439) (lf 1630279) (lf 194620404039779) (lf 1277980))) (node (node (node (lf 10134560903) (lf 139653412798566) (lf 10134560903) (lf 10134560903)) (lf 11215841098488869093392) (lf 14966972615) (lf 16040960209)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 52232641372183) (lf 69827176415294)) (node (lf 53330676293661) (lf 17114325175) (lf 1826911) (lf 3178821)) (node (lf 101716168335525) (lf 127007083520135) (lf 1062975421309026468) (lf 109961632350236))) (node (node (lf 9740205138888510980100) (lf 11879653521) (lf 12396644407632502292496) (lf 2056419)) (node (lf 47832446984199) (lf 4362575901) (lf 136903762043093) (lf 3318163)) (node (lf 3020234789) (lf 106115557171361) (lf 140202833862863) (lf 3211601)) (node (lf 12483674284) (lf 468418346611146760) (lf 130857387704486) (lf 139649252048936)))) (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 1679437) (lf 1639370194458083372)) (node (lf 918828891648401540) (lf 1499191) (lf 5839151123) (lf 13946306041455445753914)) (node (lf 1286173) (lf 1564735) (lf 14832853147) (lf 3211553)) (node (lf 56628540203047) (lf 117111747322053) (lf 123710025179297) (lf 3285391))) (node (node (node (lf 13221601413) (lf 136353804124246) (lf 13221601413) (lf 13221601413)) (lf 12819226767) (lf 6376005711) (lf 1648378493358686254)) (node (lf 7674638256168252850312) (lf 106115288719529) (lf 119311307530389) (lf 139104127525053)) (node (lf 14966595735) (lf 140200686117051) (lf 123709890863261) (lf 3309867)) (node (lf 1384489) (lf 47833655336967) (lf 57731139264549) (lf 1638472))) (node (node (lf 13355835527) (lf 11879702697) (lf 14966972559) (lf 15973843120)) (node (lf 5704425491) (lf 16845873339) (lf 51682885550102) (lf 140204511707326)) (node (lf 1297089473536073756) (lf 35738356260897) (lf 69825498701911) (lf 3342661)) (node (lf 828759099802173604) (lf 127008023044231) (lf 57731273252903) (lf 125354795368476))) (node (node (lf 110512261111943) (lf 450611) (lf 15101206735) (lf 1859763)) (node (lf 14429642899) (lf 4094009373) (lf 123709622493385) (lf 3178765)) (node (lf 6778298373) (lf 869299194305118368) (lf 14967070935) (lf 3277139)) (node (lf 7315267629) (lf 119311039013061) (lf 66527500755045) (lf 117659958689846)))) (node (node (node (node (lf 1409359877) (lf 136352864600136) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 5167947789) (lf 15906676909)) (node (lf 13892722831) (lf 34088551858198) (lf 14698586323) (lf 17114816731)) (node (lf 103914386186381) (lf 69823350956087) (lf 16846119067) (lf 3195173)) (node (lf 10847144912193109417990) (lf 125907571875973) (lf 1013431976714764496) (lf 3187075))) (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 5302181903) (lf 16040911023)) (node (lf 3422724115) (lf 105565532897448) (lf 990910679573217476) (lf 1139548160517701820)) (node (lf 999887088542466190) (lf 12953575599) (lf 139103053717661) (lf 3178813)) (node (lf 26940786663433) (lf 12027664488512367419398) (lf 59930162274341) (lf 1867876))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 53331750412361) (lf 15839396016)) (node (lf 5704425477) (lf 16845856923) (lf 122609976533143) (lf 3162371)) (node (lf 12953329809) (lf 35738289143840) (lf 12913153249393756520526) (lf 3293511)) (node (lf 828759099802157192) (lf 1035945575865442438) (lf 495453140528414790) (lf 100066832859176))) (node (node (lf 110512261177481) (lf 3691405331) (lf 114912724066449) (lf 2040024)) (node (lf 14429905047) (lf 106115557187741) (lf 1008925627905638600) (lf 3178773)) (node (lf 125905424130181) (lf 1613893) (lf 17114587351) (lf 3195235)) (node (lf 4094009357) (lf 936859236700815496) (lf 66527500754985) (lf 136351656640566)))) (node (node (node (node (lf 4630683653) (lf 123159530176596) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 14832738501) (lf 139104127590605)) (node (lf 1187857) (lf 101717107957927) (lf 981902380739747986) (lf 2072701)) (node (lf 8117414157133615939732) (lf 11732417495893935570990) (lf 123709890977949) (lf 3211559)) (node (lf 127005875314855) (lf 125908377182341) (lf 1013431976446263456) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 138553766936676) (lf 2617434119) (lf 2617434119)) (lf 35737416605737) (lf 4058707078566841466894) (lf 140203773452495)) (node (lf 12013707411) (lf 1531963) (lf 990910679573102740) (lf 69827243532351)) (node (lf 999903581216882830) (lf 140200551866551) (lf 9298167940976811344028) (lf 3244351)) (node (lf 468400752277372964) (lf 127007486189767) (lf 486445941139210276) (lf 2080894))) (node (node (lf 40134925950983) (lf 12953460909) (lf 53331750395921) (lf 811091)) (node (lf 85771907383428) (lf 68723839311931) (lf 999917878962077846) (lf 3227907)) (node (lf 123705863938193) (lf 106115691421881) (lf 15101321435) (lf 3244363)) (node (lf 163831125229612) (lf 468418346611163204) (lf 495452590436827174) (lf 123156577386536))) (node (node (lf 9887797121271134789636) (lf 4094058517) (lf 14027399313) (lf 16711876792)) (node (lf 1270064574820999186) (lf 139101174472877) (lf 1117015867454554312) (lf 3211543)) (node (lf 125355869642884) (lf 55531042054213) (lf 53332689952801) (lf 3211625)) (node (lf 15906250925) (lf 647245) (lf 57731139051561) (lf 116561118134336))))) (node (node (node (node (node (lf 155655) (lf 138551351017536) (lf 155655) (lf 155655)) (lf 15906349229) (lf 1794253) (lf 1941613)) (node (lf 95118293049477) (lf 3355738132) (lf 6107603027) (lf 8523833435)) (node (lf 14698111123) (lf 1135012671898730652) (lf 14967087323) (lf 3277083)) (node (lf 30239321546759) (lf 11953868503918762827780) (lf 6510215200) (lf 3342701))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 8707854109071898083468) (lf 69826438291535)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 46734747664404) (lf 68727664902204)) (node (lf 12819112091) (lf 11732696719070832541742) (lf 139103322218709) (lf 3195179)) (node (lf 819750800968704134) (lf 47834058006599) (lf 15504023779) (lf 1376296))) (node (node (node (lf 11208302727) (lf 139654620758136) (lf 11208302727) (lf 11208302727)) (lf 11215908654132681342992) (lf 16040714439) (lf 16040960177)) (node (lf 1220629) (lf 4501284810151336230938) (lf 51682885648454) (lf 69826371108926)) (node (lf 53330676293649) (lf 17114325167) (lf 53332690034775) (lf 3195205)) (node (lf 92919941079177) (lf 127008023109831) (lf 129757741613220) (lf 116558702215196))) (node (node (lf 9740205152082650513412) (lf 12953460881) (lf 123709085573321) (lf 2056403)) (node (lf 1252030384766599174) (lf 8389140541) (lf 123709622509769) (lf 3326211)) (node (lf 2751766533) (lf 106115557105825) (lf 15101321423) (lf 3293521)) (node (lf 1417261) (lf 119310502125765) (lf 127008761233574) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 5436448837) (lf 1639378441399271468)) (node (lf 1216014783430647814) (lf 34638307680295) (lf 6107586579) (lf 17114833147)) (node (lf 18143888236565) (lf 35738356244535) (lf 16846151899) (lf 3244321)) (node (lf 56628540137479) (lf 125907840344261) (lf 123709890961617) (lf 3309935))) (node (node (node (lf 11074183301) (lf 138552827412566) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 7449747535) (lf 1648386740299874350)) (node (lf 7674638256168252833928) (lf 136902151184567) (lf 121510599237829) (lf 139105000063196)) (node (lf 12819062935) (lf 106115691372719) (lf 139103322218653) (lf 3326251)) (node (lf 26940786663461) (lf 56629748359175) (lf 55531981545509) (lf 1736788))) (node (node (lf 11208417415) (lf 106114751783057) (lf 16040714383) (lf 130857723101360)) (node (lf 1946329093) (lf 12819325083) (lf 119311441748167) (lf 140204511576254)) (node (lf 10805813393) (lf 35738356162593) (lf 69825498701903) (lf 3211591)) (node (lf 792726454291169416) (lf 963883583378350214) (lf 61029808365607) (lf 126454307012636))) (node (node (lf 92918464454789) (lf 483379) (lf 14027448465) (lf 1728691)) (node (lf 118209782145171) (lf 8389107757) (lf 136904298930389) (lf 3244301)) (node (lf 10773348923201055662084) (lf 869299194305052832) (lf 17114587355) (lf 3211615)) (node (lf 4094009381) (lf 119311039013001) (lf 57731273498697) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 138551887888456) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 14027432133) (lf 16980484301)) (node (lf 11745222791) (lf 30239925518358) (lf 14295916691) (lf 17114816699)) (node (lf 103914654638229) (lf 69823350956079) (lf 9224371956933029675162) (lf 3227941)) (node (lf 100617059377319) (lf 125908377247941) (lf 8302034753247350751392) (lf 3219847))) (node (node (node (lf 1543577607) (lf 138553498501216) (lf 1543577607) (lf 1543577607)) (lf 35737416622121) (lf 7449862223) (lf 17114718415)) (node (lf 5570207763) (lf 136352328261814) (lf 990910679573217428) (lf 139104060407996)) (node (lf 999903581619568790) (lf 140200686117039) (lf 139103053652125) (lf 3244349)) (node (lf 57727649128487) (lf 12027736546106405347334) (lf 486445941139456068) (lf 1884262))) (node (node (lf 1122313) (lf 97318390276241) (lf 53331750412305) (lf 1007715)) (node (lf 10182981046450943836164) (lf 9224227824150620029082) (lf 999917878962176198) (lf 3187075)) (node (lf 15100813457) (lf 292768064666468384) (lf 12913288357932669026382) (lf 3342663)) (node (lf 385069) (lf 1646665) (lf 495453140528414758) (lf 105564391079976))) (node (node (lf 756683911430455428) (lf 12550856883) (lf 15101206733) (lf 2039992)) (node (lf 118209782145159) (lf 139101174472891) (lf 1117015867454570708) (lf 3227925)) (node (lf 125905692565637) (lf 46734412161093) (lf 17114587343) (lf 3228003)) (node (lf 7315365933) (lf 972888033719779464) (lf 57731273269289) (lf 138550679928886)))) (node (node (node (node (lf 4630814725) (lf 125358553464916) (lf 4630814725) (lf 4630814725)) (lf 4058562945784431820814) (lf 15906480325) (lf 139104127590573)) (node (lf 2951623176328392572936) (lf 105015777091751) (lf 1744981) (lf 68727732019261)) (node (lf 8117414157133615939724) (lf 96114251527134608856891438) (lf 139103053766869) (lf 3227943)) (node (lf 127004935774343) (lf 954875284611965060) (lf 1013430876934635680) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 139653278580836) (lf 4764917767) (lf 4764917767)) (lf 26941055115281) (lf 14027448519) (lf 140203773452463)) (node (lf 14161191059) (lf 4228358203) (lf 1761367) (lf 69826438225983)) (node (lf 1318945) (lf 17114325179) (lf 9298167940976811278492) (lf 3277119)) (node (lf 468396903785332744) (lf 113812943986823) (lf 129757741859012) (lf 92369446043676))) (node (node (lf 22541129293829) (lf 11879686289) (lf 53331750363153) (lf 811059)) (node (lf 116558232961156) (lf 4094124061) (lf 999917328870719638) (lf 3252619)) (node (lf 123708011454621) (lf 106115691421857) (lf 123710025162959) (lf 3293515)) (node (lf 1433773) (lf 360328107062231048) (lf 127008828350631) (lf 125355600674856))) (node (node (lf 86321394720901) (lf 3422855189) (lf 15101206673) (lf 2056315)) (node (lf 10537361555) (lf 139101174472861) (lf 1794139) (lf 3227927)) (node (lf 1368103) (lf 46734143692805) (lf 6510329936) (lf 3342697)) (node (lf 12684992677) (lf 745549) (lf 66527500509225) (lf 117660629778496))))) (node (node (node (node (node (lf 141838207991812) (lf 139650862661696) (lf 141838207991812) (lf 141838207991812)) (lf 15906218125) (lf 1794255) (lf 68726792429645)) (node (lf 112710479093893) (lf 32988704571412) (lf 5704933395) (lf 8523833403)) (node (lf 14698373275) (lf 1135011022429847708) (lf 14832853203) (lf 3293467)) (node (lf 56628540153895) (lf 11953940561512800755716) (lf 123710025212121) (lf 3211631))) (node (node (node (lf 10000375941) (lf 125358687682646) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 1695823) (lf 69826438291503)) (node (lf 7674566190327676371080) (lf 855785096552431766) (lf 5704810516) (lf 8389492796)) (node (lf 14966595739) (lf 106115691405495) (lf 123709890928797) (lf 3244331)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 15436906723) (lf 1490998))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 106114751783081) (lf 13893165199) (lf 15906513073)) (node (lf 1946329107) (lf 12819341499) (lf 51682885648406) (lf 572024230268092478)) (node (lf 1297071879269613584) (lf 1581121) (lf 69825498701915) (lf 3227973)) (node (lf 101716705222823) (lf 118211393151111) (lf 1892455) (lf 117658213859356))) (node (node (lf 92918464454791) (lf 7084346957107568115856) (lf 14027448521) (lf 2056371)) (node (lf 1252047976952643590) (lf 68723839311917) (lf 136904298930391) (lf 3350935)) (node (lf 6778331173) (lf 7121298999747529801888) (lf 17114603743) (lf 3342673)) (node (lf 3288703013) (lf 119311039013063) (lf 130857387475110) (lf 109963377180726)))) (node (node (node (node (lf 9798992004) (lf 125357748158536) (lf 9798992004) (lf 9798992004)) (lf 4228259887) (lf 7315529805) (lf 16980484325)) (node (lf 9731956871) (lf 34638307581975) (lf 12470404365078758055954) (lf 16980599003)) (node (lf 33537319477269) (lf 69823350956091) (lf 14967070875) (lf 3293473)) (node (lf 10846928735012546469894) (lf 125908377215173) (lf 123709890961569) (lf 3342703))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 6375989319) (lf 17114718439)) (node (lf 1204243) (lf 136901614297257) (lf 119311307415701) (lf 139105000063164)) (node (lf 14966546583) (lf 12953575607) (lf 139103053717709) (lf 3178801)) (node (lf 22542605918217) (lf 56630687948871) (lf 59930430971973) (lf 1753174))) (node (node (lf 13355901063) (lf 12953460911) (lf 8781650092566125265038) (lf 130857723101360)) (node (lf 46731190509573) (lf 16845889723) (lf 122610110881991) (lf 140203706269886)) (node (lf 12953329821) (lf 35738221944865) (lf 69825364451415) (lf 3227975)) (node (lf 828755251310133384) (lf 1035941177416278150) (lf 56631493189671) (lf 138548935098396))) (node (node (lf 110510650499205) (lf 417811) (lf 123709085556937) (lf 137454121795762)) (node (lf 12282159239) (lf 8389107741) (lf 136903762026697) (lf 3211535)) (node (lf 95119098552453) (lf 869299194036617376) (lf 140202699579599) (lf 3318163)) (node (lf 3020201997) (lf 972891882211819716) (lf 57731273498665) (lf 125356540198966)))) (node (node (node (node (lf 4630585349) (lf 139651399532616) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 14832771277) (lf 16980484269)) (node (lf 13892968591) (lf 34088551759894) (lf 14698602707) (lf 16846119099)) (node (lf 6936696433977169445004) (lf 69823216705591) (lf 123709890978005) (lf 3309861)) (node (lf 127005338443943) (lf 117111747289221) (lf 1013431976714764448) (lf 3342715))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 6375989263) (lf 17114718383)) (node (lf 5570224147) (lf 136351858475176) (lf 972894631594852500) (lf 2089087)) (node (lf 999903581619568782) (lf 17114341567) (lf 9298167940976811344076) (lf 3277117)) (node (lf 26940786647049) (lf 12027736550504854511622) (lf 486445941139456036) (lf 2031736))) (node (node (lf 22541129293831) (lf 11879686313) (lf 53331750395977) (lf 1007699)) (node (lf 117108525670547) (lf 1548349) (lf 999917878962176150) (lf 3195139)) (node (lf 15101075617) (lf 35738289045536) (lf 123710025195735) (lf 3162443)) (node (lf 483373) (lf 44535120453701) (lf 468430992672604198) (lf 109962437656616))) (node (node (lf 900812293645844612) (lf 12282388627) (lf 14027432081) (lf 16711876792)) (node (lf 1269787) (lf 139100906021021) (lf 1117012018962530504) (lf 3277077)) (node (lf 94569275629700) (lf 55530505183301) (lf 9371954918371161194702) (lf 3309923)) (node (lf 11879686309) (lf 972891882211819656) (lf 66527500738633) (lf 139650191573046)))) (node (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 13758931085) (lf 139104127393965)) (node (lf 2951695233922430500872) (lf 101717107859607) (lf 46734814781461) (lf 8389607532)) (node (lf 8117414155484147122316) (lf 11732696719620923932726) (lf 121510733455517) (lf 3309863)) (node (lf 100617059360903) (lf 1026932878649892996) (lf 1859683) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 136354877866086) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 14966989007) (lf 131407143362735)) (node (lf 12013756563) (lf 4094124083) (lf 52232641470487) (lf 69827176546398)) (node (lf 35736342732817) (lf 12819292335) (lf 9298154428528259072156) (lf 3309887)) (node (lf 468400752277372936) (lf 127008023060679) (lf 129757741858980) (lf 100066027552796))) (node (node (lf 40134925950981) (lf 106114751733905) (lf 12396644407632502292552) (lf 679987)) (node (lf 1237015) (lf 8389107771) (lf 123709622509781) (lf 3260675)) (node (lf 123708011454609) (lf 106115691389105) (lf 140202833862871) (lf 3342667)) (node (lf 1532077) (lf 468414498119122952) (lf 131407143297191) (lf 126455112319016))) (node (node (lf 95117487743109) (lf 4093943829) (lf 8265082710607389065360) (lf 8523849851)) (node (lf 12550643867) (lf 139100905906333) (lf 6376087635) (lf 3277079)) (node (lf 30239724216359) (lf 55530236715013) (lf 53332622835744) (lf 3178861)) (node (lf 11611185293) (lf 745551) (lf 13282196222757368004680) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1312424c3a90989 0x1b0a425c3af0a92 0x120c263484d8cfe 0x7f40ff8116909f) (w 0x1a7c32b84a090a3 0xcac19a81e290a7 0x215632b86c28657 0x132a42bc41f0115)) (q (w 0x5fc14848598752 0x1c9c0b681db0632 0x1b6c36a86dd0e22 0x26242dc0070da6) (w 0x19ac2f1485d845e 0x218633286c890bf 0x12d4307802f073d 0x124c34786ad0966))) (q (q (w 0x21962ad840890c7 0x3a433c65f098d 0x199425a486981ae 0x21b6135829290d7) (w 0x128a437c68d0d59 0xee426d48718906 0xe4425b48738aba 0x9dc13a810890eb)) (q (w 0x89414e81a890ef 0xca419981e290f3 0x21ee2d085d28653 0x1edc3d584ef0f59) (w 0x1eac27887b090fb 0x1a34358487f8f6e 0x220e24184c49103 0x78a442c60f10dd)))) (q (q (q (w 0xd0c1534887868a 0x222e32d85b89113 0x1ea2446c3430545 0x223e3d387a50556) (w 0x1eda448c3bf09b1 0x224e3d287a90562 0x131444ac6570d7d 0x22661c584b2912f)) (q (w 0x136a44dc68d0d5d 0xc4c361489d8782 0x228637d80e4913f 0x78a451c6fb01cd) (w 0x85414848a584a6 0xe2c25d42158432 0x22a623c859c914f 0x1ad2455c26b0509))) (q (q (w 0x1b8c38048ad8c1e 0x1cac3b7875c8dc7 0x3a380c1db0802 0x18dc0f148af8176) (w 0x22ce17a82fb1163 0x10e62198439112d 0x3a44bc26106d1 0x1b9c39648b58782)) (q (w 0x19742dc472d83b6 0x22e634881e2916f 0x12d237ec7910df9 0x14c420448bb8a66) (w 0x1b9c38148bd8a3e 0x22fe30a86b48e07 0x65415348c18a6a 0xcee19d81e29187))))) (q (q (q (q (w 0x1ad2462c26103a5 0x120c25248c78c0a 0x232e34286c29193 0xa92466c60f0c91) (w 0x1a3c28a48cf8cda 0x234e294859291a3 0x129246ac5210811 0x1cac0ed48d78cbe)) (q (w 0x23660ce81d08e57 0x194a46dc2610ca1 0x131a46ec61704ae 0x9840e848df90aa) (w 0x238e171828291c3 0xbbc35148e584d6 0x23a6135828291cf 0x1a8a475c531114d))) (q (q (w 0x23be3dd88ed8cfe 0xa42478c67d0d45 0xb9447648f38626 0x23de1c785c091eb) (w 0xfe247cc6970cdd 0xa0247dc38b08e2 0x196435148fd85de 0x2406277867291ff)) (q (w 0xa42481c65f0505 0x152c26249058616 0x24261b983da920f 0x23cc485c659113d) (w 0xb8c1ac490d8a96 0x53409e87a3121f 0x8cc0fd82670272 0x99e1a386510c92)))) (q (q (q (w 0x99a488c1450b05 0xa7c15781a1053a 0x99e0be890d0f4e 0x8940d281c70ca1) (w 0x99c3dd86cf053a 0x244e34686c884cf 0x69448ac21f0ca1 0x224c3d481ab055a)) (q (w 0x1e62133c67104ce 0x1e4436d491780c2 0x246e00387271233 0x100400389190eb5) (w 0x247630286a09233 0x1c36b86d91141 0x228633386d08db3 0x1d6a48fc26b0501))) (q (q (w 0x99c33a49218f22 0xf34223843d0886 0x240433984e30f5e 0x1282133c5df00a2) (w 0x120c483492386f6 0x4042908514924b 0x24a630d85bc924f 0xa42495c61b0b7d)) (q (w 0xbfc0f1492d84d6 0x14d446a492f85ee 0x24ce0b385b89263 0x1a7a372c6e70dc9) (w 0x196c2da46e78c0a 0x19fc37349358942 0x24e60fe81e2926f 0x16f249dc2750cdd)))))) (q (q (q (q (q (w 0x6ea49ec4a106e6 0x9d40f1493f82ce 0x250e189892c9283 0x78a4a2c0d10945) (w 0x1a3c34884090c3e 0x24c449786b50d62 0x25261d18906928f 0x252e13387ad0906)) (q (w 0xa424a6c6050c95 0x1854204494f8cb2 0x1ee44a387a292a3 0x23ca4a9c2e505c6) (w 0x11fa4aac26b02fa 0x54c328864b0832 0x89410f85790272 0x1ea415881a5044e))) (q (q (w 0x177c028828b12aa 0x133c26883bf078a 0x19d44a587af0ce6 0x1a7c3dc49578f76) (w 0x1814204868f12b3 0x19f4328864b0832 0x256c119835892b7 0xab43d489530bbe)) (q (w 0xa6c33783c50342 0x1ebc33984cd0cea 0x1a624a9c5dd1296 0x4d44a3810101fe) (w 0x254c09e81430f46 0xa7414d87a90cde 0x255c3d381a1055a 0x19d426684d1099e)))) (q (q (q (w 0x1ebc1e285dd0ce6 0x1a8a14dc7bb1296 0x17ec2dc44cd85ca 0xdaa4a5c1670bbb) (w 0x53c3d14953864e 0x256e2b986c892af 0x257626788f10d91 0x13cc4afc3e70ca1)) (q (w 0x71c44982e512ba 0xa6c2bc86710356 0x19d433985df04ce 0xa7447886ca92bb) (w 0x25861a382e50566 0x133c4afc95f0799 0x89410f86cf0886 0x1ea24b1c051034a))) (q (q (w 0x25744b182ad12c2 0x19d433985df0536 0x150c44187ae92bb 0x1a3433986c9099e) (w 0x25743dc49618746 0x99c3d6829b12c2 0x18442de42678bbe 0x10f430c84088537)) (q (w 0x19224aec6510c96 0x19ca4b0c65103f6 0x19ca4b1c6cf099e 0x2584310496589c6) (w 0x71c0d249678c92 0xf9c4b04969843e 0x25b634a81e292d7 0x135a4b7c2d70501))))) (q (q (q (q (w 0xbe419449718ad6 0x53c1b8836f12e7 0x25de2fd81bc92eb 0x1a7a4bcc4510b09) (w 0x1b9c2df497b8cfe 0x1b7436d800692fb 0x1b7632f84a28db7 0xa124bfc37b094d)) (q (w 0x87c1b646dd8dba 0x10643104981844a 0x4d24c1c64b0ca2 0xdec1ef498581fe) (w 0x23e624b88f8930f 0x1f9a4c4c72d0f1d 0x1a7a4c5c7ef06f6 0x2504151498d8822))) (q (q (w 0x78a4c8c1a1131f 0xc2c3604993832e 0x246e48d81da932b 0x76a4cbc45d0b09) (w 0x197414847278e4e 0x128c32b869e9333 0x267632c869e9337 0x10024cfc6550b69)) (q (w 0x195c351475b8eb6 0x14524d1c4a11343 0x1a4c2b689a58202 0x26a630785be934f) (w 0x1da4d5c8d70509 0x2fc13c49ad8046 0x26be30e85be817f 0x1a4d8c6590d85)))) (q (q (q (w 0x132a369c6d50da6 0xd0c36846d581be 0x26d62a185809367 0xb524dbc3730941) (w 0x1a3436549b984ea 0x26f624184c89377 0xa524dfc4ef0799 0x59c4bb49c184d6)) (q (w 0x132432f829492ef 0x27161cd85c09387 0x16024e3c65f0991 0xb9448e49c98a96) (w 0x272e07e811a923b 0xa0a4e6c0810151 0x197c48349cf91fe 0x274e33f88e693a3))) (q (q (w 0x24424eac25d0151 0xe6c25d491188ba 0x2766119864c93af 0x30e06b80fd0185) (w 0x1b424edc49504ee 0x66c3ea49dd867a 0x25944df49df8fca 0x34443849bf8ce6)) (q (w 0x278e080811a93c3 0x279617780d10505 0x19ba4f3c49109ad 0xd62169c2d305a2) (w 0xb2418149e98482 0x277634a89dc8607 0x13124f5c2270131 0x181435349ed8cae))))))) (q (q (q (q (q (q (w 0xc140ef830893df 0x110c4af8672860b 0x69411289630d9e 0x25b2184c05112d2) (w 0x1b224afc69312ba 0xc240cb895f0ace 0x1ec402885df12d2 0x25ac1e6430984ce)) (q (w 0x1b3c4b684430ce6 0x68414e89630d96 0x19d42ef80510612 0x257e0b082888613) (w 0x1652184c3090f75 0x124425b49638ac2 0x27c632e85b692d7 0x106432549f3850a))) (q (q (w 0x138c33c49f58ca2 0xf141dd84f293ef 0x132432d85d293f3 0x27f6273867693f7) (w 0x2aa4ffc24f06dd 0x13b433b4a018122 0x28162d285e49407 0x281e193832d03c5)) (q (w 0x1352504c55d09a9 0x1362505c4970aae 0x482506c0ed0932 0xbe40f14a0f82ba) (w 0x96c0f14a1185e6 0x1d163ca87449427 0x285631286270e01 0xfe250bc65b0bad)))) (q (q (q (w 0x16942f14a1988f2 0xdc41968a109437 0x28444a94a1d86de 0x287412d824f03c6) (w 0x14a4237859c92a7 0x287e30286ae943b 0xdac1b8825b0651 0x288e2b0859a9443)) (q (w 0x2896235855d0b35 0xca2513c21f06dd 0x28a61b5837104b2 0x284a515c0910461) (w 0xdac1b88327065a 0x28b60d082a09427 0x175a517ca170991 0x3fc16a4a318746))) (q (q (w 0x28d619882a09467 0x46a4f3c4df13cd 0x17cc4084a3781fe 0x183c3574a398bfa) (w 0x28f61d484c89477 0x1b2a51fc0470bc9 0x18bc3644a418cc6 0x291623c86509487)) (q (w 0xf8a372c6e5000d 0x289c1504a4780c2 0xea42ec4a27865a 0x292e04881389493) (w 0xcea526c08f0155 0x8a4150433b8682 0x29462d085d4949f 0xa9a529c55f09ad))))) (q (q (q (q (w 0x175a52ac17d0616 0x29661d48a578b42 0xfda52dc96d0d95 0xea44de4a5d88f2) (w 0x298629284b494bf 0xbd40f1832d13fd 0xe342de49ff85f6 0xbd40f14a638c22)) (q (w 0x7841834a6585f6 0x199c365430783ba 0x29a62d285e094cf 0x2972535c67f0d81) (w 0x18dc4b64a5d8786 0x1f32536c6cf0d9a 0x1d1a537c84105d2 0x24861c384011242))) (q (q (w 0x2774538c88714d9 0x198c2e14a738c5e 0x1b3253bc6ad14eb 0x29e64b681e3067a) (w 0x215a42ec44d10b9 0x1244f548578056 0x21ce272887293d7 0x236205fc2d1017d)) (q (w 0x17b452c42d180d6 0x29660a98a2891b3 0x1a21cc5510871 0x1b5c00346e18dc2) (w 0x1e36f80068daf 0x76a36fc72303b5 0x1ca40ed47238e4a 0x1c963ab840083b7)))) (q (q (q (w 0x1002394c7590801 0x1d7c20047578eba 0x1d663b4848e8803 0x168a247c76b091d) (w 0x1de42d1475d8eea 0x1da63b985a28ebf 0x1a2a2d1c7770b45 0x1e4c36f468b8f2e)) (q (w 0x1c963c987248dbf 0x1b5a389c7950e25 0x1e5439146d78f2a 0x1ca63ca87288e47) (w 0x1bd23b4c7950ed1 0x1e4438a46f58f22 0x1c763c8871c8e2b 0x1d3a3a3c7910e8d))) (q (q (w 0x1e443ac474f8f22 0x1d763c8875c8eb3 0x1a3a8c78b0ea1 0x1e2c0ed40078f16) (w 0x1be63b786f883b7 0x1c3a383c76f0e0d 0x1dbc3a4470f8ede 0x1d4e3b787528e93)) (q (w 0x1b823b2c76f0ec9 0x1dbc3ab46e18ede 0x1c663a087188eaf 0xa9a390c7410e41) (w 0x101443147419322 0x1dbe0b389f28ed7 0x16ea3b9c6350811 0x22dc140477582ce)))))) (q (q (q (q (q (w 0xe44007477782ce 0x12d425d84950ef3 0x17e4407478b8a4a 0x9b448d47918bfa) (w 0xe3c1fc479384de 0x66c2f2479588f2 0x1a4412b83008f2f 0x183c35a86ad0ca6)) (q (w 0x184423a864890c7 0x27ce19d82a29323 0x29ee2408373096d 0x192a53ec4110e01) (w 0xeac36d4a7f8c5e 0x2a0626384cb0916 0x2a0e40b85f71079 0x2a163f785f70fcd))) (q (q (w 0x1ad2543c46b0b25 0xcb41b74a898a66 0x2a2e1b984b8865b 0x19f42f486230d81) (w 0x195434f4a8d8cc6 0x121448c4a8f8b6e 0x235c1414a91890e 0x1ac40fd88b89527)) (q (w 0x62448d48b98d6a 0x1a343664a958306 0x96412681e2952f 0x2a66185836684b3) (w 0x2942465c5471195 0x125c4934a9b830e 0x1e7a493c68f0ad6 0x1c37f4a9d82a6)))) (q (q (q (w 0x2a8620884a6953f 0x1602551c2730525 0x15cc54b4aa58a8e 0xc7c0ec8322954f) (w 0xcbc19b87f6863f 0x2aa632f82928647 0x1cda555c6910d61 0xcdc54b473783b6)) (q (w 0x61c2eb4aad8ae6 0x22662978898955f 0xa52558c56b0811 0x1bc0564ab3830a) (w 0x1a4526406f80fa 0x2ad619b836c949b 0x1cf244ec0f11139 0x2ae61908ab783b6))) (q (q (w 0x9c43304abb857a 0x2afe34186a2957b 0x2b0607580f1001d 0x2b0e10782110d81) (w 0x2ad2562c6230c9d 0x1dfc3064ab5829e 0x2b260f58ac78e4a 0x83c106894f1585)) (q (w 0x91436f872e929f 0x1d8639287609597 0xefc26a4acd88c2 0x2b460f5860c959f) (w 0x6c1c286e50e95 0x124427084d6870b 0x2b5619f8a2a95a7 0x175a56bc343152d))))) (q (q (q (q (w 0x83c1484ad98cba 0x2b760f486a695b7 0x2b7e30383811269 0x1a7a570c2db157d) (w 0x267e303840d133e 0x175a571c573100d 0x8345284ae5807a 0x16842db4ae78422)) (q (w 0x2bae21a85d295d3 0xec5724aed885e 0xd0c2b986cc95cb 0x201c3f28aef8d1a) (w 0x15cc4234af1900a 0x2bd6317865095e7 0xaa257bc5a10b69 0x185c1944af981e6))) (q (q (w 0x2bf633386b095f7 0x2b46568872d0f09 0x2bfe18786870d85 0x1782580c62f0d9d) (w 0x2c163178b03877e 0x12e2583c5a115c9 0x10b435f4b098922 0x2c362a685831617)) (q (w 0xf823fbc5730fed 0x640de4b0f88a6 0x2b760f58adc9623 0x2242589c62f0da1) (w 0x1b0a448c49109c2 0x103c49a4b158616 0x1e243154935881a 0x2c6631a8912962f)))) (q (q (q (w 0x113a58dc6231329 0x24c2368631078a 0x103c429444f8ae2 0x96c1b64b1d881a) (w 0x2c7e19b814f14da 0x2c863ab87830c15 0x1e3c3154b2383ea 0x20430b8208964b)) (q (w 0xdb457d8652964f 0x2ca634086a295f7 0x2cae11a823b0e55 0x2cb631981a10bc5) (w 0xc92597c6070d4d 0x19a42f043258e7a 0x2cc61df862f09ba 0x23b2599c4570b09))) (q (q (w 0x198c3684b3585ae 0xf0407a84d8966f 0x2cee24884dc9673 0x1aca59ec4850941) (w 0x242c1494b3f8d22 0x2d061958a6c9217 0x96c127832b14b5 0x2d0e2d085b894b7)) (q (w 0x1a7a3c6c78d0c55 0x54c1b64b45881e 0x54c57d4b4784ca 0x27d257dc26508f6) (w 0x18bc52d8b498c5e 0x13842488ace9697 0x2d3631186be959f 0x17942f0822903c5)))))))) (q (q (q (q (q (q (q (w 0x1ac430b86630d22 0x11c42044b4f8d6a 0x1a443574b5188ce 0x2d56189884c96a7) (w 0xf7a5abc6330bcd 0x178a5acc4b706e6 0x2d6e31786c90cc6 0x1b245aec6630bc1)) (q (w 0x2d6c317826716bf 0x2d861a28a6c96b7 0x13725b1c2e90d45 0x151c3ab4a319462) (w 0x151c3ad4b658a9a 0x114c2c14b678a9a 0x2dae31186c496d3 0x22325b6c67f16c5))) (q (q (w 0x1114368488d81e6 0x2dc622d858496df 0x2dce12d824f03c5 0x2dd626e86690bc9) (w 0x1a7a5bbc3b90811 0x15c426a4b798d02 0x3ac0074b7b8772 0x242e189890a96fb)) (q (w 0x17942f082290349 0xfdc01283ee96ff 0x2e0e1d083ee9703 0x136a50fc2d7143d) (w 0x3a1e0c3c101ea 0x19fc35f4b858932 0x259e31a8966970f 0x2e2630a852f10dd)))) (q (q (q (w 0x2e2e12880910151 0x2e3631b83450d95 0x292516c33f1459 0x16bc2504b8f811e) (w 0x2e4e57383569723 0x16d2575c3a715d5 0xe7a5cac3770c0e 0x16845754b97883a)) (q (w 0x2e6e1d383da9733 0xeca576caed0b05 0x1d243c14b9d807e 0x6c5cfc60b070e) (w 0x2cf25d0c4a303ea 0xe044294ba38b5e 0x6a40e648538c0e 0xc440c58290974b))) (q (q (w 0x2ea60c68294974f 0x2eae21684290ba5 0x1e1c3164aed95da 0x2ac00f80a8975b) (w 0x2a611f8358803f 0x13525d7c37b1345 0x188c2ea4bb18ad2 0x1a8c33e86550da2)) (q (w 0x178418485e29767 0xb9435043098d6e 0x2ede22283ce976b 0x14ee2a084050a75) (w 0x150636f877f0c15 0x16025dcc0e30321 0x11942cd4bbb8286 0x2625dfc565177b))))) (q (q (q (q (w 0x156c09a81330456 0x110c1e94099880e 0x2f062a186c28457 0x1ab25e1c5430989) (w 0x2f1e3478bc58c1e 0xf324ffc9ff1425 0x18bc52d4bc9887a 0x28fe0228a3e94b7)) (q (w 0x16d25e5c6110ca5 0x67c1534bcd8c0a 0x135c22183ce833f 0x1f7a5e8c4d9179f) (w 0xe1a5e9c7d70be2 0x1aca5eac6d30e86 0x285c4244bd78c3a 0x37c153817d17b3))) (q (q (w 0x178a5edc8590616 0x16fa5eec5e104ce 0x120c4244bdf8b4a 0x2f8e2d285bc97c3) (w 0x3a527c22d149d 0x2f9e0748be581de 0x69a5f4c49109b1 0x5f41534beb809a)) (q (w 0xbcc12c897497db 0x2fbe2d28bdc85e7 0x10ea5f8c1f1158d 0x124425944398872) (w 0x19e627486788877 0x16e2179c2f314b1 0x93c1b44bf386f6 0x13ac1c784b297eb)))) (q (q (q (w 0x2fe629286b497ef 0x4625fdc4790ca5 0xd62097c12b025e 0x166a5fec2e715ba) (w 0x30062728bff88f2 0x19ba601c4ff0945 0xbc25a4c058b4a 0x61c14a4c078966)) (q (w 0x302e2a58bba9813 0x4e2606c6370d9d 0x164a607c6cf045e 0x12ea608c47909ca) (w 0x1662609c0d90722 0xeec2f04c1588fa 0x30661358660982f 0x18d460dc5630d9d))) (q (q (w 0x307e06888e2983b 0x8040bb4c2184d6 0x309617e86b49847 0x12da613c2fd0d61) (w 0x159c3674c29871e 0x18d42ba86ce9857 0x30be29986b2985b 0x2e0a618c2611569)) (q (w 0x139430a8b839702 0x2e32619cbfb08f2 0xc4c1a84c358d1a 0x135c22184d8986f) (w 0x30ee27184d69873 0x12da61ec31306a5 0xd5a61fc4b50836 0x5742cc4c418482)))))) (q (q (q (q (q (w 0x31160aa859a9887 0x135a529c0f114a5 0x136a623c4d5009e 0x13721e3c0f1078e) (w 0x139c3394c4981e2 0x313623a859c9897 0xc22627c1510b2d 0x18541cf4c518c5e)) (q (w 0x61c4864c538c1e 0x31562a58b54921b 0x315e24884e11131 0xfe262cc2ef0505) (w 0x4f42c04c5b88ce 0x317e228857c98bb 0x2272630c665188d 0x9ac62c489d8ac2))) (q (q (w 0x318e23c859898b3 0x12d2632c2610ca5 0x183c5a94c67892a 0x31a6110864e96a7) (w 0x1702635c4951851 0x15942ca4c6d8b4a 0x23462ab88d098df 0x31c62ac86930a29)) (q (w 0x31ce21f84410d9d 0x1ab263acc47001d 0x10642598c778cca 0xefc2f34c79882a) (w 0x31f613589e498f7 0x31fe29581510b29 0x3112640c3130525 0x125c6234c458ace)))) (q (q (q (w 0x321617282809907 0x321e23b80830159 0x192a644c4670ca1 0xfba645c6530882) (w 0x32361dc8467071e 0x192a647c1610b89 0xeec1fb4c918c72 0x32560a183529927)) (q (w 0x10ea64bc3cf09a9 0x125c4b8443b871e 0x326624b84d692e3 0x16f264dc6690b79) (w 0x19a4611c5c11846 0x327e30985c4993b 0x21ba650c5250965 0x66c1524ca38a4a))) (q (q (w 0x329e20a864c994b 0x2c62654c6231375 0x7fc0bb4b198ac6 0x32b61a182a89957) (w 0x174c0be86231142 0xb941a948a18bae 0x100c2358966995f 0x32c6433829492cf)) (q (w 0x136c26b83cb1709 0xc34058891a970b 0x32ce1488ba7052a 0x192a452c2471149) (w 0x1ad449786330496 0x111402383d2996b 0x179a65bc3ef07f2 0xc643804cb98c5e))))) (q (q (q (q (w 0x13b43394cbb862e 0x32fe0188176997b 0x16fc660c5bd03fa 0x183c45686ad0cc6) (w 0x33162d287969987 0x2cfe0f1892f167d 0x331e06580d30dc9 0x234628c849711a1)) (q (w 0x26ea664c2cd0211 0xb1c0f14ccb8676 0x333635886ad040a 0xa0a667c0bb04f1) (w 0x125c5d847938f26 0x334617686a29763 0x334e33182fd0d5d 0x1c540718ab302d9))) (q (q (w 0x335639587270dc2 0xbb414081f10d4d 0xa5401f84c899af 0x10a41da4cd981c6) (w 0xc4c2a588de99b7 0x17761bd85dc99bb 0x198266fc54b109d 0xc2c1a94ce18906)) (q (w 0x286e0d08a1a99c7 0x2812672c6050b6d 0x22542634ce7877e 0x2c162d28b04912b) (w 0x30a2674c6151135 0x2a9a675c49109c2 0x18bc4dd4ced8616 0x2c0e2d28b0299df)))) (q (q (q (w 0x1b3a678c41107b5 0x1372679c6230a86 0x33de3688cf58cca 0x1afa67cc66509ad) (w 0x227a67dc67f0a96 0x182c3504cfd8a96 0x2d5e0cb8b5699ff 0x15f2680c62f1305)) (q (w 0x11141e64d0387ae 0x12e2683c5e31a0b 0x341c3cb4d09871e 0x342e16b8ab49a0f) (w 0xdb2644c6351911 0x9d41504d0d82b2 0x344627886729a1f 0x1ac2463c2d7118d))) (q (q (w 0x12b45f14d138a5a 0x345e33284b89a2b 0x280268cc5330d61 0x10fc2ce4a018492) (w 0x347634286609a37 0x347e23c84eb0b39 0x160a690c2751465 0x11043204d2388a2)) (q (w 0xe72692c64b0ca6 0x18bc6654d278062 0x11d43294d298c2e 0x137c5304d2b8c2a) (w 0xbf44604d2d8922 0x34c631783ce9a5f 0x2fc08086990cdd 0x124461d40bf85a6))))))) (q (q (q (q (q (q (w 0x2276272889c8d33 0x1e5221dc4e10875 0x17ac52b479589d6 0x30ee2f58a5094af) (w 0x31e2699c5eb160d 0x13846464c79882e 0x1dae28e876a991b 0x2ba23c5c4eb0f15)) (q (w 0x17bc54d4d358bd6 0x17cc2fc88389537 0x1e7c2f587a09a6f 0x34e60b388aa8f3f) (w 0x2f4a499c5a11265 0x245c3d54bd39472 0x34ee2f58932922f 0xaf40588ae51235))) (q (q (w 0x6ec1428281041e 0x61c135892d052a 0x6ec0f482809a7b 0x34f60c3826b1a7a) (w 0x9ac69e80130509 0x61c2f78d3d837a 0x35060b38d3f8b42 0xa123c4c7890c59)) (q (w 0x120c4914d4382d6 0x351e15786749a8b 0x352630b825d0ca5 0x2f726a5c52d0f81) (w 0x107435a4d4d8c62 0x354620d8d269a9f 0x11e427b4d538b7e 0xa426aac5970b32)))) (q (q (q (w 0x175215fc2bd057e 0x84410789999332 0x35661d485d29aaf 0x12045454d5b8b42) (w 0x357e26283db1abb 0x10226b0c68d0cdd 0x359628c8d638a52 0x359e23c84eb0b25)) (q (w 0x13ac293815d0b39 0x17e43f14d6988f2 0x1ca43b685549ad7 0x35b61f284b48edb) (w 0x12826b7c49709b9 0x9cc14a4d7197aa 0x26342504d7381c2 0x35de2a588589aeb))) (q (q (w 0x165a6bcc63d0da1 0x157c26e4d1b9a36 0x11d429585989af7 0x35fe26f8ca09afb) (w 0x39a247c4ff091d 0x13fe14982910076 0x3606021804709b5 0x1afa505c3bf1415)) (q (w 0xed26c1c6850a9e 0x15443804d858eaa 0x19a425c4d878a9e 0x1edc27187ae9b13) (w 0x1b8438f81909b17 0x363e1d685d69b1b 0x36463388d8b0f59 0x364e2d2819b0bc5))))) (q (q (q (q (w 0x19326cac6410c99 0x1ba26cbc20103ee 0x1b8438b4d998da6 0x1c740c74d9b82da) (w 0x1544362418f8e4e 0x367e2d08bf29b3b 0x368630a84710c91 0xd4c1ac830d1655)) (q (w 0x114c1d283da9b47 0x62c18c892c9b4b 0x126407684d69b4f 0x36ae30786529b53) (w 0x49e08f81270241 0x14e26a7c41b1a9d 0x36b635786b50d1e 0x1e9a6d7c1670509))) (q (q (w 0x1ea415688931a72 0x22cc4dd4db18f6e 0x744038800e9167 0x8c0e542d185a2) (w 0x199c3564db383a2 0x81c10281209b6b 0xa0c00c8d9a9b6f 0x10f46984d9b8502)) (q (w 0x8140fd836c9a63 0x15441d284c483f7 0xeac663875e9b73 0x76c1924dbb8752) (w 0x36f60b48280864b 0x36fe2a485450eb5 0xa9c4f981951281 0x370e06889ce9b83)))) (q (q (q (w 0x24626e2c33b0da1 0x19744a54dc786ea 0x59c36e494b850a 0x372e2a5884c9b93) (w 0xed26e6c0470799 0x31226e7c75b0e9e 0x17341484c498796 0x374e0c382909ba3)) (q (w 0x374a6eac187037d 0x61c49f4dd384d6 0xa845f582a29baf 0x37660ab813897d7) (w 0x2c926c2c6e51b09 0xe8c36a4ddb8e5a 0x37762f486d58552 0x16f2017c02f0739))) (q (q (w 0x19826efc5bf197e 0x3842634de18916 0x37964d882909bc7 0x379e27384f10799) (w 0x301a6bfc4911afd 0x350a6f4c5250922 0x130c14b4deb81a6 0x7b40fa85b69bdb)) (q (w 0x37c617283509bdf 0x375a6f9c8551091 0x9bc54a4dd78bde 0x5941404df584da) (w 0x2b644794df785ca 0xb9c38048f3830e 0x37e61bd893295b3 0x702451c6d71145)))))) (q (q (q (q (q (w 0x37c1544dfb82ca 0x2f661d48bd89bfb 0x28ba031cd9900c5 0x2f62517c3b101c6) (w 0x1c543934d99830e 0x380606586d89bff 0xc4c4798ded1bc9 0x1441e748f3830e)) (q (w 0x380e0b082809bdb 0x1c7a702c67f0d41 0x59c1404e078dc2 0x212432d8d589c13) (w 0x38362a5857c9c17 0xf3a707c4830941 0xdec2524e118096 0x385601681769c27))) (q (q (w 0x1afa70bc26d0501 0x1b8270cc54d0c4a 0xdec59e4e1b9a66 0x12242a784c49c3b) (w 0x1b845954e1f8752 0x1d863b084629c43 0x125413b80e90185 0x6241d88a568187)) (q (w 0x258e27289629c47 0x389639381850db5 0x389e34182df0d41 0x2322714c5b30501) (w 0x1c8c38d4e2b86e6 0x31425a4e2d8322 0xc54187872a9c5f 0x38ce2418d749c63)))) (q (q (q (w 0xd440e081631c61 0x309271ac24100c2 0x3644eb4e378a5a 0x38e632a85d493af) (w 0x28ba71dc0e30db5 0x86c2ea4a2f831a 0x6246c74e3d8426 0x24b40d682809b1f)) (q (w 0x13fa71fc26b06a2 0x941ce4a9f953e 0x59c1bd894a9c83 0x59c2d08d3c9297) (w 0x248c1bd888a9a7b 0x31060a28c409117 0x390e60f865f1289 0x3916185817d1259))) (q (q (w 0x2b5a723c0d30db5 0x740e04e498ace 0xd5c08783509c97 0x393e1d884c89c9b) (w 0x1d2c20083871679 0x394e1c084a09ca3 0x131472ac431170d 0x23c1e94e578aa2)) (q (w 0x39661f980ab088e 0xfd41f9847909e9 0x397666d84c49cb7 0x18bc2b383430d9d) (w 0x39861a18cee9cbf 0x1a82731c9350b09 0x15942044e658c12 0x70410681929ccf))))) (q (q (q (q (w 0x14ac2044e69837a 0x29aa736c51b1cd7 0xfc0de4e6f8616 0x5742968d549ce3) (w 0x1dfc3418cfe9ce7 0x5c1ec8bd499ff 0x39de132836c9ceb 0x59c73cc2e30511)) (q (w 0x1cde39b82f09cf7 0x2c7e58f82f914d9 0x154433f8e330801 0x11942044e7d8a9e) (w 0x165c30d868f09ee 0x38dc17e86b10b32 0xdb227bc15d0a5a 0x5a41444e7f85fa))) (q (q (w 0x26041544e8185c2 0x1e32741c36d1172 0x39923a9c3b50ea6 0x11e41f7478d85ce) (w 0x2dae5b585e69ccb 0x3a161be83a51231 0x1792725c0171c95 0x2c541514e878346)) (q (w 0x281c1514b158cfa 0xa3c0098b109d13 0x4c00c81c09623 0x3a3601e86d89d17) (w 0x1c9a747c3750801 0x34c7004e91846e 0x3a4e01e8e018946 0x3a564278483098a)))) (q (q (q (w 0x347274bc1eb0381 0xdec1ba8e851b76 0x18aa74cc0cb0906 0x1b1c0c38e9b8862) (w 0xc5c13886870522 0x2bf474146c783b2 0x3a0e194836a95fb 0x39a61ec83a91cd1)) (q (w 0x704050c0a100c5 0x7ce0f481f31d3b 0x1c9c04681630502 0x36146e98319062e) (w 0x3a641c383fb081a 0x1b6c3788cc70e96 0x3a7e13580cb01a6 0x59c135816310b5))) (q (q (w 0xbb418c87269d43 0x23c0294ea3909a 0x3a9600d84a080a7 0x3a9e34382bd0d85) (w 0xa3c17881e90375 0x5fc74d4ea98626 0x3aa46e9892d0d8a 0x1b1c75082811d46)) (q (w 0x331c36d878f0e6a 0x9ac070887101a6 0x131401e89451d2a 0x29a2363c84f0906) (w 0x11d42044e9b8c5e 0x1b62756c46b1d57 0x1d5c2d14eaf82ca 0x8f611e8e909d63))))))))) (q (q (q (q (q (q (q (q (w 0x3a46417852d0f95 0x1ffa759c60f0b89 0x18c0de4d4b9a96 0x1b6c393823d041a) (w 0x385e16f8e1680c7 0x117c04ec09d0489 0x28605081be848b 0x3ad654a80630375)) (q (w 0x7a433085cf0375 0x3ad417682f10d16 0x1b6275bc6db0e6a 0x131401e8eb98162) (w 0x3a9442784831d77 0x3af60db809c9d4b 0x6ec75fc17f0e4d 0x5fc10a821c9d83))) (q (q (w 0x1a2466a8b2b0622 0x128433083751d0a 0xea431488711b76 0x1e3c3708483074a) (w 0x58c0b3826b0dca 0x3b160c38cb29d87 0x1a2a763c3fb1ae1 0x5fc0dd4ec98582)) (q (w 0x34c0b288aa9d97 0x3840718ec31d9b 0xb645958ec09d87 0x3b06135828105c2) (w 0x3b3437086db1d86 0x24b2761c0e101c6 0x83c0df4ecf835e 0x1a2466a817f125a)))) (q (q (q (w 0x12841ec83750802 0xe94135848302c6 0x7a41ec81c08d13 0xa0416082f10942) (w 0x34413584830d12 0x1a0474784a087b3 0x9ac6dd866107b2 0x248c1d287350906)) (q (w 0x1b6c37284831d86 0x38407188711d9a 0x91603d824487b3 0x3af2344c2190119) (w 0x103420980a11aae 0x3b140a584a117aa 0x1cc4386826b02c6 0x36146e98689030e))) (q (q (w 0x1bc424180d11d8e 0xafc03146898db6 0x6ec1408e8f83d2 0x3b1c6c281870d12) (w 0x272344c48304d6 0xafc04ece9d0366 0x7cc03d82f103b2 0x336c0a583810866)) (q (w 0xa0476084a11b0a 0x9ac34481671a7e 0x1b943aa86e10906 0x1cd4398870d0dda) (w 0x1c9a344c0d10db6 0x19841a882c30622 0x3b140a485a30482 0x3b0417281631b46))))) (q (q (q (q (w 0x28239ac70d04d6 0x198403d86831d7e 0x336c2d183fb0866 0x1b943aa86e11b0a) (w 0x1a9a050c6db0dda 0x35c42508da38822 0x3af6241827f1ae3 0xbb40318eb50141)) (q (w 0x52c75e828105be 0x1b84241826b0e6a 0x28606886db0e1a 0x52c21980631d39) (w 0x361466d807b05be 0x214c1408ec119ae 0x1a2405081671a7e 0x1c3443880d107b2))) (q (q (w 0x1b6c37087550dda 0x3841358ecd0dca 0x213c24184c501c6 0x1282031c6c71d2a) (w 0x28624184c51a06 0x14841ecc5750811 0x2dcc07f811b026a 0x1f2c40082fd06da)) (q (w 0x10342be4433907a 0x128405880d317aa 0x120c262803d0946 0x28603180a1109e) (w 0x1b8436d8ec10db1 0x213c24184c5007a 0x1bb6004808a8d13 0x8f239ac33719dd)))) (q (q (q (w 0x1ed2681c1bb057e 0x14844f14ebd9972 0x3af43e88d2f0812 0x211c65c88409d7b) (w 0x1ea4681817d1d7a 0x109c2bf813d028e 0xa046c28cdb05ae 0x1b1c746826b1a7e)) (q (w 0x1d5406283a3128a 0x1a2436d870d198e 0xf425180d30196 0x248c0b384c5109e) (w 0x1a26050848300c6 0x3ad420082df1651 0x15f4304842919b6 0x1a244298a8f1246))) (q (q (w 0x34c66380cb0eaa 0x213c262803d0946 0x284031848302ce 0x28656b87ee80c7) (w 0x22b416b895f14ed 0xeac74246898c1e 0xb1c45846c786ea 0x3acc0fe8a6d1226)) (q (w 0x150c4afc68d1476 0xe47384a7786e6 0x150c56b87a69a07 0x39c601a81bc9a7f) (w 0x3a160318d3f0f71 0x340c264803b1ce1 0x39c674287ba9a07 0xf8413f8e3508c5)))))) (q (q (q (q (q (w 0x1d8c363805b1a06 0x1d5c3948921198e 0x32c06984830802 0xd4c12081489c6b) (w 0x58c13f8e3106a2 0x14b40a88c629d0b 0xdd43d887a30f56 0x38d60688e3518c7)) (q (w 0x128275ec1511aa9 0x154425185431c6a 0x39c4031854b0a9e 0x100271ac7b90906) (w 0x32c3728ebf9ca6 0x59c4388d0301a6 0x39c42a785511c6a 0x128271ac0630906))) (q (q (w 0x150c24180a114ee 0x309253bc7bb0f72 0x1ffc3e48ec38c1e 0x13dc3d94ed1905e) (w 0x13de76887a90f46 0x16946698ae50f99 0x340c0b085c30b3e 0x24843638cc70992)) (q (w 0x3a446a5860f0802 0x120c25e849d09ee 0xdcc06580d301a2 0x34424184a118c6) (w 0x153c2a884a30f72 0x150c2418a770a96 0x153c2a88ebe89ef 0x340c2518cc71ce2)))) (q (q (q (w 0x19c471a84f702ce 0x32aa27bc0630906 0xcc454b40298052 0x318e56b87e494ef) (w 0x32ae0b182eb0511 0x3ad26a5c26f0dc9 0x3b3c1f04e3584da 0x10bc2158ec7061a)) (q (w 0x14043b885550d16 0x3b143af86611d0a 0x331c0688ec102c6 0x1b4c38486db0dc2) (w 0x9ac66c88710196 0x3612738cecd0906 0x18b2742c295030e 0x61c6e985d90436))) (q (q (w 0x19846dd85a31d9f 0xffc1fe85011ca2 0x39463c7848304d6 0x1d7c33082c30d15) (w 0x3b46135892d0bb2 0x1d7c1408ec90cc1 0xf847688187035e 0x10bc21584351d8e)) (q (w 0x39443b8826b0aaa 0x120c06586e1198e 0xc5c34382c49d8f 0x9ac0b1827f10b6) (w 0x374c35e85d8858b 0x2340f9485b830e 0x198416082f103aa 0xb14140885b0ebe))))) (q (q (q (q (w 0x3ec2008375081a 0x3b1c74f854f0aa2 0x344241826b0296 0x1b4c3998709198e) (w 0x1b5c37780070e0a 0x21c473884a10196 0x9ac66c8ecd00c6 0xd4207dc4f70906)) (q (w 0x1324768828f035a 0x9fc76283b50c52 0x1d543708ec102c6 0xdd42a2854b0f1e) (w 0x36fc66385490942 0x3b3443880cb0db6 0xb16241826b19b2 0x2002178c4c31d09))) (q (q (w 0xcdc21944c39d66 0x130c759883d153a 0x18bc365443381be 0x201442083370987) (w 0x6b404f8433108e 0xa044968161035e 0x76416082c3011a 0x1d7c330867d0d16)) (q (w 0xbc42648ecf04d6 0xdd42068413058a 0x36fc20584a106e6 0x3ec2a4854b0a8a) (w 0x1b5c36d878f0dde 0x31406880cb198e 0x3364766806310e2 0x3ee27b848304d6)))) (q (q (q (w 0x1ec74e81b30489 0x1cbc375845f03e6 0x59c0bf808d0da6 0xdec1c086d70dde) (w 0x6be36987090296 0x6ce0b38e8f127d 0xdec0d98767035d 0x7cc03d809c835f)) (q (w 0x5fc0d7842b086e 0xdec1c0814b0366 0x1bac66380d102ce 0x32c369872f0e12) (w 0x36fa03dc4830942 0x1b6c760807b1ca6 0x22ac14080cb0dc2 0x3b3466c80fb02ce))) (q (q (w 0x18c24184f704d6 0x1b6473484c880f7 0x1964352841117aa 0x340c36b871b04f6) (w 0x32c069848304fa 0x27643884830942 0x1a9c07dc4110c15 0x1e141728cd70297)) (q (w 0x36ec2808660835f 0x34c36c84c90d8e 0x178a0d9c4830196 0x1b320ecc5a50c5e) (w 0x3adc6c241f38662 0x35c4264827f05be 0xe1c1fd83fd0db2 0x1d2c73e81af0366))))))) (q (q (q (q (q (q (w 0x32c0698945198e 0x2764388483013a 0x1e0c0d9c60b0d4d 0xd41f083870e92) (w 0x1db4217842b0992 0x340c13f816301a6 0x23b45948da30906 0x120c04e8d0304fe)) (q (w 0x916031807b10e2 0x151435384111641 0x58c13f82450a92 0x1ec438809d1a06) (w 0x132204ec48300c6 0x100437f842f01ca 0x34c2418cc7000e 0x16c1ef40078196))) (q (q (w 0x27425040e58756 0x182471a409d8906 0x36142d08d350cc2 0x248c1ff85010992) (w 0x34c06580070db2 0x59c56f8d0310e2 0x1ec0318483013a 0x2760c385d8800f)) (q (w 0x3b3406586e11ca1 0x33644388cc71cfa 0x1caa122c48304d6 0x9fc16f823d1d96) (w 0x161466b86a7028e 0x10042aa840d0822 0x6ca11ec77104d6 0xfec135828102c6)))) (q (q (q (w 0x24b410781ba8367 0x9fc176872b02fe 0x1d7c33086830366 0x8f42178435013a) (w 0x1c2425081af048a 0x1b8436d87851cfa 0x21c40658cc70da6 0x3b3403d894500c6)) (q (w 0x1c241826b19b2 0x24fc107892c80c7 0xbb4370872b02fe 0x22ac14080cb05be) (w 0x3b3466c806302ce 0x120c03d800704d6 0x18e6aa87b0800f 0x16f203dc8850f75))) (q (q (w 0x183c0d7cbc50cc6 0x244a11ec7b30367 0x38455142458c7a 0x197448286ce84fb) (w 0x61c04e85d70c46 0xb0e5c68a788583 0x1ee2162c1d90f69 0x1a0c55e42f192f6)) (q (w 0x10de0ab87b08867 0x3a6a22fc3110e55 0x84c53544f78746 0x32ec3b64501842e) (w 0x9443198ad48aab 0x1c3d246298342 0x1a961358cd88d17 0x18dc50846eb998e))))) (q (q (q (q (w 0xcdc13086cf156a 0x150c34580d10f46 0x1bbe24184a30f76 0x327a37fccd71b35) (w 0x1bbc3d4472f82e2 0xdac19388a48ddf 0x2294196474986e2 0xcb63a482f514ca)) (q (w 0xb523a4c3451819 0x37040f182750246 0x1bae24186ea8ebf 0x19643b3ce030b89) (w 0x1a9a3b6c6a30c0a 0x1964140492385ca 0x133626687b8953b 0xa046cd81e706a1))) (q (q (w 0xb64170872a9547 0x248c1728e28957b 0x128456fc4cd0cb2 0x1d9a606c4830dde) (w 0x196449182e50c0a 0x12841b984cd0f66 0x1bbe60684830dde 0x1a8a3b3c7850c15)) (q (w 0x30362d98a9d953a 0x3332377c6ef0f71 0x2a5c31e863b1ac6 0x132264fc68d1226) (w 0xd146074d558756 0xe044af87b2981f 0x15242a286eb0802 0x1e9c25083730a86)))) (q (q (q (w 0x1e8a6b1c4830946 0x127475e4dbb81a2 0x14b42a18671097a 0x1eec6b187b11b76) (w 0x358e37784830946 0x1b3a6bcc3451af1 0x38c6aa4dbf8c46 0x235646a86b49aab)) (q (w 0x18d449786171182 0xd061a087c90676 0x150c3778ad71ac5 0x54403146ef8f76) (w 0x5446dd40638f62 0x370649788809ac7 0x380e125825703c5 0x3fc0f14e29839a))) (q (q (w 0x48408d80811c6b 0x1c440b64e51925e 0xcfc19c81e29cd3 0x91c129875e9ce3) (w 0x1eaa3afc33106d2 0x15f422883d707de 0x127433884bd09ea 0x12841b983a30af2)) (q (w 0x1bbc24184c50906 0x13d630b886e87af 0x24ba1ecc56d07b1 0x20c05681210492) (w 0x3914677424988e6 0xe8472c44739972 0x7f435a4e4580de 0x3a164b0833a9cb3)))))) (q (q (q (q (q (w 0x140a1aacae706a9 0xf5c3d84ae78d02 0x36f61708dbc9d1f 0x3a766cd82d90e55) (w 0x284407f88a506d9 0x3ade6dd84a29d3f 0x159c09a8c0f1d3e 0x213c06f8437066e)) (q (w 0xf5c37784830f52 0xe1a1ebc68b1d1e 0x2b7c49186c70822 0x2ca434d84830942) (w 0x15644a846c785ca 0x1bbc74a49518ac6 0x331c3a586c695bf 0x120c262803d01a6))) (q (q (w 0xf5c4278adf01c2 0x303c6e046c78dde 0x37c36387b90a5a 0x307c3d181510ace) (w 0xf5c4278e8f04d6 0x120c25186ef15be 0x52604f814887af 0x1b1e31782570c95)) (q (w 0x1e5a1ebc3d70f75 0x78a377cca50cd6 0x2b7e105892f146e 0x9f4747c2130321) (w 0x19ac1504e959ae6 0x98465b8a449d3f 0x3af60ab832c996f 0x642760c9930bc5)))) (q (q (q (w 0x1c845924ec5842e 0xdf46e347218322 0x174410b872086fb 0xc4c3628de50862) (w 0x120c262803d000e 0x3a390c3d7109e 0x79c1ac4b2581d2 0x3b1e10d862a9b8f)) (q (w 0x18e24e80631b75 0x29aa764c1f10501 0x11ac2cc4ecb9c62 0x39c44c281e29d9f) (w 0x3b4e13089749da3 0x254a76ac1510f81 0x1ec43d187a902a2 0x19fc34d854b099a))) (q (q (w 0x3b5e24183d7128a 0x3b5c15584cd0f51 0x13361eb869b0cfe 0x21c46dd852d00c5) (w 0x1ec42a18671097a 0x13343dc83d70a96 0x1ee2031c68b0f4e 0x18c752423d847a)) (q (w 0x1902031c4830946 0x5241ab44cd88ce 0x526189894f042a 0x1a2e55182e11d39) (w 0x3a964968ec50d89 0x39ce24e8e731b75 0x9ac18981490d15 0x1ea473987b88293))))) (q (q (q (q (w 0x104c20681490f62 0xdf420080650702 0x152c2a785511cfa 0x1c33884bd0a86) (w 0x1bac06884a107ae 0x1ba436d870d0dc2 0x32c35280d30da6 0x1e03184830946)) (q (w 0x213447683171d45 0x49c21184088293 0x38dc17e85650ab6 0x36ec3dc8e730a5a) (w 0x104e06287b10f52 0xe1c20085a11a39 0x15f4214840d19b6 0x1c8474c81490826))) (q (q (w 0x1d2c3aa80071106 0x32c06986eb0db6 0x19c425e84a10946 0xf5c24186a504d6) (w 0xc5c393400780c6 0x5265b9836c80c7 0x351c1ebc0070f6d 0x1a2e6e681d08827)) (q (w 0x178a375c171135d 0x5144cb470d8c66 0x220e2b28ece8e43 0x10224cbc6390c9d) (w 0x103c1ed4d1d8ada 0x39f630e81e29ce7 0x178a74cc5431091 0x78a751c6c10c46)))) (q (q (q (w 0xcdc3664ec58416 0x3b66116892e9daf 0x16fc20a81730739 0x3b6e35686630b7a) (w 0x29e2627c52d189d 0x15442624b6196c2 0xe342e24edd875e 0xcf47014edf8c22)) (q (w 0xbe431b89829dc3 0x16946284ee39422 0x1c342cf85b49dcb 0x3b9e17b892f1326) (w 0x1a2a640c26b1901 0x9d442f84451c06 0x1a2e0cd8ca50dde 0x1712377c6230bcd))) (q (q (w 0x24621c9c1730726 0x7454949198756 0xa042d98922994b 0x3ba613582e51346) (w 0x120c26483b10dfd 0x1bfe07186fe9dd7 0x6a2774cee90f4d 0x152c4244eed843e)) (q (w 0x2a6616b8a989ddf 0xe72778c2131575 0xcf44c24ef388ea 0x3bd62228dcc930b) (w 0xaa272ece5d0af9 0x23d43d44ef7867e 0x16742ad8e6a9df3 0x13c44544e6b8b36)))))))) (q (q (q (q (q (q (q (w 0x3bee77c87ba9153 0x31408d82030231 0x1a4c08084a50586 0x1ecc204837b0a36) (w 0x80e2b38d7d12ce 0x28f426484f70f69 0x240128ba48587 0x5c4309839d0d8e)) (q (w 0x261453c8e030e5e 0x37c16144f7981e 0x12741ea820309ee 0x351c4a287a31afa) (w 0x80e2b383d70906 0x80c3d5887f17fd 0x3bec2b38579000e 0x25140a887a28407))) (q (q (w 0xfca101c2030906 0x1ee2161c0550746 0x40408c42038406 0x32c1358eea89ef) (w 0x1ed437f82e5139e 0x1e9c13589cf0196 0x1bfe77482e50356 0x31543d98ee50f75)) (q (w 0x3ba437f87b10f4e 0x1ea4209820307ae 0x9ac67042038f72 0x27944ba87a28827) (w 0xac46a387a704d6 0x1ee41eb820304c2 0x1bfe0c6891a8407 0x2aa377c3a30ddd)))) (q (q (q (w 0xb840b64ba58126 0x3a925ffc283050a 0x6ac24184011dba 0x303e70783811196) (w 0x17a2670cdff02d9 0x185c0f14dff879a 0x303a76ec6b51d4b 0x1b8438f8cc70626)) (q (w 0x922607c0cb01a6 0x36841ec42498a6a 0x3b963468a430c5e 0x370222fc30d08bd) (w 0x198c4d44dc18a5a 0x91c45c4ee9978a 0x2f1433e889e9dd7 0x24bc7018c909df7))) (q (q (w 0x380c64542f785ee 0xbde30782f716a6 0x19ac13a870d03c5 0x3ab2645ce710552) (w 0x218e5e288630d1e 0x6be30d838d035d 0x1cda75ec2ab1d79 0x1a343af473783da)) (q (w 0xf823afc2ab065a 0x24bc5a74efd88ba 0x1e9a5abcb571dff 0x1bb2780cd471902) (w 0x1ac404c811905fe 0x3054204868f0202 0x1e8c29681511106 0x331c200840b0f62))))) (q (q (q (q (w 0x31478080df01c6 0x153c2a8854301a2 0x152c1018d470f4e 0x1a3c68946ed87ae) (w 0x18543d984091dce 0x32d43028db70c1e 0x2f843da4ee78a5a 0x14b444180c51dce)) (q (w 0x1bb43d187b102a2 0x8f25f0c0d10406 0x1a6c5f0837306f6 0x1ec406887a30a5a) (w 0x22a43d54be18406 0x1e8c296815117c2 0x3441eb82030f62 0xbdc4988efa9153))) (q (q (w 0x38c6078be18f66 0x1e8c6a387a719be 0x1bb406883d70406 0x14b477f46ed9152) (w 0x303e6a387a69153 0x21c2773c4f30ce5 0x24bc3584efb8dda 0x91428c8ccc9dff)) (q (w 0x9163468a97193e 0x102264fc87f0ce5 0x3bec3dd4f018a6a 0x3c0e2ba8a789df7) (w 0x1ac435789310c2e 0x3c163468b8d125e 0x1abc498861d1e05 0x3c0e346892f0d62)))) (q (q (q (w 0x15d42048931035d 0x3c0c1a28a970ada 0x3bec78287a2835f 0x80e1018483128a) (w 0x3b4c77dc4831d6d 0x19c40d588930f52 0x2d365a68bdc9da7 0x3a82781c0090739)) (q (w 0x38c7274ea182ca 0x216e42d84c49c9f 0x2d3a783c2211171 0xe8c6c284271262) (w 0x27e42044d858f6a 0x1ac46978b4f0a26 0x1312289c2fd0236 0x2d3e07182fd1b0a))) (q (q (w 0x19cc43f854b0906 0x36ec06580d30ce2 0x21fc2a58871109e 0x3b9a6c2c6710ce6) (w 0xf5425e849d0af2 0x260431f85e29e13 0x1a4421181e30812 0x36dc09086630d1e)) (q (w 0x57471b852d1a26 0x36ec17e8f090f62 0x36166c287b5018a 0x3c26221843d0b31) (w 0x36162418d850945 0xa02785c6631475 0x374c18b8ea11d52 0x1a6c2a584c704d6)))))) (q (q (q (q (q (w 0x34c369873301a2 0x327c06584831c9e 0x1cce24184a30ce2 0x361439983a910b5) (w 0x19c424186751126 0xab433a47338f52 0x291a754c7a71b0b 0x1ccc7544a4788ba)) (q (w 0x2d3c42747338f52 0x1ed431d89130a86 0x24c406580d30906 0x1e9c6dd82fd1102) (w 0x59c2db484f855a 0x6bc3d94b4f8b42 0x2d3c4274f0d8f56 0x3c3417e889b0c0a))) (q (q (w 0x3b9a427c6751b76 0x344c4278f0f87aa 0x12f424e8dbb05fa 0x28ea427c68d0f4a) (w 0x36c414187b305ae 0xab43d3826b0d1a 0x213c689c6750ce2 0x1cce3998ed30f76)) (q (w 0x1a343658449152d 0x1cce39987a8909f 0x2bea5bfcd0516fd 0x96c3294d0594ca) (w 0x16fc2948d269b63 0x16943078cc317c6 0x3c4616b82889da7 0x1dbe14488c70edd)))) (q (q (q (w 0x27e4789c6310bcd 0xfca4fcc5131262 0x119c00480450742 0x14d41338981034a) (w 0x15e428989f91262 0x19d415882ad0ce6 0x16a42ff426785fa 0xf5433887b504ce)) (q (w 0x53c2bc867309e6 0xfac32942678efa 0x2d4c66985bd16e6 0x99c2f787b30c1e) (w 0xbf466f80e3198e 0x19cc27980c51b76 0x1e942bc84bd093a 0x19d415687a70562))) (q (q (w 0x99e39984830946 0x24c43da8a5b1911 0xbf478688810bde 0x1e943dd8d131b76) (w 0x13cc13383d50e66 0x127433a86730562 0x99e3d48579097a 0x28021d0ca3303c5)) (q (w 0x3b4c3d9451380e6 0x224c3da83d50bf6 0x1274338887f0f62 0x99c33a82b10ce6) (w 0x17d444945ff8e66 0x19cc33885ff10fe 0x1ea439982670cea 0x17fe318865084cf))))) (q (q (q (q (w 0x353a399ca3316e5 0xc465f839d05f6 0x169430785bd0b7e 0xf5e13383d69303) (w 0x1eda4fcc0e3098d 0x353c1ce426784ce 0x28ce31884089403 0x334e51d864b0d1e)) (q (w 0xe3465f82fb04b6 0x169430785bf0b7a 0x32fe3d285f90f66 0x1b1430b86230c95) (w 0x53c1b6830b0652 0x152c4a287a305fa 0x29941b64d138906 0x237431983291da7))) (q (q (w 0x1ec421b8479148a 0xca2689c2611a26 0x344c65f4f0d85f6 0xf5c13387b50f56) (w 0x344c39a87ba9a27 0x331c3aa4d138f6a 0x397624184a31cba 0xe3420484670ca5)) (q (w 0x3c562de868f16e6 0x3c5e3ed85f9105d 0x3c5278cc8a503a1 0x183c51d8b530cc6) (w 0x35ae6b5883c9e2b 0x178a78dc63d1375 0x17e43d94f1d8c7a 0x2f4c4c087dc9e3f)))) (q (q (q (w 0x5cc50085bc9e43 0x1ecc2d289a90c1e 0x17dc79087b5093a 0x280624e83d50bfa) (w 0x18cc325860f0f65 0x28043da826114ca 0xf542fe85f71e42 0x99c1eb849d1a26)) (q (w 0x1eac78a87b287af 0x99c00385eb1403 0x3444744d1387ae 0x344c17e8efa9e43) (w 0x28ec331893c9a27 0x17d46fc4efb8c1e 0x99c2f880069bf3 0x26e2133c3d71a26))) (q (q (w 0x28b21ebc0ff0d22 0xcac78d4d1384d2 0xe8278dca6505f6 0x36aa1d0c2a90342) (w 0xca40a44dab88f2 0x3bae775836c9e47 0x1c45585b11191 0x192c3198a648b63)) (q (w 0x2d4e5a98b729e4b 0x7f40fb8d4f19a5 0x16942df8ddf0b7a 0x17cc40088030c1e) (w 0x1ea2669c1ab0bf2 0xeec789426784ce 0x1b1e30b86c69e27 0x3c760f189931e39))))))) (q (q (q (q (q (q (w 0x17fa494c38d1251 0x185432945ff88ce 0x3ca61ec8a429e4f 0x2aaa795c2b30ce9) (w 0x18cc31881e31262 0x24c43318d4c9557 0x226a6a6c6b50d5e 0x34a679587bb1a52)) (q (w 0x3c4c14f829d0741 0x198c33586b11262 0x1e8c33a8aab17ba 0x34443d882671816) (w 0xe8430b8d4c8743 0x3cac3d88c0b0f46 0x1edc13383471a22 0x34a477288448743))) (q (q (w 0xe8613383470742 0x1a445ee863303c5 0x3b72422c6170cc6 0x1ac43318691165a) (w 0x34a619e81e29557 0x32e21d0c3a10f55 0x332c4b0829d07ce 0x179a6a6c62f19de)) (q (w 0x24bc31981a11292 0x35343dd8c0b0f46 0x19d43398f2b10fe 0x252613383470906) (w 0x353630b81f90c95 0xe861d089490f6d 0x179c64580ef0799 0x24bc0a881a11106)))) (q (q (q (w 0xe861d087aa9293 0x192a60bc631182d 0x34840f14edd843e 0x1a341a18c351dcb) (w 0x19ba796c89b0c2e 0x14142838a970532 0x1ac47968ce90a72 0x127433a87bb0d1a)) (q (w 0x2d3a14cc5790b4e 0xa6479545398bde 0xe8464f8267068e 0x51412e87988533) (w 0x1a4431c858103c6 0x181435786490ca6 0x16840b384670b6e 0x1ecc3d189310bde))) (q (q (w 0x99c605854b0f6a 0xaa41148914969f 0x2ba248ac1e31ce2 0x119c48a4ae98bde) (w 0x1a4466f840901be 0x185c30a86670d1e 0x13cc5a786b50d62 0x19cc25e849d0af2)) (q (w 0xa641d0867310fe 0x24561898dd28533 0x2d3e13383471e55 0x99c1a382991e55) (w 0x36ec78287ba8533 0x332a674c4830946 0x3cb649782ff0c6e 0x24c423386390c91))))) (q (q (q (q (w 0x59c57486050d5a 0x3cbe1338c0b0f46 0x1ba114c2291db9 0x5143cc847b04a2) (w 0x3a42c0800f027a 0x1aa411482a901de 0xbfc7388f2f0cce 0x1eac3da87a3125e)) (q (w 0x1ecc1338c0b0a96 0xa641d08ce9193e 0xf6456b4299969e 0x2d3e06882888743) (w 0x2fb60dd8e7117d9 0x194a14cc2990f6d 0x16fc1f58edd83ee 0x16945f183eb9bbe))) (q (q (w 0x16945f186731aa6 0xfae1f585bc9aa7 0x192451d8639125d 0x24c41f584670cc6) (w 0x183c4388dbb0f56 0xa6614c86731986 0x3cbe6ef8edd0b7d 0x3cc66ef81f70b7d)) (q (w 0x1aca14cc2990f6d 0x1bba290c68f0a42 0xa643d24f3382fa 0x28ce5198bdc8533) (w 0x28ca443c33d110d 0x2f343254a338cc6 0x3cd62968880979b 0x198c3488b2d03c5)))) (q (q (q (w 0x12f431989489e6f 0x252617f892f0a5a 0x35163d98d450531 0x16f42df8d4f1a4d) (w 0x3ce63078a3b0cc6 0x12f4773852d1d6d 0xf54661849d0906 0x3cf673881389e77)) (q (w 0xa6614c8f3b1a89 0x1eda6a2c68f0811 0x19f45a642998532 0x18f46654b4d8cc6) (w 0x3cfe4a287ca9e77 0x1d027a0c5650b25 0x1b8455e47419ce2 0x39f63488e7c9e87))) (q (q (w 0x1acc30e8e711dc9 0x186c29a86ac9dcb 0x1ab43318dde8a6b 0x64e70381929e8b) (w 0x24bc3588e7d0d69 0x39f616383009c0f 0x26ba77bc1a11ded 0x170a4d7c61d1cb2)) (q (w 0x14b47034e5983fa 0x18f631e8a1a9e8f 0x126a50dc1630501 0xb54060c0c10a22) (w 0x6fa288c2751276 0x8bc6ff4f4980b6 0x282a117c097012a 0x15a46b74a0b89ca)))))) (q (q (q (q (q (w 0x37a626f8de89adf 0x2b42499c5ef1265 0x17cc6ea4ad183d6 0xcb6155832c9bab) (w 0x8ba64fc671193d 0x36ac619422f844e 0x355e0c58d569867 0x2c7a58ac6671629)) (q (w 0x1474a4b1f866e 0x92603982489d2b 0x39d26adc5ed1ab5 0xbbc6e14e758072) (w 0x3b8e17e8ee29e97 0x1022772c92f1dc9 0x14642c94f4d871a 0x10f42f04f4f8ab6))) (q (q (w 0x1ad43488ea49ea3 0x3d4e4978ea58d62 0x194a7aac39d0b89 0x374a76dcedb0496) (w 0x28744324f578616 0x14b40a88c4f1a36 0x3d6633382a890cb 0x18d46448ee10d9d)) (q (w 0x3d6e3a48f529dc3 0x3b427aec6630d65 0x4d2525ce711496 0x50c3d14ed18202) (w 0x302e60587a29ebf 0xc262d2863b0611 0x1f0a7b0c1510b31 0x3443e64f6381a2)))) (q (q (q (w 0x144e23d85129ecb 0x39127b3c14506a5 0x11ec0a680730492 0x8cc7b387990493) (w 0x171c5d38abd186e 0x31424e84bd0c06 0x1bb41898dbb0356 0x331c3be826b0532)) (q (w 0x2c407180d30dc2 0x21c43d3826719be 0x1ec467482991a8e 0x127425e8f0f0f56) (w 0x36ec5f082988c07 0x1eec607854b10e2 0x99c4388dbb035e 0x180c77382990b52))) (q (q (w 0x6be3d8849d097a 0x180e6dd84f110c9 0x19a42c489a50811 0x19440a888830cc6) (w 0x19cc0cb86330e1a 0x3d4c65a86150496 0x36ec29685ed0f6a 0x99c10186030f56)) (q (w 0x1bb643881af0532 0x1ecc7a3860f1db5 0x6bc29686030dda 0x21c46dd8299093a) (w 0x1e443eb41af8f6e 0x1f742f587de8533 0x17cc41846039a6e 0x17cc3da46ed8fb6))))) (q (q (q (q (w 0x1e92432c7a50efb 0xd1c15c4be19e3e 0x337e0d7867104ce 0xe8c1108dfd1379) (w 0x68431985e70ca2 0xa642fb87dc9bfb 0x2f8400342998f22 0x17cc4214791835e)) (q (w 0xf472e4e458fc6 0x241c72ec483098e 0x1b1276dc4830a96 0x152c4838de51e66) (w 0x3d3e7a784089e1f 0xe727b3cc170811 0x156c2cb4f69882a 0x11946374f6b8a32))) (q (q (w 0x3db61898f0e98df 0x16942de83731c1d 0x3dc63c88f6f8c1e 0x2c401e840d17a9) (w 0x150c26384c50afa 0x128400d837312be 0x1bb472283d50946 0x1c2418f7117a6)) (q (w 0x3dce3c885a9035e 0x397600385c91cb9 0x24f47bac66b0545 0x17cc3e9493d8c1e) (w 0xc2c49e83130fe2 0x1e4466f8e5d0d8a 0x37c4838bd307aa 0x3dc4376854b098e)))) (q (q (q (w 0x120c1338f73000e 0x14a43b946ed835e 0x11e444286490a32 0x3dc43078bd31c8a) (w 0x1bb43c881af000e 0x16946608bde927b 0x4f416481369983 0xd640f184490616)) (q (w 0x88c320844d06a2 0x36ac324823303f2 0x183c6608bd308f2 0x24f477d82d70d6e) (w 0x99c24187910dda 0x3a376c1af000e 0x3c0435947918786 0x1b1c19d45218a42))) (q (q (w 0x257478e46c799de 0x185c53f493d9c06 0x30d419e8e0303c6 0x29fe37687bb19de) (w 0x1e5c06f83a31379 0x145261ac19b1916 0x17ac4214cdf820e 0xa2c7004e45907a)) (q (w 0x150c26384c5007a 0x922700c48315ae 0x514124c79f04c6 0x24b46c6820d06ae) (w 0x34c6de86e108be 0x9ac0628f650196 0x204441885b10d4a 0x12f42fb85eb0fe2)))))))))) (q (q (q (q (q (w 0x1bb40d58483093a 0x1e7e0d78267000e 0x7bc206809f0491 0xa040328bd503ce) (w 0x2af437484a1011a 0x1b8436986f11d3a 0x31406580d30db6 0x9ac4078871174e)) (q (w 0x3cfc2f8884b0d4a 0x1e7c41c882f0fde 0x120c24e84bd1c02 0x29fc72286ed0356) (w 0x1960d78267000e 0x1c046c5eb0f69 0x3d843e5409f835e 0x203c4f084791d22))) (q (q (w 0x159c04f88390be2 0x29fc03285791c8a 0x1ec2032c1af000e 0x1c2fb85c71db6) (w 0xaa418586c4813f 0x17942f3866b0c46 0x241c26383a301be 0x27c41781ef8a96)) (q (w 0x3afa04fc4830336 0x363410b8d831b3a 0x1a9413e80d3198e 0x1fb418989430b62) (w 0x17dc2e384831db6 0x3db43f74249800e 0x27c2418249105e 0x99c03286ed0356)))) (q (q (q (w 0x36ec715409f835e 0xe8c03888a91cb6 0x19ac4de800f1bfa 0x30d406f80e901de) (w 0x12f423c88dd1916 0x1bb40cd8671093a 0x1c2fb87ab035e 0x2b7a124c09f035e)) (q (w 0x36ec6c6852d02a2 0x1a9413e80c501a6 0x1e9c18989430b62 0x99c37681ab0906) (w 0x1bb423c88dd035e 0x17dc04f85c70f56 0x6bc0328249000e 0x6bc003808d0f66))) (q (q (w 0x3a3426340658f66 0x27e2a58f6d120e 0x194a124cf6f00c9 0x16c61ac823312f2) (w 0x152c4838e93098d 0x172426246e98906 0xa2c37487b08b93 0x172c10b8d8c8de3)) (q (w 0xf418989430d8a 0x152c48386e91216 0x1bb40d580070906 0x2a8a2e5c1af04ce) (w 0x9ac352818b1e86 0x20c43f683131286 0x32c06986f10b96 0x1bb40d5848310e2))))) (q (q (q (q (w 0x33a412480650b52 0x92c6d5426784ce 0x1e8c3d5852d1c0e 0x21c406887b50be2) (w 0x19437681af000e 0x1eea032c2670492 0x2343d941af8d8e 0x17dc2f58810811b)) (q (w 0x203c2f888388493 0x198c35842498492 0x172e7888aaa84cf 0x1edc352c87d0ce5) (w 0x172e29985ca8d8f 0x1e8a374c1670edd 0x1943d685cb1cf2 0x172e3d287b302ce))) (q (q (w 0xd1c2e58f2b0fe5 0xa240b587928b97 0x183c1f546ed9d02 0x13ca1f5c5a50ce6) (w 0x19cc3078cc31a2a 0x1bc465e8d528de3 0x22b2378c60f1986 0x10223b7c60f1982)) (q (w 0x1fce28e879f8a5e 0x1edc3d689010de1 0x172e03284bd0b96 0x22a606b84951175) (w 0x1eea029c06900a5 0x1a62a1854b14ee 0x220246ec5331849 0x36143d4490b9e36)))) (q (q (q (w 0x172e2e589798f4e 0x12ea53fc6330ca1 0x27161cd89c5005a 0x22e22e5c5cb0f6d) (w 0x14a126c36d049a 0xaa2029c1a30786 0x27243dd48b984d2 0x1a344da8a429393)) (q (w 0x2b7e68c87a29547 0x2e5a612caa31391 0x199c2598c2f1dca 0x14c15288cf09f2) (w 0x48406c800f0346 0x20429982ff13b6 0x1d043d1879903ba 0x309409e8143028a))) (q (w 0x1eb42bc8671097a 0xa0a029c7a900ca 0x48416b892f1a26 0x3c299807d01b2) (w 0x3bc07487a30f32 0x309409e8143028a 0x1eb43d482b900a6 0x29c0650ce2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(15,7674638256168252850309),(20,11275640973),(23,954875284611965077),(41,5132021616057214069450100414537748),(49,14610393298168948572204),(50,16979255381),(52,9334921796636939903063),(55,62871559003799854209179781),(61,139103590645886),(70,126459139006569),(76,68010157747887788702957702),(78,4058752127206894788649),(79,571966685123678660031265521668),(80,9408979013656820613174),(84,292766964148076561),(95,76776087722471078929604763),(96,117661972979867),(97,117110270566547),(114,3837314620635906121735),(125,1639370194458026028),(147,8228238752157111845004),(151,8228238735114278961292),(164,869299194305134752),(165,13429792690594187280428),(199,17531416839961858464342022),(201,30829600855720029130375172),(207,7010591510958125006983),(215,1139537711600050302),(217,139103590645956),(236,140203236565158),(237,220455974060076),(247,69822218338743176177311826),(249,1148555358832697527),(253,1067459227310989472),(257,761165517469425729),(266,30239925592079),(276,15839125671),(277,1035950524204638342),(279,8523413693230765957263),(286,120959433408612),(290,1148557008704381150),(292,1035953272043544681),(294,76472675527316921807798417),(300,106115355779217),(307,139103456428220),(318,47832917008403),(332,1026930677478531177),(333,125909249663172),(351,33539064520742),(352,77077211823232327721869353),(353,936859236565573641),(354,140203101831270),(360,69822882502621565881204882),(361,124258908332187),(376,16912474220),(377,106115221397649),(379,1139536613699035293),(385,1135012671898615963),(386,138551351550108),(387,138551150108828),(388,1148554809681158351),(399,1432213955031851062),(401,106115690905654),(402,4648863265240792809516),(404,12953575596),(405,140200686117036),(406,1139516820879122592),(413,140200551833772),(416,631425893412187144059192344604),(426,257522661737749244834262409248),(446,27203967239142594794635270),(450,25390246441303524251942918),(457,1062975419631083653),(464,140204712755383),(480,8191327264457543311495),(483,999917878962151559),(491,9334908288592877379741),(492,17114587340),(501,9335174024613210955944),(512,224306412503116),(521,549493036448129079),(537,563003834994483255),(539,12953329760),(540,38387453479846891496267846),(541,1031445275377049801),(551,127008023109777),(559,1819489987813892140),(569,1148557008704159799),(583,14757823148216879308818),(609,140204511649982),(614,9372022476213258363054),(634,140204712886445),(635,8117553768722064375948),(639,10256777048639016419346),(640,69827377356839),(648,619038331847659695132846284983),(649,905319743711608977),(656,9335178530960073785501),(666,1139548160047816861),(668,59380540940329),(669,1135030266232471708),(672,4021840609816753848364),(682,237713202851774116047855476780),(721,222108194734179),(728,1062902842735951904),(740,4095650118955552137298),(741,76473081243058063047835668),(750,3726683702386955198500),(767,127007486189744),(769,1035953269896061033),(788,127005875363985),(798,1148544913941913775),(828,136903627710648),(836,1139536614571671572),(837,69823362190029475353534614),(844,1121518367436087446),(850,136897251409992),(867,8053751880),(873,213856219611140),(874,60151070112832410555760727),(875,216055242866692),(876,243207025469734916),(877,218254266122244),(878,5704548372),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,15905824890),(884,9335043350396437602324),(885,1139536614974136489),(886,3726535069853544513542),(887,127004733988935),(888,76473745609631425023770792),(890,3252501),(892,3318037),(894,3252503),(895,255033179546521786635035754500),(896,3320765255823988736044),(897,3350807),(899,3318043),(902,127008761045158),(903,3318049),(905,3219749),(906,3252517),(908,3350821),(910,3252519),(912,53331213426705),(913,216057927548972),(914,213861052039244),(915,217707194990636),(916,216060075294796),(917,222105241501740),(918,224854020571180),(919,125907236135081),(921,75564985024914070546292893),(922,140204712976577),(923,37479061866046405432614940),(928,1040432681274671254),(930,3219781),(931,3252549),(932,17114579119),(935,3252551),(936,3285319),(937,33551454981417354465230854),(939,222657145061452),(940,14647120165776485146642),(941,217709342736460),(942,218259904036963),(943,9408978994413086105769),(944,3542180230654153293840),(946,3318097),(947,1837528578062385196),(948,216060880781411),(949,1139531116745236680),(950,1031432075196866620),(951,1139537714687475880),(953,140203773345996),(954,486445941139210281),(955,468429891147628585),(956,959377234770149510),(958,126451958226985),(964,1783494729120989230),(965,9335065928324669931654),(966,563017030409134125),(968,1040442028197036164),(969,2213816478618603274244),(970,1031448024021803144),(971,1040455772025577641),(975,1139532216391082190),(1017,139103053717710),(1019,1004420926618452022),(1058,9335183041708607463521),(1060,463922444504809545),(1061,463924093772251215),(1062,69827377741886),(1063,140204712779966),(1064,6383316631413488566420),(1065,68726255427661),(1066,69825297276990),(1067,108313439240333),(1068,463922444504735766),(1069,314468205850217707619343589417),(1070,131401304367238),(1071,130857387319462),(1072,140203706269907),(1073,76473007712841929598509212),(1074,126455112474729),(1075,51682885394454),(1076,959353042293014660),(1077,1130524467246309524),(1078,4161200150),(1079,140204713017564),(1080,5839167508),(1081,1013428127551529110),(1082,7969952822025367224453),(1083,981885336094474395),(1084,1035932930072174726),(1085,495453140528439366),(1086,119305065365576),(1087,119305065463880),(1088,140204712886460),(1089,123709823770784),(1090,140204712960220),(1091,17114325164),(1092,1148519072331514006),(1093,468429892288585764),(1094,1148536114828992690),(1095,101709120978984),(1096,1040449725718405270),(1097,101712879157288),(1098,572017632124526614),(1099,869299194305118377),(1100,9335025395928628043977),(1101,140204713017532),(1102,123709488177287),(1103,572024229194113079),(1104,5172564151739347282571593406758982),(1105,387322213545590788),(1106,106115355779241),(1107,8117540287063462060180),(1108,1139529467276009619),(1109,3691282452),(1110,139103590645948),(1111,98416291004548),(1112,140203773083820),(1113,1148557006153957565),(1114,968384434159108228),(1115,468429891147554852),(1116,855784545655636019),(1117,9335025395928627650708),(1118,121510330744989),(1119,139102986543292),(1120,139101979771037),(1121,7010591510958125162646),(1122,869295894495002760),(1123,139102985756733),(1124,47834460618772),(1125,69825498669118),(1126,139104194699472),(1128,1139534415481462938),(1129,9335065933273479381197),(1130,9335115464072481964189),(1131,46733808001044),(1132,463926292795432998),(1133,130855843930281),(1134,1139540462392582301),(1135,572008835561537558),(1136,869295894495019144),(1137,35737483583508),(1138,35737819127828),(1139,8389607453),(1140,4026982420),(1141,7969952819276588228756),(1142,8523849788),(1143,17046675516),(1144,16845348924),(1145,38387232159450402621153321),(1146,8523849793),(1147,1031448573777617060),(1148,1017933926738911410),(1149,972894631259349128),(1150,68722832474141),(1151,8389099571),(1152,16711852233),(1153,5570527252),(1154,105007051849766),(1155,572010484829143110),(1156,887266306565939270),(1157,1148557008704340161),(1158,38387195238940657437827113),(1159,35737349390365),(1160,436900845800923153),(1161,140204713033950),(1162,572013781887410217),(1163,109960826789897),(1164,222855504085979456873701720068),(1165,2140029502323630850052),(1166,130300517498945),(1167,4026982436),(1168,30226466255621554296102916),(1169,8389492801),(1170,572010484829167686),(1171,139102919516317),(1172,1139536614974398665),(1173,1139536614974398628),(1174,4161200166),(1175,139100905914525),(1176,139103053660317),(1177,56631627382825),(1178,468429892288651341),(1179,15905841277),(1180,103916332499109),(1181,1126024165750956215),(1182,631421359645224706064170565801),(1183,468429889805295654),(1184,100617327853740),(1185,69823350890534),(1186,5704925213),(1187,139102046765213),(1188,626467483646420820944699498583),(1189,454910296507883540),(1190,15973351533),(1191,69822679752751),(1192,1148557009107034335),(1193,869295895434494109),(1194,91817744277559),(1195,12953329692),(1196,16912433260),(1197,140204511707351),(1198,1071976571437711533),(1199,1148557008570138820),(1200,15973613741),(1201,8302025743298780012704),(1202,16711868629),(1203,1148556458747240655),(1204,833265998501306502),(1205,972895731307806868),(1206,140204578291884),(1207,12683984932),(1208,120411020517526),(1209,106115691421853),(1210,106115221553309),(1211,454903697290608648),(1212,16710631478),(1213,8523849836),(1214,1031448570488660090),(1215,55531042054164),(1216,76473081517828225436754088),(1217,1135037963283333292),(1218,9408839379524223475862),(1219,3837377677628094857224),(1220,201764276387884),(1221,8412616117598292582454),(1222,68727664648261),(1223,7010591510958058078358),(1224,130857253478605),(1225,1040433780048076967),(1226,105011884277870),(1227,1062963875161702575),(1228,4058752127206357917734),(1229,68726725189652),(1230,8389492787),(1231,563007134804615245),(1232,8389287996),(1233,68725181546556),(1234,9224371956933029675165),(1235,1148538865957093533),(1236,139103590695076),(1237,46733807878164),(1238,900812295524917382),(1239,1139536614974521517),(1240,69825297104947),(1241,1148555359906676919),(1242,14966071328),(1243,13221142610),(1244,9224227824150620070042),(1245,140204713033918),(1246,47834460635158),(1247,1121513419029667974),(1248,3691298838),(1249,391851654179504150),(1250,8449626720235536687237),(1251,47833453846550),(1252,139644487000096),(1253,8117414157133615890579),(1254,62870636653085369849487502),(1255,8389099540),(1256,572010484829044787),(1257,8523849757),(1258,7674624745369370738828),(1259,8449599696438547423365),(1260,130857723101233),(1262,140203706269883),(1263,8523260544995784310824),(1264,5839167517),(1265,8117553784115428565140),(1266,68725181399069),(1267,1013431976379195542),(1268,292766963879641105),(1269,113260906021007),(1270,67626274054214),(1271,15905824828),(1272,486445941139071012),(1273,9408668240540568223894),(1274,15973589168),(1275,136903627808952),(1276,423386199232012295),(1277,4058752127208035762198),(1278,136904298913976),(1279,1139516820946346144),(1280,1139516821214101576),(1281,136904298897592),(1282,127008962560166),(1283,106115691372716),(1284,8302007728900404797638),(1285,1040455223679312073),(1286,972895730301067411),(1287,68010194790013415992754316),(1288,106115557081245),(1289,869298094525046944),(1290,38387490413869084560539692),(1291,468430991665971238),(1292,1013428676904648840),(1293,32988704645161),(1294,9335065929974206242976),(1295,139104999022653),(1296,106115490054304),(1297,1013428677844271264),(1298,1013428677844263072),(1299,7121271975400583848096),(1300,869298094524858513),(1301,8781505959783715618961),(1302,1040432681274720431),(1303,468430991934283783),(1304,549710364953821236456986525734),(1305,9261387048317634576481),(1306,9408708773487305965734),(1307,8117414171977224265876),(1308,1035937873579024425),(1309,139105000005820),(1310,463918595878494230),(1311,127008760733831),(1312,140203706310846),(1313,140204511650014),(1314,130856984846512),(1315,3837359656632179826705),(1316,4058752127208035786790),(1317,67102135271650004267352209),(1318,7674750854956036792455),(1319,1076461478293684399),(1320,495453140528439334),(1321,9408852906269715611783),(1322,828762946816958503),(1323,544992186539229222),(1324,106115490054289),(1325,140203236270257),(1326,8523409190730717003911),(1327,463918596079820822),(1328,9335065929974743187604),(1329,125909249663177),(1330,139101174472878),(1331,140203706007731),(1332,130857387729094),(1333,69827377872958),(1334,140202632265900),(1335,9298194926832661831741),(1336,140202632233132),(1337,140203236507820),(1338,1130533264211607716),(1339,1148557008100139191),(1340,140202632134828),(1341,972894627433177157),(1342,32946549349750620708782124),(1343,127007553093807),(1344,14647138180724011745284),(1345,9371972920119112179817),(1346,8412616117600708796470),(1347,1013431976714764495),(1348,1139540462392541341),(1349,990909030103941189),(1350,9261305965378909757502),(1351,563009334029361188),(1352,3136320334185749331972),(1353,46733808074772),(1354,31131979875570177766735876),(1355,140204712902846),(1356,7121271971551084273725),(1357,495452590638030889),(1358,8389099556),(1359,25994192765705135744663556),(1360,59929088598036),(1361,1148557008703332384),(1362,69825498669088),(1363,140204712845502),(1364,45633893752854),(1365,1139537714083233975),(1366,140204712845505),(1367,3837386691973973729321),(1368,122609976590540),(1369,247725470047715335),(1370,1148524020469465245),(1371,175375997321260),(1372,4648867771589467684908),(1373,4648867771589669011500),(1374,222105711386670),(1375,8389099579),(1376,14429642884),(1377,69827176046639),(1378,129756332163183),(1379,4575283472122610548780),(1380,4575283472122610548785),(1381,2361444477154332344336),(1382,3320778767723590647824),(1383,1040453574143418569),(1384,4575283464424686755886),(1385,999917329072070806),(1386,8781474434586324025489),(1387,140204712902839),(1388,309512213530320782689804173358),(1389,247725470584791078),(1390,8389009453),(1391,1139548158973935644),(1392,8389140539),(1393,1004420927289540672),(1394,468430992672219143),(1395,563001636575395866),(1396,486445391383175204),(1397,3837386691975651647561),(1398,3837386691975785865248),(1399,140204712845495),(1400,7932964712101116903478),(1401,1135029716073300092),(1402,140203236393136),(1403,486445941273698372),(1404,968378385771675814),(1405,1139521219596877969),(1406,626464157919780223451028258966),(1407,69825297129531),(1408,140203236507838),(1409,1071983720276877513),(1410,1148544913942175945),(1411,468430992873545735),(1412,990910129817288852),(1413,572024229194244175),(1414,572024229395554336),(1415,3837359659931050491912),(1416,31434395847454166983286789),(1417,1148555359436914878),(1418,9261094287949012394078),(1419,1783486482179801134),(1420,140204712927439),(1421,131404458352762),(1422,68725181653069),(1423,140202632290461),(1424,4021840617514677665836),(1425,4021840617514677665853),(1426,100615448477828),(1427,76471494859125663271723153),(1428,8389353532),(1429,1819489987478298665),(1430,127008761110703),(1431,68726255362108),(1432,9408879931166014644374),(1433,53331481927712),(1434,12684615805),(1435,1148548762098712766),(1436,7969961829224622252167),(1437,999917329072046230),(1438,6107603012),(1439,9335115471767049961629),(1440,140202632290476),(1441,468430992873914404),(1442,68727664681037),(1443,106115624304785),(1444,140203236368560),(1445,140203236368577),(1446,9261387048311526793310),(1447,46733271007261),(1448,14631444681),(1449,1139536612759666865),(1450,572025878461554743),(1451,9335092953770523697309),(1452,534854480019477858642341445640),(1453,1148554809681100897),(1454,138004683088070),(1455,1148548762367148230),(1456,17114579116),(1457,68727664549917),(1458,1824027674583752780),(1459,1783495277937418316),(1460,436900846203641888),(1461,8523287566048020906046),(1462,69827377504285),(1463,9408965499558397796542),(1464,53331481591825),(1465,12953534641),(1466,8523395679381877997718),(1467,981902929958609095),(1468,8389492827),(1469,972895731106570441),(1470,118207634522244),(1471,591805162583386717836973244550),(1472,972891882211819653),(1473,68916741666351189388239046),(1474,8523395679932774531204),(1475,69827377872990),(1476,140204712829133),(1477,936844940499099788),(1478,17114808495),(1479,6493974569610130817159),(1480,490950090522533970),(1481,31435871794158843363450912),(1482,4612154448320548937801),(1483,1067478469435760772),(1484,3837386693624919089225),(1485,3837386682078973206596),(1486,12027664488512367419431),(1487,32946918275626545650696196),(1488,269901154846019095143719149629),(1489,490950090522583125),(1490,7674777876553801015432),(1491,463906499438460975),(1492,463901001544548359),(1493,468430992672694351),(1494,1765480330611507246),(1495,563005484463366204),(1496,1148538315999994054),(1497,631416522428858307262317821990),(1498,68727664902209),(1499,1076486768202145926),(1500,727939573918184966781059522583),(1501,53332622712861),(1502,8302034751047723458720),(1503,1013428677307343008),(1504,122604070322238),(1505,122601385640006),(1506,139105000005852),(1507,139103590645979),(1508,963885232645791878),(1509,125908041703600),(1510,8781442869801547219012),(1511,569517707998579934010404946054),(1512,69521204589670402100478086),(1513,1035937876733272169),(1514,30225949719762040749342724),(1515,9335178527112722612397),(1516,3837386689776091471910),(1517,3732416484562157569832648654241855),(1518,1121527164602957921),(1519,129757876101284),(1520,125355600846953),(1521,129757876101316),(1522,100615448576132),(1523,12282159236),(1524,972895731307823254),(1525,69520245219352135872135336),(1526,455617249159622868925638058020),(1527,1121527164602982497),(1528,4575283472122610548773),(1529,3837377684775725768740),(1530,869299194305118383),(1531,8449622216635707965641),(1532,1139540463198052540),(1533,129757473218736),(1534,68723839180832),(1535,88255274473444137918169092),(1536,1013431976379097248),(1537,52232909922324),(1538,1126026915805282482),(1539,990910679573217413),(1540,463901001544704022),(1541,702631367368433729),(1542,563009883583586364),(1543,16711491638),(1544,1013431976714756297),(1545,8117540287063193264261),(1546,1013431976714305681),(1547,127008761307337),(1548,67076786634807),(1549,1148548761964372158),(1550,140202833731774),(1551,46733606666269),(1552,46733606707229),(1553,1031448572636496004),(1555,1139548159443738781),(1556,8449581680390569533588),(1557,140203706294462),(1558,17114456254),(1559,9335178530960543547549),(1560,1148524020469407901),(1561,76472860093848946206097584),(1563,571992890830938160),(1564,972895731106570390),(1565,544996034964398118),(1566,571992890830938144),(1567,972894631594926228),(1568,436884902143926289),(1569,8302034753246813757597),(1570,1148541614534819985),(1571,999917878962176135),(1572,1040453574143393927),(1573,16711950551),(1574,1013430876934611104),(1575,1139534415682797725),(1576,140204444541154),(1577,1139541011276013700),(1578,4686035998007800373303),(1579,1139528917520589001),(1580,68723167961108),(1581,972891332455989384),(1582,10805321822),(1583,14026547294),(1584,1130525566757953671),(1585,9408979010356272169014),(1586,129756332302505),(1587,990910679572709523),(1588,1071986467646464175),(1589,8449581680389965119635),(1590,127008962543780),(1591,8302025743848468717728),(1592,9408852908469007302810),(1593,140201759989950),(1594,8191327264458146988164),(1595,139104060408019),(1596,1139529467276435661),(1597,1071983719337238694),(1598,68725181440029),(1599,8302034751047790600349),(1600,69823350890518),(1601,999919528296767623),(1602,68723839221796),(1603,7563957791726800871560),(1604,140201625723056),(1605,1040432130780610710),(1606,1031442526463713481),(1607,129757741613093),(1608,129756265054383),(1609,8523368653936427344008),(1610,436884902144081949),(1611,569519521424225367597751271558),(1612,999919528296767638),(1613,129757741736132),(1614,1031440326299287684),(1615,16710893640),(1616,9335065929974743187652),(1617,1148557009039925461),(1618,382838956158517253),(1619,1071986467445186736),(1620,140204712640623),(1621,24741763325972),(1622,1148518522240155798),(1623,68723839320096),(1624,423386197419933718),(1625,2089249138005804045390101610545156),(1626,9335115477817450897565),(1627,4665511347147453021144332090482857),(1628,140203236311206),(1629,38386715538020300621275180),(1630,16711950549),(1631,76473081391716988361842793),(1632,1062976521021923496),(1633,139103590645928),(1634,1040457421293019305),(1635,224855832305670),(1636,981889732597473426),(1637,1148557009173799084),(1638,1139548159443722414),(1639,102266796662933),(1640,8389607469),(1641,9334917258952988688425),(1642,16617114660564635238629881849370001412),(1643,8389017645),(1644,391858251249369095),(1645,12027736547755672788998),(1646,4685909891719199383574),(1647,9224371956933029675195),(1648,30225285519868054475153412),(1649,105007723020320),(1650,1067410293070250020),(1651,1040457422434017446),(1653,1031442526463664276),(1654,140204712845375),(1655,140204712976574),(1656,4021858626415561875526),(1657,140200484135007),(1658,1130525566690705558),(1659,77077802650529023699435670),(1660,1130525566757953686),(1661,572025879535558743),(1662,4686022487208918261815),(1663,117270416639039205540323372),(1664,9408974511706863960236),(1665,3837314625581896466439),(1666,1139521219596763281),(1667,571996610354761197641585180806),(1668,8449599694789079015572),(1669,1148524019664003133),(1670,7121298999746992775313),(1671,855786745887121574),(1672,16711950537),(1675,1130524467044843668),(1677,1013430876934627488),(1678,140202699505868),(1679,1013430876733251744),(1680,9224227824150620070045),(1681,114905475432480),(1682,1144044063160664238),(1683,954875284611965093),(1684,140200551760044),(1685,139103322087600),(1686,1139534415213011092),(1687,139101979811997),(1688,9408915952815201378438),(1689,544992186538844167),(1690,544994935452770340),(1691,1035953266741813289),(1692,55529028526100),(1693,544992186539212841),(1694,3837386693622234423334),(1695,140204711862326),(1696,56631627276329),(1697,55528692809733),(1698,139105066926284),(1699,16711606441),(1700,139102180974737),(1701,224853550481412),(1702,139104194371757),(1703,139101979844796),(1704,995412079304810661),(1706,391858252457369607),(1707,468430989786751023),(1708,4058752127208774099017),(1709,495452590638293065),(1710,990909025942659141),(1711,4462657519994195737160312458649670),(1712,1148557008368713906),(1713,123705863348245),(1714,139103322218702),(1715,1013431976714739913),(1716,1013427027637182621),(1717,9371972902526926135401),(1718,66498779337646440900501652),(1719,1148538315932745878),(1720,2535548814157015136179504292085764),(1721,47832447107091),(1722,563017029335531597),(1723,4685936918815998287894),(1724,1148555359436914863),(1725,9408852905719624155286),(1726,1013431975707672733),(1727,1139534415213011140),(1728,999917878961578119),(1729,69826371084375),(1730,16711688375),(1731,38386900045993434027507756),(1732,1022438075987951764),(1733,119311306784854),(1734,30829305680793252013326340),(1735,3837386691974174941191),(1736,136903760986196),(1737,1071983720276615337),(1738,76775497444674020832575662),(1739,130855843766437),(1740,31435871762645741338026025),(1741,30225359324858747822686214),(1743,3837386693624247951396),(1744,139104194502857),(1745,68724644683836),(1746,3837359664329499680836),(1747,69825901027375),(1748,999917878961954963),(1749,1139536614907257008),(1750,76473265962750964663812252),(1751,55528692981780),(1752,129756332302509),(1753,828759099802173573),(1754,139104060407987),(1755,8744747577974843482260),(1756,572004986935435337),(1757,10469679125),(1758,55529699688493),(1759,140202632265839),(1760,1148557008301310109),(1761,68725181480989),(1762,9408965508355497320620),(1763,292766964148117536),(1764,55531041792020),(1765,572025878663061566),(1766,963883583378350217),(1767,30830929165428868883472390),(1768,4095641109555126394930),(1769,56629010030633),(1770,4464575966839121977352),(1771,463926290647744553),(1772,8302034738402198470798),(1773,4095636594410358423596),(1774,4827785482278566801817606686490711),(1775,1062975421308829864),(1776,549493036447842323),(1777,423386199232012307),(1778,572008833883758630),(1779,9187491977934352736390),(1780,1139534415213011077),(1781,55531041865733),(1782,1035941177416278183),(1783,468429893160902701),(1784,68723839320112),(1785,4685936917166730846270),(1786,3800258986957171122180),(1787,562985690904993797),(1788,463926292661215273),(1789,468400752277127173),(1791,589329282504815960586917822598),(1793,12483698857),(1794,69827377856572),(1795,1139536614571491485),(1796,55529364144169),(1797,4058752127208505663561),(1798,69825498636368),(1799,5839167556),(1800,1035941177416278159),(1801,454910297112125460),(1802,94569275629717),(1803,8389091364),(1804,572024229798355023),(1805,122408203811973330150506500),(1806,55531444805705),(1807,572013783632502857),(1808,19647184611749197334495236),(1809,4464575992130506661895),(1810,143617668984422448746939432964),(1811,8389492795),(1812,837762450564874376),(1814,30829748429675369062522886),(1815,990910679573217301),(1816,1819524072808636460),(1817,563017029469773901),(1818,95669055627419),(1819,1139540463197888669),(1820,554003234286264358),(1821,14647106637931078631428),(1822,468430992672546863),(1823,292768064666525737),(1824,954875284611965065),(1825,5704785949),(1827,1787975782719700998),(1828,140204712927415),(1829,468412297619251205),(1830,292768063861006357),(1831,463918595878346759),(1832,76472675441732034132869265),(1833,55531042127949),(1834,572025878461669447),(1835,572025877991931983),(1836,8707894651363545030829),(1839,140203236532407),(1840,140204712976567),(1841,3837377684225969987616),(1842,1013428676904665284),(1843,123710025187532),(1844,14315123785353289572356),(1845,8302007725051845279901),(1846,123709890871453),(1847,105011884302446),(1848,12819292332),(1849,4021858624766025973828),(1850,3689691127350883926025),(1851,869299194304921745),(1853,454899299244023828),(1854,864796144500572316),(1855,9334921800490532733085),(1856,55529699647508),(1857,869298094524956832),(1858,1148548760823390391),(1859,1040455772025577607),(1860,7121271975400583823510),(1861,468400752277233669),(1863,10847144917140509089798),(1866,10847144930335655264275),(1867,4021858607171692167176),(1868,1004359347591594057),(1869,140203236565190),(1871,1022421581367271590),(1872,38385534842797548581830662),(1873,8523413666837587509310),(1874,139102986404014),(1875,69825297096763),(1876,16711688246),(1877,123709689569486),(1878,15101280465),(1879,1992433027887862530054),(1880,3763586205431351590988),(1881,139103590449316),(1882,17282053211673979174780475922614108164),(1883,10469679186),(1884,243207025671061508),(1885,28412966863737468869582852),(1886,1139534413736370345),(1888,8781690634856966750377),(1889,1139536614571647133),(1890,12483657775),(1891,1648378493358686271),(1892,59927410655277),(1893,14905541237436853002284),(1894,46732935503877),(1895,1013431976714690720),(1896,8191340761509778399382),(1897,9334921800490532847776),(1898,1013415480079679516),(1899,140204511576257),(1900,1139542110183596189),(1902,129756332138661),(1903,125907840344228),(1904,1148539964663341225),(1905,9408866404422468894877),(1906,76473782494107423305220253),(1907,1121519466880598216),(1908,139103590645924),(1909,76472675527316921807872160),(1910,1035927981732978822),(1911,4685936918815998361673),(1912,4648867771589668995111),(1913,8301989711202689261700),(1914,1076477972109123721),(1915,1040432131183337622),(1916,12885942397),(1918,3837359656632313847816),(1919,1139548159443583133),(1921,954875284611965063),(1922,17114833053),(1923,1139531664823124145),(1924,1013430876330582176),(1925,139103590703292),(1926,139101174489277),(1927,69820151992636555179573303),(1929,127007486189734),(1930,1139536613296578748),(1931,8412724196295184293984),(1932,7121280983148990349448),(1933,1148557008704118973),(1935,125352446599209),(1936,46733271162909),(1937,869298094659174560),(1938,9335115477815639122096),(1939,139102181236912),(1940,140204511649996),(1941,136902084051112),(1942,1148557005885464733),(1943,1062975421309124776),(1944,1062975421308870824),(1945,127001042673703),(1946,1148557008301424797),(1947,1139548709937668268),(1948,1139536614034833596),(1949,9408979015303471423660),(1950,8191178622027588354190),(1952,1013430876934635727),(1953,2398351474449486757892),(1954,9335115476717939294376),(1955,1139536614907035805),(1956,3837251556495415623687),(1957,8389304349),(1958,1031444175261343941),(1959,9335065929974407610572),(1960,1071983720075501775),(1961,139102986289309),(1962,71335072920924164893999236),(1963,105010273116201),(1964,1130507972356915350),(1965,1148557008100360349),(1966,1139540463332327612),(1967,85768417058849),(1968,1013431976714698909),(1969,900805693085909013),(1971,1040455773367926985),(1972,954878033391034500),(1973,1139534415481471136),(1974,69820151992636555179597879),(1978,1022421581367271574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443054,get4 s2443054 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443054 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c50381a11171 0x68e16b82fb14ca 0x14c467c0690b01 0x1e641978e7693b7) (w 0x2aac29987a30282 0x1eb40d18c25827a 0x14c06f89db00ca 0x1eb20d1c7a70b96)) (q (w 0xb5c2c08065184a 0x1a40d188670506 0x14e2e587a700a6 0xdc20d1c5a511ed) (w 0x1eca2e5c36b1e0e 0x276e14481670ede 0x1943d685251555 0x1eb429289da984b))) (q (q (w 0x1e9402987b100ca 0x276c16b8c2493b7 0x14e02987b10f4e 0x1ac2110c22103c5) (w 0x22642044845908a 0x359a4edc6650d1e 0x341a095cd1f0256 0x301c3c84c258336)) (q (w 0x19ac33682770f2e 0x3fc0428ec48f23 0x1b8408d8121157a 0x19d2042c01101b2) (w 0x217c36a4c358562 0x1afc18586230bce 0x152c0f7865710aa 0x1b563318ccc83df)))) (q (q (q (w 0x322c1548b1b1a99 0x370427a8f3a9637 0x2e5c3594ce98a4a 0xc541a586ec9a0f) (w 0x122434285029a27 0xbac39545038a9e 0xdfc45b4d1585ba 0x1d7a45bc16b1a86)) (q (w 0x31dc44c475f9e36 0x4fc3cc48998c2a 0x150c3d18d19982a 0xb5c14188671292) (w 0x1e9c09e8aab1a3e 0x252603287ad0a4a 0x1eca6a9c2e30f45 0x132477483ab0dda))) (q (q (w 0xa2418a865f02c2 0x1eb429283530506 0x4ac15446ed80ca 0x13ac3c883530616) (w 0x2aac16b86ed0f56 0x1eb429287a70336 0x6bc029894900ca 0x4ae3d487a700a6)) (q (w 0xa0c13486591635 0x1e9c0cd8aab05ae 0x1943d6852500a6 0x9d415446ed81be) (w 0x33a427a83010676 0x37c37687bb1102 0x1e9c0cd85250256 0x4ae03287ad00a6))))) (q (q (q (q (w 0xa0a376c19b03dd 0x1bb40d7479184da 0x14c09587b10f4e 0xc2c74f85e88257) (w 0x225442a83a30c46 0x1ec403484c70996 0x1eec155819b1d7a 0xb4434540698ebe)) (q (w 0xa941938277114a 0xaac03480df054e 0x1e9c0cd84bd0256 0x3ccc44a405380a6) (w 0x4ae06b89ca80d3 0x6be1708dc70511 0x1022168c2f516e5 0x3dac2ce8d1b18f2))) (q (q (w 0x102420587008d17 0xf242a78551042e 0x1a3c546889f0d82 0x1ac40be83130cfa) (w 0x38c0708085001e 0x1eec0958c811286 0xb6416b8f3502a2 0xb8c3d1853305c2)) (q (w 0x1eea042c0650f5a 0xf2633e868d19fa 0xc4c2a588551ed9 0x1ec41e486b08ebf) (w 0x1ea417187a30a66 0x21403287ad05ae 0x21602987a911d2 0x1ecc1e4cd431b19)))) (q (q (q (w 0x1b0430e803b042e 0xca4496829304fa 0x19f40d58eeb0616 0x172c35886b5056e) (w 0xa2c474843705ae 0x287420448a584d6 0x242c45287ba9293 0x1eb42e385790a4a)) (q (w 0x2296042805300ca 0x2e5c31186eb1d81 0x1a4460384b30d7e 0x1ad413386650cfa) (w 0x18c446d49cb8d62 0x14bc2be840908a2 0xf5427c89cb0a3a 0x152c03287ad097a))) (q (q (w 0x187c20448db8f62 0x17842f183bb1326 0x1a4434786bf0c46 0x1ac435a82670cfa) (w 0x97c0398ba484cf 0x4f40a084510f32 0x16042be87a30812 0x99c299851d0a5e)) (q (w 0x1943d688db0f56 0x15f2133c7b10a96 0x1e640d187ab08ba 0xadc69c8a590f66) (w 0xa2c2a582670f4a 0x58404280650f5a 0x1ec447482d71156 0x1fca30fc053114a)))))) (q (q (q (q (q (w 0x213e19b890b109e 0x1943d6861f0f76 0x2154787461f810a 0xfc26548a58a96) (w 0x1a2a46dc0e3052a 0x242e2928579086e 0x1944e5ccbd0f59 0x38c10b83c8951b)) (q (w 0x171c640894304fa 0x2b7a1e4c31304d6 0x1eca56fc2d705c6 0x1b143118bef0792) (w 0x1ea40d583130a96 0x2a343d8828b1e56 0x250a1e4c0530c3e 0x170258dcc811772))) (q (q (w 0xb5c0b086b1095a 0x19cc5a68283050a 0x1e946d787b30b4a 0x1eb4135854b186a) (w 0x14c54687b100ca 0x3bfa029c61f0792 0x1cd404243c98a66 0x3a8a029c0530f76)) (q (w 0x179a042c6630cfa 0x191c32181cd1b9a 0x2f2230fc5991d9e 0x194407784b507ca) (w 0x18cc64586691b12 0x3d4c17f8b2d0496 0x14cc0cd8aab16ae 0x2a3612081c087cb)))) (q (q (q (w 0x3d4a5d2c3950811 0x3bc6ff4bb98342 0x28b43a088830cd6 0x18cc0d081dd02a2) (w 0xe8c6c48796945b 0x1e5e1f183e106e6 0xf8c1f083771231 0x2f266ae83de9233)) (q (w 0x22545408431162d 0x5742e54b178996 0x215c503824c8b97 0x93617e81211b6e) (w 0x345a42bc2b91459 0x57471b86b1049a 0x2152126c53305fa 0x2c5c44a84c70436))) (q (q (w 0x1a3c24989a4912b 0x220c6a249a58a66 0xbf42e54a2d9182 0xe7c00489be8b97) (w 0x183c3288d89087a 0x65c125870d0c2a 0x19cc2778cb516ae 0x26fe2998f530c66)) (q (w 0x14cc17e884511b9 0x13d479d83c8908b 0x215a1e4c68d0a66 0xf962998f5307ca) (w 0xaca42bcf2d1181 0x211633a8845137e 0x33342b685750f3d 0x1e7e6778a43171a))))) (q (q (q (q (w 0xd41d58bc90989 0x10043ad86e51502 0x15942ad84090816 0x1c7458d45658a86) (w 0x4f468c49bf8e4e 0x1e5e02c87969503 0x8fc3d2872b0dc2 0x16643cc84510482)) (q (w 0x1e5a58bc525182a 0x1cac38086e108b2 0x1e64120823f0f4a 0xc541878b1702aa) (w 0x1594540835306b2 0x116603287ad0a4a 0x153c2448ebb1129 0x357c32b8b0a8f2f))) (q (q (w 0x2a062a883a51b72 0x1943d6852508b2 0x1ecc43187a488b3 0x1e5c22c85f70bfa) (w 0x1e8c06680c705c6 0x171c25e828b07ca 0x1eb42928053018a 0xd1c1ea87b700ca)) (q (w 0x253c0d6819087cb 0x3541718e4d0502 0x1b4c36b86f30e36 0x6b64a1831304d6) (w 0xb5c56f81511459 0x6406682810f46 0x320407180e1035a 0x171c1f287a704d6)))) (q (q (q (w 0x1943d6852500a6 0x245c228891887cb 0x14942b28c150b32 0x2a041ea80650f5a) (w 0x31c2fe87b30f2e 0x1e8c3d2876f019a 0x171c145824d1d7a 0x1eb42928053018a)) (q (w 0x187a126c15700ca 0xdbc01882b71326 0xbec3238b970652 0x1ab45e284b9020e) (w 0x1a3c24985150d62 0x220c2cc84750812 0x193a22cc52502ae 0x1a445328b730c66))) (q (q (w 0x102430a86ad17f2 0x93422c855b0b12 0x1ea40ab890b1106 0x31425e83d507ca) (w 0x1943d6852500a6 0x19a451f424d8f6e 0x13ac3c584b514ba 0x14c062824d0f56)) (q (w 0x1eb43d885250f76 0x1bcc06a424d80ca 0x6414043e58da6 0x68c3d9445987ca) (w 0x378a2b2c16102ce 0x53472845898916 0x37c3cc8ef70c3f 0x12041b984c7148e))))))) (q (q (q (q (q (q (w 0x14cc45d84bb0cda 0x241a323c0650f5a 0x1b6401e80e514f6 0x1e8c06680c7112a) (w 0x1eb406285c70c8e 0x17f4145854b00ca 0x15e425e83d509f2 0x14cc5dc40e58f6e)) (q (w 0x191e0f780650f5a 0xb8c04f865f0501 0x14bc2ff8408813f 0x6ec55582330a3a) (w 0x1e942b28cbf14ca 0x334063809e8edf 0x1eac2b286470f46 0x1943d686ed0f4a))) (q (q (w 0x5f40d0876f0f52 0x1e9407287ab03de 0x1943d680530dda 0x314c617409f8f6e) (w 0x12ec332828105ae 0x14cc45d80110032 0x1eb406287a307ca 0x114c281875a81cb)) (q (w 0x16042be810d08ae 0x13e407280cd0db6 0x15e403284bd07aa 0x9ac2a588db0b12) (w 0x179c1f48e2881cb 0x264c31981610ca2 0xbec17a8a650502 0x436130826705ae)))) (q (q (q (w 0xa0416b8c5d06d5 0x4343d282b70aca 0x229418583130f52 0x1e9c13580e50f56) (w 0x9342bc854b013e 0x1eec03287ad00a6 0x3ae424584c6813f 0x2ee40f740e587ca)) (q (w 0x16c0de410d8a66 0x7bc44a817d0db2 0x31c145854b0b8e 0x59c08687a3019a) (w 0x1e9437887b30bf6 0x32f43d884bd1a8e 0x19c443e87bb00a6 0x1943d6867309de))) (q (q (w 0x43c704410d813e 0xc640bf892c849b 0x152c126858084cf 0x30d437887b304d6) (w 0x1e8c3af87a91126 0x13bc08687a7108a 0x19c425e86730cea 0x1eb404f8cbd0f62)) (q (w 0x1eec02980c500ca 0x328c4a8824480a7 0x27e02980650f5a 0x436032884f0f59) (w 0x2b7c1858c950f45 0x4343d48cef1e0a 0x1943d6809f0f62 0x29a04fc0530d1a))))) (q (q (q (q (w 0x110420440a7811e 0x2aca122c415021b 0x27c4704424d81c6 0x20bc302816707d3) (w 0x2a2a277cbc50d5a 0x140e3748777018a 0x23a414080190359 0x185c79141ad84d6)) (q (w 0x159635886b50d22 0x191e06380cd0dc1 0x3452376c39f1941 0x9ac70446478c8e) (w 0xe3c64d8c288de3 0x3346a1475f8c1e 0xa2413783848edf 0x147424984b28f2f))) (q (q (w 0x213e1358c08908b 0x2994204851d1101 0x1b3a431c6370c6a 0x2e2419b886307b2) (w 0x225628e840890c7 0x1a345c483d90d99 0x18d46a6889a914b 0x14740f184090c2e)) (q (w 0x1d244528ccd067a 0xf665c4868d07b2 0x3302485c1671a69 0x196c26249198c1e) (w 0x264e06286e892a3 0x22ca4f8c5f51b31 0x2e5a195c2fb0656 0x333c13c84b90016)))) (q (q (q (w 0x185c0fc864e9167 0x1f9417187be945b 0x10fe21f8a2c947f 0x333253dc61b0811) (w 0x1b6a1a2c68d068a 0xc5c3938acb00ba 0x35cc126826703d6 0x17bc29c892d037a)) (q (w 0x59c13581871bae 0x50422e857e80bb 0xca45a3857f8f32 0x14bc5194a818c2e) (w 0x2a0435a86af0a3a 0x1743da86c712de 0x1e8c3d9854b02ce 0xd1c33880650f76))) (q (q (w 0x159202ec7a504d6 0x1abe299814f05fa 0x192a02ecea900ba 0x28ec1b08653021a) (w 0x19cc25685bd0cc6 0x183c33a851d0a5e 0x382202ec05d1986 0x4361358539143e)) (q (w 0x16f24b7c533184d 0x1a3c5d24a1f895a 0x2e920d9cbc50366 0x2f8c31884ad178e) (w 0x28ce339860f17de 0x20c2540c3d90f75 0x20cc3ed882f1216 0x140c33284ee9067)))))) (q (q (q (q (q (w 0x12e41b9877489df 0x1ad43bac6650c0a 0x13bc16b8a8b8d62 0x1ab2277c6e9018a) (w 0x3824332865d19ca 0x140e0b385250a06 0xb5c5fc87750d61 0x149437480c50a06)) (q (w 0x14941b1868a8a07 0x12e406286888d17 0x3b3c224864e8eeb 0x385425c4aab88d6) (w 0x55c55545c38b86 0x2acc1b288829567 0x29945b989969567 0x2e241d0499785ea))) (q (q (w 0x332c21f89129617 0x140c3d9443f8c6a 0x2c5e2ac8a428a07 0x1d2203dc52500f5) (w 0x10dc4414b1b8aea 0x2e365328ea496af 0x78a5dcc3371859 0x1a443758e031922)) (q (w 0x2992375c60f0cc6 0x19ba5e3c2611922 0x16d4005859f04f2 0x31425c8373073e) (w 0x1ac430282d70506 0x101434784930d5a 0x193a1cfc1e10a4a 0xe7c204861508ea)))) (q (q (q (w 0x22ca1cfc261148a 0x9e400680bb0f16 0x1a3c24986ad0cde 0x34ac20442798a4a) (w 0xe7c31985a704f2 0x2e340f0826104d6 0x1e9c3d9828b0a4a 0xb2453841e19d7a)) (q (w 0x1024249855918e2 0x1eec5c4888109ea 0xd1436742798a4a 0x14943dd86350ac6) (w 0x149460386ec873f 0xb2430b83008973 0x124c28a86ad0d62 0x6ca164c5250d1e))) (q (q (w 0x188c70541b38dd6 0x33cc4fd46eb8a86 0x27ec1858dbe8ddb 0x22ce05c80da8f17) (w 0x27ee275846f0b25 0x1ac430a86650971 0x1a2e292868b17f2 0x3d02538c60515d1)) (q (w 0x31dc6504bc988d6 0x29ee2928ba514f6 0x34d41bb8def158d 0x17dc0b389331c12) (w 0x285c42d4c098b42 0x216e0c383a90bfa 0x34f250bc46b132d 0xc5c3954c5d830e))))) (q (q (q (q (w 0x1e2263bc6e118e3 0x2364424821715d6 0x6c1c286db1ab6 0x3824144865f0166) (w 0x353466540b385ae 0x1f9430286231136 0x334c62e8d351ab6 0x1f543fc880102ce)) (q (w 0xe147948802870b 0xe164318b890d1a 0xd1635583451375 0x14cc3f98e7d18e5) (w 0x35341a2886f0c92 0x30b458d8d28868b 0x1ac430b87f30d57 0x356c31183451136))) (q (q (w 0x436346810d0fae 0x2745ec830b19e5 0x1f741d481871ba6 0x2f4c431810d101e) (w 0x2cc44d410d8b8e 0x34ec69a84110c0a 0x1adc03281671c46 0x32a46ad40b38b42)) (q (w 0x2cc3eb87d30686 0x1fba1a2c5c717a6 0x2e2408683450742 0x1ac429987cc821b) (w 0x1f7c70482d705c6 0xe86346879f068b 0x9ac1d08f291071 0x226a1d0cb890d1a)))) (q (q (q (w 0x124c3028409087e 0x9a432e8d610b6e 0x1f7c1a287f102ce 0x2e2434685a717a6) (w 0x14cc6658a3e868b 0xb5c44d86b10c2e 0x340c37047898d1a 0x9b4137801b1656)) (q (w 0x38243bb82890cbe 0x1f4a3cfc5f902ce 0x1e241a8879f1cc2 0xd14677862f0616) (w 0xe1408683a110c6 0xf240a187ca868b 0x20bc41c87ef1546 0xe1408683a1068a))) (q (q (w 0x21241478854821b 0x30221a2cbd910b2 0x356c32f84890c4a 0x152c3d583859092) (w 0xf263d2869b0f76 0xf261e480530f69 0x153c2008d4b1811 0x388c1c2841106fe)) (q (w 0x109c41888331a76 0x13bc3f98837013e 0xf243ed8f17101a 0x1ecc08686710d36) (w 0x1f442998a8a821b 0x382406282d705c6 0x9ac3f18d6b1a72 0x197c6de818e870b)))))))) (q (q (q (q (q (q (q (w 0xb8c3cf890e8793 0x18454644ef8286 0x1f5604f87b48f13 0x1f523ebc8631005) (w 0xfa23eec5f918ba 0x1ac443782d70c0a 0x1f921f4c68d02ce 0x1cd4677862f1d0a)) (q (w 0x2cc2be84510fae 0x1fc23ebc7bb0bf2 0x2cc5218c6314ee 0x150c3dd85f90d1a) (w 0x2ce3d287dd0fae 0x1ba435680c51a2d 0x9945628d828faf 0x11440a08799159a))) (q (q (w 0x10442be8bab0f46 0x168469d8ae90c0a 0x1adc35780530f6a 0x152c2c081670bf2) (w 0x2cc3d287a907aa 0x2ce3d887b3021a 0xe842f58c5d0f49 0x2c2c3e94385870a)) (q (w 0x2b5c3df43a18fc6 0xfa43dd47d38fa2 0x1f442ba87d287d3 0xfa43e9c5330fe6) (w 0xe141d085f909de 0x10c43a943858166 0xa4448385d1042e 0x38c42a86c51362)))) (q (q (q (w 0xe862a58cdd0626 0x3921f4c34f0f3d 0x344c4d847539d16 0x70401b87531b5e) (w 0x13bc2c083e9127e 0x1943d285f902ce 0xe141ea83a10a96 0x1ec43d980b3021a)) (q (w 0x183c17d8f448167 0x1fca086c7a9115a 0x2d4c3274385932e 0x28ec33e86bf0c46) (w 0x1ea42a5860f070a 0x152c086857d08a2 0x2762086c0b31502 0xe162c1835908a2))) (q (q (w 0x1e621f4c46d0f31 0x193c1808e0704a2 0xe140a283e9145a 0x1eec2a586bf0c46) (w 0x22141a38775174a 0x1a4433e86650c1e 0x22b416b8bc50d1e 0xe16691864e8603)) (q (w 0x1ef40a18ce31859 0xfa629987e30fe6 0x193c20486350f75 0xd642c2823308a2) (w 0x3d5c61644ef85ae 0x1f443f987cd0fa6 0x50c27747538a66 0xb5c48c83e90ea6))))) (q (q (q (q (w 0xc04297851d0c1e 0xfa444d87ba87d3 0xc042998c0b0c1e 0x2ce3d880b3021a) (w 0x1e62086c25103c5 0xf920a0c7a30282 0x188c6ad43018b12 0x38243cb877687d3)) (q (w 0x15e405944ef82ce 0x1e5e76386be8ea7 0x373a3cfc65710aa 0x1ef626284c7007a) (w 0x23a23e9c01907c9 0x39f4452445988b2 0xa0400c83e50216 0x13d435882d711d2))) (q (q (w 0x1f76346826b00ca 0xb843628217137d 0x2bfc0d689430626 0xb8c06688e8835b) (w 0x1f8e0708e3a8fbf 0x236439482171759 0xb5c2d8480d9ab6 0x16c6307868d1476)) (q (w 0xf841ed80170711 0x20ce1868722802f 0x17a2437c5331109 0x11a464945e98cc6) (w 0x218e43187a888d3 0xc340f38a2f1235 0xa043da80c70622 0x1f7c17188e906a6)))) (q (q (q (w 0x1f7e1358143121e 0x1f7244dc5431eb5 0x14cc3da8a2f068e 0x218c04f87df0f46) (w 0x116613584588fbb 0x14cc44d85890fb9 0x218c04f87df0f46 0x34123efc9c90fbb)) (q (w 0x4f435781410a26 0x1ed41a287ab10c7 0x1eec2a5875300a6 0x14e3d487df0fba) (w 0x13142e88f6d0f69 0xc4c6f288550d8a 0x14c3ee87bb0a96 0x1e9c46787a880a7))) (q (q (w 0x4f44ff434580a6 0x6ac44787a9068a 0xd1602987a70ea6 0x39f4204856d152d) (w 0x220427a8f2d087e 0xe3c1f9443f9712 0x14c21f87a689eb 0x14c69f46c5868e)) (q (w 0x1f762c0854b0f76 0xa0c140801901c9 0x1e8c29986c48fbf 0x1b161a287dd0286) (w 0xec41a5c34b0fbd 0xec643384cb11be 0xfcc1fb84af0c3d 0x1eac039851308f6)))))) (q (q (q (q (q (w 0x12be29983a30752 0x196c42a8ae50695 0x13121a5c3b10cbe 0x1b143dd834b095e) (w 0x1d4c032809f0f6a 0x5143cc813d00a6 0xd143ee81430f46 0x152c21f87ba8697)) (q (w 0x50c3d185330696 0x1e9c1a283470fba 0x188c6ac405380a6 0x8f42388894868b) (w 0x183c1c78c65178e 0x1a6c04687ab1402 0x14c2f885eb0b8e 0x8f63ea87a90ea6))) (q (q (w 0x8f402985b10119 0x10542de434b8b8e 0xd2c3ea43b18832 0x1e9c1d087ba8697) (w 0x8f402985f10743 0x14a11ec7d50696 0x17c43d5434b811a 0x1ea221fc0530833)) (q (w 0x1d4c3ea843f10c6 0x16240d6443f847a 0x2214421854b11b6 0x1943e6853304d6) (w 0xe820d6c7530356 0x6b42f887a310de 0x14c11e808d0286 0x6b604f87a7087e)))) (q (q (q (w 0x205a11ec5f70f95 0x1ed21d0c8430be2 0x14e02984198832 0x19ac7ba81c30551) (w 0x16f47388be7087f 0xe3c1c9872f1d66 0xd2c30781ad00a6 0x1e92029c09f0ea6)) (q (w 0x317441741ad8a06 0x6b441887db0fda 0x1e921a5c60300a6 0x1ec3d587b510b6) (w 0x183c356866517ee 0xe4e05985250696 0x12be5598ba50b85 0x2fe41c987e505f6))) (q (q (w 0x1ab4332868f0cc6 0x2cc292834b0c1e 0x144e75585988727 0x227c11985431556) (w 0xc4c1a9813d186e 0x1a3c33e8bf905ae 0x1e9c292860f0d5a 0xe4c059834b00f6)) (q (w 0x2b9475782808167 0x216432f865b0916 0x9046fd434b9092 0x1d8c3a384630712) (w 0xf8420687290eb6 0xe262a8854f07be 0x12ba1c9c0530f61 0xbec33186650d1e))))) (q (q (q (q (w 0x1ea430788ad178a 0xe4c5e98525035a 0x2f4c0d68392881b 0x3b3c0aa8916835b) (w 0xea42a18389174a 0x1eac3da834b0eea 0xb5c2d4805300ca 0x2f143478665115a)) (q (w 0x39642e141558a4a 0x1ec0aa87a48697 0xe4c059828b035a 0x226203dc40d17a6) (w 0x3d3a059c4eb0a4a 0x13ac23c80b31792 0xe4c292807b0167 0x55632e8e3c80f7))) (q (q (w 0xfba0d6c493134d 0x7821c4c3f9008e 0x1ea4292805316ae 0x7860ab8d1e80a7) (w 0xe4c03d808d00a5 0x103629280b280a7 0x118e6ad86bd10b1 0x37cc35c84bf0cc1)) (q (w 0x28f2257c5a11ab6 0x1f8c5d445b19552 0xc3422f87270dc2 0x9e61cf82788d73) (w 0x320425780b30f55 0x149413582790626 0x2ce02983930f66 0x1af469983c91091)))) (q (q (q (w 0x23640d5830f08c6 0x2694164439f8c4e 0xf2644185128593 0x4f40a88d5306a5) (w 0x14941a382c90792 0xe7e1cf8d5a8593 0xe7c6f985430591 0x9e43d9840d0f56)) (q (w 0x2cc1c9805300f6 0x14940d98bc480a7 0x6ce32a8d588167 0x14c03d80b30725) (w 0x111c09b40538f6a 0x2ce19389b880f7 0x17842f180510799 0x14e04f805284f3))) (q (q (w 0x1f5a164c0b107c9 0xc4c6f943278bde 0xd642448ac88727 0xe7e0a18eef084e) (w 0x1eda02ec05d0f51 0x1ec41ec805d00a6 0x1024171839e80bb 0x14cc28e852f0f46)) (q (w 0x18141b98377064e 0x16840b38ae90b72 0x17d434d87b30f76 0xf643d887a50f6a) (w 0x1f8202ec7ab00ba 0x140a193c053197a 0xc9e02e83270bea 0x14c1938cbd107d))))))) (q (q (q (q (q (q (w 0x32f4409432780ba 0x17602e8053064e 0x172193c6290c3d 0xc5c361439f813e) (w 0x152c1c943c98d0e 0x103628585368727 0x48408b84170b1a 0x139426a4463815a)) (q (w 0x25740f144af8abe 0x1a4c34a8b2d0bc2 0x18bc52d86cb0cc6 0x59c2ee45038662) (w 0x16e62f985d28a27 0x177624884df09a9 0x193a30fc14513d1 0xd8c5328365149e))) (q (q (w 0xd9630a86b51b6a 0x279a314c63114d1 0x240c251468781e6 0x1ca60bf8e248d8b) (w 0x16562ad85170b29 0x1d4e5d5842b12a1 0x6923b1c18b14a1 0x1dd62f185e100a2)) (q (w 0x1dae41084790ed5 0x20ac46881231931 0x165c2c9876b00ca 0x17b457b45938a32) (w 0x19cc2c9476b86f6 0x1f5e02987ac8b27 0x32643d747db80ca 0x165c2c987db0246)))) (q (q (q (w 0x23443d741238a32 0x48e2c987db0246 0x1eb22c9c7d70f5d 0x164e091859309be) (w 0x6541138dd90571 0x1f7619f82a90546 0x3b4a3efc0510551 0xaa2409c09104b2)) (q (w 0x204c4f5885d10be 0x4e426e804b079e 0x101c083832f01e6 0x48c27288d1092e) (w 0x7ca025c1570aae 0x280c3d648138ab2 0x164e2ad8592902f 0x172025c04b0f5d))) (q (q (w 0xab441084eb178a 0x27c032815713fe 0x6ac025868f0a32 0x1f82415c1571ed6) (w 0xcb43ec47e1865a 0x1f84156867709da 0x12c03281571056 0x12e02580650b26)) (q (w 0x17233bc0650f5d 0x27fa3ecc5251a3e 0x1f863eb8821055a 0x1f66196809f0fb2) (w 0x359451d860f142d 0x1f663ec8bc50fb2 0x170c1b08aab1749 0xbec53286a9144e))))) (q (q (q (q (w 0x199c331832d0096 0x149445686650a4a 0x276a2e1c7d90f5a 0x149402e84eb1a36) (w 0x1f642e1809f0fc2 0x2e5a02ec157065a 0x1eb46bf8bf91122 0xa940ee82fb034e)) (q (w 0x3400580ed1d12 0x170e02e87af04ee 0x137c6f480db14c1 0x14942e587af0922) (w 0x170e02e85c30f5a 0x2ce45bb8a0d001d 0x137c6f4868b18ae 0x172e3d7804b0922))) (q (q (w 0x1eb2345c55d1d9d 0x170e02e85c30b96 0x27f21b1c3630d69 0x36a463a45cb855a) (w 0x137c6f48a7b0aba 0x1eb402587af0922 0x17675e805d0b86 0xaac1ae88c314c9)) (q (w 0x170e1bd8af686bb 0x377a354c4450c9d 0x1720ffc5bf03fe 0x2e0400747d98cee) (w 0x11941dc83c11b52 0x1eda1e0c55d09ca 0x1eca232c7d90b96 0x1746dd87a51b92)))) (q (q (q (w 0x1eca3f0c52d1d7a 0x36ec415c7a50dd2 0x1f84232829900ba 0xa64415483f9d7a) (w 0xa6675e87e108ca 0x484211868b0811 0x38dc0ae8299018a 0x12c3f0883f05fa)) (q (w 0x3cc57e42998fb2 0x18740ae87d9140e 0x22a345c2fd1c6e 0x9e08e811b004e) (w 0x2bf443b87dd14c9 0x55c19780f3026a 0x172c025868b0ac2 0x5b2045c2990fb2))) (q (q (w 0x26045e945cb85d6 0x17544c087b48d17 0x34540c081bf0422 0x2a44141875700b6) (w 0xdd432f865b090a 0x1b740b284a70946 0x1eac20487a3084e 0x36ec24e868b0f4a)) (q (w 0xa6404585290a5a 0x1742328ebd0096 0x13942ae8bbc80bb 0x287423783648117) (w 0x1f6402e84e50a52 0x6041e084088303 0x12e02587d900ba 0x300202ec5570245)))))) (q (q (q (q (q (w 0x6b2091c56102ae 0x13441e841818a3e 0x18ec1e285e0835b 0x2e1c37784c48533) (w 0xb9c16d8d8686cb 0xf462af8a9685b7 0x119674d805103b1 0x135a237c2ed1435)) (q (w 0x1346332867d1782 0x2b62072c30101c9 0x1fa2180c9a315c2 0x2dca345c7eb00ca) (w 0x1bbe5f5836f04ea 0x17123ecc2e51c11 0xa0c0b08659123a 0x36523eec2e50512))) (q (q (w 0x206a3f0c403082a 0x12ba415c06500a6 0x247a257c55f10c2 0x183c5ef483f85ca) (w 0x21562af89129087 0x37d242dcbab1735 0x1a3451d48638036 0x32c0698a9e90df)) (q (w 0x10bc380487784d6 0x111c2268cf69103 0x32c723444d8272 0x226e1d686da9133) (w 0x227e0c683ad0bb1 0x32c452c4870945 0x18d41e784dc9187 0x233e36686cf0cca)))) (q (q (q (w 0x128a46fc43d079d 0x2e742e949039342 0x157c4f349198baa 0x247620b85969237) (w 0x32b22cbc5170b2d 0x3c241e6495181e6 0x3cc19782a89303 0x26960798a4a932f)) (q (w 0x1a4c34a893d0bc1 0x24f6521862f0cc6 0xd562d08e3d06a9 0x269e2d08e3d1725) (w 0xa1a4d8c3bb1705 0x23fc704428791fe 0x26ee1e2862891ff 0x26fe614838f1939))) (q (q (w 0x3a221fccb5107f1 0xf1450449419282 0x27662918c4c9393 0x1ca24edc2ab11c1) (w 0x10ac23049e985be 0x23fa230c5850b02 0xc0c0904a0185ca 0x155c64c43038232)) (q (w 0x28262b58ba49407 0x12d250bc3bf1cc9 0x13a43394a1b8a3e 0x22be01688ae943b) (w 0x1612513c2e91879 0x101c29e4a2d963a 0x8b40f14a3f8806 0x15ac5bb84d8949f))))) (q (q (q (q (w 0x3cc2488c5715a6 0x298623b8b8a94a3 0x2e1253bc4771e4d 0x2406d4a819582) (w 0x5660ac8a289517 0x194c3288205149d 0x54c1b74205858e 0x29065208bdc9453)) (q (w 0xb4a527ca1106d9 0x15cc58f42d38182 0x2a463118b86951b 0x284417c86331305) (w 0x2a8e080813685f3 0x2aa6510824f1421 0x2602555c975029e 0x169453485e300a2))) (q (q (w 0x1444b44a699a22 0x1cca4b4c5e10bc6 0x2ace33187338cd6 0x2f2a05fc0c1017d) (w 0x29945a940c188e2 0x14343374ac1849e 0x2ee05c80bb09ae 0x2e94286c61117c5)) (q (w 0x2ec464183ce8cdf 0x2b2607984dc958b 0xf32566c17311ed 0x2ea256bce9b08ca) (w 0x19943584ad995ca 0x2bae00d892095cb 0x2bde31a856f1225 0x1b0a57ec3750941)))) (q (q (q (w 0x10c41ed47978f2e 0x10c62a684530d7e 0xf6c1f18039076d 0x26960a689a4876f) (w 0x2c6e2a684530af9 0x2cae13b80ed0549 0x13d603583bd09e9 0x16ea59cc0d910d1)) (q (w 0x38f436045bb83da 0x1c04173831a96a7 0x1b0c5c3821b1d4e 0x2d5e3ab873f0cfe) (w 0x13da545c00d1515 0xe6c58444f78a3e 0x33341168912970b 0x37125c9c68d0d9a))) (q (q (w 0x107c1ce48b19162 0x10a43a9402b8056 0xb1c0fc82208ea7 0xaa44f5813083f3) (w 0x2622110c27501fe 0x21343cb8ea70436 0x262633f854f1b06 0xf361e6844316dd)) (q (w 0x10225b7c3c31d0d 0x3a1a5cbcba50536 0x14bc35943cb8796 0x19de33b87ac9737) (w 0x1f0a5cecba50b79 0x2026404881513ca 0x2a2a4f2c0290849 0x124c25b84b30a3e))))))))) (q (q (q (q (q (q (q (q (w 0x108c20f8be2896f 0x2b9e2428ae69753 0x2eae28b85230811 0x1a9c107840f0e01) (w 0x2ff4570835906a6 0xe401b89c2975b 0x100c2028576806f 0x2f8c6a88842880b)) (q (w 0x197c6aa45778c1e 0x56e0ad8c149387 0x2ec61498e8f0529 0x1b844bd83791ce5) (w 0xde63138a150e56 0xb9c1a881eb0d41 0x9c46e88432977b 0x16c42a78379097e))) (q (q (w 0x28bc1d4884d04fa 0x2124244837884e3 0x9c418b86bd0b12 0x33c2138c3a9145e) (w 0x2e1a1bcc97b081e 0x10ce426840f8436 0x6b209bc0ff026d 0x158434341ad809e)) (q (w 0x1a1e29189fa8b63 0x2312409c6931025 0x139450b48c58562 0x261e2fb898693f7) (w 0x812226c5750899 0x53452541f983f2 0x1f8620e87e0840b 0x21024d8c4031361)))) (q (q (q (w 0x2bd250bc8150be2 0x17c43f84a4b88f2 0x1943dc4bc18fce 0xba40678d70978f) (w 0xdcc3b68922819f 0x22e4330476d85ca 0x29ac4de830b01be 0x3ac245cc4830cfe)) (q (w 0x360c33f88b91c66 0x1ee424184c50aa2 0x18444f28ede937b 0x284408180b293cb) (w 0x2bac25140b38d2e 0x18145f141038942 0x395c2e387bd16f2 0x153c0814aeb8906))) (q (q (w 0x383c1b98aeb1793 0x19fc71985a907aa 0x2f22575c4831cae 0x2bac3dc4bc98906) (w 0xe342864aeb80ca 0x2de45d08b3c9797 0x2e8624183fd1652 0x2f9e5e585a51ecd)) (q (w 0x1eec58bc693162d 0x3d82575caeb17ce 0x40a5f3c51b0ab6 0x1ee433f8e331cae) (w 0x16a41ea848300ca 0x310a5f5c7bb09fa 0x11e475b8c018a36 0x393c0674c098ab2))))) (q (q (q (q (w 0x32624184a30192 0xf540648be70f45 0x1ea42d487b508f2 0x120c5758beb1812) (w 0x3263d380650f72 0x2fec0fb89b70b89 0x1564366833b0c26 0x120c0648beb0d26)) (q (w 0x33e0358b248193 0x1c9450a82db19fd 0xb6e3ab8ecb0c4e 0x2e1a4dbc6051c09) (w 0xcec53645c98b92 0x2f9e19d8d0e964b 0x9843d3883f0f51 0x10225f5cedf02c2))) (q (q (w 0x304604c7bb1912 0x158c7704c0b8192 0x302c5f587bb0812 0x158e3d28bc70192) (w 0x9845e48a911489 0x2ef416d4a4587aa 0x29143d48b550626 0x395c3d387b50f4a)) (q (w 0x158c33f8ba11c66 0x2bac2d483d50906 0x2bac003877d178e 0x7dc76f840885b7) (w 0x184c4b08bfb0c6a 0x1eec2b38b2508f2 0x1ef2064c2db0192 0x38cc72b8bc90b92)))) (q (q (q (w 0x1c064867f1742 0x2f1c2d483d50906 0x2de45d18ba08193 0x32404641f7800e) (w 0x159c49e42db800e 0x1eec5c8897a8ac7 0x1943dc87b30ac6 0xb6c06480070906)) (q (w 0x326064800717c2 0x198c4b6821f0bc5 0x2c5c756896085b7 0x21e4366493d8c5e) (w 0x1a4c2ac81cd03a6 0xe740048409004a 0x5c4329846b08ea 0x92412b86130e5e))) (q (q (w 0x1f3243cc93d17a6 0x221a49ec7c30be2 0x1c064849d10f2 0x127443c856714da) (w 0x22aa522c0c9000e 0x3ac43304a9181a2 0xe8c31188b895d7 0x232245cccc51b26)) (q (w 0x1f9c200837d198e 0x38cc72b854f1172 0x197432c848306ca 0xcc03287b904de) (w 0x188c4de48b9833a 0x1946628d930746 0x1d5a464c5a90b8e 0x36e41b2854f8a9e)))))) (q (q (q (q (q (w 0x19fc71986610b46 0x22e446487e70fea 0x171c24180650f76 0x153a45cc19d0b52) (w 0x19842d183651cae 0x171c241867f1c66 0x9ac0ce85a9178e 0x1eec0648a451172)) (q (w 0x17f43d54365948a 0xd943d280c9000e 0x153e2fb87b286cb 0x1eac1b285a3800e) (w 0x3243d543658192 0x25ec668860a9173 0x232633f8cc70f0a 0x153e003854f1171))) (q (q (w 0x32425e8c250f4d 0x1e942a785a506ca 0x120c6aa80070bfa 0x1eea1b2c0c90f56) (w 0x232443848b9948a 0xd9433f8e330b52 0x1943dc88b90a9e 0x1eac00385f10f6a)) (q (w 0x7c448f43658192 0x3d322a7c2ed1c0a 0x22e64fd89bb1416 0x232641789331061) (w 0x20724dec46b0811 0x109240ec82700ca 0x6ea212c0890c32 0x29d451d4a0b95b6)))) (q (q (q (w 0x35c6334a3b8c1e 0x254e1568952948b 0x24762b0891d1445 0x288e0328053103d) (w 0x102253ac55d150d 0x10bc72a4a879d9e 0x10b42158b8695b7 0x2d564978c2e885b)) (q (w 0x2e46109821b0bb1 0x2b5a2cbc55b0b2d 0x106c5c143098612 0x146c28a4ba187de) (w 0x145c5fb4ba38202 0x331c6d74bbd8926 0x2f26135848313f2 0x290235ccba70d71))) (q (q (w 0x15b43664a418c5e 0xd401b4bd38d26 0x247c32388aa806f 0x2d465a883f097c3) (w 0xea42a58bdb1be5 0x1214243837c97b7 0x13fa5f5c4a70946 0x121c2008cbb0e06)) (q (w 0x1882243c65f090a 0x10ca103c2070846 0xcdc58044238a96 0xddc4cf83e28867) (w 0xe961d28b0e8c43 0x432381c9c70525 0x8c47b410d84ba 0x192a4cfc669193a))))) (q (q (q (q (w 0x15cc5ad49c78c26 0x167c1a286ca961f 0x182c5bc43458cc6 0x27525fbc7850802) (w 0x2f0c36849d58102 0x24ea5e1c6650902 0x1b42605c1e312da 0x8222efc4dd0bbe)) (q (w 0x15cc5694c158056 0x1d4c2004c2581e6 0x2eb65d68584985f 0x176610682110bb1) (w 0x136a5a2cb450af9 0x11ec5264c4389f6 0x2d945c34a4d84ca 0x317618886de989b))) (q (q (w 0x1932631cbb915ad 0x188c7374c678c22 0x31d62238e1098e7 0x1dd20bfc17f1415) (w 0x25ba505c62f0b4a 0x33bc414496f9a2e 0x320e23c8cb698f3 0x28aa648c0530f71)) (q (w 0x270c1264a2b8c66 0x278e28f89e29387 0x1022649c0df10d9 0x301c007466f8cde) (w 0x2aa655489749937 0x238446282251271 0xdc416381f907da 0xac4130867b06de)))) (q (q (q (w 0xac607d84a683f3 0x192c329822d0999 0x15cc76b422d86be 0xccc3098d24858f) (w 0xbe2199c35f0652 0x191479842f986c2 0xdc64ca836c86bf 0x1c240a3845b0c15)) (q (w 0xfb639686df0f0a 0x120c4fc889910e1 0x1a7c719860a899b 0x152c23784cd0f02) (w 0x2aca266c26b0cfe 0xe34060829b06c2 0xcdc5e98bb90812 0x1e8c26687bb0cea))) (q (q (w 0x19dc24187b9128a 0x127433984e90f5e 0x1ecc6c287a70f4a 0x19c435287ab03f2) (w 0x1eac48087ac86c3 0x34c18b8eb4871b 0x17bc69c86c31ae6 0x2aea266c167030e)) (q (w 0x374c3048e0902fe 0x9ac0b385ef0a72 0x143c103811c8a73 0xbe4604864b0a0a) (w 0x2d2c52d867516b6 0x1e8c29c87b50c5e 0x7e43d28347128a 0x4763dd84830b52))))))) (q (q (q (q (q (q (w 0x140c19883070ddd 0x81e15689531426 0x1eec103811d0f4d 0x336c706411d83f2) (w 0x27e43aa84cd124a 0x120c1358bc908de 0xa1a103c54b0cfe 0x254c5098dbb05ae)) (q (w 0x47410387a7055a 0x13a43d786770f72 0x59c1c6849d0ce6 0x1eac0fc87a506c2) (w 0x28546ed411d993e 0x120c4a2895683f3 0x28743d789010f5a 0x2e8a08ec11d0f56))) (q (q (w 0x2d1465d42078ab6 0xa1e33f854f109a 0x189c0c58d570439 0x872183c319042a) (w 0x854313818b129e 0xb7c55f42158632 0xd862088b9e843b 0x335c54e86a70b66)) (q (w 0x273c32b80d30942 0x1b421c6c26b0d46 0x16cc5cf44cd8bd2 0x22ac4cd84a7003a) (w 0xa5410986fe8a1f 0x326229cc26b10da 0x148c453455b8ad2 0xef61de83ee8b67)))) (q (q (q (w 0x2b222f4c4e114a1 0x112c09845ef8ae2 0x9bc6f0444b826a 0x19ee2af8b248c8b) (w 0x3812352c2ef0f45 0x3243d746ef85de 0x1bfe09180c98f5a 0x1bfe37f852303c1)) (q (w 0x323a3aac3bb1cc9 0x13ac5df478186e6 0x1e16064840902ae 0x3243c2851703c1) (w 0x13ac2d941e18246 0x20a41b2881e8b67 0x1eac37f81e08f0b 0x26342428b2083c3))) (q (q (w 0x7d40b384a3094e 0x19fc4cd86a30dba 0x229e17e8b468dff 0xc6a44bc2ab112d) (w 0x7c414448c58e72 0x28da470c2ed1c0a 0x53c1278b731422 0x213454c88ec924b)) (q (w 0x254e5bb84dc9273 0x20a24abc021001d 0x20ac41249959446 0x1f6e3ed87ae9057) (w 0x5260a783d70291 0x1e943d9890b0f69 0x59c6dd86dc87af 0x17a43d287b30f5a))))) (q (q (q (q (w 0xcbc44b87db0292 0x1eba0a4c7ab1e2a 0x68404f85e7077e 0x29941eb88978c66) (w 0x2b440c481ba87af 0x104413680d109de 0x59c3bb8e090512 0x1e943d987a30f6a)) (q (w 0x1eac44b83d70c06 0x82c17e82d70d36 0x1f6a1ebc14914ca 0x377c114866b15f2) (w 0xbec19783d70c1e 0x33a114c14914ca 0xd740ca8f191b66 0x93c11482ab065a))) (q (q (w 0x1eac0a48a6505ea 0x52639188c4819f 0x8a62a58423109a 0x1942127c5771985) (w 0xc4779432d92d2 0x28cc1f5824e86bb 0x13be33f8bb487af 0x3644301ccfb0f75)) (q (w 0x2f7431186028fb7 0x118a44bc5a518a2 0x16fc66081ff135a 0x2ac44d241ff8b4a) (w 0x5340ff86130c22 0x13a41e5861f0f32 0x18c43d287a30f5e 0x3147a5849d06be)))) (q (q (q (w 0x1f6c44b82e5139e 0x2f746a3862318a2 0x7fe33987b90b4a 0x1e9c0ff8d4707ad) (w 0x93e6a3824e83ff 0x184413a88f90811 0x3cba1ebcddf03c6 0x184c0ba85bd1ed2)) (q (w 0x19cc279897d07ae 0x93c402867f165a 0x36142d28c51100e 0x118e67d87fc87af) (w 0x2f74318857907ad 0x138c23143d78b4a 0x28cc4028bdd0c46 0x19cc2d28c51100e))) (q (q (w 0x36140ff8d4707ae 0xa7c26c43d78f4e 0x19e467383bf092e 0x2014204846309d2) (w 0x351c1eb83eb1796 0x31446c28631100e 0x16945ee86230f4e 0x15b476841ff83fe)) (q (w 0x118e273805c87af 0x93a1ccc3990811 0x19cc66183eb143e 0x1ec2127c5a50c1e) (w 0x13bc41b43eb89da 0x1ec31444d98ffe 0x3fc1818e6d0b0e 0x120c4a287c11daa)))))) (q (q (q (q (q (w 0x18a203dc7fb0ffa 0x146c09b8409088e 0x13b634b8510826f 0x161c09b83050a7e) (w 0x1f4209bc5a50b1e 0x54418144ef89de 0x1eb47a584ee89e7 0x39c403d813709e6)) (q (w 0xb40f184d909ce 0xa6c30286130052 0x36145f18c6d1846 0x1ee42d28b2d18a2) (w 0x3cba014c3eb049e 0x29a203dc5bf06ba 0x139c2c685910c86 0x102414e84ec826f))) (q (q (w 0x260418284490bca 0x1694181859914d2 0x544182429b8012 0x178c14f813a8607) (w 0xe643148631088e 0x16941698697059e 0x101c6f38a04853f 0x301416a849b053a)) (q (w 0xa6c2c58303053e 0xbc0158675049e 0xe74004800b04ea 0x78c16981370c22) (w 0x13c4596807b0c26 0x301209bc5a509ce 0x45a14dc6970a0e 0x126c29f893b0596)))) (q (q (q (w 0xb4c09b858f0536 0xbc1ce82750016 0x1ec309861103c6 0x2cb427884e70056) (w 0xa43d8824f0b4a 0x1e9c3398d8507d6 0x2e3d38d4703fe 0x1ea2014c167151d)) (q (w 0x1584627402f855a 0x1f1403287c680f7 0x7fe09e8584826f 0x4ba127c2e50eed) (w 0x10246be852b010e 0x1e8a043c20702a2 0xbbc5a7412f9e96 0x27c3d7429b82ce))) (q (q (w 0xa7e6258676853b 0xbc14f824f0f71 0x1ecc3d6837b0bf6 0x1ec465e87a50016) (w 0x39aa127c675055e 0x26c41448dbb1ac6 0x93c43f87ab08f2 0x59c14f87b905ca)) (q (w 0x1e943d987ad005e 0x1ec465e800b0ce2 0x93e3d38675055e 0x71e2f381c713e9) (w 0x36ea156c59f0a25 0x2cb4318894b128e 0x1e943d982ad17ba 0x2c3d38c0f049e))))) (q (q (q (q (w 0x19cc27187b90f5a 0xa743dc424f8f56 0x19dc3dc424f849e 0x93c48084e9053b) (w 0x2804017424f8ce6 0x303c00587a50f66 0x2e3d3824f0cea 0x179a017c2e51539)) (q (w 0x45a127c631078a 0xe7461142ad881a 0x45e5d48116859f 0x12ca169c2e511d1) (w 0x47a16ac49109c6 0x14c40448121024a 0x102470189f4823f 0x29042b68575067a))) (q (q (w 0x132a181c62f16b6 0xfda19ec0e30756 0x9161fa85e7048a 0x2c1818c550f75) (w 0x6ac33888930607 0xd746c8867286bb 0x19cc04f8d8a86bb 0x1eb4338835d0f72)) (q (w 0xe6665e87b086bb 0xd7633a87ad06ba 0x117c07180190dc1 0x35cc14082831b7a) (w 0xe76135892d052a 0x247a1d5c67f0825 0xeae17283ab0b56 0x18043bd87691831)))) (q (q (q (w 0x158c3dd867f0756 0x171c33887a90406 0xd74241800b0356 0xa743d88c350f5e) (w 0x21da101c35d093a 0x250c14283ab8076 0xfae13583131902 0x1ebc61a83030f51)) (q (w 0xd7424e86770f72 0x249c20442038406 0x18540cb824f0607 0xfde1018cb51ea6) (w 0xa42206cc4b0405 0xeae13582930756 0x1ec447a8b0f0f75 0x2dd2206c203081a))) (q (q (w 0x32044a180df02fa 0x2c4aa824e8827 0x24c41fb44478406 0x1e8c6dd88e287ef) (w 0xd74135844707ee 0xd7620687b90016 0x133c2b481c70811 0x1eec3178b5b15ee)) (q (w 0x1ec433a867306ba 0x80c20687b91896 0x71c61a87a8838f 0x19cc27387b0838f) (w 0x1024318832c8407 0x46c28d852b0b1a 0x314455482f9017e 0x36ec0ae85130b3e)))))))) (q (q (q (q (q (q (q (w 0x1a6c145894b018a 0x71c3d285a9093a 0x19c4339887f0016 0x29a208dc7b10406) (w 0x2c145832d0b1a 0xcb633986750b4a 0x284406e8117059d 0x2dfc319800d0012)) (q (w 0x1e8c0ae80bf065a 0x1a6c1458483128a 0xc242d281c7093a 0x1ecc3d7800b07aa) (w 0x80c3d8811b023a 0x3764e587b0817f 0x127414f40bf817e 0x2fc3dc87b101ba))) (q (q (w 0x2c1458f2a817f 0x2fe05f80dd838e 0x306a08bc2070811 0x7744c1411b8c76) (w 0x27a214fc9690eea 0x17ec44542cf85da 0x1ee41848602865b 0xf545f78623013e)) (q (w 0xdb2184c0bf097a 0x188c185829f0e66 0xa2c67d8b4d109a 0x152c3dc800b038e) (w 0x1ea40a782f9017e 0xe7c3dc88fd0f46 0x59c005826b07aa 0x71c3d283090f66)))) (q (q (q (w 0x2902005c7ad0cea 0x2fc00587bb066e 0x1274773400b8f52 0x2fc2bc84bd0016) (w 0x53c1b8400b87aa 0x3d2c3d1829f9422 0x18cc3dc87bb0cfe 0xd7c6618c510c46)) (q (w 0x1eb40e385a517de 0x2c3d787a912ca 0x59c19642f9817e 0xbe4196c7b30613) (w 0x25943d681c70f4a 0x14da17cc00b0f5e 0x296c5ad89f50ad2 0xd764b285790c5e))) (q (q (w 0xdc606580d3059d 0xd7c3118633053d 0x19fc3d985a517de 0x14ec1ae87bb0612) (w 0x71c3d285790f72 0x1ebc4b287ad017e 0x2fe17c87a90016 0xcb214fc1671115)) (q (w 0x1eb417c80bf0aee 0xf5400587af12ca 0x1ea408e81c70f4a 0x2fe2498a1a8017) (w 0x2e005834701b9 0x2df206ec0f70221 0x14cc3e340f79702 0x10c02682448223))))) (q (q (q (q (w 0x9160ab891c838f 0x1a8217cc3751975 0x1ee2184c2ed1d92 0xc3462e432d91ea) (w 0xd7e086801e86bb 0xfde24b856b19bd 0x103633883471125 0x1d6a223cba50965)) (q (w 0x336436d8d9b0c0e 0x195c34080c7019a 0x335c35188e90d4e 0x27b224dc26b05de) (w 0xbbc24d86a30852 0x193c33e86e689b3 0x16bc08144e98d92 0x40e2418e330d3e))) (q (q (w 0x3062276cb731569 0x8a42d084ef8912 0x2d143048ddb0e02 0x108c67d867f12f6) (w 0xfb2114c8ed1d4e 0x108c753822913a6 0x25ec0fa8e0d0b02 0x1854181422991da)) (q (w 0xdbc168836a8607 0x213465d8b5685a3 0x10b42a6857c87db 0x29402388de89e3) (w 0x20663a8081139a 0xde43518b2312f5 0x2962a685470cfe 0x2c241cb84f70811)))) (q (q (q (w 0x1f60a688bd00fa 0x2f8a1cbc47511a5 0x1b2a279c60f174a 0x2d8227bc63718d2) (w 0xb944e745078ae6 0x101c2b48ac48a23 0x14de32f83088a27 0x350a29fc34317a5)) (q (w 0x207a1c1c38311ae 0x13b22b1c8210016 0x32941444587930a 0x58c144458d81a6) (w 0x164618b8ea08b1f 0x184432984150b89 0x152426c857c8b33 0x194414449b8936))) (q (q (w 0x124422344d98ac6 0x146c0ad444789be 0x304c434415b8ab2 0x16ae2b086868ac7) (w 0x10222d7cc071165 0x139405c88731406 0x139464d45ab8b56 0x12d42d5889d0922)) (q (w 0x1ee22d5c49109ca 0x3ac439460191da 0x16ac29185170812 0xfc46c089568c53) (w 0x21d400743f18962 0x22741dc849107e2 0x11e431485ab09ca 0x145c29184090aba)))))) (q (q (q (q (q (w 0x5446be43f18b56 0x32c403484ca8963 0x145e65d8a6a80d3 0x16ae34985690d91) (w 0xbb40dd81eb1c09 0x314c6bf41eb82c6 0x18a61f88bf91bd2 0x1ec4025c04b0f4d)) (q (w 0xc5418c87a90f72 0x266c550850e862b 0x18c60b18e968a1f 0xb9417181111059) (w 0xb447868a208223 0x190e1ae8e6885a3 0x19e606983ab123e 0x1a06172876d1345))) (q (q (w 0x85e10b821b1259 0xa9a10dc86f104d 0x4443fe46879ce2 0x1a8617789ce8223) (w 0x1612364c2ef0d4d 0x11e423d87b10282 0x1b9e1c783ef08a2 0x142461488af1809)) (q (w 0x68c5e5853d0926 0x12f40298a3f07a6 0x1a82284c5790dce 0x21142044733818a) (w 0x1ee4646838f18ae 0x1ebc67587a30e66 0x149441545098a12 0x1da628487b08e67)))) (q (q (q (w 0x57c614802100e9 0x8ac641859b133e 0x1d63ca8479071e 0x1c4010899f1851) (w 0x1f743d4415f871e 0x1ee4062875500ea 0x57c0078c6b0812 0x1da43ca8bbd0a46)) (q (w 0x1424373838f0e66 0x1d41f887b080eb 0x19cc3db40758a12 0x1e5429e407580ea) (w 0x26fc334806b14c6 0x2a2c25b8c290ebe 0x1d61c780750012 0x19a424a89c501b5))) (q (q (w 0xe3c03a84b30976 0x1ac62d840880eb 0x124c64e800f14c6 0x12cc4eb8a450cd2) (w 0x13d225bc075071e 0x102464e800f08ce 0xef224ac38f092a 0x30a21dec40908ce)) (q (w 0x147c1de849510d2 0xe3c03a84b70a62 0xef40af83f8877b 0xe3c03a84b70a3e) (w 0x60470687ba80eb 0x16143d784090282 0x11c4233847b09c2 0x1eba0afc07508a2))))) (q (q (q (q (w 0x183c17843bd80a6 0x124c20442f18c0a 0x13ac0af87b087f3 0x984060415f80ea) (w 0xfcc2228648896f 0xaa227ac38f0046 0x10e1f980450086 0x198c3498a630811)) (q (w 0x13e02787de8a13 0x14f603a84eb0f61 0x1b9e03a84e10f5d 0x4466488c650221) (w 0x122470c8b4507d9 0x19843d787b50a96 0xa04088867f0a9e 0x9ac45580c51a12))) (q (q (w 0x14f40af807509c2 0x16f42cf866917c6 0xe3c17885c502c2 0x1d4c11487b88223) (w 0x14c2a58e0d11e6 0x1ebc3d287b510ca 0x2f8c29e807509c2 0x446088838f05e2)) (q (w 0x61c0de82c30bad 0xe3c3d287b510ca 0x18144ac422982be 0x8a432a859f0b7a) (w 0x1942114c053071e 0xfcc02a81bf0466 0x2abc2ea83a30c46 0x1e943da8865030e)))) (q (q (q (w 0x8a40b088f70b3e 0x2bd2114c15f071e 0x1eec50581d9043e 0xa2c088815f0452) (w 0x19242248894843f 0x183c5c4895f110a 0x87c3734229871e 0xb0e0b0883e843f)) (q (w 0xbc631a8575166d 0xe3c10f872f110d 0x2f4c20442f185e2 0x221c76f82f107db) (w 0xbc61c7821f0e5e 0x126c3d48c310f45 0xb5c0d587b90586 0xbc413581610502))) (q (q (w 0x1b9c029821f0a7a 0x1252178c1110f76 0x147c60444498926 0x1e8c06282611a12) (w 0xb0c24d88ab0f52 0x2b340b084490f72 0x14c17888f714c6 0x44410f81ab0dce)) (q (w 0xc144dc41118a7a 0x14142858b411162 0x87e19d86930a3e 0xb940b089ef0b89) (w 0x14c3dc838f005e 0xb0e03a84e10f5e 0x1adc10f84b71811 0xbc6130838f0e5e))))))) (q (q (q (q (w 0xc162c0813d1271 0x98417887bb0a96 0x1ee416187a9111e 0x13843d787a700a6) (w 0x6ac088853d00ea 0x87c3b986ca85e3 0x25ec3d487bb066e 0x184c3d382c30f72)) (q (w 0x23dc2e286630c0a 0x4441c78edf1d66 0x188c31a8602843f 0x13d449b87ba8913) (w 0x8c1f984431682 0x10242448d9702ee 0xbbc3d185310a3e 0xb0c3dc87a9153a))) (q (q (w 0x57c270838f0f5e 0x58403a82f10a7a 0x1d427083bd043e 0x44608887a6843f) (w 0x6043d48bb90811 0x1ee435087a30fba 0x57c11480c5071e 0x145408388b08453)) (q (w 0x2f92083c6930ada 0x3b7c4f2843f0172 0x57c1c7822914c6 0x8a60888343043e) (w 0x10241158635166d 0x68c76f88f707e6 0x8a4004802d0042 0x57c270838f020e)))) (q (q (w 0xd0c03a84ab043e 0x3b742e241078222 0x41c0af838f0c26 0x10e0278042820f) (w 0xe8c0d1c9d10509 0x71434342298f5e 0x2e411483f30392 0x1d427080c502be)) (w 0x14f408387bb02c2 0xe3c2de861302ee 0x3c08888f7005a 0x5cc8f7005a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(5,2040039),(11,802216581217963559589350285382),(15,7674638256168252850309),(19,544755279439118145865691381904),(20,563009334029361193),(21,116561655931021),(23,8389140516),(27,47832446869511),(33,62871559093888341176107143),(37,139103321989174),(39,896320791733747847),(41,139102516093015),(46,1139534415481471191),(49,14610393298168948572204),(50,16979255381),(52,8522967770889374326806),(55,62871559003799854209179781),(58,125908578640073),(61,1139534415280136349),(62,64987622045089563243847813),(64,569512871704852527901645709457),(66,1130530511204114494),(67,619038029468603799143686766725),(69,1013428127551529120),(70,126459139006569),(76,68010157747887788702957702),(78,4058752127206894788649),(79,16980435031),(80,9408979013656820613174),(82,314474552747722727613100793926),(83,7674566190327542120583),(84,292766964148076561),(89,8080543201829485658269),(92,69219342060636068518084729),(93,68312389455026564260602003),(95,986407079945412756),(96,125907840344240),(97,117110270566547),(100,1013427578131259513),(103,1139516820878729288),(110,698090929738981388),(114,28412966872730374338822148),(123,65289927296000907241775238),(125,1639370194458026028),(129,2535603289563668006457667412885573),(131,9408870919018017628281),(134,12483698833),(136,1031441426146574457),(139,9224385462233481183389),(141,1148544913673674942),(142,16711688264),(143,64382863919840119001161876),(145,123709488177345),(147,8228238752157111845004),(149,8117526762517664342163),(151,10470006869),(155,1139528367697264668),(160,85771571437601),(164,2361467000100808409132),(165,13429792690594187280428),(170,468430990323638319),(172,869298094524833937),(173,1148541614735728785),(175,125908377280713),(191,3837170492802037260324),(192,140202431127709),(199,17531416839961858464342022),(201,30829600855720029130375172),(207,7010591510958125006983),(209,4685909891719534772244),(214,1035947224730230935),(215,35737148063764),(217,4538394495273078022217),(227,69823509836049005923197063),(236,140203236565158),(237,220455974060076),(240,123708011126856),(245,4686036001853272301606),(247,8523220012053610373207),(249,1148555358832697527),(251,4612231004015917965384),(252,314470320990746151607964385324),(253,1067459227310989472),(255,10805321808),(257,16711868512),(258,8191178622027387027601),(259,1126023616599310493),(266,572013781216280623),(267,7449534511),(269,9408979005957957517398),(270,1024059),(271,1031445824998547577),(272,510088727061914898414886371472),(277,1035950524204638342),(278,76775497444670171669586105),(279,8523413693230765957263),(286,8412417925680925843484),(290,1013428677844246721),(292,1035953272043544681),(294,391843407506776071),(295,127008023109798),(300,106115355779217),(307,69822679736361),(312,2576175538225112369901912153579564),(316,8781690634858846077128),(318,47832917008403),(323,38388006895683750626705463),(332,1148544913740849359),(333,563005484463104029),(334,14363033724),(335,468429892288585769),(342,41875225674209645930340890209701494924),(344,13429720633001222963220),(351,33539064520742),(352,77077211823232327721869353),(354,140203101831270),(355,140204511518913),(356,3099179117818564100100),(359,37781182613454676386004996),(360,139101174431904),(361,68723839262740),(362,1121517267924459716),(365,9408970011955728621740),(377,106115221397649),(379,1139536613699035293),(380,2576088874563385199977861585756204),(384,309512213788584212968776409134),(385,1139541012282720413),(386,58337459990928344589541470),(387,4685941425712012869679),(388,68727664427053),(394,572025328839942191),(399,1432213955031851062),(401,106115690905654),(402,4648863265240792809516),(403,76473081477279882985767057),(404,12953575596),(405,140204712665277),(406,16912474177),(409,9371981943265782390969),(413,140200551833772),(414,423386198628032519),(416,631425893412187144059192344604),(418,77077396677983184741916745),(421,4787215711312213259218618181722280),(426,31435871794158843229233184),(430,1751935993403334700),(431,7674683292164526555269),(432,4021840607618468773892),(433,9335115471768325136545),(434,123703179010133),(440,37782068084199508924489749),(444,4686036001855420047430),(446,27203967239142594794635270),(449,55531041619973),(450,8781713125361339580448),(452,972891882211803271),(454,562996687497822263),(457,38387195238940657974779959),(459,1139534415682797773),(460,16711852128),(462,3726634151795065544742),(463,9335079439123485098071),(464,9371981927318366920809),(466,3837359664329499680776),(469,387356301359243285),(472,125909249695949),(475,807168341448901064183173947460),(480,1013428127551529143),(483,999917878962151559),(484,69825297080375),(485,1040455773166428295),(486,77078245336349749439611014),(488,1148557008301646014),(491,9408825870374608806038),(492,17114833109),(498,3099179116718851145732),(500,1076416942569087049),(501,4685860351023786680356),(502,140201558638782),(504,123709488275657),(507,1126020867820282043),(508,117112150016204),(512,224306412503116),(514,1144037465621446861),(518,136902151184424),(519,572025878461538351),(521,69823657405496341939363895),(524,126457259958377),(529,572025878663061551),(530,8117504253867792375965),(534,69827377635407),(536,38387896246746154290192452),(537,140203236507841),(539,12953329760),(540,38387453479846891496267846),(541,1031445275377049801),(543,8375677594009993519254),(547,69219305198682468769243342),(548,8449568168491773141124),(549,932349587209011350),(550,9408807865323961450646),(551,127008023109777),(556,3099323250599295860742),(559,1819489987813892140),(560,12396648908482947579920),(561,1139547610023682263),(562,140203236565127),(564,8523368653386268418184),(567,68722832547881),(569,1148557008704159799),(579,314462765019928638537383469100),(583,14757823148216879308818),(589,4612122915423689965597),(599,9408911458012673679558),(600,123709957972125),(604,626466576952128180762808254664),(609,140204511649982),(614,77077802691065268636467366),(616,9261238420729274294334),(620,9335088446873300566118),(628,9408911456362936270973),(630,1148524020469547165),(631,549493036716580919),(632,69827377766479),(633,9335092958719668560078),(635,1148555359772344495),(639,10256777048639016419346),(640,69827377356839),(641,140203236270263),(643,17114521772),(644,1148555909058379977),(646,127008962617540),(647,4612068863981824344084),(648,8389140500),(649,9408875425917187055816),(651,314474552969038610054706028588),(656,9335178530960073785501),(666,1139548160047816861),(667,68727664697389),(668,31131979925111421794402308),(669,1135030266232471708),(670,125908377215072),(671,17114554551),(672,4021840609816753848364),(679,69827377422381),(682,237713202851774116047855476780),(685,1148538315999994006),(689,66498890031621679220957318),(690,1139531664957341856),(699,9335092958719869878472),(703,648571678964129821),(707,77077212224099429842657430),(708,51682885427219),(710,5704744965),(711,32988369068052),(712,38385719310238285677346822),(713,1139534415480692820),(714,8302021240249244057760),(715,1013430327178862752),(716,125907840139428),(721,1026887241333121097),(725,140203706245335),(727,66498890031626626956189845),(728,123709488275639),(729,1013427027905683604),(732,4464607518428148318249),(733,3984965149812410785837),(737,3984965150914137202761),(740,38388006931717495716503634),(741,88255274455424241649295364),(748,468430990793383983),(750,1013431976379195590),(751,5172633488774476053746941877870742),(756,1139528917520556215),(759,968389382498730167),(767,127007486189744),(768,16912474172),(783,436884902009708561),(784,4612154448319139618824),(788,1139534415213011132),(792,490949537008263176),(798,1148544913941913775),(801,247607655226182268162763169796),(802,67076786675731),(803,274744867983368198),(823,1040457422635442382),(827,16980295892),(828,2028453911743996141588677147295765),(829,1148541614467506348),(832,125902470684737),(836,1139536614571671572),(837,1139528367697477686),(844,1121518367436087446),(848,8388845588),(850,10470006845),(852,1062963875161890992),(853,17114456236),(855,139102516682909),(860,2089303610390326816050881071562756),(866,5704744980),(867,8053751880),(868,8389492765),(873,213856219611140),(874,1139535515060002990),(875,216055242866692),(876,243207025469734916),(877,218254266122244),(878,5704548372),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,125908377215062),(884,9335043350396437602324),(885,8818548027131586863177),(886,631406847849362325410199158806),(887,69827377856541),(888,55529364185129),(890,3252501),(892,3318037),(894,3252503),(895,4686035991410126430228),(896,3320765255823988736044),(897,391851654649405462),(899,3318043),(902,127008761045158),(903,3318049),(905,3219749),(906,3252517),(908,3350821),(910,3252519),(912,53331213426705),(913,216057927548972),(914,213861052039244),(915,217707194990636),(916,17531453724441157293981700),(917,222105241501740),(918,224854020571180),(922,140204712976577),(923,37479061866046405432614940),(928,1040432681274671254),(930,3219781),(931,3252549),(932,17114579119),(935,3252551),(936,3285319),(937,468430991934496847),(939,222657145061452),(940,14647120165776485146642),(941,217709342736460),(942,218259904036963),(944,3542180230654153293840),(945,4058752127208975163439),(946,3318097),(947,1837528578062385196),(949,486445391383535689),(951,55528692883461),(955,468429891147628585),(956,959377234770149510),(958,126451958226985),(960,129757740572709),(962,8486515701484524347494),(964,3837251565841264443409),(965,631416519255919238044409389078),(966,563017030409134125),(968,4027015188),(969,2213816478618603274244),(971,13503588686185123004494),(975,13503588675189469765710),(990,252568181091784311385539313736),(1001,3099219652963989602310),(1002,16979378263),(1003,139096341798996),(1004,563005483121000489),(1008,9371981930071911170222),(1009,1787976884513071108),(1017,139103053717710),(1019,1004420926618452022),(1028,9298113886232248909874),(1030,311992023466418580665611681865),(1033,1148541614736023735),(1035,136904298659924),(1038,1139536064413335652),(1045,1139533865389334624),(1049,14499433610549794291756),(1055,68723839262756),(1057,139103724937380),(1060,463922444504809545),(1061,463924093772251215),(1062,69827377741886),(1063,56628540153878),(1064,6383316631413488566420),(1065,68726255427661),(1066,1148557009174143191),(1067,1148557006959206557),(1068,463922444504735766),(1069,3837386691974577856580),(1070,131401304367238),(1071,130857387319462),(1072,140203706269907),(1073,31132385735466646170296341),(1075,51682885394454),(1077,1130524467246309524),(1078,4161200150),(1079,140204712960188),(1080,5839167508),(1084,77077322990138862961893481),(1085,495453140528439366),(1086,119305065365576),(1088,28715308972093318854197292),(1089,123709823770784),(1090,140204712960220),(1091,17114325164),(1092,1148519072331514006),(1093,468429892288585764),(1094,1148536114828992690),(1095,101709120978984),(1096,1040449725718405270),(1097,101712879157288),(1098,1139532216055480524),(1100,218258762539014),(1101,14647178705423942434820),(1102,123709488177287),(1103,4058752127207096115207),(1104,5172564151739347282571593406758982),(1105,387322213545590788),(1106,5704417299),(1107,1139516821348786321),(1108,1139529467276009619),(1109,3691282452),(1110,139103590645948),(1113,85772041625732),(1114,968384434159108228),(1115,468429891482845189),(1116,1040457423105220809),(1117,9335025395928627650708),(1118,121510330744989),(1119,139102986543292),(1120,139101979771037),(1121,696339),(1123,139102985756733),(1124,8486529217773179535401),(1125,69825498669118),(1126,139104194699472),(1127,631418941461494533986939224198),(1128,1139534415481462938),(1130,9335115464072481964189),(1132,463926292795432998),(1133,423386197420032007),(1134,1139540462392582301),(1136,69827377340436),(1137,35737483583508),(1138,35737819127828),(1139,8389607453),(1140,4026982420),(1141,7969952819276588228756),(1142,8523849788),(1143,17046675516),(1144,16845348924),(1146,8523849793),(1147,1031448573777617060),(1149,972894631259349128),(1151,68726255222825),(1153,68725181480980),(1154,105007051849766),(1155,572010484829143110),(1156,887266306565939270),(1158,38387195238940657437827113),(1159,35737349390365),(1160,436900845800923153),(1161,140204713033950),(1162,572013781887410217),(1163,109960826789897),(1164,807170154911494033511581073480),(1165,1148541614467752086),(1166,1013428677844246688),(1167,4026982436),(1168,30226466255621554296102916),(1169,8389492801),(1170,990898032773144724),(1171,139102919516317),(1172,1139536614974398665),(1173,1139536614974398628),(1174,4161200166),(1175,139100905914525),(1176,139103053660317),(1177,56631627382825),(1178,468429892288651341),(1181,1126024165750956215),(1182,8486403079601895841820),(1183,468429889805295654),(1184,7121271975400315388054),(1185,69823350890534),(1186,5704925213),(1188,76472860107361944447033504),(1190,15973351533),(1191,69822679752751),(1192,1148536114761842854),(1193,67103426737417438858125462),(1197,140204511707351),(1198,1071976571437711533),(1200,15973613741),(1201,8302025743298780012704),(1202,16711868629),(1203,1148556458747240655),(1205,972895731307806868),(1206,140204578291884),(1207,76472675617392213225611412),(1208,120411020517526),(1209,106115691421853),(1210,106115221553309),(1211,454903697290608648),(1212,16710631478),(1213,8523849836),(1215,55531042054164),(1218,9408839379524223475862),(1219,4464566976134219612168),(1220,314474552673895213422917165100),(1221,8412616117598292582454),(1222,68727664648261),(1223,7010591510958058078358),(1224,130857253478605),(1225,9335043375135651045417),(1226,1139537163924217958),(1227,968380035039117478),(1228,4058752127206357917734),(1229,68726725189652),(1230,8389492787),(1232,8389287996),(1233,68725181546556),(1234,8191322743263783526545),(1235,3837386693622905561120),(1236,139103590695076),(1237,46733807878164),(1239,1139536614974521517),(1241,1148555359906676919),(1242,14966071328),(1243,130300651741244),(1245,127008962699471),(1246,123709689569484),(1248,3691298838),(1249,391853303446970375),(1251,130857253077165),(1252,8523409190731657134287),(1255,8389099540),(1256,572010484829044787),(1257,8523849757),(1258,7674624745370176069774),(1260,1013428677710028960),(1261,869295344739205256),(1262,140203706269883),(1263,8523260544995784310824),(1264,5839167517),(1265,8080633274370245238932),(1267,1013431976379195542),(1269,113260906021007),(1272,3800452665382795665449),(1273,9408668240540568223894),(1274,15973589168),(1275,136903627808952),(1277,1040455223410761924),(1278,136904298913976),(1279,1139516820946346144),(1280,68726255263785),(1282,127008962560166),(1283,106115691372716),(1284,8449613206687674122437),(1286,972895730301067411),(1287,68010194790013415992754316),(1288,106115557081245),(1290,38387490413869084560539692),(1291,9298194951023394496617),(1292,1013428676904648840),(1294,16711868617),(1298,1013428677844263072),(1299,4686035980413466574877),(1300,869299194036617361),(1301,8523251542751781896337),(1302,563003285440143392),(1303,468430991934283783),(1304,549710364953821236456986525734),(1306,9408708773487305965734),(1308,1035937873579024425),(1309,1139536612960993444),(1310,463918595878494230),(1313,140204511650014),(1315,3837359656632179826705),(1316,4058752127208035786790),(1317,1148544913673625776),(1318,905329638712156295),(1319,7121298993149788815517),(1321,9408852906269715611783),(1322,828762946816958503),(1323,544992186539229222),(1324,106115490054289),(1325,140203236270257),(1326,8523409190730717003911),(1327,463918596079820822),(1328,923334141616988300),(1329,125909249663177),(1330,139101174472878),(1331,140203706007731),(1333,69827377872958),(1334,140202632265900),(1335,9298194926832661831741),(1336,1067409743313969188),(1337,140203236507820),(1338,1013430876934693071),(1339,139101979672721),(1340,140202632134828),(1341,76473007712840831697854670),(1342,32946549349750620708782124),(1343,127007553093807),(1344,1040453574210543748),(1345,9371972920119112179817),(1346,8412616117600708796470),(1347,8302034753247484936352),(1348,1139540462392541341),(1349,10470203527),(1350,140202162528413),(1351,563009334029361188),(1352,46732935462941),(1353,46733808074772),(1354,31131979875570177766735876),(1355,140204712902846),(1357,495452590638030889),(1358,8389099556),(1359,25994192765705135744663556),(1361,8191340761509778399374),(1362,69825498669088),(1363,140204712845502),(1365,12953518237),(1366,140204712845505),(1367,3837386691973973729321),(1370,1148524020469465245),(1371,175375997321260),(1372,4648867771589467684908),(1373,4648867771589669011500),(1374,222105711386670),(1376,139103590424753),(1377,69827176046639),(1379,4575283472122610548780),(1380,999917328870719671),(1381,2361444477154332344336),(1383,1040453574143418569),(1385,999917329072070806),(1386,8781474434586324025489),(1387,9408879935014238273736),(1388,3837386691972967055367),(1389,69827377619015),(1390,8389009453),(1391,1139548158972928061),(1392,8389140539),(1393,1004420927289540672),(1394,139102986592444),(1395,563001636575420442),(1396,486445391383175204),(1397,302088200883787143912926838834),(1398,3837386691975785865248),(1399,140204712845495),(1400,7932964712101116903478),(1401,1135029716073300092),(1402,140203236393136),(1403,140204712845519),(1404,968378385771675814),(1405,1139521219596877969),(1406,46734747738185),(1407,69825297129531),(1408,140203236507838),(1409,1071983720276877513),(1410,1148544913942175945),(1411,468430992873545735),(1412,990910129817288852),(1413,140204712829111),(1414,572024229395554336),(1416,31434395847454166983286789),(1417,1148555359436914878),(1418,9261094287949012394078),(1419,140203236532443),(1420,140204712927439),(1421,69825498570825),(1422,68725181653069),(1423,140202632290461),(1424,4021840617514677665836),(1426,140202632208556),(1427,76471494859125663271723153),(1428,8389353532),(1429,968375087236694163),(1430,127008761110703),(1431,68726255362108),(1432,9408879931166014644374),(1433,53331481927712),(1434,12684615805),(1435,1148548762098712766),(1436,117108525670534),(1437,999917329072046230),(1438,6107603012),(1439,9335115471767049961629),(1440,140202632290476),(1441,468430992873914404),(1442,563017030140936269),(1443,106115624304785),(1444,140203236368560),(1445,140203236368577),(1448,8043753304171084284040),(1449,38387896273771601955930159),(1450,9335178530960543432861),(1452,534854480019477858642341445640),(1454,138004683088070),(1455,1148548762367148230),(1457,68727664549917),(1458,1824027674583752780),(1459,1783495277937418316),(1460,436900846203641888),(1461,8523287566048020906046),(1462,69827377504285),(1463,1040455772226904199),(1464,53331481591825),(1465,12953534641),(1467,981902929958609095),(1468,8389492827),(1469,972895731106570441),(1473,68916741666351189388239046),(1474,8449599695888791535749),(1475,69827377872990),(1476,140204712829133),(1477,936844940499099788),(1478,139102986444974),(1479,6493974569610130817159),(1480,468430990793498671),(1481,140204712902876),(1482,4612154448320548937801),(1483,1031448574113259726),(1484,3837386693624919089225),(1485,9335178530960543686844),(1486,8707894651365021622478),(1488,68916926151808524284928198),(1490,1031444175731146949),(1491,463906499438460975),(1493,123709890928846),(1494,37782510936674313141977120),(1495,563005484463366204),(1496,88859811125191751070040070),(1497,631416522428858307262317821990),(1499,1076486768202145926),(1500,17114456257),(1501,53332622712861),(1504,8486403093895547002934),(1505,9408911450314413629510),(1506,139105000005852),(1507,8322211925),(1509,127008962617545),(1510,8781442869801547219012),(1511,569517707998579934010404946054),(1512,69521204589670402100478086),(1513,17114554558),(1514,30225949719762040749342724),(1515,9335178527112722612397),(1516,3837386689776091471910),(1517,455617247499208736162452267081),(1519,129757876101284),(1520,247723270688972806),(1521,129757876101316),(1523,9408681751889541693606),(1524,972895731307823254),(1525,382848854179086342),(1526,455617249159622868925638058020),(1528,4575283472122610548773),(1529,3837377684775725768740),(1530,869299194305118383),(1531,15053106169081231933484),(1533,129757473218736),(1534,68723839180832),(1535,88255274473444137918169092),(1536,8302034752697057943709),(1537,52232909922324),(1540,981896882443124862),(1541,9408857406568660320428),(1542,563009883583586364),(1544,1013431976714756297),(1545,8117540287063193264261),(1546,584371778990724007074964283556),(1547,127008761307337),(1550,140202833731774),(1551,46733606666269),(1552,46733606707229),(1554,1148536116775297207),(1555,1139548159443738781),(1557,140203706294462),(1558,17114456254),(1559,123314270987379752888311884),(1561,76472860093848946206097584),(1562,16711688361),(1563,571992890830938160),(1564,972895731106570390),(1565,544996034964398118),(1566,571992890830938144),(1567,972894631594926228),(1568,436884902143926289),(1569,614085967522769794792330674326),(1570,1148541614534819985),(1571,999917878962176135),(1572,1040453574143393927),(1573,16711950551),(1574,14942434725584272367692),(1579,1139528917520589001),(1580,68723167961108),(1583,14026547294),(1584,1130525566757953671),(1585,9408879935014238224577),(1587,1071982619355881648),(1591,8302025743848468717728),(1592,14905541203348301398060),(1593,131404458352765),(1594,126457260597391),(1595,314455812589494558115252715524),(1596,9408979005958091751510),(1597,1071983719337238694),(1598,68725181440029),(1599,8302034751047790600349),(1600,69823350890518),(1602,68723839221796),(1603,7563957791726800871560),(1604,140201625723056),(1605,1040432130780610710),(1609,10133946423),(1610,436884902144081949),(1611,569519521424225367597751271558),(1619,1071986467445186736),(1621,24741763325972),(1622,1148518522240155798),(1623,68723839320096),(1625,2089249138005804045390101610545156),(1628,140203236311206),(1635,224855832305670),(1636,981889732597473426),(1640,8389607469),(1642,16617114660564635238629881849370001412),(1643,8389017645),(1648,30225285519868054475153412),(1651,1040457422434017446),(1654,140204712845375),(1655,140204712976574),(1658,1130525566690705558),(1660,1130525566757953686),(1661,572025879535558743),(1664,9408974511706863960236),(1667,626473226154834532916337803396),(1668,8449599694789079015572),(1669,1148524019664003133),(1670,7121298999746992775313),(1674,222105442828317),(1678,140202699505868),(1680,9224227824150620070045),(1683,954875284611965093),(1685,139103322087600),(1686,1139534415213011092),(1687,139101979811997),(1688,9408915952815201378438),(1689,544992186538844167),(1690,544994935452770340),(1691,1035953266741813289),(1692,55529028526100),(1693,544992186539212841),(1696,56631627276329),(1700,139102180974737),(1703,139101979844796),(1706,391858252457369607),(1709,495452590638293065),(1713,123705863348245),(1714,139103322218702),(1715,1013431976714739913),(1716,1013427027637182621),(1718,66498779337646440900501652),(1719,1148538315932745878),(1721,47832447107091),(1722,563017029335531597),(1723,4685936918815998287894),(1724,1148555359436914863),(1725,9408852905719624155286),(1726,1013431975707672733),(1730,16711688375),(1732,1022438075987951764),(1734,30829305680793252013326340),(1735,3837386691974174941191),(1739,130855843766437),(1741,30225359324858747822686214),(1743,3837386693624247951396),(1744,139104194502857),(1745,68724644683836),(1746,3837359664329499680836),(1747,69825901027375),(1748,999917878961954963),(1749,1139536614907257008),(1750,76473265962750964663812252),(1751,55528692981780),(1752,129756332302509),(1757,10469679125),(1758,55529699688493),(1761,68725181480989),(1762,9408965508355497320620),(1764,55531041792020),(1765,572025878663061566),(1769,56629010030633),(1770,4464575966839121977352),(1773,4095636594410358423596),(1774,4827785482278566801817606686490711),(1780,1139534415213011077),(1781,55531041865733),(1782,1035941177416278183),(1784,68723839320112),(1786,3800258986957171122180),(1787,562985690904993797),(1788,463926292661215273),(1794,69827377856572),(1796,55529364144169),(1797,4058752127208505663561),(1798,69825498636368),(1799,5839167556),(1801,454910297112125460),(1803,8389091364),(1804,572024229798355023),(1805,122408203811973330150506500),(1806,55531444805705),(1807,572013783632502857),(1808,19647184611749197334495236),(1811,8389492795),(1814,30829748429675369062522886),(1815,990910679573217301),(1816,1819524072808636460),(1817,563017029469773901),(1818,95669055627419),(1819,1139540463197888669),(1820,554003234286264358),(1822,468430992672546863),(1823,292768064666525737),(1824,954875284611965065),(1825,5704785949),(1828,140204712927415),(1829,468412297619251205),(1833,55531042127949),(1835,572025877991931983),(1839,140203236532407),(1840,140204712976567),(1841,3837377684225969987616),(1843,123710025187532),(1845,8302007725051845279901),(1848,12819292332),(1850,3689691127350883926025),(1853,454899299244023828),(1855,9334921800490532733085),(1856,55529699647508),(1857,869298094524956832),(1858,1148548760823390391),(1860,7121271975400583823510),(1861,468400752277233669),(1866,10847144930335655264275),(1868,1004359347591594057),(1869,140203236565190),(1871,1022421581367271590),(1876,16711688246),(1877,123709689569486),(1878,15101280465),(1881,139103590449316),(1882,17282053211673979174780475922614108164),(1889,1139536614571647133),(1894,46732935503877),(1895,1013431976714690720),(1899,140204511576257),(1900,1139542110183596189),(1903,125907840344228),(1905,9408866404422468894877),(1906,76473782494107423305220253),(1907,1121519466880598216),(1908,139103590645924),(1910,1035927981732978822),(1912,4648867771589668995111),(1914,1076477972109123721),(1916,12885942397),(1918,3837359656632313847816),(1921,954875284611965063),(1925,139103590703292),(1926,139101174489277),(1929,127007486189734),(1930,1139536613296578748),(1935,125352446599209),(1936,46733271162909),(1938,9335115477815639122096),(1942,1148557005885464733),(1947,1139548709937668268),(1948,1139536614034833596),(1950,8191178622027588354190),(1953,2398351474449486757892),(1955,1139536614907035805),(1956,3837251556495415623687),(1957,8389304349),(1960,1071983720075501775),(1961,139102986289309),(1962,71335072920924164893999236),(1964,1130507972356915350),(1966,1139540463332327612),(1967,85768417058849),(1969,900805693085909013),(1978,1022421581367271574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443054 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b401789db0ff9 0x1ac1f983a30346 0x184c0bb80b90332 0x58401687bb0c1e) (w 0x57c1c788f70b7a 0x41c06281110a7a 0x5da017c07509c2 0xc2c06f8d97087e)) (q (w 0x1afc36188670c46 0xa1432c86e70a96 0xbc062811102be 0x41c3dd802d02c2) (w 0xc2c021402d8a7a 0x1e8c06b86c3001e 0x19fc33580c50d42 0x1ee4017811102be))) (q (q (w 0x152c1c7802d1d66 0x14f403a84e10f5e 0x1e8a017c1070f76 0x1ee401780d90d42) (w 0xe3c0168eb3018a 0x241c4bd882c805b 0x8ac2228dc50f76 0x2401183f30746)) (q (w 0x18143078613182e 0x199424083f90892 0x342447b85bd14c6 0x13841c7802d1b12) (w 0x87c29e815f00ea 0xf5443e40098222 0x2603a8009093a 0x1b92016c089024d)))) (q (q (q (w 0x103c465402f8072 0x1e0c59086df16ca 0xe63058b1b0efe 0x63a021c2170d81) (w 0xb643c8403f807e 0xaf40fa803880eb 0x2134351897b168a 0x79c48f40398cfe)) (q (w 0x2e606886c48113 0x41e561820d1c71 0x44624c80ed09b9 0xee496803b10d9) (w 0x14441358cd70cf1 0x1c643b3412785ca 0x2a7457e892302da 0xb942d486a30cae))) (q (q (w 0x335a0afc51101a6 0x1a8c0af818f8cb2 0x106c156415f85ca 0x2faa0d1c53b0056) (w 0x38c464a41c59132 0x248c60689a2843f 0x13dc497422985ca 0x8ae23886151182)) (q (w 0x21541e88ed90d69 0x34c1c142ad8a5a 0xb0e0fa85ba857b 0x12941728485158d) (w 0x268456342f19526 0xbc413f84a1090a 0x10a44c341f183e2 0x17f47a442f187c6))))) (q (q (q (q (w 0xe3e29488be8707 0x19dc029811d0f6d 0x25221dec3d50f5e 0x10dc272805d0116) (w 0x220a045c579077a 0xb421dec1570a4a 0x19c415b8579086e 0x38dc6dd43f38516)) (q (w 0x19da207c60512fe 0x170a20dc3bd15ee 0x45f5440f881e 0xbac36f871102da) (w 0x36ec79088ab05ba 0x1ecc17b84298f46 0x109c1358307081e 0x106c3dd83f30356))) (q (q (w 0x22c3d583bd0f5a 0xa4418a842885ef 0x179431f817d1e8e 0x15e43d985a50bc2) (w 0x6ac213826b0d36 0xdec6dd84a6862b 0x14b40ae8ece881f 0x1ed41e28315081e)) (q (w 0xfcc20d87bb05ee 0x15743d6808b0f56 0x1ed217bc3bd0cee 0x17dc2f887b31376) (w 0x22c3d5867705ee 0x312c3db42f7877a 0xbde17b83bd0cee 0x19943478ba50695)))) (q (q (q (w 0x183c4568bc50cc6 0x1ebc6b28677073e 0x205a18ac2f70116 0x6ac1a387b71126) (w 0xc563d78065062a 0x16721a5c2f70811 0xd2c294861506c6 0x139c4fe84631d5a)) (q (w 0x1eb218ac3150f6e 0xb5c474834b9b76 0x14a430a8d2f0d6a 0xe7e2c9840886c7) (w 0x2f143d98c27081d 0x1eac20485190d1e 0xd8c1cf82f70116 0x12e21b1c31505ee))) (q (q (w 0x137c02e8a7b048a 0xd8c02987af0922 0x22e17b808b062a 0x1022122c4411ea1) (w 0xdec3d942f7944a 0x1c6c1888832862b 0x140588bb110da 0x122c51e400584d6)) (q (w 0x90a147c6b9051e 0x10a121c731027e 0x36403e40438632 0x1d843a3801680fb) (w 0x154421c43638eb6 0x1eaa1cfc42d0c4a 0xef604685f10012 0x3be2010c02112d5)))))) (q (q (q (q (q (w 0x171c1de43f3865e 0x1ecc2fb87aa877b 0xfcc1a187ba881f 0x106e23d8d9687e7) (w 0xf8c1ed8013005d 0x3a607482a8805f 0x109e18c854f18e1 0x28a2090c1a30241)) (q (w 0x74c3d241a384b2 0x96613087a483a7 0x1f0a130c4f1090d 0x1bc4417423d847a) (w 0x73c3d244298fda 0xa643318a42839f 0x1a344ad44398ade 0x10d621a8dda887f))) (q (q (w 0x108628284210811 0xec164c0190591 0x28f2231c86d0893 0x3d7c3d844819342) (w 0x11602280a68913 0x822053c1450f61 0x14c345420984ba 0xec5f544938fd6)) (q (w 0x14cc4b744958756 0x12ae61a87a4894b 0xf1a1fbc69707ed 0x265426c43c78ae2) (w 0x29e0538798896f 0x2fd226cc1531499 0x38cc5e34335866a 0x13c617f8b2689cf)))) (q (q (q (w 0x1d8a27ac3f11865 0x2f405d44f78c4e 0x2f60fb8bc68177 0x882083c211020d) (w 0x17dc17841f78672 0xbc61d7839e8443 0x1882138c5f104e1 0xffc4c443398bee)) (q (w 0x94e12987a4873f 0x1e9212ac2550f49 0x5bc3d2425784ae 0x91e12387a482df) (w 0x1e9212fc25f0f49 0xaac3d242af855e 0x98e13187a48557 0x1e92125c24b0f49))) (q (q (w 0x1b43d2407380e6 0x19e03387a480db 0x1e92035c06b0f49 0x65c3d24195832a) (w 0x6760ce87a4832f 0x1e920cdc19b0f49 0x5cc3d2417182e2 0x1c603887a482e7)) (q (w 0x1e920e1c1c30f49 0x6643d241c98392 0x72e0e587a48333 0x1e920e8c1d10f49) (w 0x6ac0d241cd839a 0x69e0d581a6834b 0x5e20bbc1ab02ed 0x6ac03b41798356))))) (q (q (q (q (w 0xae60d582b880ef 0xaca15bc1ab056d 0x40c5e341ab8356 0xbb43188e048207) (w 0x16f410081768567 0x66c2f242018b82 0x14163138b52875f 0x1752285ca670541)) (q (w 0x1e5a0c5c2170316 0x8940d2421796ca 0x144602d8e20844b 0x222c4d1827f12fd) (w 0x26dc2e2451986f6 0x66c15582a68a3f 0x6545084529865e 0x3cc19782a706ce))) (q (q (w 0xaac1b7453b8556 0x2ca45d6453d84b2 0x10ae2c085850856 0x15b612b81710399) (w 0x8c0e48b2b001d 0xa840b78a068047 0x2b20e4c2ab039e 0x1fe03f825500da)) (q (w 0x2b6521862f16b9 0x1b7212ac00b0f69 0x15be0b38d3b093e 0x164e12b824b03c5) (w 0x17ec4bb8511127d 0x1c44001816c8a23 0xb8437186df01ce 0xa0c1428abd05b2)))) (q (q (q (w 0xa441d58293031a 0xaac51a459d84d6 0xe542e245bb8336 0x96432945c18c22) (w 0x17863eb87b88b87 0x385c141801902d9 0x1c4c39182df04da 0x66407a82a68bcb)) (q (w 0x24ac0b88b3e81eb 0x22f460941998c36 0x14c41ca84ba8bf7 0x180e1718dc28977) (w 0x188c32e89050da1 0x2760c3809d155e 0x6761e1819d0bcd 0xf3a1e1cbcf17d1))) (q (q (w 0x100e2018c3f1516 0x7222f3cc750271 0x91c0bd81e304ea 0x66c0e881cf04a6) (w 0x7260b083ea82f7 0xf0a1f5c0d9001d 0x9401043c38922 0x74c77681ce8043)) (q (w 0xa9c0ca81e28c17 0x18864f9833b04ea 0x2fb2318c8f5178d 0x18fe0f281630476) (w 0x742322c64501a9 0x17e449f46778336 0x7400d88aa8cf3 0x1a1e16f8790803b))))))) (q (q (q (q (q (q (w 0x131e264842f098d 0x2e3a146c28d051d 0x38f4440428f80ce 0x2854360887b170e) (w 0x16da345c67f0b42 0x1aa22dbc60902d2 0x15c565443d887a 0x1ca449f81bd0d2f)) (q (w 0xbac16e8be1018e 0x1bc40b38daf02fe 0x69a350c26b0ede 0x96c5f38941009a) (w 0xda419a825916e6 0x218c73d43358662 0x20bc4648e091876 0x206a354c2e31062))) (q (q (w 0x1aa44428e430a3a 0x1fb4592834103ca 0x188c18588311ba6 0x15a42d58a971486) (w 0x206a1a0c68d1056 0xd042048b891c86 0x10a2354c82b15ee 0x230442b853505ae)) (q (w 0xd0420486a90f92 0x20ac57b868d0ffe 0x2e43fd4341906a 0x1f0416b851d0853) (w 0xcac57b88851262 0x2e24214453590de 0x1f0416b85350812 0xcac57b88851262)))) (q (q (q (w 0x34436e442990de 0xaac19a453582ce 0x156c1f38d6e866b 0xf3c59d8c4287cf) (w 0x2d0c42d8bf08ab7 0x2bc2354c5a10ed6 0x18bc21f46b98516 0x1b6c0c587268d83)) (q (w 0x5a436288a505ba 0x168413588ab1bd6 0x18bc0ce418b81a2 0x10ce5798432833b) (w 0x142e31b81950a15 0x3c944568f150aed 0x17e435046e58c1e 0x1b9656086e48dcf))) (q (q (w 0x5846d68d4f1475 0x183c36286dd05ae 0x127429a80d1107a 0x1c360cb870c8e27) (w 0x349a38cc1871331 0x164c2de89a91a56 0x22b45e282cb0cc6 0x167c5e642cb8c1e)) (q (w 0x1cbe319870d0496 0x5da398cf0b1351 0x5de4d780318062 0x1cce30982570ca5) (w 0x1d1e2af8a53192d 0x10245bb8635095d 0x157c608852b0a36 0xb6e4b082da895f))))) (q (q (q (q (w 0x1d1a295c62f15ea 0x137c2ee86cf088a 0x35f22eec55f0922 0x15b43d9474782ba) (w 0x188c1d1804710f6 0x30042d58d6f1a62 0x1a4c20440478abe 0x157c60e86cd0eab)) (q (w 0x37c4308d7a8ebf 0x1c6414b83a30c46 0xa5e2af81870582 0x26f23b0c15d149d) (w 0x2c5c12c8af513ea 0x157c05647638c5e 0x11d430c864e815b 0x2b41e284090ecf))) (q (q (w 0x162c15b836e815b 0x11d4327841d0966 0x1a542048b730a46 0x2c04261811b0cca) (w 0x148e3b1862f162e 0x4be3dc812f0f59 0x11d433d86190ca5 0x204c1988c1d0812)) (q (w 0x24742cb82f68b17 0x55e26f815705ef 0x399a17bc4df05ed 0x169438645978b2e) (w 0x5c43098bde8ed3 0xaa406c80868edb 0x198c3358669001e 0x8c41178097012a)))) (q (q (q (w 0x30c3b086330342 0x1da43b04087865e 0x165c2cd409584b2 0x5c42df409793b2) (w 0x156a118c61d045f 0x136c3368445009e 0x15cc1a184d71366 0x202c0af8826888b)) (q (w 0x1faa2adc0070452 0x20622cbc7e9000e 0xc2c1d5455b8ab6 0x187611481268b37) (w 0x19946308bb709a9 0x1aa23b4c6cd0d9e 0x22143f7898b167a 0x1a6c3f887bf1262))) (q (q (w 0x57c11487ee8d53 0xb94215415f8fea 0x57e0af87e68ee7 0x20e45d38ced0b39) (w 0x33b41d5459d84d6 0x21bc16b88e90eeb 0x16743ba897e8ef7 0x10222cec0070ef6)) (q (w 0xf5c2044775985a 0x2bbc35443d7889a 0x1f0a226c40b15ee 0x102422687e710ae) (w 0x1dd2226caf70a26 0x4dc42b83430a7e 0x1eaa226c44d0926 0x390c22687af0b3a)))))) (q (q (q (q (q (w 0x1136003867109f6 0x3cc2b98cf90889 0x1dcc3dc44458ce2 0x1c30e87b88927) (w 0x11142ad87b88a27 0x19c427d851302be 0x4820afc44d000e 0x268c25382d7018a)) (q (w 0x57a015c3730056 0x2e6438041218832 0x2ca418686430b02 0xb946578bfd1666) (w 0x20fc00c826b174e 0x1eb20afc5f105a6 0x14e2090c7a90242 0xc3422f86431c36))) (q (q (w 0x20fc1728bfd06a6 0xc7655b831c888b 0x3592226ce490f71 0xab222fcb931632) (w 0x1ee43d18b190606 0x48422687a71842 0x359435a429d853a 0x2342156caf70c2e)) (q (w 0x18dc20481e3059a 0x215457b838f055a 0x23c436642ad87a2 0xa742af82e507e6) (w 0x166c3af42cd8242 0x1e8c222813d1afa 0x1e9c47480cb0f6a 0xb941b2858d059a)))) (q (q (q (w 0xa747a581210abe 0x48609083650f5e 0x102214ecc1d07d9 0x125c10342cd8126) (w 0x18d427442078d26 0x81c181c40908d6 0x117a103c55f0962 0x4843d643ed8abe)) (q (w 0x2ab43dc41218f52 0x1e9c1958334888b 0x15cc3b4444d8f72 0x142c508445f866e) (w 0x1e9c3d18331066a 0x117a274c347111e 0x142e090867109f6 0x13a2025c04b0f71))) (q (q (w 0xab2226c44d1e96 0x113409042ad8656 0x5f402383028657 0xc2c436892d01be) (w 0x31f43d187470ec2 0x77412c87b50f72 0x11e156855f1682 0xcaa181c6131ea9)) (q (w 0x157c5a08879008e 0x11e3d681210a16 0x11c3d78419000d 0x8ac20440478f5a) (w 0x4863468af7124e 0x8ae1358cd70a1d 0x1ad42b486171649 0x3cb457b89310812))))) (q (q (q (q (w 0xcae3d387b910ae 0x8a4285c6810f65 0x390c3d1832b0a1f 0x144e35b86b88657) (w 0x1ee2195c32b0f51 0x12f43d1861d0242 0xcac02387a91842 0x156e23c89628657)) (q (w 0x1eb22cec6030f7d 0x1c3d7432b8656 0x212c20889208c6f 0x120c05e8e0f1246) (w 0x86c3dc4643978e 0x86e16b82e5178e 0x16341ea86430f5d 0x20e22f5c5eb0436))) (q (q (w 0x12dc42082290d02 0x11c31b87b10bd6 0xd943d744b78656 0x1ea419584b70bd7) (w 0x554192432b8f5a 0x10aa0aac6870506 0x62a174c2e90286 0x1e8c3d985a115b2)) (q (w 0x3d2c3dc418b84d6 0xbb4670442b8f46 0x12de47488ab0d0e 0x1ccc1858c9307cd) (w 0x15a43498b410d9a 0x96464480c10812 0x234546818a8183 0x11c3d387b50182)))) (q (q (q (w 0x342c1c640c18656 0x2f1c3d38f4b0f46 0x11c1ea80c10f5e 0x1132023c32b04b2) (w 0x1eb419580470516 0x3062bb8884808f 0x3043dc81270f4d 0x11c2d481d90336)) (q (w 0xeac4bf4127897a 0x18bc21f87b88317 0x262c4d1432b808e 0x2cdc26982a887cf) (w 0xfcc65c85e310be 0xb9430e83e70336 0x11c31781270656 0x217c4a84127897a))) (q (q (w 0x1db44b6432b8336 0xa441858ae30da2 0x1c340be89df04d6 0x18bc35b85a503b2) (w 0x1b0440243e7808e 0x20042fb8519089b 0x11c09387f907ce 0xf9e21f87f4824f)) (q (w 0x270457980df1661 0x5f435b83e7087e 0x18bc0938c7b0336 0xe343d343e7808e) (w 0x66c1ea83e705ca 0x11c093862f18f6 0x1b5413c41278f52 0x1944325846d0842)))))))) (q (q (q (q (q (q (q (w 0x1cbc488879d04c6 0x150c413837b0bee 0x202c67789130182 0x18bc5e387b9104a) (w 0x168c3d54279808e 0x49c13c86810f5e 0x11cc1dd8d1c84f3 0x244c6d08e610fd6)) (q (w 0x11c3178bc70f72 0x1ea409382790a1e 0x14ac14c8eaa824f 0x2c5c2af8a430cc6) (w 0x11c09385eb04f3 0x16ac21c8408824f 0x150c52142998c5e 0x1ee434f857d0cfa))) (q (q (w 0x192c39a84510c0a 0x96431787b115ea 0x49c3b18127008e 0x1c40074047808e) (w 0x198c6bc406b80d6 0xf1420441278e1a 0x18bc4fa82988777 0xd74379429984b2)) (q (w 0xd7600c80d508c6 0x3a5436d43e7800a 0x18bc19544218e3a 0x11e02387ac8657) (w 0x29cc5af859312b9 0x2c5c317856713ba 0xe8c67a86cc8873 0x213c160830b01be)))) (q (q (q (w 0x1e0425342c19ba6 0xe8c04e443f850a 0x37c26b84db0cca 0x89c0d3409d909e) (w 0x11ce44c8792844f 0x230c36d821d0e4d 0x135e07987a689a7 0x199c444866d0bbd)) (q (w 0x2f82287c88d01e6 0x89a0bfc26b02fe 0x392c4d540498092 0x1ee20b2c16501a6) (w 0x33bc40a422798f2 0x146602385fd1472 0x17e469b8cef1075 0x2a9c3dc452b808e))) (q (q (w 0x2f1c18585a38f5e 0x1ebc28987e48bbf 0x10a44204513978e 0x17cc28c852b160a) (w 0xe0c3694429808e 0xd84192877f0426 0x2b84491816301f6 0x26842508a9d0452)) (q (w 0xb944e780d30196 0x84e58287ee81f7 0x177c02386b701f5 0x1f9c10987f081f7) (w 0x58c71e831c8427 0x190e3518a9d0caa 0x6ec32d827f0945 0xbb418e8a951c7a))))) (q (q (q (q (w 0x230c0b2821d0c86 0x200458287f8863b 0x2c7c3df46438a06 0x1aa635b87e50fee) (w 0xc743da85731601 0x11c35b80fb0616 0x2a343e6431d8bbe 0x17e432188030d73)) (q (w 0x1aa418e85f30bfa 0x177c07d80471e96 0x9fc77881b8863b 0x51c353846f00ae) (w 0x139c51684110cb2 0x383c0698899070e 0x17e42fe8f4b10e2 0x1cec3a2870f000e))) (q (q (w 0x1ebc18f87390e7e 0x177c02386b7063a 0x228a18ec7b101f6 0x375442780351186) (w 0x2a9c420431f9d9a 0x177c67787b88bbf 0xc741858047063e 0x10442a046c1897a)) (q (w 0x248c4d1846f0da3 0x1b56172826b0452 0x1b020a5c14b1345 0xc4418680470daa) (w 0xc7c11346c1863a 0xc74023830b178e 0xc3418886d50d82 0x201218fc31d008e)))) (q (q (q (w 0x1ebc360caa7088a 0xc7c379c30b178e 0x3b3401a88a28ee7 0x9fc11547759186) (w 0x6fc0dc85fd071a 0x11bc39489c10eea 0x3b34135821d1186 0xac6158899a8373)) (q (w 0x9ce13980b10529 0x268c353801b06c1 0x12f40dc438d9206 0x1a9e3b9831d008e) (w 0x2c4c40185870f99 0x4f4087857d0a86 0x2f5406f8a2d163a 0x267433e824d052a))) (q (q (w 0xd8416b8d730d3e 0xc2c35b838d1de2 0x1c2fc85fd0be6 0x11c4388e0f0036) (w 0xed432c824c86c3 0xe1c26384c909ce 0x1cec3a287510fc6 0x75419087390e7a)) (q (w 0x17e400d836103ae 0x21c470785f30bfa 0x1a9c3d780070906 0x11c35b831f0ee6) (w 0x1ee218ec7b1063a 0x29ba18fc30b07a2 0xb6c52543218962 0xb6e23c862f0986)))))) (q (q (q (q (q (w 0x1fd4402825b0b15 0x1ea43a3812e86c3 0x307436686930812 0x1ebc18583d10abe) (w 0x3ee18e80fb06ca 0x11d4329825b0f51 0x150434f43878c32 0x2a6c19043b58816)) (q (w 0x10243dc86a3076a 0x188c317867d0d26 0xf442af86cf0d9a 0xc443d78047183a) (w 0x200a186c30b061a 0x18bc0238db10582 0x102430c84750d9e 0x29b460e86cd0d26))) (q (q (w 0xc461b287af0abe 0x1a4c204838714d9 0xd943d7855f0d9a 0xd9407d830d183a) (w 0x28e207dc30b063a 0x9e43668d370a12 0xc3660e80470abe 0xc343c282db1015)) (q (w 0xb6e02385f30bfa 0x1ebc186c55f14d9 0xc741b280fb03ca 0xb942d140fb8616) (w 0xc7600380fb06a2 0x196c4c68e750bad 0x9fc25184a70cae 0x19e40dd81bf1766)))) (q (q (q (w 0x230c0b2821d152a 0xc8618e87a882cb 0x59416b8ab50f99 0x2c040238f4b0d46) (w 0x2d0412d86cd0cfa 0x15cc18e86c10642 0x874461872882cb 0xc86766831d925a)) (q (w 0x24fc3da82bd1529 0x21bc52188c30142 0xd4416c82d70d1a 0x1fd2050c0fb008e) (w 0x15cc05083878686 0xcc440240a182ca 0xc8c28943b58fea 0x59405083d18d6e))) (q (q (w 0x131e1a187e48143 0x131a264c05b06f9 0x37c4191c6b70646 0x2860b280fb0142) (w 0x290c31187190f69 0x15cc34680471226 0x764232822482cb 0x59417287b8844b)) (q (w 0x59605080fb06a2 0x374c4208aad1005 0x10cc22644c7808e 0x1adc263862f1226) (w 0x3ec19084338ae6 0x1ebc0b280a1008e 0x141c3d740a1800e 0x28605081e5000e))))) (q (q (q (q (w 0x1ebc0b2c3d10d81 0x10cc3d74321800e 0x9ac23743d1800e 0x2a5c1b0830c8867) (w 0xab43d443618abe 0xab41da8360855b 0x1d7c25887c0855b 0x162c3df43618abe)) (q (w 0x3d2c1b0825b0e8e 0x157c3af830d055a 0x11c3be80a0855b 0x1464582852a861b) (w 0xd842fc850a86c3 0xed602380a1061a 0x113658280c11029 0x17f42268e611075))) (q (q (w 0xed2226c0470bf2 0x17f42f982130686 0xed602380a10bf2 0xd42263c681178d) (w 0x2842fc80fb0436 0x1ae210dc3b5008e 0x200c19884291e96 0x17f42f982130c86)) (q (w 0x11a1dac0470bf2 0x110c3aa44298efa 0x2c045a58e9b0986 0x40a273c7e50fde) (w 0x150c2a48b130cfa 0x383c74d83a3098a 0x139c28187ff1002 0x8943f741038906)))) (q (q (q (w 0x2f40818343098b 0x1ebc02385f90bfa 0x86c081c429076a 0x35d42a0421b8142) (w 0x82c32c865f133a 0x11940be81a50522 0x11a1dac28b03b2 0xb9c1da44e79e3e)) (q (w 0x21bc0be87b9057e 0xb5c21484e703b2 0x2842fc80fb06a2 0x1ee2173c21b008e) (w 0x22ac40083710e6a 0x5f40d881d9123e 0x2842fc80fb125a 0xc34173821b008e))) (q (q (w 0x17cc1a187f081f7 0x2841b282db008e 0x11e474241b181f6 0x18bc13c84c51016) (w 0x11c2fc85fd0362 0x3ec050836505b6 0x86e11288268363 0x6c4145830d04f2)) (q (w 0x17e407d836505b6 0x2212050c0470142 0x268a07dcaf71262 0xb9410e89230da2) (w 0x1efc07d87f50363 0x2a5a16dc5a91c86 0x1c2d142e7936a 0xb6c57787b8861b))))))) (q (q (q (q (q (q (w 0x11c05082350476 0x11cc32a8d8e85b7 0x8d457087270d46 0xdc6172858d0476) (w 0x8ec11a85a90361 0x6c602380a105b6 0x1614230845317ed 0x1dfc0a5834f145a)) (q (w 0x1cac36f872d0eca 0x15c0de42db95c2 0x9fc44c87b5152a 0x1dfc158814b01a6) (w 0x230c39386df1596 0x11c10e80a115ba 0x1a8c71c87b480af 0x9fc73a81bc8297))) (q (q (w 0x196c2518d750942 0x230c2ea8e390bb2 0x200a158c211041a 0xac43d087cd1a1a) (w 0x84411b814b05ae 0x2841198057041a 0x1aa202bc0471e96 0x15e02b83431e96)) (q (w 0x52e0d881650b52 0x1efc6fc81210fcd 0x4863f887ef0fea 0x390c09083430619) (w 0xb6a090c14b008e 0x8ec11a82410452 0x11c09087b10297 0x15bc33041218142)))) (q (q (q (w 0x1a7413d87b50b42 0x59c5478a9d0dba 0x4840b2804700ae 0x15e21480070f5e) (w 0xc2c1a682e70925 0x48602380a11ba6 0x48442080fb0f99 0x15cc16040fb9842)) (q (w 0x177c2cd8d388243 0x11c00381211072 0xd1c1a0863701f6 0xf4207dc04700ae) (w 0x3ee07d80570de6 0xc7410786d51571 0x48656e8ecd043a 0x3ec35b80470142))) (q (q (w 0x8d416d405780ae 0x15a07dcadd0482 0xe1c18640578852 0x15c58280c102cb) (w 0x6c673087b88183 0x30602b80c10b2e 0x2bdc2d58b490811 0x59431780a10466)) (q (w 0x106c405416580ae 0x390c09b829f09e2 0x1ee43ce88270676 0x3040b28597044e) (w 0x28411980470482 0x1c02b862f0b8e 0xd3c1c240c18642 0x150c2048e3f0c2a))))) (q (q (q (q (w 0x33bc48985ab0616 0x4de317823315ee 0x1bc469c83490755 0x28409b87b882cb) (w 0x4de02380c100ae 0x1ee411281651039 0x171c0508137044e 0x304145800700ae)) (q (w 0x2bcc3674137808e 0xf443d7830b19de 0x15c31786b7026e 0x3063d880c1000e) (w 0x4de349850d0811 0x15f4204845118cd 0x329a0b2c5430ad2 0x25b409b84090c26))) (q (q (w 0x1aa431e8b130d26 0x15c31789bb02ca 0x89209bc0a10466 0x1ebc7a581370686) (w 0x11c05080c10296 0x1f2a09bc057000e 0x2a3a0b2c801151a 0x3d2c0b28167129a)) (q (w 0x1ebc02b862f0466 0x11c05080c10296 0x1adc0908137000e 0x1ec406080a1008e) (w 0xc040db82208183 0x8d41bd888b1c3a 0x1134109413790a6 0x11c2fc85fd0b8e)))) (q (q (q (w 0x52c0d887ea8297 0x171c10d82268297 0xd84185892c82cb 0x2f1c0a5828b02ca) (w 0x3040da85f900ae 0x3ea02bc0470142 0x11c05080c10bf2 0x40e060810300ae)) (q (w 0xe34496820f1575 0x15c0818add01f6 0x6d42fc85fd0d6e 0x1ec402380a10182) (w 0x1ebc3dc83ed00af 0x2b2060c05706ca 0x1f9a056c62f162e 0x1fc42ce8371095e))) (q (q (w 0x11c02b80c10142 0x8cc10387c281f7 0x40e02b80c10142 0x40c1b882070f99) (w 0x11c02b80a10466 0x2fea081c0c11e96 0x12bc3e5814b8c26 0x3d2c07d867b0206)) (q (w 0x15c06080a10466 0x30409b80a081f7 0x31143cc4103808e 0x40c3d5847909ca) (w 0x15c05080470482 0x397c3d340fb81f6 0x19ea07dc0fb00ae 0x1fc440888390296)))))) (q (q (q (q (q (w 0x17cc2fe85f904f2 0x284119804701f6 0xd245d940fb80ae 0x1ed40c382970616) (w 0x11c07d80c10abe 0x15c13c80570142 0x17cc13c87b48183 0x17ac02380570182)) (q (w 0xc8c15640c180ae 0x15c1b280c10f5e 0xa5c185831081f7 0x1ebc02380fb0f6a) (w 0x3ee02b83650182 0x1ea42af80ad1681 0x3043d780a10466 0x2d02056c05706ca))) (q (q (w 0x34dc51c88030296 0x157c05680fb0be6 0x15c1b280c10f5e 0x1eb402380a10466) (w 0x23a416b8b9a808f 0x30fc25980c5083a 0x118c41f40578a5e 0x22545c940a185a6)) (q (w 0x3a056cb8915ee 0x19c036811901fa 0x98c64385310106 0x3ac00f800e8183) (w 0xf5c236809301e2 0x98c18580c10812 0x122405380a10302 0x57c062813d0286)))) (q (q (q (w 0x1eac3da87b905a6 0x11c056849d0f4e 0x3c041828e803f 0x1ec2050c07d0812) (w 0x137200fc7a9003e 0x282026cded009a 0x5f426640a1829a 0x37c43689c10616)) (q (w 0x124431d83c509ba 0x5bc28340c1808e 0xad445a80710c16 0x2b4c62384d501d6) (w 0x1244338801f09c2 0x34084401f808e 0x31d40d683cf0276 0x111447387a2801b))) (q (q (w 0xcdc54686cd0cfa 0x2b43dc401f803e 0xf9c16940f1808e 0x3ee3d4883f05d2) (w 0x171c24e80f10f4e 0x78c0f280470532 0x7c093862f13ba 0x1c344b6401f8f62)) (q (w 0x40e3178b13166e 0x106402380090119 0x46606c8b848213 0x13a40f982ef11e1) (w 0x389a093c28b0f52 0x8ba09bc1d71642 0x168441d8b250c26 0x2b442088a10b3e))))) (q (q (q (q (w 0x3cc56483a30686 0xc9209dc0470922 0xd4c1078bfd15c2 0xa2c35b82e506b2) (w 0x31d409c8127027a 0xd0c02384911592 0x309400f813b01e6 0x7c195801f008e)) (q (w 0x103a084c109024f 0x424567819b03b2 0x7e023801f024e 0xbdc13c81290bb9) (w 0x11c00f83f11236 0x42604e87b4803f 0x9cc0be81870589 0xba4378835d0f66))) (q (q (w 0x1274172883f05a6 0x2c22093c433008e 0x193c0628531082a 0x239c30c8d390f46) (w 0x89433e84090f66 0x2c0452180c10b56 0xb0412d87b50c5e 0x1e9c09387a91682)) (q (w 0x3c400f80470bfa 0x4243d340c18f56 0x2b3c0048d37003e 0x11c00f80c109c2) (w 0x2b240a685e68183 0x187c3d1879901e6 0xfcc3d482e505d2 0x30400f80f10922)))) (q (q (q (w 0xd0c28740f1808e 0x7c06082b901e2 0x20456440f18ce2 0x2b24546800c8103) (w 0x7cc3498b4103be 0x1b3c31a8b010ed2 0x11c24880f10662 0xba43d140f18182)) (q (w 0x28043d941098f52 0x23ec5bb41278f52 0x49c0f986930042 0x13546d4800f0f72) (w 0x3c42708009188e 0x2b400f84910182 0x1fd2010c7b1008e 0xc7c43640ad815a))) (q (q (w 0x8448d80df015a 0x2eac71740ad808e 0x1ed43d489c905a6 0x11c01084df0922) (w 0x30429185dc8183 0x1e9c04e886d0616 0x137c1f88671015a 0x11c010891b01be)) (q (w 0xfc43d5801f0bfa 0x11c2d880470042 0x2e94584401f8042 0x2761e584188043) (w 0x32e200fc573003d 0x158c45940ad8336 0x71c0388417096a 0xefc44883f507de))))))))) (q (q (q (q (q (q (q (q (w 0x3061c584e10922 0x201c4118e430fa1 0x49e27e840881e3 0x1252094c01f0f75) (w 0x1fc007413b8626 0xcc3d389a51b52 0x1e640e2813b029a 0x12f42c2845108ba)) (q (w 0x2ccc5b3854d0a86 0x109c73f87b880ff 0x14ec3d384950616 0x1fc3d48259029e) (w 0x19c42a684fb16ca 0x4a45998579097a 0x22ac39b88e880ff 0x1fe03f85808297))) (q (q (w 0x57e36d80b117fd 0x1eb2055c2cd0155 0x321c055407f80fe 0x1fc3d540ab829a) (w 0x59672187a280ff 0x25fc36e85cb0d89 0x71400087a301a2 0x2ccc3ab8b670e2e)) (q (w 0x1fc09485470a9a 0x1fe3d587ad0b02 0x2ac0b7c46d0811 0x10920d6c263190e) (w 0xf7c23b8c8b06e6 0xe8c49884090336 0x12645068c3917a2 0x154033806d001e)))) (q (q (q (w 0x4ec3d384d7035a 0x29c3dc89271636 0x12f433888f509f6 0x1fc094813d0af2) (w 0xdec24f8aea80cf 0x331c017889f06ea 0x3cc4a0406d84d6 0xd9c0d8c253048e)) (q (w 0x4f444787a7065e 0xbf430041b58f52 0xc2c1b641b785ae 0x71e58d813d092a) (w 0x1ea40db81b504b2 0x1fc25e812900ce 0x129c00e86d680cf 0xec27f83ab0df6))) (q (q (w 0x1eaa0dac8c304d6 0x2992033c7ad00ce 0x27fc3d441b7832a 0x3d7c44787a70856) (w 0x76603f8067027a 0x3c4103c3130369 0x19c00f84bd068e 0xbac17c40f183b2)) (q (w 0x3c8424a84a7090a 0x1f0458d80d1128a 0xdd4243420d8ff2 0x97c16b81c6841f) (w 0x1eac6dd814111d2 0x1fc25e8129041a 0x1eb407881d900ce 0x24c40cc840880cf))))) (q (q (q (q (w 0x2cb434089710f72 0x103c07989bb0b4a 0x19c427d87a70832 0x72a03fc0670af2) (w 0x9640cd86770046 0x8e197841901ea 0x1fc44787a90f4e 0x1c3459f407f80ce)) (q (w 0x3c62bb860f0462 0x274c3f286e50fe9 0x6665428bc10f7e 0x223c0cc80230f51) (w 0x19c03f81650252 0x169407888468047 0x12f41d08a830c3a 0x81c0118067003e))) (q (q (w 0x6d203fc023097a 0x1fc3d440f18616 0x103c37287b880ff 0x2a040b985c482cb) (w 0xe40a785430056 0x1eac27d840f0bee 0x59434d897b0c0a 0x19c4094807f0832)) (q (w 0x210a015c0670af2 0x8f449e87cf0392 0x285a03fcc2111ea 0x3447a5843f0c1e) (w 0x1f020b2c249127a 0x15dc5c681611522 0x169438687b91086 0x1fc1358165081e)))) (q (q (q (w 0x1fc4e987a280ff 0x8c01584bd0252 0x1c02011c7ad00ce 0xf84601842f0432) (w 0x28c13f82d905c2 0x18422e89111666 0x90430f8c410f12 0x2984204402b828a)) (q (w 0x269409885710226 0x24bc17f833f0122 0x19e493814d01e6 0x24c4ea85711e79) (w 0x1fe0a680f308da 0xcfc0d380511591 0x2c5415182a50a86 0xf82028c6650cce))) (q (q (w 0x16e2051c3db0992 0x386431283a70caa 0x16c0c481bc8227 0x1ecc76187a8828b) (w 0x14429041658f72 0x1ecc307807f00ce 0xac15c87990f72 0x3cc338834711ea)) (q (w 0x1e6419788a68333 0x321a0e3c7b90f52 0x10241e5817500ee 0x210c0a6892704ba) (w 0x1e643a085a51376 0x3cc0cc87b90f66 0xd1c47a802b0572 0x11740e3402b8ce2)))))) (q (q (q (q (q (w 0xe8c05280a302eb 0x150c2a380f309b6 0x28e14f8b1b1186 0x28c01c81750af9) (w 0x1e9c27d829f0056 0x8c2bc86710252 0x1c4c423402b8f56 0x28e2bc87d11e96)) (q (w 0xdcc0b082d71475 0x10ac51d87b282eb 0x1b141b9816105ae 0xa7c6dd84a70dba) (w 0x20520ccc0230056 0x1b74362880f02ea 0x3d8c29a8f4b094e 0x8c01581990f86))) (q (q (w 0x4a458d813a8057 0xadc1684129897a 0x201c1458671108e 0x4ec09081b88277) (w 0x7c25e8807029e 0x2fac0c282be8243 0x100209dc8e90296 0x151c35e86bb00da)) (q (w 0x2702036cb1b0afa 0x29426982cf007a 0xe6476854f0072 0xadc3d482f30f31) (w 0x11741ba806c814b 0xeac052806d948e 0xa2c25e86710276 0x4841338b1b1186)))) (q (q (q (w 0x230c76680390216 0x4a40908267053e 0x3d0a01cc02b0046 0x99c1898e3f0076) (w 0x266c2088260814b 0x129c251814b11c2 0x3b3446180a504ce 0xe601c87aa8243)) (q (w 0x32ac4a2820f094d 0xe0a068cb1b01a2 0x61c0b185911596 0x1b9416b87cd123e) (w 0xc2c3e08267168e 0x6e2094c79b062e 0x4a43e7854f1596 0x1f2c18b812100da))) (q (q (w 0x230c05280d1053e 0x2c6c24a82671d9a 0xac00f84bd0146 0x203a036c0390046) (w 0x3c8445584a702ea 0x1f0c7b188090a6a 0xac135803900da 0x5340d6402b8046)) (q (w 0x1b61358ba68073 0x1022051c6670d65 0x198c31c80d18762 0x24a2090c6530c96) (w 0x282094c61b1eba 0x286061826300fe 0x66c1d7866b15f1 0x5d62b98b928277))))) (q (q (q (q (w 0x10ec20485a70175 0x36c1e18c3918ae 0x2ee24888b31516 0x171206dc2af0ce9) (w 0x95c3098171182a 0x666738898e830b 0x233c332804d1eb1 0xd0c0798c2d0d9a)) (q (w 0x15c4504404d8016 0x183c5e588d4835b 0x72612a87b68373 0x198c4d480310b79) (w 0x132018c60f178a 0x7660d5804d8ae6 0x18445c586410c91 0x8360a684770106))) (q (q (w 0x26920ecc1d90ce9 0x53424b856b0102 0x8c40ca81988103 0xbda107cf75054e) (w 0x4566968629022a 0x15840a884b1150d 0x29d420442118d1e 0x12d2109c39700ba)) (q (w 0x183c09042198b5e 0x6541534121978a 0xbb42c741998332 0x88634781208437) (w 0x3f409589730269 0x14ea075c14f01d6 0x157422340fd829e 0x6c407e412b8aae)))) (q (q (q (w 0x6dc1b441358556 0x3cc19781b1854e 0xaac0d841b78556 0x9e71a80268363) (w 0x89e16f82ed0e4d 0xe4420383b916a1 0x282038c5fb00e2 0x12415440a1924e)) (q (w 0x12663a8ac90cda 0x137c292812b0425 0x14b408a82ca845f 0x34ac5bb84f4846f) (w 0x4e211ec4e500ba 0x33454f40498092 0x30f2124c26b018e 0x291a12fc14305c6))) (q (q (w 0x15f42fa8b6506ea 0x94c741426188ba 0x83a129c975029e 0x12213cc0f31ce2) (w 0x41c0df404981e6 0x2e43d1427b8306 0xf1c00740b985ae 0xb542988402852f)) (q (w 0x2c22f42998812 0xd2c47287a2855b 0x17143f08e408563 0x95c309817103a6) (w 0x12ac3d442bf83ba 0xd2c4bf42c18f6e 0xb366fc87ac858b 0x3ce2167c2550f66))))))) (q (q (q (q (q (q (w 0x1eb479c80b905fa 0x2d1c13087988173 0x1a8c16b82df0e56 0x19fc2378da70666) (w 0x1eec3d680b90f72 0x47400586750f6a 0x474167826b12ca 0x1edc1608ea912ca)) (q (w 0x9860ab87b08173 0x2e63db80b90405 0x1ea2101c6270291 0x138c15640b98172) (w 0x194a167c7b70172 0x184c331869301a2 0x141c5dc82c704b6 0x1a4c00684dc81a3))) (q (q (w 0xb1c19b81df0cca 0x141c2b98bb9055a 0xa5406f800b151a 0x1fba006c26b030e) (w 0x13435487e90536 0x34412a87b9001a 0x2e416082cf155a 0x662006c7a90f6e)) (q (w 0xabc15f8e7101e6 0x194c2368930809b 0x30f41258121014e 0x3ce430782d7125e) (w 0x23d415887b9124e 0x1343d340b99896 0x2c3dd89650172 0x30e40d68298809b)))) (q (q (q (w 0x3cc34c8be912e2 0x124427189f70356 0x81205cc3470016 0x2062b5808104ba) (w 0x1fc040820d0811 0x1e8c48a87a701e6 0x1eb43908e430f32 0x1eac3dd87b10172)) (q (w 0x2c625804d0f6a 0x206189818a809b 0x12f433a82af0f4e 0x1ecc3d589650f5a) (w 0x1eda05cc04d0f76 0x39ec3d140d192ca 0x34416641218696 0x2e43da87ab0f66))) (q (q (w 0x343db800b009a 0x2e61a381d8809b 0x24c416b834b0505 0x259457b81751e72) (w 0x19d415787a704d6 0x34434087b881a3 0xb12068c9650f5a 0x1eb457b81751262)) (q (w 0x1ee41728bae82eb 0x1eac06887b302ea 0x13405c89650f5a 0x1edc50e87b7001a) (w 0xaac035817a801b 0xeba026c5bb04ee 0x2e6155819b1d3e 0x3460a78a1106cd))))) (q (q (q (q (w 0x2dcc07f844b03ed 0x1d840a7832f04ca 0x11e4275809681ff 0x5d653f8760812f) (w 0xf320bdc19b03dd 0x178c42f804f0cc6 0xd0c258829c809f 0x6660cd8c8a8317)) (q (w 0x178c3348d6d1b11 0x766317819b1972 0x25d412982471421 0x7be2fa8bd883bf) (w 0xdac1b7824714c9 0x4cc03c80dc83ef 0x247a03cc08f051e 0x1a0c5b1408f8592))) (q (q (w 0x3c0c2e240dd8e02 0x15b40b886130352 0x8361698bc68353 0xdf2123c5990605) (w 0x94e24184a11c3e 0x289a0c5c5670315 0x191c142413f827e 0x3c3452c425b8502)) (q (w 0x1e9a0fbc40d03ee 0x7da12ec7bb144e 0x103455541f782a6 0x18d44e386aa850b) (w 0x8845e2428f974a 0x2a2417f80308443 0x3a12018c60f0a66 0x15fa14acc1d0c6a)))) (q (q (q (w 0xa143d1854b03ee 0x1ea412c83050f72 0x1edc44987bb0a96 0x1e9a0fbc00d0f5e) (w 0x1edc3dd80db0726 0x343d781f70392 0x36e06d87a683ef 0x1ea46c289f10f4d)) (q (w 0x1edc3dd854b04aa 0xa160fb800d0f5e 0xaa432582750219 0x382c0be80df0c46) (w 0x325418581ef0996 0xc430787a305c6 0x24443cc83a90bea 0x1ed448687a70a96))) (q (q (w 0x1edc00687af0016 0x122c3b786d88063 0x241c2658b070cbe 0x24341d485f50a96) (w 0x2c3da800d0f5e 0x5f456a42758f6e 0x40420488d90c72 0x37c1028131080a)) (q (w 0xcfc128809110b2 0x14cc0a68f5303ba 0xc43d982750f46 0x1e6448687a70af2) (w 0x1edc00587b51222 0xc600687af0a96 0x2460068d770f5d 0x7ba098cdf70db1)))))) (q (q (q (q (q (w 0x241c24581310312 0x1ebc1d4890d0a96 0x1ee44e88091001a 0x1eb43da83a90062) (w 0xa140fb87b70016 0xc63dd800d0f5e 0x1712048c8930ce9 0x5c430984511212)) (q (w 0x372098c3a90e66 0x1e2c38140dd965e 0x343d783a901b6 0x6263db803104aa) (w 0x1164172806d01b9 0x1ecc0c480e101c6 0xf643dc82e50262 0x343d7825501b6))) (q (q (w 0x7943db80310122 0x41403c800e80db 0x3d7c3d18125025a 0x6045e9851508fe) (w 0xa3c25486630c6a 0x16fc32584ad0736 0x5c430985c10b8a 0x1b42f687b30e66)) (q (w 0x15243a48a7904ae 0xb9433985430a8a 0x15e41ea83d90f72 0x24400687af04aa) (w 0x1eba036c7b70062 0x116203cc00d10b2 0xb9403c80e101c6 0xf643dc806d1776)))) (q (q (q (w 0x1ebc12a809101b6 0x1eb401887b7001a 0x2e5c46c87b280db 0x1ebc2a18ed70cc6) (w 0x2f4c12a8187001a 0x27c45dc87b7066e 0x343d787b704aa 0x1eb43db89790f52)) (q (w 0x19d2048c06d0062 0xd1c3db828b0356 0x30b41a28b9681bb 0x343d783430a7e) (w 0x38e06e87a70bea 0x41606e8b0b0f4d 0x4962a285491019 0x4b635b800d0f5e))) (q (q (w 0x9a46568045034d 0x2e2c03c80df0fb2 0x1e8c23b814d0106 0x4b44888bbb0f32) (w 0x14fc61684090816 0x1e9c3db800b0686 0x1ee407187b301ba 0x1b40488031020a)) (q (w 0x1eca018c7ad0392 0x1b1a022c7ab0012 0xe643db40318062 0xfa461540318062) (w 0xc601887ac80db 0xf5424e8ee70f6d 0x1e6018800d0af2 0x6a412380250b89))))) (q (q (q (q (w 0x29e412b81710c26 0x1e8c2b384b10e92 0xa2c31889450f76 0x1ec41ea8483093a) (w 0xb043db800b00f2 0x36c00687af0062 0x1040e640918f6e 0x4cc04c885113d6)) (q (w 0x29e42c9810102b6 0x35f43a489850812 0x358c6dd856712ce 0x18c410687bb018a) (w 0x297c06f82c100ca 0x1ec43da87af0122 0x1edc005800d00f2 0x2e3db80db0062))) (q (q (w 0x38412985511091 0x35543db8255109e 0x343d780310906 0x159c58f40418016) (w 0x1ea43d180410f76 0x1e43d887af13c2 0x1edc4bc8031001a 0x10406e800a8083)) (q (w 0x2f1c47a80408017 0x10600687af0062 0x343d788710061 0x1940c58dba80cb) (w 0x1e43d880410f76 0x2e00587a70062 0x343d784c70061 0x1ecc005811d0f52)))) (q (q (q (w 0x8a45e340418f6e 0x2c08e87a90082 0x343d780310f6e 0xfbc1c483d28017) (w 0xc61bc8b64801b 0x68a020c0f30a51 0x296417a82fb0652 0x2c01587ac80cb)) (q (w 0xea437688588057 0x174c01f85d480f3 0x213421a8a6a807f 0x1ee204cc1490123) (w 0xf7a025c04b0116 0x543308bb10982 0x12dc3ae8001003a 0x89c38e88ab04d6))) (q (q (w 0x5bc6a440db91d2 0x2d1c2b283290a3a 0x65c51540dd82a6 0x3740328a6506b6) (w 0x3d6206ec25914ee 0xbfc5aa8409023e 0x38e0ee80f3124e 0x22f40f183f70cdd)) (q (w 0x15dc16541018e1a 0x2b5c2218e9a820b 0x3fe19780fe823b 0x1e5c31585470a2d) (w 0x4b633f8b33161a 0x1d6424783ff0f3d 0x5be216879682b7 0x402075c0eb001d)))))))) (q (q (q (q (q (q (w 0x4064dd85a50eda 0x62617686091c09 0x8040d68c4901d5 0x26ec2d288bd0232) (w 0x385c04c40eb8922 0x194463981748317 0x65e7718ab482eb 0x1902027c04f0159)) (q (w 0x194c22087f30442 0x6c2056c60f0c96 0x123434541a3940e 0x6a60ae82f6834f) (w 0x1d5a0d5c5610091 0x2ccc5528b6516d2 0x6b406e8140835b 0x1ea40a5872b0216))) (q (q (w 0x93c204410b8f72 0xa44297851d02fa 0x52e1058319171a 0xb740d8c6af0f45) (w 0x9ac3dc814b0216 0x7c3dd87a711d2 0x42e00587a90082 0xf8c56d8377042d)) (q (w 0x72622e867f1dfa 0x19842d68431076d 0x1645d886db016e 0x22dc0a3845d0392) (w 0x1c3c3c787b3025a 0x1cb4080871d0e9e 0x10c3d182270e56 0x42c343867f18b2)))) (q (q (q (w 0x1eec45588e904d6 0x1043d3800b003e 0x42e3da87af0f52 0x12c0d48c590f45) (w 0x1043d3810b0f62 0x42e3da87af0f52 0x5741b6830b0121 0x1a1c33f842b0086)) (q (w 0x8c3d8804b0116 0x9641ea810b0f5a 0x1eec3d388e905ae 0x1ebc3d48041003e) (w 0x2ec2045c00b0f6a 0x5b4001800101ce 0x89c37e87150e3a 0x23a43dc867f0086))) (q (q (w 0x1ed445581611086 0x2c3d7801f0f76 0x17dc048c7a704d6 0x2c1ea808b081e) (w 0x1ed43d787a90082 0x23a40f688aa8117 0x58442187b88217 0x1e9c085808a83db)) (q (w 0x1ebc3da87a90082 0x29c1c780268117 0x95c1318357027a 0x72c105894f1262) (w 0x5843d18e2d049e 0xec16b82d902fa 0x22ac15a88e30f72 0x23d418988e91286))))) (q (q (q (q (w 0x1ed4338828b04d6 0x2c00f87bb068e 0x42e0a181ac804f 0x36433183cb001d) (w 0x77406180e316aa 0x1964561872a81b3 0x3d7c471890f0216 0x66430b80d90f46)) (q (w 0x1eec1ea802b01e6 0x66c127800b003e 0x2a4c46385b481b3 0x1ecc709837b0cb6) (w 0x35942d887ad020a 0x72e0cd824f07aa 0x1d40e580d90f61 0x72e1348af881b3))) (q (q (w 0x77617283f30506 0x66c0ee80d90f71 0x9e3da80270f4e 0x78c00784991275) (w 0x210c11881731e6e 0x66c04e81dd0f72 0x169438685f70122 0xf540458027081e)) (q (w 0x9e3da87af0016 0xa2447081ed0f65 0x22c01382e11d02 0x1ebc00f87bb0f6a) (w 0x14745c640278016 0x183c386808b973a 0x6b2048c9bb0b4a 0x374357809d8282)))) (q (q (q (w 0x3763da872b01b3 0xec0c880d90e3d 0x52c06e83170522 0x1ee402587b10056) (w 0x1eec3d3826b07aa 0x2c3da8041003e 0x354716827281b3 0x51c0e4801300b2)) (q (w 0x1be4387878f025a 0x1ecc10e872b0e5a 0x9c4e987a30202 0x1eec06c867f0086) (w 0x1043d3800b003e 0x12743da87af0f52 0x3763d787a904c2 0xc2c1f180950629))) (q (q (w 0x24b202cc03b00b2 0x1646c686e1084e 0x5d4228847d0f32 0xd2c3d880cb01a6) (w 0x10c06e87ad0046 0x9c1ea80d90cfe 0x7c3dd87a704b2 0x1ed43d787a90082)) (q (w 0x24437240598016 0x198405a815a8123 0xaec39381db0eba 0x36624e876d03c6) (w 0x29ac42682bb0869 0x2540c2830b03c6 0x8c1a587b11422 0x10c2f2878701b2)))))) (q (q (q (q (q (w 0x1e9c135802707aa 0x19fc2d2870d0082 0x1eec3da80910f72 0x17dc00587af003e) (w 0xf540058059081e 0xdcc25240598f52 0x247c17582c30f46 0x1ec43d9802b02d2)) (q (w 0x153c3dc804b0122 0x1e9c00f87bb07aa 0x1ee204ac00b0082 0x25420780910a9e) (w 0x1ea402087a700b2 0x7c3dd87b507aa 0x9c062800b0f5e 0xb5c6838b088083))) (q (q (w 0x21449881010022 0x1e8c1f28459049e 0x1412f803b02fa 0x1ed41ea83131286) (w 0x7c3dd87b1093a 0x9c06287af1a5a 0x87a002c00b0082 0x1e8c008c2e30216)) (q (w 0x93c0cc861701c6 0x143d3819b01e6 0x1eec3da8d2d0f62 0x9c06287af003e) (w 0xeaa002c00b0082 0x1cbc7a940598626 0x41429687b306f6 0x1eb4011834b0f62)))) (q (q (q (w 0x9c3da83d5000a 0x1eec196800b0f5e 0x2c02087af003e 0xb840448c36804f) (w 0x1e9c0798198810b 0x9c044c1e5010a 0x1ebc00f87bb0f6a 0x1ec2013c00b0082)) (q (w 0x1ed40028023020a 0xf54013840f0f5e 0x1eec020832d0016 0x22400587af003e) (w 0x1ebc00f87bb0082 0x1552002c7b50016 0xec19c85510a96 0xe7c2108037067a))) (q (q (w 0x23a406d816b0e4e 0x19fc02188ab0d0e 0x746d240278016 0xf2446d8ddb07ca) (w 0x152c24d8cfb0b12 0x19fc021826b000e 0x1f5430040378016 0x47c4de4041800a)) (q (w 0x1e8c194817513c6 0x10416b82ef06da 0x31401b87b1086e 0x1f543dc87b5004e) (w 0x2c00387ad04b2 0x3bd442f4027800a 0xcbc33b82a10172 0x9643d3888f0336))))) (q (q (w 0x5bc1ee40378f52 0x19845d884c1097e 0x1d74000801d002a 0x22ac343872719aa) (w 0x1c6c74a878704d6 0x10633f80430bca 0x10b400e801307b9 0x1e5c39387e315b6)) (q (w 0x19fc02183c900d2 0x96459a836c8113 0x18ac21b8a6b0616 0x10404485510a96) (w 0x17dc02185e50f0e 0x1f543dc867f004e 0x1ed425e80370f52 0x9e005800507aa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,56080864976936),(3,66527433515093),(4,15369674953),(5,120),(6,69521204585165703364550852),(8,4685909884022617899037),(11,802216581217963559589350285382),(14,4630962181),(15,17114521721),(16,69219120722232883017269396),(17,7933054824775393484840),(19,4685932402020687642664),(20,563009334029361193),(21,968390481539825761),(22,67405731934249298007662740),(23,123616502338691271628070930),(24,1002769819828085233265911865414),(27,8523359642329528320040),(28,981871040161447976),(29,4161200135),(31,2231322579063310783884993268908072),(33,69827176095791),(34,14295007304),(35,17114497145),(36,569519521387264314459261501481),(37,15101075580),(38,77077544423125892612939816),(39,5172603778213237989150174949457960),(40,621515420888817453818830643241),(41,139102516093015),(43,76473782435556781670899767),(44,4685860351023786680341),(46,1139534415481471191),(49,14610393298168948572204),(50,139101174431889),(51,9335020879133048807569),(52,8522967770889374326806),(53,110510717607976),(54,77077322891006340013678665),(55,62871559003799854209179781),(56,65289927318518902627016744),(57,110510650499112),(58,4362559508),(59,900795251014271017),(60,77076031231611611451564054),(61,1139534415280136349),(62,7933059331675972051077),(63,968387731620339857),(64,38387121402423667723870263),(66,69823350890541),(67,4685793756146604852239621397282973),(69,626468994951386398606839259310),(70,126459139006569),(71,25389656068909432026865670),(75,123709353959584),(76,314474552673773600288448823340),(78,14942565340419967426633),(79,16980435031),(80,76472491149944326888497192),(81,1139540462862303411),(82,4685765758937326567428),(83,123154966519841),(84,292766964148076561),(85,8043717261627418091656),(86,9372085526609383825584),(89,8080543201829485658269),(93,5132019148640833932820583650861188),(94,544985588530061384),(95,986407079945412756),(96,69823509831552003835764776),(97,117110270566547),(100,1013427578131259513),(103,1139516820878729288),(104,7121298997547969659037),(114,28412966872730374338822148),(116,855784546461073555),(117,69823915659921624640233513),(120,105009132511287),(122,7932955736791659372584),(123,65289927296000907241775238),(125,475406757781021669106756452392),(126,7932969247040316088360),(127,8301904128514372903062),(129,9408879931164336685096),(131,572014334193311791),(132,105563586273377),(134,12483698833),(136,999917328065290387),(137,38387859348754407243718697),(138,1139534415213011101),(139,9224385462233481183389),(140,8449599695888791609477),(141,1148544913673674942),(142,9408879935014842319048),(144,954848889688039465),(145,123709488177345),(146,311992023466450110261653766217),(147,13826097243),(148,9335083946571738980540),(149,8449622218285445210325),(150,60814756982695405956235399389583343648),(151,16913170588),(152,69217386214818015691218984),(154,968380035038945320),(155,4612136427873383317563),(157,8523364144838100836392),(159,4686035980413466550289),(160,85771571437601),(162,3837386678228132069383),(164,2361467000100808409132),(170,2555893126505803441505386650501140),(171,123709488275649),(172,869298094524833937),(175,8052839599858199612684884603092996),(178,990878238006607936),(184,125905692565544),(185,125905155432488),(187,76473007717345529561391145),(188,125355399610409),(189,8523219990611120283688),(191,3837170487853496639494),(192,140202431127709),(196,69827377799213),(197,314474552673773598088888680484),(199,8389615661),(201,30829600855720029130375172),(202,100617059360808),(203,1148543262258495645),(205,127005875298344),(206,1148544912062472232),(207,7010591510958125006983),(209,76471679358093247563087912),(210,819750800901324841),(211,21104029991808657678981247812363452435),(212,1013428127954116765),(213,569520428081629025431142531113),(214,1824027674583572512),(215,35737148063764),(216,139102516682780),(217,4538394495273078022217),(218,47284704755767),(219,9335020881332072218664),(220,76473081517824926968938653),(225,101716034101288),(226,1787975786545356806),(227,824245051793604624),(228,551318249168903006821270602810786891046920),(229,968378385771577395),(230,792724804889280552),(231,828753601908244520),(232,828759099600601128),(233,828759099466383400),(236,631419243619153454699425988648),(237,220455974060076),(239,106115221397544),(240,123708011126856),(245,4686036001853272301606),(248,32946364882313732575207461),(249,1148555358832697527),(252,314470320990746151607964385324),(253,1067459227310989472),(255,10805321808),(257,314470321470298439982804025388),(259,572004437380833335),(260,8707709974639616860300),(263,76473007555196150827106344),(264,9335183028513326948509),(265,9335065933273747882199),(266,572013781216280623),(268,8117540287063797235863),(269,68722496970772),(270,1024059),(274,9408879935012694573097),(275,217711691407406),(277,562996687497781268),(278,76775497444670171669586105),(279,1139536614907371733),(283,76473007712839181356212264),(286,1139534415212912816),(289,980468157966578024442530897949),(290,127008761323727),(292,3173119234093455941638),(293,11879702568),(294,391843407506776071),(300,12953460776),(301,225205272552120326),(302,9371765713300472725533),(303,572010483352526877),(304,118211795755104),(307,69822679736361),(312,2576175541247685173355517024067628),(313,30239120072723),(316,76473007667786141511548968),(317,4685941425711475925000),(318,47832917008403),(323,38388006895683750626705463),(326,2089303612808252278287980057387012),(330,1148541613997940919),(331,972895730904744068),(335,468429892288585769),(341,106115288719400),(344,116558702059575),(345,4686036001853272301576),(347,136351858475049),(348,136352328261673),(350,6778691589),(356,3099219652964123844614),(360,139101174431904),(361,68723839262740),(372,68725986828317),(376,572025879065714767),(387,4685941425712012869679),(388,68727664427053),(402,4648863265240792809516),(403,76473081477279882985767057),(404,12953575596),(406,16912474177),(410,9408875411621656584232),(421,14228357141),(426,31435871794158843229233184),(431,7674683292164526555269),(433,17281992423875962987930555386316767248),(434,123703179010133),(444,4686036001855420047430),(455,139103322087612),(462,3726634151795065544742),(466,3837359664329499680776),(471,1040455772025577512),(477,1040451375120089287),(478,117106109390951),(480,1013428127551529143),(484,69825297080375),(501,959353042293112966),(504,123709488275657),(505,12819292285),(508,117112150016204),(521,69823657405496341939363895),(529,572025878663061551),(531,1819524076835168311),(533,16912711765),(534,69827377635407),(537,68723168092201),(539,12953329760),(540,140203236532264),(542,129756265242800),(548,25389729855890675002957845),(551,127008023109777),(556,3099323250599295860742),(562,140203236565127),(564,8523368653386268418184),(567,68722832547881),(576,4612149937022662311958),(579,314462765019928638537383469100),(580,123155771826209),(589,4612122915423689965597),(603,37782621459495174577225732),(604,626466576952128180762808254664),(605,8449581680390233628820),(609,140204511649982),(616,9261238420729274294334),(617,4612068849687434674180),(619,14429642806),(620,110513871790215),(630,1148524020469547165),(631,549493036716580919),(633,9335092958719668560078),(635,4685941425715099918383),(639,10256777048639016419346),(640,69827377356839),(642,4686022491058282971183),(648,250085953230192743415229333508),(651,314474552969038610054706028588),(655,8449491581454416584764),(657,631424381959769236288298270902),(666,55531041792029),(667,68727664697389),(668,31131979925111421794402308),(670,869299193969377320),(672,4021840609816753848364),(679,69827377422381),(685,1013430876867469472),(690,1139531664957341856),(710,5704744965),(714,8302021240249244057760),(729,1013427027905683604),(731,563007134804754477),(736,125908377247908),(737,129756332302376),(740,38388006931717495716503634),(752,68177841807444),(756,1139528917520556215),(759,968389382498730167),(767,127007486189744),(768,16912474172),(769,68725181521949),(783,436884902009708561),(784,9408668240540165390376),(799,55617339886201042805039145),(802,683379777538981855730166046724),(828,544991083470594086),(832,125902470684737),(835,8389091348),(836,1139536614571671572),(837,2576175536109455283082613892792364),(843,158473856260901196308523589639),(848,3837377666082014568477),(850,10470006845),(855,139102516682909),(866,5704744980),(868,8389492765),(873,213856219611140),(876,243207025469734916),(877,218254266122244),(879,213858904293420),(880,222652312633348),(881,3318039),(883,4464566964588139323421),(884,9335043350396437602324),(885,8818548027131586863177),(887,69827377856541),(888,55529364185129),(890,3252501),(895,4686035991410126430228),(896,3320765255823988736044),(899,3318043),(906,3252517),(912,53331213426705),(913,216057927548972),(914,213861052039244),(915,217707194990636),(917,222105241501740),(918,224854020571180),(920,139103590383780),(928,1040432681274671254),(931,1013431975707943069),(935,3252551),(937,468430991934496847),(939,222657145061452),(941,217709342736460),(944,8301904132362797957277),(945,1148544913673560104),(947,1071980420131061933),(949,486445391383535689),(951,55528692883461),(955,468429891147628585),(956,959377234770149510),(964,3837251565841264443409),(966,563017030409134125),(969,2213816478618603274244),(990,252568181091784311385539313736),(1001,3099219652963989602310),(1002,16979378263),(1017,139103053717710),(1055,68723839262756),(1057,139103724937380),(1060,463922444504809545),(1062,69827377741886),(1065,68726255427661),(1068,463922444504735766),(1069,3837386691974577856580),(1070,131401304367238),(1077,1130524467246309524),(1091,17114325164),(1093,468429892288585764),(1095,101709120978984),(1098,1139532216055480524),(1100,218258762539014),(1101,14647178705423942434820),(1102,123709488177287),(1103,4058752127207096115207),(1105,387322213545590788),(1108,1139529467276009619),(1109,3691282452),(1110,139103590645948),(1115,468429891482845189),(1116,1040457423105220809),(1117,9335025395928627650708),(1118,121510330744989),(1121,696339),(1125,69825498669118),(1126,139104194699472),(1132,463926292795432998),(1134,1139540462392582301),(1140,4026982420),(1141,7969952819276588228756),(1143,17046675516),(1146,8523849793),(1149,972894631259349128),(1151,68726255222825),(1155,572010484829143110),(1159,35737349390365),(1162,572013781887410217),(1163,109960826789897),(1164,807170154911494033511581073480),(1167,4026982436),(1170,990898032773144724),(1171,139102919516317),(1175,139100905914525),(1176,139103053660317),(1177,56631627382825),(1178,468429892288651341),(1185,69823350890534),(1186,5704925213),(1193,67103426737417438858125462),(1203,1148556458747240655),(1224,130857253478605),(1225,9335043375135651045417),(1227,968380035039117478),(1232,8389287996),(1235,3837386693622905561120),(1236,139103590695076),(1245,127008962699471),(1248,3691298838),(1249,391853303446970375),(1255,8389099540),(1257,8523849757),(1262,140203706269883),(1265,8080633274370245238932),(1267,1013431976379195542),(1269,113260906021007),(1277,1040455223410761924),(1280,68726255263785),(1282,127008962560166),(1287,68010194790013415992754316),(1292,1013428676904648840),(1302,563003285440143392),(1303,468430991934283783),(1304,549710364953821236456986525734),(1310,463918595878494230),(1316,4058752127208035786790),(1322,828762946816958503),(1323,544992186539229222),(1325,140203236270257),(1326,8523409190730717003911),(1329,125909249663177),(1330,139101174472878),(1333,69827377872958),(1336,1067409743313969188),(1338,1013430876934693071),(1342,32946549349750620708782124),(1353,46733808074772),(1354,31131979875570177766735876),(1358,8389099556),(1361,8191340761509778399374),(1362,69825498669088),(1365,12953518237),(1376,139103590424753),(1377,69827176046639),(1379,4575283472122610548780),(1383,1040453574143418569),(1387,9408879935014238273736),(1388,3837386691972967055367),(1391,1139548158972928061),(1394,139102986592444),(1395,563001636575420442),(1396,486445391383175204),(1398,3837386691975785865248),(1402,140203236393136),(1404,968378385771675814),(1405,1139521219596877969),(1407,69825297129531),(1409,1071983720276877513),(1412,990910129817288852),(1416,31434395847454166983286789),(1426,140202632208556),(1428,8389353532),(1430,127008761110703),(1433,53331481927712),(1436,117108525670534),(1442,563017030140936269),(1445,140203236368577),(1452,534854480019477858642341445640),(1458,1824027674583752780),(1461,8523287566048020906046),(1462,69827377504285),(1463,1040455772226904199),(1464,53331481591825),(1465,12953534641),(1467,981902929958609095),(1468,8389492827),(1469,972895731106570441),(1473,68916741666351189388239046),(1475,69827377872990),(1477,936844940499099788),(1478,139102986444974),(1480,468430990793498671),(1482,4612154448320548937801),(1485,9335178530960543686844),(1486,8707894651365021622478),(1488,68916926151808524284928198),(1490,1031444175731146949),(1491,463906499438460975),(1493,123709890928846),(1505,9408911450314413629510),(1506,139105000005852),(1507,8322211925),(1515,9335178527112722612397),(1517,455617247499208736162452267081),(1519,129757876101284),(1521,129757876101316),(1529,3837377684775725768740),(1531,15053106169081231933484),(1534,68723839180832),(1540,981896882443124862),(1541,9408857406568660320428),(1547,127008761307337),(1550,140202833731774),(1551,46733606666269),(1559,123314270987379752888311884),(1565,544996034964398118),(1566,571992890830938144),(1568,436884902143926289),(1574,14942434725584272367692),(1579,1139528917520589001),(1580,68723167961108),(1583,14026547294),(1585,9408879935014238224577),(1591,8302025743848468717728),(1595,314455812589494558115252715524),(1599,8302034751047790600349),(1600,69823350890518),(1602,68723839221796),(1621,24741763325972),(1623,68723839320096),(1625,2089249138005804045390101610545156),(1636,981889732597473426),(1640,8389607469),(1643,8389017645),(1651,1040457422434017446),(1661,572025879535558743),(1664,9408974511706863960236),(1669,1148524019664003133),(1674,222105442828317),(1680,9224227824150620070045),(1686,1139534415213011092),(1687,139101979811997),(1689,544992186538844167),(1690,544994935452770340),(1692,55529028526100),(1696,56631627276329),(1709,495452590638293065),(1714,139103322218702),(1715,1013431976714739913),(1716,1013427027637182621),(1722,563017029335531597),(1741,30225359324858747822686214),(1743,3837386693624247951396),(1745,68724644683836),(1747,69825901027375),(1749,1139536614907257008),(1757,10469679125),(1758,55529699688493),(1764,55531041792020),(1765,572025878663061566),(1769,56629010030633),(1770,4464575966839121977352),(1773,4095636594410358423596),(1774,4827785482278566801817606686490711),(1780,1139534415213011077),(1786,3800258986957171122180),(1788,463926292661215273),(1794,69827377856572),(1796,55529364144169),(1797,4058752127208505663561),(1798,69825498636368),(1803,8389091364),(1804,572024229798355023),(1807,572013783632502857),(1820,554003234286264358),(1823,292768064666525737),(1825,5704785949),(1833,55531042127949),(1835,572025877991931983),(1841,3837377684225969987616),(1845,8302007725051845279901),(1848,12819292332),(1860,7121271975400583823510),(1861,468400752277233669),(1868,1004359347591594057),(1882,17282053211673979174780475922614108164),(1894,46732935503877),(1903,125907840344228),(1905,9408866404422468894877),(1906,76473782494107423305220253),(1908,139103590645924),(1916,12885942397),(1929,127007486189734),(1930,1139536613296578748),(1964,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2443054 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11440fd81ff0f61 0xcdc3258d010ec6 0x1f543178c6315ea 0x1ed425e87a904b2) (w 0x9a020c00507aa 0xdc02087bb0a9e 0x1ee425e87b507aa 0xcb2013c0050faa)) (q (w 0xde00280270faa 0x1ed407d84390f61 0x9c1a387d50f72 0x1eec023849d000a) (w 0x13a020c00b006e 0x13e317819b07e6 0x1ecc443811d0205 0x20fc020816903ca))) (q (q (w 0xdc3dd804f0f4e 0x12f43ea87b9004e 0x161ea87b5000a 0x15c404980df0265) (w 0xc2c2048cc90526 0x15941b6852f0a3a 0x1b8409e8141015e 0x1abc3d18d15035a)) (q (w 0x2c135801f0f76 0x168445b8ad905ae 0x58416b87310f66 0x1ee412c88ab11d2) (w 0x8541ea87b10056 0x1ea402580050be2 0x9ac005801f0f76 0x171c05687b2804f)))) (q (q (q (w 0x31dc1244037800a 0x1abc3d180c7019a 0x2c3d7801f0f76 0x9c01b85a115b2) (w 0x1ee412c826b042a 0x17c41ea87b10056 0x1eec3d4804b000a 0x9e00587af003e)) (q (w 0x1ee401381b70f4d 0x9e3d482590f5e 0x27042e884571899 0xde07383df07c6) (w 0xc000801d002a 0x1b8200ac00b0be2 0x2b645ca8661034e 0x1bec00a84b70b42))) (q (q (w 0x22ac34387230e56 0x17c433f8da704d6 0x4c01b40158016 0x2c2f88003003a) (w 0x173c0188b868027 0x9cc05a86610b9a 0x2c2f8826b0cfe 0x3540008012803b)) (q (w 0x76c39586f7003a 0xa4a000c9d31b4e 0x9ac18b8e170892 0x1c8c37d80008027) (w 0x274c24e80150026 0x1eec6d383d50056 0x142f887af003e 0x18940e240138016))))) (q (q (q (q (w 0x1eb41858a6b0076 0xb5c0d4815d06da 0x316447487270f46 0x7c3dd8da70d0e) (w 0x18945fb40158016 0xeb444f8d3306f2 0x32c06988990a72 0x1c9c39681570f5a)) (q (w 0x17c400f87bb1b4e 0x1ec400a821d0016 0x1ea412c87af0026 0x1e8a009c005004e) (w 0x7c3dd89d301fa 0x2c3d387a904b2 0x4e3d780270026 0x1684330867d15bd))) (q (q (w 0x2c405b879302be 0x1bec38a84ff0006 0x9ac5d387230e4e 0x14189803b1902) (w 0x2c3d7801f0f76 0x23c03a40038026 0x320412f800305b2 0x7c3dd83130076)) (q (w 0x127400580130f5e 0x12e426880568007 0x1244189822f09be 0x5400187b0802b) (w 0x1eec64080df07aa 0x4c00587af003e 0x8dc04087b28007 0x8c60f87b10f46)))) (q (q (q (w 0xf5413580030f5a 0x4c3d7801f0f76 0x1c843cc40038016 0x1ec400887a30142) (w 0x1ee4005801f0f76 0x37a426f80ba802b 0x7669681150a4a 0x1ee400285c7002a)) (q (w 0x1c9c2a98afe802b 0xbc1d68771038a 0x2a4c10580b507b6 0x24bc1fe8e53126a) (w 0x216c35a81f105ae 0x1dac1bd8bf30c0a 0x8dc29687b30b42 0x8c3d88e430f46))) (q (q (w 0xc3d380150f5a 0x7c3dd83d50f72 0x142f880130f5e 0x16416440038016) (w 0x2db4169891f0076 0x5617283131902 0x1eec00988f50005 0xe00587af003e)) (q (w 0x192c53286391129 0x183c39885c11dd2 0x9640b081690f66 0x2b469a87b28027) (w 0x142e3891f03ea 0xc00587af003e 0x1e9c07981a2804f 0x1ec40158013004e)))))) (q (q (q (q (q (w 0x17c41ea87b90096 0x79400587af000a 0x4e3d482590006 0x9e07682771d11) (w 0x147a017c5a10b6d 0x1ecc0b981d3004a 0x3d4013800f005e 0x153c3d3888f065e)) (q (w 0x1ea412c801305da 0x7c3dd80050be2 0xc0f2800b0f5e 0x1d6c44d85d68027) (w 0x197457c8e1902fa 0x79c14082690cb2 0x2ccc55280c7019a 0xb840a181af121e))) (q (q (w 0x794738800b0be2 0x1e6405380a8804b 0x1ec401287a30142 0x1e9c17085c7003a) (w 0x4c0028003010a 0x1ebc005801f0f76 0x1ecc0b48d9e804b 0x1ec472187a3046e)) (q (w 0xf5401287ad0046 0x17c400980030f5e 0xb84300800b000a 0x7c3dd80030026) (w 0x145a001c00b0f5e 0xea41bc82f104e2 0x4e00585f11c3e 0xcbc5ed84370a79)))) (q (q (q (w 0x178400987a7111e 0x142f88003000e 0x1162009c7a90016 0x1ec2011c7a31a16) (w 0xbbc24d8d9b00da 0xcdc03c80e10046 0x1c2f0826b145e 0x2c00285f10006)) (q (w 0x188c524402384b2 0xa9c333817d0d96 0xcbc03c80df0546 0x1eec01187a7111e) (w 0x142f880030026 0x170a009c7a90016 0x18143a1801708a2 0xde470f8e050e4a))) (q (q (w 0x1ea41d482f10312 0x1c2f0801305da 0xc00580050be2 0x961358cd68047) (w 0x943d3888f0c41 0x1eec19b807901be 0x1ea400981e50046 0x142f880070bc2)) (q (w 0x90a009c0030016 0x32bc1a884590db6 0x64659828d04fa 0x28bc5d382d3107e) (w 0x2c2f8800704d6 0xb2454e402385ca 0x273c00585f1000e 0xd45ac40278902))))) (q (q (q (q (w 0x102431a80271786 0x273c06284bb017e 0x120400585f10752 0x115c6d183da804f) (w 0x1eb401387b28063 0x1eec01187a707e6 0xba41a3810911ea 0xf54338857909f2)) (q (w 0x178400982e5097a 0x142f88003000e 0x1f4c14140278016 0x197c2458d33190a) (w 0x9c092884910b2 0xb941d482e90062 0x1c2f0801311ea 0x14001800b0be2))) (q (q (w 0x10243118990804f 0x2c942a185591c16 0x3d6436540318262 0x356c46c862302fa) (w 0x1e406f80310f66 0x1eec01387b1183a 0x8c3d383f311ea 0x17c400180070bc2)) (q (w 0x8e009800b000a 0x9e33f8537120d 0xf842bd89a11091 0x1eec0c0803900aa) (w 0x15e408480a7004e 0xb941a387ad0752 0x1c2f0802317fa 0x4c00180050be2)))) (q (q (q (w 0x195c3c640358016 0x150c01888490f66 0x1e9c1f98b25183a 0x1ec447a87bb004a) (w 0x4c01181e5006a 0x17c400180070bc2 0x1eca001c00b000a 0x247c37881611086)) (q (w 0x2cb404540058006 0x4e4dd85a50c1e 0x147420483c50bdd 0xdcc0628b090a5e) (w 0x1ecc0b387770512 0x124400287a70026 0x2c00185fd0056 0xe5444a401387aa))) (q (q (w 0x26ec3078be3115a 0x17f435081b08047 0x1ea43dc800b0006 0x14742f78408804b) (w 0x3452018c4910a5e 0x2e34087820b035a 0xd600585fd0dd2 0x14bc28e83bb0061)) (q (w 0x1ecc00f87bb006a 0xac00982d70046 0xf5400580030bfa 0x1ecc01287a70362) (w 0xac00982d70046 0xf543d4804b0f62 0x1ee400580030bfa 0x14743478bd68047))))))) (q (q (q (q (q (q (w 0x16944218b9d03fa 0x5f428840258c2e 0x9b4137801b054a 0x38243bb828904d2) (w 0x1d0401287b302ce 0x1e643d3844f01e6 0xd1c15c861f000a 0x17f41ea802b0ce2)) (q (w 0x13ca002c00b0006 0x2e2c0f1401b9376 0x2e6c04186910412 0x10240bc861508ee) (w 0x1e64227807d029a 0x6c3d981670f12 0xb5c17187a3124e 0x17f41ea802b000a))) (q (q (w 0x5da002c00b0006 0x210c3078be31aca 0x34b200dc9bb0b4a 0xa7c3d685251326) (w 0xc2fe801b0f66 0x143d840258016 0x8e3dc8023004a 0x1e8c1ea80eb0055)) (q (w 0x17f43da802313a6 0x2c00f87bb0006 0x51c03081c88063 0x1cac3858787025a) (w 0x385c4e982670e46 0xd600585fd02ce 0x2c56185010cf1 0xd404c80378cfe)))) (q (q (q (w 0xc43d981671c2e 0xc00f87bb0f52 0x23d400587b50046 0x7c3dd87b50046) (w 0x4ac4f340318016 0x137c0d48bab0432 0xadc55540358922 0xc21586710516)) (q (w 0x39aa01dc00b0d36 0x11d43a38a05099e 0x2cc0df840902fa 0x8cc1328b73122e) (w 0x1e9c1978b2d0ec2 0x1eb4215815d0076 0x1ecc4dd85a5006a 0x2c00185fd07aa))) (q (q (w 0x1ec43da80230d36 0x1a9447f40358062 0x13e00181a90083 0x59c027888b0f59) (w 0x2c00185fd006a 0xc43d887b50046 0x1eec3da80231df2 0x1caa011c00b003e)) (q (w 0xadc18b8065013a 0x19c41458dd304ce 0x2c001801f0f76 0x17ba018c7af0046) (w 0x8201ac491087a 0x1a22010cbc50d1e 0x8434780c5174a 0x1e9c01a87f3178a))))) (q (q (q (q (w 0x183c56088dd0062 0x17f43d783d50056 0x96a010c00b0006 0x1e8c369850504de) (w 0x2b1c46e877f0d0a 0xddc1bf86050c1a 0x24cc2d0814515d2 0x44c01087b302ce)) (q (w 0xf5402587b10056 0xc2fe801f0f76 0x1ee43d780230016 0x3c19f819e8043) (w 0x30c29981191dca 0x181403386b28063 0x59c3c48ae90f32 0x14cc02880310f66))) (q (q (w 0xac00887a301e6 0x24543d385c707aa 0x7c3dd85fd0046 0x1ab2008c0030016) (w 0x1e8c307852d0422 0x1eb46fc8e430f66 0x171c00887b1003a 0x1ea415c80030046)) (q (w 0xc33887b90042 0x3752008c7af0016 0xd9c1198265122e 0x53c00088e905ae) (w 0xc2c18b84270dc6 0x19c41458dd3056e 0x274c3d1802307aa 0x7c3dd80030022)))) (q (q (q (w 0x2132000c00b0f5e 0x1242a18b870406 0x171c00f87bb029e 0x8743d487a7065e) (w 0xf544e987a30002 0x1eec00880230006 0x1ea400587af003e 0x1ea43d7849d04c2)) (q (w 0x1e9c19781aa8003 0x4bc3d8815d0076 0x1ea400087ad0056 0x2c00185fd07aa) (w 0x1a6c3d780230b8e 0x1eec00888f50022 0x600587af003e 0x245c0ac81c7056d))) (q (q (w 0xbac0e087a300c2 0x1ea400982d703d2 0x19c401287b1000a 0x2c3d785fd07aa) (w 0x1ee4001800102c6 0x5f42a18a30800b 0x3cc18d89970d86 0x1b8439f87a70f52)) (q (w 0x31c13486590cba 0x32ac0bf825b019a 0x58c0a281d503ae 0x124400f87bb0002) (w 0x2c00185fd0056 0x592008c7af07aa 0x1e8c29988dd14e2 0x12c3d8802b0022)))))) (q (q (q (q (q (w 0x17f43d783d50f52 0xc00081630016 0x4600287b50f72 0xa04185817d0395) (w 0xb843d383510376 0x7c3dd89150476 0x58c00585fd0f5e 0x1ed400880030002)) (q (w 0xfcc57c4005800a 0x7ac3d3826902fa 0x4002843308de 0x17f43d7801f0f76) (w 0x51a000c00b0006 0x1c8c1d2870b00c2 0x33ec10e85811bb6 0x17f421189d30a96))) (q (q (w 0x5845ef40058016 0x1bbc0bf87b30c0a 0xadc55587a30dce 0x1784338828b1386) (w 0xc2fe8001000e 0xfaa008c7a90016 0x21c07f892501de 0x274c3d185270186)) (q (w 0xf543d985a5165a 0x1c2f087ad097a 0x2c00185fd0002 0x59c01b818a8027) (w 0x1ed400887a70026 0x1c2f080050f62 0xc000800b0bfa 0x317c32740058f52)))) (q (q (q (w 0x1c2f080290c0a 0x2c00185fd0002 0x6843b38c0a8023 0x148c60e8ddd0812) (w 0x199c34980110f62 0x1ecc2a186630cca 0xcdc52d86cf0d96 0xf54338862f18c6)) (q (w 0x400387ad097a 0x4600580030bfa 0x9bc02d805f0325 0x754159843303d6) (w 0x1eec33f80050612 0x1c2f087a90022 0x2c00185fd0002 0x1dc05540058f6a))) (q (q (w 0x24c4ee835f021a 0x11942d28575048a 0x28040a687b315ae 0x42430f81810f32) (w 0xd1c3d684bd07aa 0x1c2f0800505ca 0x400580030bfa 0x892008c7b50c5e)) (q (w 0x2b5c235811b052a 0x4c47f87b28027 0x12f41ea80110f62 0x178400282e50f6a) (w 0x2c00185fd000e 0x1417288ef0002 0x17f400080070bc2 0x1caa002c00b0006))))) (q (q (q (q (w 0x1c02008c423043a 0xd8c09b806104f6 0x4e00585fd06f2 0x4c0b38e170d15) (w 0xbc41bc87570022 0x2c2fe80071c3e 0x2de461740118752 0x2c0038541002e)) (q (w 0x4e396874b0752 0x188c32d8e990d9d 0x5e1d48a490bae 0x3d640f986eb0d95) (w 0x5c0be81870f4e 0x419b807901be 0x1400580030bfa 0x9c0308362802f))) (q (q (w 0xde4008802f0566 0x17f40038e1f05e2 0xd42008c3a90016 0x6ca00ec2351722) (w 0xfec3c786a30c5a 0x17f410e80130e5a 0x37d2009c0110016 0x24cc46c8e0906fe)) (q (w 0x1b6451e40138026 0x51432f826f1d16 0x86c219846f0476 0xb9400e801302c6) (w 0x443dd80170f52 0x1c2f080050752 0x2c00185fd0002 0xe03980388003)))) (q (q (q (w 0x1c445482970811 0x164938c5709c2 0x15c42b580c10811 0x150c5b54011959e) (w 0xc4c4a1841302fa 0x22f459c81d88027 0x5e0cd8f13033a 0x6e200ec14f05a1)) (q (w 0x2ddc2f740219376 0x26a476f86690812 0x9631283b28047 0x344035819503a1) (w 0x9e155832f0186 0x1afa007c06f001d 0xa631381831c72 0x54c13284d9001d))) (q (q (w 0x9e12c8026801f 0x160a007c47b001d 0x3342015c5490ea6 0xfe408b402f831e) (w 0x13ac2d98c6f10d6 0xe2c20440318a4e 0xc2006c00d0ab2 0x259c5d5403182a2)) (q (w 0x29f201ac0091ace 0x38644998ae91196 0x62470b80990292 0xe633f8167006e) (w 0x4e4088800f10b9 0x2dbc3118b870a86 0x3cc1df85a51606 0x3482007c32f029e)))))))) (q (q (q (q (q (q (q (w 0x1e8a01dc4ed0d2a 0x1ea41f887ad0c06 0x12600087ab0246 0x146c5bb80f709b5) (w 0x1240a88c7f0ab6 0x11e42728561113a 0x23ba024c0010f56 0x49a027c00b003e)) (q (w 0x1934345847108ce 0x1a7c31186050c0e 0x89c70c874f1232 0x1ed404684f70b42) (w 0x19fc09a80110f4e 0x2c3d7801f0f76 0xbbc3d182df05da 0x11417287a904b2))) (q (q (w 0x1ec400087ab0012 0x51c22a81f880a3 0x16042be8b8715ce 0x1b7c384872b16ca) (w 0x27ac551840880ab 0x176a02bc9bb19ce 0x1ed429c818d007a 0x150c35e809b00ae)) (q (w 0x2d143d9865b028e 0x102c4298d75145a 0x1c2438280f900aa 0x134c36f81db0616) (w 0x34c0658043036a 0x53c09a87a70456 0x1eec33f80010f56 0x1ea416f82ed003e)))) (q (q (q (w 0x1eb417787a305ca 0x1243d8804f00a2 0x1e9a01ec00b0f5e 0x84c4748d650782) (w 0xfc403d85610696 0x10e00087ab09ca 0x24bc53a838f0811 0x10a027c05d0a5a)) (q (w 0x92c02787a305c6 0x12c272823d0f52 0x10e3dc80010f56 0x1eec2f48c3d0f4d) (w 0x2c00087ab003e 0x1eb41a586c48097 0x12e244804b009f 0x1602028c3bf0275))) (q (q (w 0x2342d0803f0d7a 0xa0201fc7b50f66 0x83c0b681c30396 0x14401f85a90046) (w 0xc2c18786df0e22 0x8fc11c835309ae 0x163461e83590f4e 0x1eb40018799014e)) (q (w 0x1eec0258005124e 0x43d5800b003e 0xf402187b10f72 0x5a4031403f8f5e) (w 0x247c18386db0492 0x23a406680c715b2 0x443da808d0b42 0x7c3dd80450012))))) (q (q (q (q (w 0x43d5800b0f5e 0x1e9c3d1804f04d6 0x1ee401f87a9019e 0x12e0058001007a) (w 0x17fc19486170459 0x53c0ef840906da 0x12c69782fd124e 0x1eac00587af003e)) (q (w 0xfc3d482590002 0x295a01fc03d0f72 0x7340be8c3b004a 0x1d3436d80af00d6) (w 0x96c391872702c2 0x168456c876f060e 0x1eec00887b5011a 0x1eac00587af003e))) (q (q (w 0x9ac3d982590002 0x116c24389448023 0x443d6858508aa 0x1eec57d87990282) (w 0xbac16e80430f62 0x1e9c16b87ab1e2a 0x1e8c17187a9019e 0x7c01e87b9007e)) (q (w 0x4600580010f5e 0x3c4c33189310d61 0x961df819b075e 0x269c5768e630e01) (w 0x1eb43d9808d0b42 0x24c2025c7b50016 0x28c53189530ae2 0x70c57c866b0cda)))) (q (q (q (w 0x8c0b88e7104f2 0x135c012804b0c1e 0x1eec55289270f4e 0x1eac002800b003e) (w 0xb6405382070002 0x1eb401f82d705c2 0x7c3dd89270006 0x1eac3dc8011000a)) (q (w 0xf402187b10002 0xdb2012c00b0f5e 0x33c0a787a701e2 0xb5c01287a904b2) (w 0x4400287ad007e 0xf400087ab0f72 0x1022002c00b0f5e 0x3a2008c9310252))) (q (q (w 0x29743bc402584ee 0xf6275806b1432 0x960cd83f30049 0x1cc23488fb0811) (w 0x4fc09e87990b2a 0x13ac23c86b704ba 0x32401e80250f4e 0x1ee400087ab097a)) (q (w 0x960058005013e 0xc201fc437012d 0x1ea401287a301ae 0x2c064803d007e) (w 0x1eac3d88005097a 0x10b470640258002 0x1e9c2a783c91bb6 0x152c2118cfb02f6)))))) (q (q (q (q (q (w 0x27c3dc85c7004a 0x5c0844025800a 0x1ec400487b9009a 0x1eac04f80470872) (w 0x5e002800b0002 0x9ac3d48dbd01f5 0x130c3498c088063 0xc412c83371696)) (q (w 0x10e43d880170f4e 0x1eec023849d008a 0x171c04f87b9004a 0x43d580050016) (w 0x40f08ef8802f 0x1ec400583650bc2 0xd44b3800c804b 0x14c00480250f76))) (q (q (w 0x1ec4064847909d6 0x1eac00284bd0016 0x1ea2006c0170002 0x274c3d188f5004e) (w 0x43d5849d0bc2 0x1722012c0050016 0x9e5e380070906 0x16843d384ef050d)) (q (w 0x114012867f05e2 0x152c01387ad0bc2 0x3400b87b50002 0x1912012c00b000a) (w 0x385c34186f50032 0x2dc40aa83250eb6 0xac1a98b2906aa 0x6040018799014e)))) (q (q (q (w 0x16842db85790f56 0x1ed41de8001008a 0xba41728109002e 0x11c24e85e10f52) (w 0x1400680250f76 0x181436440038016 0x3b8c22887a30ca6 0xaac1b7833503fe)) (q (w 0xa2c1f9800304b2 0x1eac004800d002e 0x11c24e85e10002 0x1400580250f76) (w 0x5f403581ce8007 0x11641ce8161015e 0x1ea415a82e5107e 0x402287ab0ce2))) (q (q (w 0x28bc24e85e10936 0x1400680030f4e 0x943dd8047077a 0x5e00b87b50016) (w 0x1e8c00b8259032d 0x178400187a70936 0x1eec023849d0012 0x43d5800d004a)) (q (w 0x1782001c00b000a 0x1ec0904005978e 0x1eac27283f10006 0x88c320400d8002) (w 0x6c6d588cd0782 0x1243dc800d0f66 0x1eac0f084790f52 0x2c00f80030002))))) (q (q (q (q (w 0x283c3d4400d8f62 0x2e0c0098ba1083e 0x27ec0628dbb05ae 0x1ed469c86f1077e) (w 0x139400187b31a82 0x7c3dd83f10f5a 0x43d584790016 0x245409187a8802f)) (q (w 0x1eac00b88b90f6a 0x7c3dd80030002 0x1ec400687a70016 0x1ea46b48040801b) (w 0x1400180451402 0x2c00680c90f5e 0x363d880010f56 0xa2c00bc8f50071))) (q (q (w 0x1ecc00f87bb001a 0x102200cc00b0006 0x124447589e316f6 0x3e402a401b89c2) (w 0x6c3d680cb10a6 0x31416b87a9029e 0x1e9c455891f002a 0x1cac3d187070032)) (q (w 0xdc70b818913a6 0x59c00680010f56 0x7c3dd80030f66 0x1eaa00ac00b0f5e) (w 0x1e8a00cc0010bd2 0xefc45d80130d42 0x350445587b5018a 0x138424880190f4e)))) (q (q (q (w 0x17e40b380010f56 0x2c00f87bb0006 0x1fc49883268027 0x187c1448799018a) (w 0xa00cc00d0006 0x305c498401b9b92 0x1022012c66915ca 0x17bc26e8931005a)) (q (w 0xefc3a082ff004a 0xa436f4025924e 0x1dfc3c18b6515fe 0x24cc69a83810c1a) (w 0x6c06280250f6a 0x1ea415c80f30c7e 0x43d58671019e 0x7c3dd85f902ce))) (q (q (w 0x4c3d685350f46 0x2c001800d0f72 0x29400e87a88037 0x1e9c15b88ab0196) (w 0x14d415e87a30036 0x543dc80130f5a 0xc33887b302ce 0x2c3d7801f0f76)) (q (w 0x6f408386968027 0x34c75a8a950376 0x17cc70c86ff04fe 0x19fc351821d0d02) (w 0x1eec00188c3005e 0x1eb400687af003e 0x43d580130012 0xcc45140158016))))))) (q (q (q (q (w 0x1e9c0d289c11d9a 0x339c007863302fa 0x230c00a87b51606 0x274c34087a30f52) (w 0x1eac00980090f5a 0x7c3dd80030002 0x62007c00b0f5e 0x8c0b0802105ae)) (q (w 0x1eb472187a3124e 0x5600087ab0012 0x249c033807f0021 0x310452a81ba8023) (w 0x17cc00887990482 0x8c0b080150f6a 0x390c07987a3124e 0x19c406787a90572))) (q (q (w 0x1eac00980090f5a 0x1ebc001800d0002 0x4600787b90016 0x38fc3da82d70041) (w 0x241588313122a 0x1eec00180010f56 0x13a00ac00b003e 0x1ea478a82d705fa)) (q (w 0x1ee400887a7002a 0x1ebc0098009001e 0x32004c0010f56 0x240028003002e) (w 0xec3dd400f8016 0xb5c14583f3001e 0xbbc3d18a010f52 0x24002800311fe)))) (q (q (q (w 0x2c44072400f8016 0x1c2a58dcb00d2 0xcdc52d83688023 0x34e43da80110f76) (w 0xadc135824d1a82 0xbbc3d4800f0f4e 0x17e447f8a0105ae 0x2400680050ce2)) (q (w 0x1ef2007c00b0006 0x19fc2f98e571aea 0x2f400384830a96 0x11402387ad0f76) (w 0x40048005001e 0x6800b0006 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h26 h28 h44 h46 h58 h59 h64 h76 h79 h116 h120 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2443054 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2669 u56 56)⟩,⟨Z287,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2064,(R u57 Z3111 57)⟩,⟨(R u79 Z648 79),(R Z1547 u90 90),(R u37 Z2290 37),Z3428⟩,⟨Z942,Z1729,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4121,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R Z2804 u117 117)⟩,⟨(R Z377 u136 136),(R Z1389 u123 123),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z723,(R Z1577 u15 15),Z2365,Z3506⟩,⟨Z980,(R Z1763 u97 97),(R u57 Z2490 57),Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4152,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1199,(R u101 Z1987 101),(R Z2858 u117 117)⟩,⟨(R u65 Z450 65),(R u21 Z1456 21),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z792,Z1597,Z2381,Z3613⟩,⟨(R (R Z1015 u28 28) u148 148),Z1800,(R (R Z2591 u116 116) u122 122),Z3946⟩⟩,⟨⟨Z160,(R u120 Z1226 120),(R Z2034 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z528,(R u26 Z1511 26),Z2251,Z3325⟩,⟨Z883,Z1643,(R u79 Z2415 79),Z3689⟩,⟨(R u85 Z1066 85),(R (R Z1843 u44 44) u164 164),(R (R Z2641 u116 116) u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4103,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771⟩,⟨Z293,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨(R Z669 u69 69),(R Z1552 u90 90),(R u101 Z2310 101),Z3469⟩,⟨Z946,(R Z1737 u33 33),Z2466,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R (R Z2827 u53 53) u56 56)⟩,⟨Z403,(R Z1393 u123 123),Z2145,Z3193⟩,⟨(R u79 Z756 79),(R u79 Z1582 79),Z2369,Z3522⟩,⟨(R Z988 u81 81),Z1773,Z2541,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R u101 Z1998 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z466,(R u85 Z1481 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z799 u12 12) u15 15),Z1608,Z2387,Z3639⟩,⟨Z1029,Z1810,Z2600,Z3952⟩⟩,⟨⟨Z174,Z1235,Z2044,(R u121 Z2942 121)⟩,⟨(R u79 Z550 79),Z1516,Z2257,Z3351⟩,⟨(R u26 Z901 26),(R Z1654 u128 128),Z2420,Z3701⟩,⟨(R u21 Z1078 21),Z1851,(R Z2646 u123 123),Z4054⟩⟩⟩,⟨⟨⟨⟨Z35,Z4107,Z35,Z35⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨(R u79 Z334 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨(R (R Z695 u46 46) u142 142),Z1558,(R u101 Z2320 101),Z3488⟩,⟨(R Z959 u17 17),Z1753,Z2479,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R u37 Z1970 37),(R u120 Z2838 120)⟩,⟨(R u1 Z408 1),Z1438,Z2161,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u79 Z771 79),Z1586,Z2373,Z3547⟩,⟨Z993,Z1785,Z2557,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1218 120),Z2011,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u26 Z478 26),(R u85 Z1490 85),Z2205,(R Z3263 u123 123)⟩,⟨(R u79 Z807 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2399,Z3647⟩,⟨(R Z1040 u116 116),(R Z1815 u97 97),Z2613,Z3960⟩⟩,⟨⟨Z183,(R u57 Z1248 57),(R u120 Z2049 120),Z3052⟩,⟨(R u79 Z556 79),Z1524,Z2266,Z3385⟩,⟨Z922,(R Z1658 u128 128),(R u79 Z2426 79),Z3757⟩,⟨(R u21 Z1083 21),Z1866,Z2655,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨(R Z349 u69 69),Z1368,(R u121 Z2106 121),(R Z3155 u117 117)⟩,⟨Z719,Z1571,Z2358,Z3496⟩,⟨Z970,Z1757,(R Z2485 u128 128),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4141,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1190,(R u37 Z1974 37),(R u120 Z2842 120)⟩,⟨(R u65 Z434 65),(R (R Z1446 u76 76) u90 90),(R Z2168 u122 122),Z3225⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2377,Z3608⟩,⟨(R (R Z1010 u28 28) u148 148),Z1796,(R (R Z2565 u58 58) u178 178),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨Z148,Z1222,Z2024,(R u57 Z2925 57)⟩,⟨Z503,(R u26 Z1501 26),(R Z2220 u123 123),Z3320⟩,⟨Z817,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2411,Z3663⟩,⟨(R u21 Z1050 21),Z1822,(R (R Z2619 u59 59) u179 179),Z4023⟩⟩,⟨⟨Z247,(R (R Z1282 u81 81) u90 90),(R u120 Z2054 120),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R (R Z639 u5 5) u15 15),Z1540,(R Z2274 u76 76),Z3418⟩,⟨(R (R Z933 u81 81) u90 90),Z1725,Z2435,Z3774⟩,⟨(R u85 Z1104 85),(R Z1870 u116 116),Z2662,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1110 85),(R u101 Z1889 101),(R Z2672 u56 56)⟩,⟨Z288,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨Z654,(R Z1548 u90 90),(R (R Z2299 u46 46) u173 173),Z3430⟩,⟨Z943,Z1732,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u101 Z1941 101),Z2806⟩,⟨(R Z378 u136 136),(R Z1390 u123 123),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z751 79),(R Z1578 u15 15),Z2366,Z3517⟩,⟨Z982,Z1765,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1205 u56 56),(R u101 Z1995 101),(R u120 Z2888 120)⟩,⟨Z455,(R u21 Z1462 21),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z793,(R u79 Z1598 79),Z2382,Z3632⟩,⟨Z1017,Z1801,(R Z2592 u122 122),Z3949⟩⟩,⟨⟨(R Z163 u12 12),(R u120 Z1227 120),(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨Z532,(R u26 Z1512 26),Z2252,Z3326⟩,⟨(R u26 Z894 26),Z1644,Z2416,Z3690⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1844 u44 44) u164 164),(R (R Z2642 u116 116) u123 123),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z1905,(R (R Z2776 u53 53) u56 56)⟩,⟨(R Z296 u69 69),Z1341,(R u57 Z2080 57),(R Z3129 u53 53)⟩,⟨Z671,Z1553,(R u101 Z2311 101),Z3470⟩,⟨Z954,Z1749,Z2468,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R (R Z2829 u53 53) u56 56)⟩,⟨Z404,Z1425,Z2147,Z3204⟩,⟨(R u79 Z757 79),Z1583,Z2370,Z3524⟩,⟨Z989,Z1774,Z2545,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1215 120),(R u101 Z1999 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R u26 Z469 26),(R u85 Z1482 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R Z800 u12 12) u15 15),Z1609,Z2388,Z3641⟩,⟨(R Z1037 u116 116),Z1811,Z2604,Z3953⟩⟩,⟨⟨Z177,(R u57 (R u26 Z1239 26) 57),(R u120 Z2045 120),(R u121 Z2943 121)⟩,⟨(R u79 Z551 79),(R u26 Z1517 26),Z2260,Z3372⟩,⟨(R u26 Z903 26),(R Z1655 u128 128),(R u79 Z2421 79),Z3703⟩,⟨(R u21 Z1080 21),Z1855,Z2649,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4111,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u37 Z1912 37),(R u120 Z2792 120)⟩,⟨(R u79 Z335 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨Z705,Z1560,(R u101 Z2322 101),Z3489⟩,⟨(R Z962 u17 17),Z1754,(R Z2482 u128 128),Z3866⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,Z1182,(R u37 Z1971 37),(R u120 Z2839 120)⟩,⟨(R u1 Z414 1),(R (R Z1441 u76 76) u90 90),(R Z2164 u122 122),(R Z3209 u122 122)⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),Z2374,Z3598⟩,⟨Z995,(R Z1787 u33 33),Z2560,(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨Z139,Z1219,Z2016,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R u26 Z479 26),(R u85 Z1493 85),Z2214,Z3317⟩,⟨(R u79 Z811 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3649⟩,⟨(R Z1041 u116 116),(R Z1817 u97 97),(R (R Z2615 u59 59) u179 179),Z4018⟩⟩,⟨⟨Z186,(R u57 Z1251 57),Z2050,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u79 Z557 79),Z1529,(R Z2271 u76 76),Z3412⟩,⟨Z925,Z1712,(R u79 Z2427 79),Z3767⟩,⟨(R u21 Z1084 21),(R Z1867 u116 116),Z2656,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4115,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u101 Z1936 101),Z2796⟩,⟨Z353,Z1369,(R Z2112 u97 97),Z3158⟩,⟨Z720,(R Z1574 u15 15),Z2359,Z3500⟩,⟨Z971,Z1758,(R Z2486 u128 128),Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1193,(R Z1983 u167 167),Z2849⟩,⟨(R u65 Z440 65),Z1447,(R Z2169 u122 122),Z3227⟩,⟨(R u79 Z776 79),Z1592,Z2378,Z3609⟩,⟨(R (R Z1011 u28 28) u148 148),Z1797,(R (R Z2567 u58 58) u178 178),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨Z151,(R u120 Z1223 120),Z2026,(R u57 Z2926 57)⟩,⟨(R (R Z506 u76 76) u90 90),Z1504,(R Z2221 u123 123),Z3321⟩,⟨Z818,Z1633,(R u79 Z2412 79),Z3665⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1839 u44 44) u164 164),(R (R Z2620 u59 59) u179 179),Z4025⟩⟩,⟨⟨(R Z272 u5 5),(R u26 Z1294 26),(R u120 Z2056 120),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨(R (R Z640 u5 5) u15 15),Z1541,(R Z2275 u76 76),Z3424⟩,⟨(R (R Z934 u81 81) u90 90),Z1726,Z2444,Z3794⟩,⟨(R u85 Z1106 85),(R u37 Z1873 37),Z2663,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4077,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),(R u101 Z1891 101),Z2753⟩,⟨Z290,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R u79 Z657 79),(R Z1549 u90 90),(R u101 Z2304 101),Z3446⟩,⟨Z944,(R Z1734 u33 33),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z1957,Z2823⟩,⟨Z400,(R Z1391 u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u79 Z753 79),(R Z1579 u15 15),Z2367,Z3519⟩,⟨(R Z983 u81 81),Z1770,(R u121 Z2516 121),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1206 u56 56),(R u101 Z1996 101),(R u120 Z2889 120)⟩,⟨Z459,(R Z1470 u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z797,(R u79 Z1599 79),Z2383,Z3633⟩,⟨Z1018,Z1808,(R (R Z2593 u116 116) u122 122),Z3950⟩⟩,⟨⟨(R Z165 u12 12),(R u120 Z1228 120),Z2042,(R u121 Z2940 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R u26 Z1513 26),Z2254,Z3327⟩,⟨(R u26 Z897 26),Z1646,(R u79 Z2417 79),Z3694⟩,⟨Z1076,Z1846,(R (R Z2644 u116 116) u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4105,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R u37 Z1906 37),(R (R Z2777 u53 53) u56 56)⟩,⟨(R (R Z326 u5 5) u15 15),Z1352,(R u57 Z2083 57),(R u121 Z3132 121)⟩,⟨Z672,Z1554,(R u101 Z2316 101),Z3471⟩,⟨Z956,Z1750,Z2472,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4131,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R (R Z2830 u53 53) u56 56)⟩,⟨Z405,Z1427,Z2154,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u79 Z762 79),Z1584,Z2371,Z3525⟩,⟨Z990,Z1775,Z2551,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R u101 Z2000 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u26 Z476 26),(R u85 Z1487 85),Z2198,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u79 Z805 79),Z1614,Z2390,Z3644⟩,⟨(R Z1038 u116 116),(R Z1813 u97 97),Z2607,Z3954⟩⟩,⟨⟨Z179,(R u57 (R u26 Z1242 26) 57),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨Z554,(R u26 Z1518 26),Z2261,Z3375⟩,⟨(R Z906 u17 17),(R Z1656 u128 128),(R u79 Z2424 79),Z3752⟩,⟨(R u21 Z1081 21),Z1862,Z2650,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨(R u79 Z343 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨Z709,Z1562,Z2325,Z3491⟩,⟨Z967,Z1755,Z2483,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4139,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1187,(R u37 Z1972 37),(R u120 Z2840 120)⟩,⟨(R u1 Z415 1),(R (R Z1443 u76 76) u90 90),(R Z2166 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z773 79),Z1588,Z2375,Z3601⟩,⟨Z996,(R Z1788 u33 33),(R (R Z2562 u58 58) u178 178),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨Z141,Z1220,Z2020,(R u57 Z2923 57)⟩,⟨(R Z481 u12 12),Z1496,(R Z2217 u123 123),Z3318⟩,⟨(R u79 Z812 79),(R (R Z1630 u64 64) u160 160),(R Z2406 u15 15),Z3651⟩,⟨(R u21 Z1044 21),Z1818,(R (R Z2616 u59 59) u179 179),Z4019⟩⟩,⟨⟨(R Z188 u76 76),(R u121 Z1274 121),(R u120 Z2051 120),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨Z558,Z1530,(R Z2272 u76 76),Z3415⟩,⟨Z928,Z1723,(R u79 Z2428 79),Z3769⟩,⟨(R u21 Z1085 21),(R Z1868 u116 116),Z2657,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u151 151),(R u101 Z1937 101),Z2797⟩,⟨(R Z375 u136 136),Z1372,Z2117,Z3167⟩,⟨Z721,Z1575,Z2361,Z3501⟩,⟨Z972,(R Z1760 u97 97),(R Z2487 u128 128),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1194,(R u101 Z1985 101),Z2850⟩,⟨(R u65 Z441 65),(R u21 Z1449 21),Z2170,Z3231⟩,⟨Z777,(R u79 Z1595 79),Z2379,Z3610⟩,⟨(R (R Z1013 u28 28) u148 148),Z1798,(R (R Z2588 u116 116) u122 122),Z3943⟩⟩,⟨⟨Z153,(R u120 Z1224 120),Z2029,(R u57 Z2927 57)⟩,⟨(R (R Z509 u76 76) u90 90),(R u26 Z1506 26),(R Z2222 u123 123),Z3322⟩,⟨Z819,Z1635,Z2413,Z3668⟩,⟨(R u85 Z1060 85),(R (R Z1840 u44 44) u164 164),Z2636,Z4026⟩⟩,⟨⟨Z284,(R u26 Z1296 26),(R u120 Z2057 120),Z3105⟩,⟨(R u79 Z645 79),Z1542,Z2276,Z3425⟩,⟨Z936,Z1727,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3800⟩,⟨(R u85 Z1107 85),(R u37 Z1875 37),Z2667,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4078,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1112 85),(R u101 Z1895 101),Z2770⟩,⟨Z291,(R (R (R u26 Z1313 26) u58 58) u154 154),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨(R u79 Z660 79),(R Z1551 u90 90),(R u101 Z2307 101),Z3447⟩,⟨Z945,(R Z1735 u33 33),Z2462,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4125,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),Z1958,Z2824⟩,⟨Z401,(R Z1392 u123 123),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z754 79),Z1580,Z2368,Z3521⟩,⟨(R Z985 u81 81),Z1771,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1213,(R u101 Z1997 101),(R u120 Z2901 120)⟩,⟨(R u26 Z465 26),(R u85 Z1475 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R Z798 u12 12) u15 15),Z1606,Z2385,Z3635⟩,⟨Z1020,Z1809,Z2594,Z3951⟩⟩,⟨⟨Z173,Z1229,(R u120 Z2043 120),(R u121 Z2941 121)⟩,⟨(R (R Z534 u12 12) u15 15),Z1515,Z2255,Z3328⟩,⟨(R u26 Z898 26),Z1653,(R u79 Z2418 79),Z3696⟩,⟨(R u21 Z1077 21),Z1849,(R (R Z2645 u116 116) u123 123),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4106,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u120 Z2790 120)⟩,⟨(R u79 Z331 79),Z1358,(R Z2086 u33 33),(R u121 Z3137 121)⟩,⟨Z683,Z1557,(R u101 Z2317 101),Z3473⟩,⟨(R Z957 u17 17),Z1752,Z2474,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u37 Z1969 37),(R u120 Z2837 120)⟩,⟨Z406,Z1429,Z2158,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z763 79),(R u79 Z1585 79),Z2372,Z3545⟩,⟨Z992,Z1782,Z2553,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1217 120),Z2009,(R (R u120 Z2909 120) u128 128)⟩,⟨Z477,(R u85 Z1488 85),Z2201,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u79 Z806 79),Z1620,Z2394,Z3645⟩,⟨(R Z1039 u116 116),(R Z1814 u97 97),Z2610,Z3959⟩⟩,⟨⟨Z180,(R u57 (R u26 Z1245 26) 57),Z2048,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z555 79),(R u26 Z1519 26),Z2263,Z3384⟩,⟨Z921,(R Z1657 u128 128),Z2425,Z3756⟩,⟨(R u21 Z1082 21),(R Z1865 u116 116),Z2651,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4113,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨(R u79 Z346 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z718,Z1566,Z2356,Z3495⟩,⟨Z969,Z1756,(R Z2484 u128 128),Z3872⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,(R u37 Z1973 37),(R u120 Z2841 120)⟩,⟨(R u1 Z421 1),(R (R Z1444 u76 76) u90 90),(R Z2167 u122 122),Z3211⟩,⟨(R u79 Z774 79),(R u79 Z1589 79),Z2376,Z3602⟩,⟨Z1001,(R Z1791 u33 33),(R (R Z2563 u58 58) u178 178),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨Z147,(R u120 Z1221 120),Z2022,(R u57 Z2924 57)⟩,⟨Z492,Z1500,(R Z2219 u123 123),Z3319⟩,⟨(R u79 Z813 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,Z3661⟩,⟨(R u21 Z1046 21),Z1819,(R (R Z2618 u59 59) u179 179),Z4022⟩⟩,⟨⟨(R Z191 u76 76),(R u121 Z1277 121),(R u120 Z2053 120),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨Z618,Z1536,(R Z2273 u76 76),Z3417⟩,⟨(R (R Z930 u81 81) u90 90),Z1724,Z2429,Z3773⟩,⟨(R u85 Z1103 85),(R Z1869 u116 116),Z2661,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u101 Z1938 101),Z2799⟩,⟨(R Z376 u136 136),Z1375,Z2126,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z722,(R Z1576 u15 15),Z2362,Z3505⟩,⟨Z979,(R Z1761 u97 97),Z2488,Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,(R u101 Z1986 101),Z2851⟩,⟨(R u65 Z449 65),(R u21 Z1452 21),Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z791,(R u79 Z1596 79),Z2380,Z3611⟩,⟨(R (R Z1014 u28 28) u148 148),Z1799,(R (R Z2589 u116 116) u122 122),Z3945⟩⟩,⟨⟨Z157,Z1225,(R Z2032 u56 56),(R u57 Z2928 57)⟩,⟨Z512,(R u26 Z1507 26),Z2250,Z3323⟩,⟨Z823,Z1637,Z2414,Z3670⟩,⟨(R u85 Z1062 85),(R (R Z1842 u44 44) u164 164),Z2639,Z4027⟩⟩,⟨⟨Z285,(R u26 Z1305 26),Z2059,(R u57 Z3106 57)⟩,⟨(R u79 Z647 79),Z1546,(R u37 Z2287 37),Z3427⟩,⟨Z941,Z1728,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3810⟩,⟨(R u85 Z1108 85),(R u37 Z1879 37),(R Z2668 u56 56),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
