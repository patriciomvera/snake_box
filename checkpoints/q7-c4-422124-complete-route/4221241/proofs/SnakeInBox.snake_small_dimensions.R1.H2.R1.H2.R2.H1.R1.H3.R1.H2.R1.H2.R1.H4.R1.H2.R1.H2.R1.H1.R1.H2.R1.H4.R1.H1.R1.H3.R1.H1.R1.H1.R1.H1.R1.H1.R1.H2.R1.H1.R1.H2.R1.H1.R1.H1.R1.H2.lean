import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819341499) (lf 6913040483) (lf 3457381)) (node (lf 237589) (lf 827461) (lf 7584211025) (lf 136349911810076)) (node (lf 999903581552427150) (lf 16040714383) (lf 8389501021) (lf 16643981379)) (node (lf 12684992653) (lf 8389402717) (lf 3457321) (lf 12684992653))) (node (node (lf 11074183301) (lf 103916399665309) (lf 131407143297191) (lf 3506545)) (node (lf 712727) (lf 127008023044231) (lf 1007715) (lf 12080021539)) (node (lf 1466531) (lf 132505178579089) (lf 1148555360443678942) (lf 126458870415456)) (node (lf 12819226767) (lf 53332690034775) (lf 3522869) (lf 12819226767))) (node (node (lf 95118293082253) (lf 4228243487) (lf 1941739) (lf 3416479)) (node (lf 10404369013426501156891) (lf 1695939) (lf 1859795) (lf 16107462768)) (node (lf 6912598055) (lf 188022327394326) (lf 1729451534465237088) (lf 131956831289446)) (node (lf 434227) (lf 140202833862875) (lf 3375433) (lf 434227))) (node (node (lf 936845489248256140) (lf 104466222612656) (lf 1135037413930401964) (lf 131951059927056)) (node (lf 846763051944411276) (lf 14832738445) (lf 136905641238745) (lf 136351522422836)) (node (lf 1532079) (lf 15034163414) (lf 3358995) (lf 139654620758136)) (node (lf 9002857884217955877012) (lf 1843297) (lf 3539285) (lf 9002857884217955877012)))) (node (node (node (lf 1597573) (lf 16845856923) (lf 1603340847750594628) (lf 3408231)) (node (lf 3557007381) (lf 13222035588) (lf 7583965233) (lf 98966650126366)) (node (lf 6509830175) (lf 7583965263) (lf 1139548161054703836) (lf 17046683715)) (node (lf 3288719399) (lf 105181121531399715726917660) (lf 3244331) (lf 3288719399))) (node (node (lf 2617434119) (lf 12685058205) (lf 9076843046387410583718) (lf 3506547)) (node (lf 118208171532435) (lf 5436399685) (lf 2023669) (lf 14362001443)) (node (lf 6778363941) (lf 14698602707) (lf 1148553160883421374) (lf 136354475212896)) (node (lf 1450033) (lf 69825498701911) (lf 3522871) (lf 1450033))) (node (node (lf 918828892453707908) (lf 12819325087) (lf 1941613) (lf 3211649)) (node (lf 102814874558611) (lf 1925339) (lf 16980582645) (lf 16912769148)) (node (lf 162730942447652) (lf 119311441748167) (lf 3260675) (lf 16107044971)) (node (lf 12550840499) (lf 123710025162911) (lf 3490121) (lf 12550840499))) (node (node (lf 10109040946669330530323) (lf 12752191664) (lf 110621361578709332567638062) (lf 86871887822876)) (node (lf 1302559) (lf 5436465223) (lf 1121531563521802424) (lf 14362894422)) (node (lf 1417261) (lf 8255168603) (lf 3473689) (lf 1417261)) (node (lf 170428463464486) (lf 6510321745) (lf 3490135) (lf 170428463464486)))) (node (node (node (lf 1335443) (lf 68723570810925) (lf 1892455) (lf 3178861)) (node (lf 85771907383428) (lf 6912925767) (lf 132507191877809) (lf 123155906297886)) (node (lf 10625756950164884652048) (lf 6510223377) (lf 9335178535360133824700) (lf 126458199326806)) (node (lf 4228243495) (lf 139103322218701) (lf 3178801) (lf 4228243495))) (node (node (lf 10134610055) (lf 16980091037) (lf 16108036326) (lf 3408249)) (node (lf 153933775552532) (lf 22012362822) (lf 2007219) (lf 819235)) (node (lf 88255274414894044026257412) (lf 22817767444) (lf 8523849825) (lf 876644)) (node (lf 11879702673) (lf 69825498701855) (lf 3326269) (lf 11879702673))) (node (node (lf 96217938927759) (lf 17114325151) (lf 110016824881924623630434348) (lf 10939924496)) (node (lf 120409073901723) (lf 6241787981) (lf 16712130791) (lf 13087703092)) (node (lf 876589) (lf 122609976533143) (lf 3416479) (lf 16912449643)) (node (lf 1387141674136125476) (lf 140202699612375) (lf 3244363) (lf 1387141674136125476))) (node (node (lf 10403111059) (lf 581699) (lf 140203907735759) (lf 13087506460)) (node (lf 86441664369572614550798358) (lf 14966989007) (lf 8523849851) (lf 1597540)) (node (lf 4094009381) (lf 14967070875) (lf 3293467) (lf 4094009381)) (node (lf 1396149972701069334) (lf 123710025179345) (lf 3318163) (lf 1396149972701069334)))) (node (node (node (lf 4630814725) (lf 11658900734476825231388) (lf 1612349146650951718) (lf 3309935)) (node (lf 253975) (lf 56630687883271) (lf 1085498367919587504) (lf 131951999451166)) (node (lf 417827) (lf 123709085573265) (lf 8523604031) (lf 136353804124246)) (node (lf 16040468655) (lf 1135030266232520908) (lf 3375413) (lf 16040468655))) (node (node (lf 13355901063) (lf 139100905906333) (lf 893035) (lf 3539321)) (node (lf 18790744084) (lf 1695949) (lf 2023603) (lf 1925155)) (node (lf 1368103) (lf 1761367) (lf 8389599345) (lf 16912449636)) (node (lf 132503030833297) (lf 52232641437727) (lf 3547567) (lf 132503030833297))) (node (node (lf 927837190414786694) (lf 12819341497) (lf 139104127393965) (lf 117657408552976)) (node (lf 981886983818403986) (lf 7315628109) (lf 16577781975) (lf 126455917625396)) (node (lf 1417379) (lf 9076770979996205891734) (lf 3383707) (lf 136355548954736)) (node (lf 6936804533563976614036) (lf 140202699579551) (lf 3375445) (lf 6936804533563976614036))) (node (node (lf 3556941843) (lf 1728707) (lf 140203773255855) (lf 126454307012636)) (node (lf 122606218076303) (lf 16040714439) (lf 17114816731) (lf 1597547)) (node (lf 12685025453) (lf 1810525) (lf 3309861) (lf 12685025453)) (node (lf 4228358203) (lf 123709958095056) (lf 3514795) (lf 4228358203))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 106993846205060452603936802) (lf 3506533)) (node (lf 3556941829) (lf 6778560517) (lf 7584210993) (lf 138548935098396)) (node (lf 8191210140077751713934) (lf 8781650092566125265038) (lf 8389369917) (lf 16644595832)) (node (lf 15906349229) (lf 6510321693) (lf 3506473) (lf 15906349229))) (node (node (lf 13221666949) (lf 139100906021045) (lf 9076870068535266394310) (lf 3359091)) (node (lf 5838659603) (lf 963883583311200390) (lf 1007667) (lf 12080930868)) (node (lf 1859747) (lf 132506252353681) (lf 1148555360443678910) (lf 15033262176)) (node (lf 16040583343) (lf 69825498701915) (lf 3359031) (lf 16040583343))) (node (node (lf 112710479126669) (lf 8523341871) (lf 1958123) (lf 3359103)) (node (lf 87421711769747) (lf 1794255) (lf 1859763) (lf 16643981347)) (node (lf 6912532487) (lf 1540282755446259734) (lf 3195139) (lf 136354877866086)) (node (lf 3959857203) (lf 123710025195679) (lf 3408201) (lf 3959857203))) (node (node (lf 936845489248256136) (lf 104466222612656) (lf 1957999) (lf 136349106503696)) (node (lf 990895282651873428) (lf 15906480269) (lf 136904835801273) (lf 138550545711156)) (node (lf 1925295) (lf 16644776150) (lf 3375385) (lf 139654889193596)) (node (lf 9002857885867424645268) (lf 53332690051105) (lf 3359063) (lf 9002857885867424645268)))) (node (node (node (lf 1204359) (lf 9224227824150620029082) (lf 1603340847750594596) (lf 3457383)) (node (lf 3556941829) (lf 1630279) (lf 13577312605488510795824) (lf 10603749406)) (node (lf 2214830097) (lf 6510223437) (lf 1139548161054703804) (lf 17047249022)) (node (lf 4228259887) (lf 139103322218715) (lf 3260715) (lf 4228259887))) (node (node (lf 4764917767) (lf 16980091061) (lf 9076870068535266164902) (lf 3539315)) (node (lf 118208171532423) (lf 180325276237892) (lf 2056437) (lf 14362632278)) (node (lf 3557072901) (lf 14430134419) (lf 9408965512754617893054) (lf 138553498501216)) (node (lf 3288702993) (lf 53332690001951) (lf 3359035) (lf 3288702993))) (node (node (lf 9961593105863934074886) (lf 17114325179) (lf 68727060930661) (lf 85771570872336)) (node (lf 120407060603027) (lf 1053962173398220994) (lf 16712114357) (lf 17046683683)) (node (lf 19864535076) (lf 122610110881991) (lf 3293443) (lf 16108052592)) (node (lf 12148170899) (lf 140202833862863) (lf 3539273) (lf 12148170899))) (node (node (lf 10134659219) (lf 12617973936) (lf 140203907735783) (lf 10940022812)) (node (lf 52231030448159) (lf 6375989319) (lf 1121531562716496056) (lf 15033172035)) (node (lf 3288703013) (lf 6376087579) (lf 3490073) (lf 3288703013)) (node (lf 170428463464470) (lf 6510321697) (lf 3539287) (lf 170428463464470)))) (node (node (node (lf 1597587) (lf 68723570810909) (lf 1612349146651181126) (lf 3244397)) (node (lf 1237015) (lf 5839052807) (lf 132507057660081) (lf 10604019742)) (node (lf 1335331) (lf 7583965201) (lf 1139544861982818492) (lf 14362173526)) (node (lf 7449600047) (lf 123709890863261) (lf 3211569) (lf 7449600047))) (node (node (lf 11208351879) (lf 103915996946589) (lf 16644907238) (lf 3449251)) (node (lf 153933775552532) (lf 22012362820) (lf 2056439) (lf 1335396)) (node (lf 99517413499013) (lf 22817570836) (lf 8523817073) (lf 1925220)) (node (lf 16174686383) (lf 69825364451415) (lf 3211583) (lf 16174686383))) (node (node (lf 113810124972175) (lf 140200551866527) (lf 139104396091597) (lf 98965710602256)) (node (lf 837756402579759250) (lf 7315529805) (lf 16712130775) (lf 117659824472116)) (node (lf 876603) (lf 9076798002144061571270) (lf 3482023) (lf 16913358972)) (node (lf 1387141674136125460) (lf 122610245099679) (lf 3293515) (lf 1387141674136125460))) (node (node (lf 12013756563) (lf 811075) (lf 140203907735727) (lf 117658213859356)) (node (lf 86441664369572614550765582) (lf 16040730831) (lf 17114833147) (lf 15435874371)) (node (lf 3020201997) (lf 14698569883) (lf 3359007) (lf 3020201997)) (node (lf 16711622837) (lf 123709890961617) (lf 3342687) (lf 16711622837)))) (node (node (node (lf 9463472261) (lf 12685107381) (lf 131407277777095) (lf 3342703)) (node (lf 5838725143) (lf 98531217821735768159698950) (lf 1085498367919390896) (lf 136350046027806)) (node (lf 811043) (lf 132505178595473) (lf 69827243532351) (lf 138552827412566)) (node (lf 12819226791) (lf 1008927827197264028) (lf 3391797) (lf 12819226791))) (node (node (lf 13356032135) (lf 1564735) (lf 909419) (lf 3187075)) (node (lf 1269787) (lf 1679555) (lf 2056419) (lf 1335403)) (node (lf 385063) (lf 52232641372183) (lf 8389599329) (lf 17046683748)) (node (lf 16174686353) (lf 69825364418591) (lf 3211591) (lf 16174686353))) (node (node (lf 44533509529617) (lf 12819341489) (lf 1135039063399416012) (lf 123154966773776)) (node (lf 981886983952621714) (lf 14832771277) (lf 2039929) (lf 12080472116)) (node (lf 1532077) (lf 9076798002144061472918) (lf 3211535) (lf 138554572243056)) (node (lf 9002857885867424759972) (lf 140202699514015) (lf 3391829) (lf 9002857885867424759972))) (node (node (lf 172051) (lf 1859779) (lf 8855513644349823500462) (lf 10469859356)) (node (lf 999886538786652302) (lf 13893165199) (lf 17114816699) (lf 1925315)) (node (lf 15906250925) (lf 6510321755) (lf 3326245) (lf 15906250925)) (node (lf 4094124083) (lf 123709958062288) (lf 3342691) (lf 4094124083))))) (node (node (node (node (lf 1204357) (lf 12819325083) (lf 1053968771877191842) (lf 3539301)) (node (lf 172037) (lf 6778626117) (lf 7584194609) (lf 139648446742556)) (node (lf 2214846493) (lf 1712209) (lf 14020088513050138345532) (lf 16912449603)) (node (lf 15906218125) (lf 8389369933) (lf 3522857) (lf 15906218125))) (node (node (lf 2617368583) (lf 139100906021021) (lf 9076870068535266394278) (lf 3391859)) (node (lf 5838725143) (lf 1035941177349128326) (lf 811059) (lf 1335363)) (node (lf 1351717) (lf 1008921229322190992) (lf 1148555360443547838) (lf 15772418144)) (node (lf 16040452239) (lf 53332690034719) (lf 3408183) (lf 16040452239))) (node (node (lf 95118293049477) (lf 8523341855) (lf 1925347) (lf 3383707)) (node (lf 102815008792731) (lf 1925327) (lf 1728691) (lf 16644333688)) (node (lf 95668720124038) (lf 1540282755446259734) (lf 3227907) (lf 138553901154406)) (node (lf 483379) (lf 123710025162959) (lf 3424585) (lf 483379))) (node (node (lf 936845489248239752) (lf 12752224440) (lf 69826572574823) (lf 138548129792016)) (node (lf 990895282651873420) (lf 8707854109071898083468) (lf 1121531563521933528) (lf 139650057355316)) (node (lf 1532067) (lf 16644833497) (lf 3408153) (lf 1532067)) (node (lf 3422871575) (lf 6510338129) (lf 3408215) (lf 3422871575)))) (node (node (node (lf 1335431) (lf 1548349) (lf 1603336999258325028) (lf 3506535)) (node (lf 99516339626131) (lf 5839118407) (lf 132507192107185) (lf 13087522846)) (node (lf 6509830173) (lf 7583965261) (lf 1139548161054572732) (lf 123159664394326)) (node (lf 3288719375) (lf 123709890977949) (lf 3309867) (lf 3288719375))) (node (node (lf 4765048839) (lf 12684992669) (lf 9076870067985174806694) (lf 3252619)) (node (lf 86871553228934) (lf 180325276237892) (lf 2007267) (lf 15033172003)) (node (lf 6778429477) (lf 6241689621) (lf 8523849849) (lf 139653010145376)) (node (lf 7583703057) (lf 69825498701903) (lf 3277117) (lf 7583703057))) (node (node (lf 9961593105864873598982) (lf 12819226783) (lf 62129722662989) (lf 86871082516496)) (node (lf 120409073885339) (lf 1679437) (lf 16980549813) (lf 17046986878)) (node (lf 19864616998) (lf 122610110881943) (lf 3326211) (lf 16643981419)) (node (lf 837768498751226002) (lf 123710025097375) (lf 3162443) (lf 837768498751226002))) (node (node (lf 10403094675) (lf 1597507) (lf 132507192058063) (lf 98966515908636)) (node (lf 52231030431771) (lf 7449731143) (lf 1121530463204868280) (lf 15033983072)) (node (lf 4094042157) (lf 14967087323) (lf 3522841) (lf 4094042157)) (node (lf 170427658059798) (lf 12986944728738600452128) (lf 3342685) (lf 170427658059798)))) (node (node (node (lf 873787397950718084) (lf 11658617006051033448476) (lf 1612349146651181094) (lf 3342701)) (node (lf 188435) (lf 6912794631) (lf 132506789224625) (lf 126454441230366)) (node (lf 303139) (lf 101553901350691461298487312) (lf 2089087) (lf 15772336214)) (node (lf 11879702695) (lf 139103322218653) (lf 3309873) (lf 11879702695))) (node (node (lf 13355835527) (lf 139100905971885) (lf 16644964585) (lf 3473785)) (node (lf 18790662164) (lf 876635) (lf 2023651) (lf 15435874339)) (node (lf 94569074278532) (lf 186923151294484) (lf 8523817057) (lf 16107044964)) (node (lf 11879686289) (lf 52232909938719) (lf 3277119) (lf 11879686289))) (node (node (lf 96217938911367) (lf 140200551768223) (lf 139104396091565) (lf 9664225296)) (node (lf 981871590655615122) (lf 6241755205) (lf 17114783975) (lf 123157382692916)) (node (lf 10994736881380318609442) (lf 8191327264458147414166) (lf 3514795) (lf 17046683755)) (node (lf 1387137825643986964) (lf 140202699579599) (lf 3342667) (lf 1387137825643986964))) (node (node (lf 14161240211) (lf 1614019) (lf 140203773452495) (lf 123155772080156)) (node (lf 87421577519247) (lf 14027448463) (lf 16980599003) (lf 15436636262)) (node (lf 7315365933) (lf 16846119067) (lf 3522847) (lf 7315365933)) (node (lf 16644513972) (lf 1013431976714764496) (lf 3440993) (lf 16644513972)))) (node (node (node (lf 10000375941) (lf 12685107357) (lf 128108608413863) (lf 3441009)) (node (lf 188423) (lf 127008023109831) (lf 1085498367650955440) (lf 138549069316126)) (node (lf 1351843) (lf 132506252353741) (lf 14093884496544365527102) (lf 139652339056726)) (node (lf 11745419407) (lf 1135028616763637916) (lf 3473717) (lf 11745419407))) (node (node (lf 9195012228) (lf 4228341791) (lf 876643) (lf 3219847)) (node (lf 50031738740763) (lf 1794253) (lf 2056403) (lf 1925283)) (node (lf 319495) (lf 188022797295686) (lf 8389533793) (lf 15435915366)) (node (lf 1080961229026328720) (lf 105785658228184424664121374) (lf 3227975) (lf 1080961229026328720))) (node (node (lf 10035389090457605750796) (lf 12819308721) (lf 1135039063399415980) (lf 9664552976)) (node (lf 1286173) (lf 15906513101) (lf 3080313) (lf 15772057652)) (node (lf 1925293) (lf 9076798001593970114710) (lf 3293455) (lf 139654083887216)) (node (lf 9002857885867424759956) (lf 8265145767599913156766) (lf 3473749) (lf 9002857885867424759956))) (node (node (lf 3556941843) (lf 630853) (lf 1974385) (lf 15771861020)) (node (lf 999903581552459926) (lf 16040845519) (lf 16846119099) (lf 16107044931)) (node (lf 11611185293) (lf 8389369947) (lf 3375401) (lf 11611185293)) (node (lf 8254906427) (lf 123709823844560) (lf 3375461) (lf 8254906427))))) (node (node (node (node (lf 1335429) (lf 12550824091) (lf 55531981545509) (lf 3359079)) (node (lf 434197) (lf 6778560517) (lf 62129722499121) (lf 10940039198)) (node (lf 2214846481) (lf 6510223439) (lf 139104127525053) (lf 16913031292)) (node (lf 8707709976289488437388) (lf 8389369885) (lf 3162411) (lf 8707709976289488437388))) (node (node (lf 4764852231) (lf 12685058221) (lf 8781695141208057757862) (lf 3424627)) (node (lf 5838659591) (lf 1035945575395639430) (lf 203417839222834) (lf 1597603)) (node (lf 3557138469) (lf 1080978823360118928) (lf 1148555359906676926) (lf 131956428636256)) (node (lf 8781505959783715618958) (lf 53332690001999) (lf 3506487) (lf 8781505959783715618958))) (node (node (lf 112711552966797) (lf 11732696719070832476190) (lf 2056427) (lf 3441023)) (node (lf 120407194837147) (lf 1794243) (lf 9224480056518695862450) (lf 16912449571)) (node (lf 3288653861) (lf 122610110882003) (lf 3252619) (lf 139653412798566)) (node (lf 417811) (lf 140202833862871) (lf 3457353) (lf 417811))) (node (node (lf 1543675923) (lf 12752224432) (lf 110620845065368920025317422) (lf 139647641436176)) (node (lf 990895282651824268) (lf 1695823) (lf 1121531563521933496) (lf 14362001475)) (node (lf 1053944579064430754) (lf 6376104027) (lf 3424537) (lf 1053944579064430754)) (node (lf 4228177943) (lf 53332689952801) (lf 3473751) (lf 4228177943)))) (node (node (node (lf 1597575) (lf 68723570860085) (lf 1603340847750348836) (lf 3539303)) (node (lf 99516339626117) (lf 6912860231) (lf 132507192074417) (lf 117658348077086)) (node (lf 6509830161) (lf 7584096337) (lf 1139548160517701820) (lf 14362116182)) (node (lf 7449485359) (lf 139103053766813) (lf 3326251) (lf 7449485359))) (node (node (lf 11208302727) (lf 16980091053) (lf 136905372803303) (lf 3375481)) (node (lf 2214780949) (lf 22012280900) (lf 2007251) (lf 15033720928)) (node (lf 6778298373) (lf 22817767492) (lf 8523849841) (lf 15435874404)) (node (lf 11216124826914795126800) (lf 53332689936415) (lf 3309885) (lf 11216124826914795126800))) (node (node (lf 87420906365063) (lf 17114325167) (lf 62129722662957) (lf 9663963152)) (node (lf 102815008776339) (lf 5436448837) (lf 17114800375) (lf 12080144436)) (node (lf 19864616996) (lf 119311441649815) (lf 3350935) (lf 16644923512)) (node (lf 1482805) (lf 140202833862815) (lf 3195211) (lf 1482805))) (node (node (lf 14161191059) (lf 565315) (lf 132507192058031) (lf 10469531676)) (node (lf 52231030431767) (lf 14027448519) (lf 2056315) (lf 819267)) (node (lf 7315267629) (lf 14832853147) (lf 3277083) (lf 7315267629)) (node (lf 170428463366166) (lf 123710025212121) (lf 3211615) (lf 170428463366166)))) (node (node (node (lf 4630683653) (lf 11658900734477227884572) (lf 1612345298024710182) (lf 3285391)) (node (lf 5838659603) (lf 56630687948871) (lf 1085498367919587536) (lf 15771877406)) (node (lf 319523) (lf 132506252353743) (lf 8523735103) (lf 131955757547606)) (node (lf 12819243183) (lf 139103053652125) (lf 3326257) (lf 12819243183))) (node (node (lf 11208417415) (lf 139100905971869) (lf 1925227) (lf 3506553)) (node (lf 18790744086) (lf 12175328519692063703106) (lf 2023635) (lf 15436374118)) (node (lf 98967120789636) (lf 186923151294484) (lf 8523751521) (lf 16643981412)) (node (lf 16174686381) (lf 69825364418639) (lf 3350935) (lf 16174686381))) (node (node (lf 113810124955783) (lf 1144019321196232862) (lf 132507057627309) (lf 13087408144)) (node (lf 981886983952629915) (lf 7315497029) (lf 17114783959) (lf 12080414772)) (node (lf 1433773) (lf 9076798002144061571222) (lf 3547567) (lf 17047576702)) (node (lf 1387141674136010772) (lf 122609976598687) (lf 3244369) (lf 1387141674136010772))) (node (node (lf 1220629) (lf 1630403) (lf 140203773452463) (lf 10469802012)) (node (lf 105014032031895) (lf 14966972615) (lf 16980598971) (lf 1925187)) (node (lf 11879686309) (lf 9224371956933029675162) (lf 3211553) (lf 11879686309)) (node (lf 1531963) (lf 123709958095064) (lf 3473761) (lf 1531963)))) (node (node (node (lf 11074117765) (lf 16980091067) (lf 127008828350631) (lf 3482023)) (node (lf 5838659591) (lf 118211393151111) (lf 1085497268139327664) (lf 139648580960286)) (node (lf 1368227) (lf 123709085556881) (lf 140204578824383) (lf 15033204832)) (node (lf 16040452263) (lf 1826911) (lf 3506485) (lf 16040452263))) (node (node (lf 86321394720901) (lf 8523341883) (lf 1007723) (lf 3391869)) (node (lf 10404368998033204142098) (lf 1925325) (lf 2056371) (lf 16107044899)) (node (lf 843815) (lf 188022797295638) (lf 8121098337) (lf 15772467302)) (node (lf 1466419) (lf 123710025195735) (lf 3342663) (lf 1466419))) (node (node (lf 792713258540826760) (lf 12685090993) (lf 1080994218401956012) (lf 15771762704)) (node (lf 121508719730843) (lf 15906611405) (lf 136905775456441) (lf 131953475846196)) (node (lf 1433763) (lf 136904298930391) (lf 3522833) (lf 138555109113976)) (node (lf 9002839869819446395028) (lf 9371954918371161129118) (lf 3490133) (lf 9002839869819446395028))) (node (node (lf 3557007381) (lf 6778626117) (lf 7584211053) (lf 131951865233436)) (node (lf 999903581552459918) (lf 14966972559) (lf 2072701) (lf 16107724912)) (node (lf 15906218149) (lf 6510321741) (lf 3408169) (lf 15906218149)) (node (lf 94905178124558541550665754) (lf 1859683) (lf 3391845) (lf 94905178124558541550665754))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7660ec84b103c5 0x1d96125824f02cd 0xd0a2ffc6410bfd 0x2dc2b185590bc6) (w 0x144c255850e8ecf 0x144e04381d28a1f 0xf541a947698382 0x19142f1476b89ae)) (q (w 0xd0c3b7c5c10edb 0x105c25281ec8ee3 0x154c2aa860b0b4e 0x4fc1a185e70bd2) (w 0x19142d147738522 0x7ac3bbc5630eeb 0x21c3bcc1c10166 0x18fe320863e8ef7))) (q (q (w 0x2ca02cc1a500b1 0x12f4290477d8142 0x80c06d477f896e 0x1e0e3b685628f03) (w 0x1e1e05b8785867e 0x2943c4c1c103d5 0x1e3626b83568f17 0xd6a321c6450c85)) (q (w 0x74a1aac355096e 0x13343af435b80fe 0x12cc28444b78996 0x92412681668f1f) (w 0x1e462008412849b 0x17623c9c4f30a19 0x13aa3cac5e30c8a 0x1e4a275c4ed0952)))) (q (q (q (w 0xcca276c22b099a 0x188c25347978f2a 0x94429246238ab2 0x187c2f3479987b2) (w 0x19042ed479b8c16 0x1e7e26484e88f3b 0x142a3d0c3c906ad 0x168c0f447a389e6)) (q (w 0x1e9e0e081d48f4b 0x1ea626784d30e39 0x1eae26584c90dc5 0x1eb625884bf0a15) (w 0xadc2c685f10ba5 0x134c27445d382aa 0x1334115850c8f5f 0x5542a7858e8f63))) (q (q (w 0x1ece25783588b1f 0x1ed62cd86410c61 0x10323dbc2510201 0x133428647b9894a) (w 0x13dc0b347bb846e 0x1efe0bb81668f7b 0x523e0c6410b35 0x143a381c6c50e06)) (q (w 0x167a3e1c39708a6 0x7543e2c5df0bf2 0x187c2ee47c78666 0x103419987c98c02) (w 0x1f362fc85de8f97 0x18c23e7c4490a1d 0x5ec0b347d18f3a 0x1f5632286068fa7))))) (q (q (q (q (w 0x5523ebc38f0595 0x133c274458d8b1a 0x1f6e1ca87ba8fb3 0x1f762ac86070825) (w 0x523dbc3cf0f6d 0x742346c6870d1a 0x65413047df8382 0x19042bf42618336)) (q (w 0x1f8e0a487e18b36 0x171227ec4fd098d 0x13cc29047e58c66 0x1fa631685448fcf) (w 0x88e111823502cd 0xadc00087e90ba1 0x1fae1d4833c8fd3 0x1fb62ed86410b85))) (q (q (w 0x1fbe063838f06ed 0x59a3f8c1c103d1 0x1f5a112c2250472 0x4b42064239872e) (w 0x15362a7854c8faf 0x153e2a885db065d 0x169c3f9c5f90bd1 0x1fde09681488feb)) (q (w 0xcc23fcc4f5098d 0x59a3fdc3830112 0x13d427b82cb08b2 0x8e4112850f0a1a) (w 0x65411882668473 0x8e611c87fd8336 0x139a3ffc36109c9 0x103a400c4cb03e6)))) (q (q (q (w 0x6540a24803825a 0x201e0cd8144900b 0xec08f84ab0a46 0x201e40385289013) (w 0x202640484e50696 0xec405c11f0289 0x14f438b480d8336 0x20460ca8266901f)) (q (w 0xd82409c53d0dbd 0x148c25584e50696 0x10741f084d1101a 0x47c26888070842) (w 0x125a403c4210076 0x1482406c49d02f6 0x12ac27248158696 0x205e29485230696))) (q (q (w 0x203624b880d08c1 0x7b240cc4fb02cd 0x17e42e4481b8fea 0x15b240fc583103b) (w 0x208605c856d8aae 0x9ac134822d0499 0x2096140832e9047 0x2413c0810cd9)) (q (w 0x1e922a2c5470a8a 0x4b439d45478ab2 0x20a6140873a8f4b 0x167c2aa85df066e) (w 0x21c0e087a503aa 0xcdc3f682ac8bbf 0x201c1c085de8f4b 0x20460cd88108bbf)))))) (q (q (q (q (q (w 0xaba2efc5310bbd 0xb74230482b8fda 0x1b92416c499093a 0x31407e482f9002) (w 0x132c29886e49063 0x20d60f986e49067 0x177c41984e70a62 0x177e20e84d1100e)) (q (w 0x1b5a27ec32909f9 0x155c2c248078502 0x16a62ab85a88b0b 0x1682419c0870f4d) (w 0x9840a245578aae 0x16262c4815484c3 0xada2d0c4a503d1 0x86c0b345d18ba2))) (q (q (w 0x20e614082aa906f 0x1324279881509c9 0x43411c8684902b 0x78211cc757023e) (w 0x1b9411b87bb097e 0x52c03b8087024a 0x15542b485830172 0xabc2e385c90aa6)) (q (w 0x1a1426482810472 0xa2c13b87630e76 0x20241c183790272 0x107401d811f09a2) (w 0x20d211cc29d0842 0x15442ed8337010e 0x1cec14082af0b86 0xa2c264881509ce)))) (q (q (q (w 0x154e210841d09a2 0x8e42a988090ec5 0x107401d811f09a2 0x19042b242398842) (w 0x17fc2e145538b36 0x166e2ff857e8b07 0x1dea2e4c08703a9 0x171a404c099048a)) (q (w 0x20562b485c78c3e 0x732413c087104d 0x14dc11c483580e6 0x7ba41ec5df1077) (w 0x1344273483f8132 0x1a62421c4c91083 0x211e40488458202 0x1b7c42381091089))) (q (q (w 0x141c408484583e6 0x5840f9883506ee 0x13d401d811f028a 0x114c16584f5098e) (w 0xd2c1a788450932 0xa7421084d104ee 0x66c0ce81630992 0xec08f8145032a)) (q (w 0x177c11c883d1086 0x1fa20cec41d083e 0x1ddc05b423986f6 0x13440ce84e48697) (w 0x13920cec4c9083a 0x1344264819d0692 0x1e742b2419d883a 0x55c0ca882c8693))))) (q (q (q (q (w 0x107401d811f028a 0x107e3ad87530842 0x20fa061c0c301f9 0x20ec20f4507848a) (w 0x20ee0968738883f 0x6762ef819d083d 0x107e2a885db0661 0x434341822904c1)) (q (w 0x8a43414261823e 0x1dc04081dd0aa3 0x6fc0f982610166 0x15542b185a703da) (w 0xd042f185e90ab2 0xec09c828b0142 0x1662130c19d0e36 0x28441983410eda))) (q (q (w 0x160630f85808aab 0xa2c2aa45db8ad2 0x1b8c0ce871b1076 0x206c1a0426184c2) (w 0x1eac05081c10aab 0x4e4145871b04c2 0x111c40c4261833a 0x20661a480b28bc7)) (q (w 0xd24198483b8662 0x210e04e80b6907b 0x159a130c5df04c1 0x13cc29145678c66) (w 0x201608f88048bbf 0x67413084c90ffd 0x67620e83e109a2 0x7b2130c55303a9)))) (q (q (q (w 0x8a40ee47ff8382 0x211e096814a908b 0x15662ac85a303d9 0x2da424c04100c1) (w 0x207c423484b902a 0x19142be481f855e 0x3ea427c5a3109b 0x1fd41a0485180da)) (q (w 0x89c41b41f183e2 0x14a417b82a28feb 0x47c0a2819b102e 0x1074268803b04ee) (w 0xa0440f44218842 0x4e4417828b0e76 0x1076268841d0842 0x17f2210c5850291))) (q (q (w 0x102a2d1c5a30c8a 0x207e0ea8817894a 0x20be24e82dd0931 0x1fd241bc29d06c1) (w 0x214e13482650362 0x20442ac3870661 0x9ac0da876490af 0x216e114885984ca)) (q (w 0x76a3d7c35f0f5d 0x142c25f885d82ee 0x10bc273485f82f6 0x104073486189a2) (w 0x1fb63f682b290c7 0x41404088190665 0x219626587ae9033 0xd4a433c3c506a5))))))) (q (q (q (q (q (q (w 0xcca434c329077e 0x5dc0ec486b8502 0x1d4c3fa486d84d6 0x8b40b3486f8456) (w 0xf3c2924871843a 0x72409a81da90e7 0x2054058487582b6 0x160c15740b18562)) (q (w 0x1876319861c90ef 0x9a243cc5e70689 0x183420b487b8366 0x7c42f484a50bf2) (w 0xeec43c41f18682 0x1f2420445e9814a 0x21f6224850a90f3 0x99413581b70499))) (q (q (w 0x182e30f860a90ff 0xfea440c8070665 0xf241fd4883862e 0x221e09f8416910b) (w 0x222618b83c507f5 0x222e1df838d07ed 0xcd2303c84d0c0d 0x187c300484d8f8a)) (q (w 0x171630e85c48c03 0x1fd4126819504d1 0x6d41264195844e 0x69a30ec26504d6) (w 0x65412681b100a2 0x65630e82270fea 0x1d943fa81b504d5 0x7720d3c853049e)))) (q (q (q (w 0x1dc30fc50d097e 0x2236197833306f2 0x49425f887d081d 0x9aa43ec1e303ba) (w 0x1db4317488f82f6 0x224e062820a9123 0x5123e8c7d10661 0x7620a2c19b006e)) (q (w 0x65c3df489580ee 0x9ac0bb81e28f7f 0x7243df4177844e 0x78e13581dd03c6) (w 0xcfa02ac0550201 0x148a3cac3310f2a 0x225e26a842d0976 0x10b244cc3130565))) (q (q (w 0xb741fe489b89b2 0x15362a68000913b 0x10520f8c29103e1 0xf1c3c6489f8802) (w 0x228e1f885209143 0x22961488401082d 0x17a453c5e30a45 0x9a2017c02f0066)) (q (w 0x6642f148a9849a 0x8bc10f81669157 0x21560448854843f 0x178a2bac5b90ae9) (w 0x22b6294852508e6 0x13e421686f50595 0x22be29084470976 0x22c611381b704d5))))) (q (q (q (q (w 0x178c0b382530a49 0x12fc220850a9167 0x8ac13281dd03c6 0x14e4299876283c7) (w 0x149c2598528916b 0x14a614087388a4f 0x22de00f817d0269 0x51202cc30100b1)) (q (w 0x47445b4145823e 0x73609081cc916f 0xa9223dc44308f5 0x9ec20242a584ee) (w 0xa8e13b82a2880b 0xa9a13ac2750511 0x110422d428984ee 0x116e220845e854f))) (q (q (w 0x118222ec44108b9 0x47409a445f8882 0x4de08e8136826b 0x1efa230c2071069) (w 0x10e422847bf823a 0xa6e138829a88a3 0x119a234c43b08d1 0x10f420144678876)) (q (w 0x4c608a81308807 0x21d241ac23510bd 0x1334446416582ca 0x21d6266887c90bf) (w 0x22a5c54b0001 0x152400045438a86 0x1a62b080688003 0x5522a4c58702a9)))) (q (q (q (w 0x16ac0ff41558b16 0x15862e682b683ff 0xada2c3c5cf056d 0x17ec20142b78baa) (w 0x162e31284a68807 0x129a2d5c627094d 0x18a425345cd8c56 0x15ce3228572894f)) (q (w 0x7fa034c64500d1 0x19042c541ff8c8a 0x16ae31985aa8b17 0x157a2b5c5f90ad5) (w 0x18ec2a4455f8b72 0x158631d85608a93 0x161a2a1c63d0a85 0x18b42de45878c7a))) (q (q (w 0x630b80008b73 0x15720aac61702a9 0x17c42b8455d8be2 0x152e2f8854a8ae3) (w 0x16c22bdc5b70af5 0x16dc2cb45b18b6e 0x16de37d80148b2f 0x52160c2c10029)) (q (w 0x1be400a427984f2 0x9b613680148b7b 0x5213bc2770029 0xaec00a427b84f6) (w 0xb1e16380148577 0x522e7c6f10029 0x1c2c00a45d58e0e 0x17e637f80148be3)))))) (q (q (q (q (q (w 0x522fdc6e90029 0x1bb400a46178dea 0x189e36880148c4b 0x52314c6570029) (w 0x4c16540158ce2 0x18ae35382ca8027 0xb2a004c0090595 0x1af4315400f801e)) (q (w 0x16de35e85b68597 0x1182202c1230809 0x1aec2de44618242 0x9b6352826c8b7b) (w 0x100a13dc12304f5 0x1acc2e744038236 0x175636485d48b9f 0x17e22f8c6cd0be1))) (q (q (w 0x1aac2fd45f98d82 0x185e35b86168bf7 0x189a312c6af0c49 0x194431446278d46) (w 0x5633580148c53 0x207a315c4cd1069 0x1ee40e8462d825a 0x18ce3e085ff025a)) (q (w 0x2400780130e05 0x17fc205463b8e9e 0x19062d481ea8c7b 0x19161e083cb001d) (w 0x194622d81830a19 0x174a32bc7b503a5 0x103421c816f05ae 0x194428442d78816)))) (q (q (q (w 0x19c618b83f48ca3 0x149c0bcc1791155 0x94413482650a4a 0x76a353c4d707b2) (w 0x5940e486bd8042 0x18ac0cb816702cb 0x1b460f1826b04ca 0xcda374c8b701cd)) (q (w 0xc3c15946ed8102 0xd2419b46f18a52 0x20437cc0b90deb 0x5fc22d46fb8706) (w 0x142c28681db05be 0xcca37fc4b30972 0x5ec3de47078f3a 0x1492385c50f0a1a))) (q (q (w 0x133436847b989e6 0x5fc09a46d18456 0x12fc0ed81dd0042 0x772010c50f0a1a) (w 0x59a0b2c1c902ca 0x15123dec1b50362 0x71416b481f812a 0x4fc20a42d7894a)) (q (w 0xd6241ac40108ca 0x4fc44f487d897a 0x13dc0e48892911b 0x532455c2670f7a) (w 0x5220f3c0b703ce 0x1fba45bc117022a 0x1fbe27a83d30652 0x79e2c2856d03cd))))) (q (q (q (q (w 0x22e604a807b0165 0x15340e2809503d5 0x4a409e813b0b1e 0x22ee0a7814d025e) (w 0x25445ec1c703d5 0x23062c08634917f 0xcba461c0770665 0xf643dc48c586f6)) (q (w 0x135c3dc48c789ae 0x142c16f845a9193 0x99c128869a9197 0xf4431d48cd8212) (w 0x135c2ef88c905fa 0xe3c06d80e0919f 0x2040f086810396 0x20ea468c4cd00ee))) (q (q (w 0x1a6c46888d38132 0x5ec46688cf04a2 0x116c0ad817f030a 0x1e8c28682df06f2) (w 0x1c6429b876109e6 0x2336266847d0a7e 0x23461ec82511191 0x143246ac099016d)) (q (w 0x1e8c46788d785be 0xf4c31d48cf89e6 0x8ac46648d987ae 0xb5e0a382d6919b) (w 0x7b246dc2810565 0x94413348dd827a 0x2386232841291bf 0x7aa40fc09d103d)))) (q (q (q (w 0x112c20448e38132 0x9cc377870511cb 0x5542da48e784de 0x15e22dac1f9048e) (w 0x1d7a2bcc1310a96 0x2336466853f0a7a 0x23a605480ab0e05 0x1e8a475c26f065d)) (q (w 0xa40a548ed88aa 0x23be2c2856d016e 0x15862b0861108a1 0xb4e21c816f05a6) (w 0x1582308c829065d 0xa7c00745618872 0x6bc2a48590853f 0x16460b784508a93))) (q (q (w 0xaba478c56d016d 0x105a479c27104de 0x6240f748f5894a 0x4540a548f78316) (w 0xa142a748f9822e 0x23f6015841691f7 0x6260c78189113d 0x236a47fc0850171)) (q (w 0x240626e8637103a 0x137420586010c69 0xa042a749038802 0x241e26e8631120b) (w 0x15423f4c07b0fd1 0xa447e45518456 0x23f62b686388053 0x1a72484c4dd016e)))))))) (q (q (q (q (q (q (q (w 0x1022485c76307b2 0xb64207490d8802 0x12fc286490f85aa 0x1334115891183c2) (w 0x102411587ce9227 0x245e1f58906922b 0x6360c5818d01e5 0xada16cc2d90811)) (q (w 0x244248cc37b06fe 0x11ac2934911899a 0x1d8c3a2890b1237 0x118c446491d8eb6) (w 0x242c128891d0a4e 0x1dc48987630d3a 0x1f5405b80b90132 0x137431c862f0ada))) (q (q (w 0x103a48ec379024a 0x15143098591065a 0x23c404a890f11de 0x15b447f856d0172) (w 0x137431c86310bfe 0x241c29a8917123a 0x13b436548ef919a 0x13b438448f18d8e)) (q (w 0x23c4477890f8e0a 0x23be29a890706f2 0xaca478c3070561 0xe0447749178622) (w 0x115409a48ef920e 0x247e29a873a923b 0x173a490c0810ced 0x248e0048013001e)))) (q (q (q (w 0x177c3dc82fd07a2 0x1e8c22984550eca 0x1cec266822b09ae 0x1acc29d85350e72) (w 0x23bc492c7350e66 0x4bc0a748ef919a 0x2e42ed814e924f 0x24ae40e86369253)) (q (w 0x21be11586c910dd 0x9bc13989150e09 0x1ba63748912922b 0x128421e81ff0b11) (w 0x2fc10c84510812 0xcb4094813b03ca 0x2e40a7814d0132 0x16b430981e7016e))) (q (q (w 0x245400085450ade 0x210c47f88b9116e 0x18bc2b685850bfe 0xdec26e86390c62) (w 0x73c1c0837f0706 0xfac1bc88ef119a 0x2fe092840e8003 0x13720f2c2cf0a9d)) (q (w 0x7aa0f3c56b0c6e 0x6ec3ae41f983f2 0x448341ff8cce 0x10e421e84088003) (w 0xb3e04c81ec8433 0x23b2196c60b0c69 0x1e8a11ac4cd046a 0xa74181456f85be))))) (q (q (q (q (w 0xf5c029831b08da 0x22b40db82668607 0x11540c3431b84a2 0x16e42e846138082) (w 0x449246358536 0x22343884001919a 0x1f9c231846b1087 0x135423188429173)) (q (w 0x17ea421c8b90a4e 0x1c540098009001e 0xf6c46a868e9173 0x1f54421836d1172) (w 0x137431c862f0ada 0x1aac38b82350eca 0x8ac3d182df0e2a 0x14ec38d84ed099a))) (q (q (w 0x14d438e48438e1e 0x4466884311db 0x6ec46f88ec9087 0x19cc34786590452) (w 0x210c0868109021e 0x646680010e2e 0xcba421c08f01c1 0xa041aa828b1056)) (q (w 0x264425482b86ca 0x236a476c2b31097 0x24c1f280b7102a 0x1cdc1f083811056) (w 0x1d944564815873e 0x23fe303814c91df 0x11ac3a1813f111a 0x205438c490788c6)))) (q (q (q (w 0x8d43af48158002 0x1b141cf88ef102a 0x1d8438c84d70e9e 0x205646680010eb2) (w 0x24562b485c70565 0x5b420584a10a09 0x18fc2ff816f02d6 0x3c405e858682db)) (q (w 0x15240d7823d0b26 0xc44183830b02da 0x15cc2fa818d07da 0x2dc2b285630ace) (w 0x89c13340bd8132 0x1a6c1ec825111de 0x1b140d48381017a 0x1c043a7874d0d86))) (q (q (w 0x2f63ac84d70e6e 0x6dc0d98765114d 0x18ec14e842c82db 0x148422b84bb09f2) (w 0x135c3a786c511de 0xa2c14082ae82df 0x18ec22b8765112e 0x126c0b783d107aa)) (q (w 0x4e409f83050e86 0x171c2fa814d07da 0x5b42b485670b02 0x1b143a784d7120e) (w 0xf64128852682df 0x5bc05b80990d36 0x1cdc05e89070702 0x1d9446740bd8eb2)))))) (q (q (q (q (q (w 0x1d7c25b822b046a 0x1b143b08815017a 0x43ac87190e9e 0x166c0a540bd919a) (w 0x5be200813f081a 0x99a0c6c5310179 0x9340b3830b8366 0x143c286845509ee)) (q (w 0x12863a786c506f2 0x164e049882b0e6d 0x7bc0f588f705ad 0x15942b185ff0eea) (w 0xf8428c8593016e 0x1a6c25087010d86 0x2f41d683a30762 0x1d7c25b822b073e))) (q (q (w 0x1c644668759031a 0xada16bc0010e6e 0x171c45d82b304fe 0x158c2b487750b02) (w 0xf8428c8593016e 0x1cdc380874d0d86 0xf941d183ad073e 0xec434d84a105ae)) (q (w 0x8ac25b80bd0e32 0x43ac818d0ebe 0xa0c11c42d7919a 0xacc158802705aa) (w 0x1dd42e380f3117e 0x2dc2b185690ae6 0x1a6c1f482450132 0x13d431d82e70942)))) (q (q (q (w 0xde4287850d08a6 0x9e380874d0d86 0x236a11cc13f0295 0xa0e1f685f50fca) (w 0x14742ae861908cd 0x4fc09d84a30096 0x3cc28381eb004a 0x158c2b987750c86)) (q (w 0x961228099016e 0x1a04025c2810df5 0x10cc236863b072e 0x143c24f849b09ea) (w 0x99c12684550a16 0x198c0dd80250d36 0xa0c1828311060e 0x12dc11582d7004e))) (q (q (w 0x1b1405e818d0ebe 0x43ac87370e9e 0xd2c0f74025919a 0x2f60dd8266804f) (w 0x100444682ed082d 0xe043af40f3827e 0x2dc3bb8506831b 0xb6c03042838132)) (q (w 0x39c1b780f50732 0x23a4047803f01c2 0xf8427f83811056 0x18ea01fc2290e6e) (w 0xfc3af87ef0f86 0x3d60dd82290606 0x1d7c13386130499 0x1d0c0b78125007e))))) (q (q (q (q (w 0x8a43a786c501ea 0xfe39b82810376 0x13c07c88430079 0x10c190806100ca) (w 0x6ec114803f11b2 0x43c340869b0cc6 0x1d64012810d0212 0x646680010e32)) (q (w 0x59c11184550a15 0xd4c01c80ac804b 0x148425d8424807f 0x108a027c42f08d6) (w 0x11ac0ce85210976 0x183a027c42f009e 0x95445640f58b52 0xb562a3857c81f3))) (q (q (w 0xb5e3498099004d 0xbb638483d90d15 0x100409f88ff082d 0xd2e2ed80b68607) (w 0x68c3fa4399829a 0x65630e819510a6 0xe8e0db81b302cd 0xeb622385210ead)) (q (w 0xf96090811d03b5 0xe0409288950df1 0x1a5434e816f07d3 0x12861d1826a88cf) (w 0x12de26581f307ca 0x12da1d6c4430759 0xeb40f984cb02ca 0x23bc34244b789a6)))) (q (q (q (w 0x12dc11482270cd6 0x134c1d682810df6 0x8ec12882d6896f 0x23bc11381b704c6) (w 0x1acc397873b027e 0x139c21783ad096e 0xb5e26984cb03e6 0x142c0b783e90ea5)) (q (w 0x128422384410e7e 0x12821f4c3e50502 0x5941f283e90e66 0x12de298855087d3) (w 0x1ce228cc2810df6 0xfa411585190a62 0x139c21782d707d3 0x426984cb03e6))) (q (q (w 0x14661c0874485af 0x9c2b2813f0a9e 0x119e2338099016e 0x119a2a3c2350ec9) (w 0x148c28583d90476 0x111c22184410eae 0x119e0b283e50942 0x49403b84bf03bd)) (q (w 0x5bc23986f90a46 0x19ac0b383810eca 0x154434286790cfa 0x119c114821b044e) (w 0x11a2233c2810df6 0x10542c7828f0c36 0x534252816b082e 0x1f542c082cf0296))))))) (q (q (q (q (q (q (w 0x15a4120823d0eea 0x26405b80270ac6 0x1cec09f83d90d26 0x119c39886b10e5e) (w 0x7cc273842f08fa 0xb5c00084d30996 0x119e1d1826285af 0x139c21783e905ad)) (q (w 0x40f984d30996 0x1d9423b852685af 0x59a1f4c2270fea 0x98c23b84bf10ba) (w 0x11a61f485270a4a 0x18d2250c5bb0535 0x1bc21d2c3a5075e 0x13b434e875b1096))) (q (q (w 0xd721d7c3790702 0x1314049855d8516 0x170c0ee80b7055e 0x1be42a780770aca) (w 0x9f41d245738502 0x17d415982b107da 0x15a42b3813d0b8e 0xc3c04c80b7004e)) (q (w 0x1cc437787350d26 0x8ec12883af0ae6 0x10440b283e508d2 0x132c2738431075a) (w 0x426982d703e6 0x47404881de874b 0xfa40088121000e 0x10c41d683a50452)))) (q (q (q (w 0x134c26581f309ce 0x1d8a1d2c2d70002 0x2e41c0807710ea 0x8a42b685ff0a9e) (w 0xacc34285cb0b86 0x1cec414830f0df6 0x40f983a50eba 0x14c43ad43a585ae)) (q (w 0x14dc39a43e98a6e 0xfa401083790ae6 0x1cd4025867e87d3 0xe941f482290a6e) (w 0x40f984d30996 0x153c2b2404b85ae 0x1a6404c83af016e 0x1cd43ae828107b2))) (q (q (w 0x8404c890a874b 0x15b42a780b706f2 0xa0446d85cb0b86 0x13b416f8922875f) (w 0x1ce41e883d50f46 0xebe1d787330e76 0x154411585290df5 0xe94187853d075e)) (q (w 0x1d6a1d2c1f30996 0x14c43a586c10da2 0xb5c02583a50a6e 0x762025c00103e6) (w 0x216c32642d78452 0x1a5c343869f0cd2 0x9ac35381fe874b 0xf6447743af87ca))))) (q (q (q (q (w 0x8a4342867d0cd6 0x22c423e83a5075e 0xfa60dd826a875f 0x11a6334864d0452) (w 0x9ac43f81bb0cbd 0x11a425b856787ca 0x43c084810d075e 0x199c3ab8194875f)) (q (w 0x8a41f244698d4e 0x11a41d244b78cd6 0xe9429b8698874b 0x11a60868109021e) (w 0x14dc3a581950cc1 0xebc25b83a508d2 0x434084810f03e6 0x426984cb0096))) (q (q (w 0x4c00785f88097 0x67c40543a58e96 0x10120cfc4290846 0x1af40ee43af888a) (w 0x68e0d1847a880b 0x1e8a234c8c90fce 0xfc3c6457391ae 0x164e1958278807f)) (q (w 0x148a2edc1f309d1 0x133c27245f588e6 0x139c29887a88c27 0x186600081f30996) (w 0x9c30dc0990d1d 0x196230ec23b04a2 0x8a42b34635832a 0x42408786730d1e)))) (q (q (q (w 0x5942334567821a 0x86c1d1826888cf 0x1874355871508ce 0x1c742178711027e) (w 0x132c0f985670a62 0x119e02580010c32 0x142c202891d03b5 0x52a2b3c4b30972)) (q (w 0xd842744619909e 0x1c6c11585670c3b 0x12c26583e108ce 0x1a3a233c00103e6) (w 0x18d6084810f0c6a 0x19360258467101d 0x18d635587150c69 0x94403b88d30d1d))) (q (q (w 0x18ac0bf826303b2 0x13cc3d1857308b6 0x7cc265822b06f2 0x16fe2df829a84c7) (w 0x8413185370e39 0x193438d822b0c6a 0x12c0f984670e2e 0x7b2000c0010996)) (q (w 0x9bc15540218286 0xf441a9426384e2 0x108c20e84248c6b 0xa9220ec4cf0a2a) (w 0x1af620d864d85f2 0xe417b83510545 0x18c00d804885ef 0x89c436401b80c2)))))) (q (q (q (q (q (w 0x13340f140498eca 0x1354235816c80c7 0xd4635e852083c7 0x99235ec1990379) (w 0x1bfa378c8b10eca 0x67421245678ace 0xa04376419d8846 0x1bfe3cd84128ddb)) (q (w 0x2392388c7bd04d5 0x1e6c20b47778802 0x149c0cc88708f1b 0x1f96411825104ca) (w 0x1f2a407c4cf0f71 0x1db41a048158502 0x210e43c83329057 0x102a425c281066d))) (q (q (w 0x4640f4484f8802 0x2841a0485b822e 0x99410287be90bb 0x41c46a486d84d6) (w 0x6ec06286550d16 0x195637b86a50746 0x23ca43cc7750c5d 0x21c19985dd0b8e)) (q (w 0x1b3a453c26f112b 0xaba45dc8a703e6 0x2dc2b488bf8b8e 0x31c34580990212) (w 0xd7c375826f04e2 0x1bee08686fa919b 0xd7c37588cd0cde 0x1bd405948cd84de)))) (q (q (q (w 0x20408683830deb 0xdbc1b883f6919f 0x134c1a884ea91af 0x2396298870891b3) (w 0x1bac3cf870511b2 0xdd4466835311ae 0x22ec269837106e6 0x23661c088ea919b)) (q (w 0x7cc10687690d9d 0x13243cf850d11ff 0xdd41b088d90e0a 0x1e742f5855706de) (w 0x1b9c138885d0bca 0x1fc059490787c2 0xfe418282ac923b 0xdbc1b8826f04e2))) (q (q (w 0x9c442e85e70b8e 0x21c19949258dd6 0x1b9c4838924925b 0x10bc44386f2920f) (w 0x9c4155830f0dfa 0x182c2e3827304de 0x24962ee88d88557 0x2172483c8cd120d)) (q (w 0x204199492f84e2 0x23c422493184de 0x9143c586cf03e6 0x31c065868b04da) (w 0x16a43ce89310cde 0x1c2449785eb0bca 0x241c25484b9099e 0x74a422c8cd0dce))))) (q (q (q (q (w 0x11cc29347c58f8a 0x1c2437e824f119b 0x149c0d28100920f 0x14e448381669263) (w 0x39c38280450a5a 0x33411487bb04da 0x1dc040866f0196 0x1bdc35285d90666)) (q (w 0xdbc1b8837504de 0x11426b88ee819b 0x14e407387090dfa 0x9b4382808f0a5a) (w 0x1a9406582290f76 0xdbc1b883750dee 0x32e08288d2808b 0x135c29282510d16))) (q (q (w 0x20429683870e12 0x241c3d88704920f 0xdc41ba80450cde 0x1db449786e706de) (w 0x18bc26e4045819a 0x18c426e40cd8eda 0x24ce199879d120f 0x24d6367826f010e)) (q (w 0x1164228701008a 0x9bc22484090ddd 0xc8c1fc484584e6 0x13542358520926f) (w 0x24ee1e585269273 0x24136493d88e2 0x250618b893f8026 0x7624a1c12d0ddd)))) (q (q (q (w 0x9bc3eb486d90da 0x8c4287494584e6 0x221a422c845128f 0x1bba443c27304e2) (w 0x252e3678949928a 0x243a4a0c31d1281 0x2172487c53b0a6a 0x207447940cd819a)) (q (w 0x149a4a6c4dd0c6e 0x7aa4a7c47107b6 0x19042f549518476 0x177430089488c83) (w 0x18124a4c26f065e 0x13bc31144218842 0x23c43644ef84e6 0x1186118846103e6))) (q (q (w 0xcca436c1f30809 0x9bc04384ef0bb2 0x225436744ef8382 0x1bdc118846110da) (w 0x1c0413684c904de 0xc641fd4461929a 0x155c4a181d4912b 0x9bc04483350bc2)) (q (w 0x250e0e083790cde 0x254e0ea85570c09 0x21b428689430d9d 0x36410382030412) (w 0x1324022826d08c2 0x1bd2136c94d0e02 0x20404c810504de 0x33c064868b0cde))))))))) (q (q (q (q (q (q (q (q (w 0x65c3e940c986f2 0x1bdc352826504d6 0x11861388340819f 0x33a37ac8a70d9d) (w 0x143428580c91176 0x7cc0ee40c98992 0x33c27786ce819f 0x1e861af87a089df)) (q (w 0x1324036807309dd 0x1ce0e088e280db 0x74a036c06d0191 0x3261378089109a) (w 0x9bc277c797125d 0xe0c064479780fe 0x1b9c26987a10dd6 0x35c36781c10f2e))) (q (q (w 0x80c118822b0cde 0x1d4038806d041a 0x2534380804504da 0x1d60e0862280db) (w 0x1bcc2ec87d5110d 0xf541ae829d11b2 0x221c37940d789a6 0x35e06b88e484db)) (q (w 0x21b23cbc76b11c9 0x104c37947a18996 0x149c23184750fa7 0x2b407b85310e12) (w 0x1c41398271069a 0x35c46c85d90faa 0x1c14375894d0e02 0x3dc293434d80da)))) (q (q (q (w 0x1c0403884d3007e 0xbdc17c88e5129a 0x1bac06b834d0f2e 0x2534380806d0e0a) (w 0x35e102852480e3 0x81407bc25101b5 0x12f426983d50a4a 0x11403888e50656)) (q (w 0x1c14375894d0e02 0x1c12038c6e700da 0x14f437e42f78a62 0x35e10480d68657) (w 0xcac136c04f04d9 0xbdc38484d30e0a 0x23642ec87d50dce 0x99a195c7050dd6))) (q (q (w 0x3c411d826911fe 0x1bf41d180bb0132 0x1bdc35281090a7a 0x23642f085570aea) (w 0x11ac3e940bb8d16 0x148c231853d0dfa 0xf7c05d8209040a 0x1f54269827304e2)) (q (w 0x1c1437588d90bb2 0xbdc17640bb873e 0x1bac19580bb01d2 0x1c0402280710dce) (w 0x98a038c06d129a 0x9b437e40bb861e 0x133c2e387d50176 0x1c2419e839f0bba))))) (q (q (q (q (w 0x23642ec876d0fd6 0x253438082710e0a 0x1c6038806d0dd6 0x98a078c6f71281) (w 0x1d42fe4209860a 0x132c03ac8e70d9e 0x8ec134426d84e6 0x183440e82ae85ef)) (q (w 0x9c41a6c8870657 0x7042c543df84de 0xcf445f85e68aeb 0x9bc138835f0dce) (w 0x188c2fe8944867b 0x132c36786ef0382 0x1344217833d09ca 0x9cc1cf83df0de6))) (q (q (w 0xde41fc433d89e2 0x21742f2879d11d6 0x162e138835f0dce 0x1e5e268842f09c9) (w 0x3c419e858b07f5 0x17942ff88e68b17 0x9c41af86e710ba 0x119437f84608fa7)) (q (w 0x134437386f30142 0x9cc13884e90f5e 0x1f4c38284f104da 0x9cc0f9807488c3) (w 0x118403ac70509e2 0x114038858b0dfa 0x2534380806d0e0a 0x9c40508344808b)))) (q (q (q (w 0x1ce122807288c3 0x118437383c90d16 0x129c2e687f30b52 0xe7c27882730382) (w 0x2514096895288cb 0x1bf443b88e6894f 0x162e1378271085e 0x9c42c5834d0de5)) (q (w 0x1dbc479434d84de 0x13941af86e710ba 0x132c2678271069a 0x1c402287090dea) (w 0x1164a6870100da 0x12f419480f70a49 0x2ac01f406d81ae 0x2c1e3806d1142))) (q (q (w 0xfe1af84d3008a 0x1c61a9803906ad 0xfec18e8317001d 0x1d437e40f78dee) (w 0x12bc19487af01ee 0x3de1af84d300e2 0x1bf403a826d0f5d 0x1c1427880f7067a)) (q (w 0xfe022803f0e12 0xe044a480010d9d 0x1c1419c803f0dd6 0x1dc0f086ce807f) (w 0x15b42ff80b5128a 0x1d615785cb0b86 0x3de13782710126 0x9bc138809900e9)))))) (q (q (q (q (q (w 0x56c1038203026a 0xc005868b01b6 0x1bbc01f84c9008a 0x49411b891080eb) (w 0x2514206866f0d9e 0x17fc03b83790706 0x17742e18333104a 0x1bac18782ab1072)) (q (w 0x9bc13880750792 0x10bc37e803f04e6 0x12c37540758dde 0x4d2025c33906be) (w 0x2ac07b80db02b6 0x2c0388355098a 0x129a07bc6ef0006 0x12c36781c1010e))) (q (q (w 0x2ac3c0404b8dde 0x2c03a835501ee 0xa8401f84c909a6 0x1c201fc04b008a) (w 0x12c01f837306e2 0x1bca01fc4d3008a 0x139201fc03f07be 0x2ac1ae4075895e)) (q (w 0x134c02584e481ef 0xd62136c4ad040f 0x10a401b804b00ea 0xf7c37982a104da) (w 0xfe2698045007e 0xabc025c76f10b9 0x9b6137827100eb 0x1b9a155c37911d5)))) (q (q (q (w 0xfe01f833d84da 0x1f5a1a6c26f1259 0x1bf437780bb0b06 0xdce139826f085e) (w 0x10721efc60111cd 0x3a253c5230976 0xff41b882f1063a 0x68c29244c587ee)) (q (w 0x160e26781a38a42 0x59a067c4cb019d 0x1bdc352824d00aa 0x13dc1ba80d880ab) (w 0xde4487894a8b17 0x241c3ce85ff11d6 0x13ba37ac03f0e02 0x13be337826f0102))) (q (q (w 0x17942ff83951089 0x1bac13884ef10ba 0xb7414f44ef8dea 0xf2405583f906ba) (w 0x12f427b837501b6 0x24d214fc00b0966 0x8c4287829f0fb6 0x35214fc6f7072a)) (q (w 0x116a37fc3710792 0x143c13382dd0926 0x56c101820507f2 0x133449a476f81b2) (w 0x15411787818a1a 0x1e0202ac0ab01a2 0x1dbc02a80d30406 0x15600586ff0b16))))) (q (q (q (q (w 0x2ac10280570201 0xe4406a80d9001e 0xa7c37f805506de 0x1c202ac00b0dee) (w 0x11202bc4b3097a 0x1bac01f870100aa 0x15627786e70dea 0x74a068c89d0a1d)) (q (w 0x15b432a40d38382 0x217413386fd0bd6 0x81410182710a72 0xe8c06f88de83a7) (w 0x14b437e8709098a 0x31437b86a50a72 0xfec248826681bf 0xf3c12885270406))) (q (q (w 0x235c37e870901b2 0x2c06f85390a5a 0x80e46b80d481bf 0x1c241e384d701ad) (w 0x74c37380d78a5a 0x80c46b81d381b6 0x154382800b01be 0x1c0402286f50dd6)) (q (w 0x74c06a40df807e 0x1f742e041d386e2 0x118c23582090de6 0xdd41b7852107f2) (w 0x9c406b84d701b6 0x1c2429c86fd04e6 0x1c140e983630a5a 0xd41ae40d78e02)))) (q (q (q (w 0x2ac26b87b700da 0x14b41b1870905da 0x1c1438080d701d2 0x1bac02a80df0016) (w 0xfe022803f0dea 0x19bc022c22901c5 0xde403b80810d9e 0x9bc4758333069a)) (q (w 0x1b600780f080ab 0xff206bc79d00a9 0x3c49f40df860a 0xc5c37b806c81d3) (w 0x2941a2406d85b6 0x22241e686e70d16 0x3a2078c39f04e2 0x3c41fd40e98dee))) (q (q (w 0x141a036c06d01d2 0x65c24d40f18b52 0x19bc10980c8832f 0xe441c987050193) (w 0xe441fe41d386f2 0x118406b85e48407 0x119438483c70dce 0xfd4382803f073e)) (q (w 0x35e0e0820303a6 0x24bc37381f30f5d 0x20419a85d90eda 0xff41bc83930cde) (w 0x35c36784cb04de 0xff206bc94d0e02 0x74e30187cd0556 0x1bbc0f986cf0fae))))))) (q (q (q (q (q (q (w 0x2534380827304de 0x253438084e90413 0x13240e988e6853f 0x74e4a68701053e) (w 0x134438488e10de5 0x9cc13881d3099e 0x74e3ea894d0e02 0x3261bc838d0191)) (q (w 0x74e0e985c111e5 0xf0c28e82450d15 0x191c06483f5073e 0x3a438484f10b56) (w 0x704231846d08d6 0x13243678705101a 0x134421784e50996 0x1b2064c2730dee))) (q (q (w 0x1a2c1fd83fd0786 0x1f6437387090bd2 0x1f5c36784cb0f5e 0x183430585ff0fe6) (w 0x82437788870c12 0x74c37e80c90de6 0x1c04139826f04e2 0x152036c0d7129a)) (q (w 0xab42e1879d007e 0x9c4137806d060a 0x1561948070807f 0x1c0401f835f0679) (w 0x2ec375403f929a 0x2036c5c7007e 0x32601f86eb125e 0x35e274822b0acd)))) (q (q (q (w 0x1b603685e70191 0x221c306881d0175 0x1bca05dc03f0dd6 0x1b436780bb06e6) (w 0x24ba036c03f0dd6 0xc3c13185c10eda 0x1b9a05dc03f0dd6 0x1b603680bb040e)) (q (w 0x249403684c907bd 0xfc37584c90e0a 0xd2405a406d80da 0x229c23386ce8177) (w 0x1bac136806d0dfa 0xa941a9403f807e 0xfc4a6870080db 0x3261948356807f))) (q (q (w 0x9c426e88910681 0x74e1e3852081d3 0x1df2103c23703c1 0xa842c94209810e) (w 0x98e26c835506ae 0x10aa136c291055d 0x174a137c46b09aa 0x153214fc23f0486)) (q (w 0x2142155c07d0116 0x81406c406b80d6 0x1db4050833e840b 0x60c1008166855b) (w 0xe92100c50d0a12 0x2472176c74b0012 0x16a42f04335820a 0xca431a433d83d6))))) (q (q (q (q (w 0x81407d434589ae 0x12ec118850a869b 0x29c46e4357895a 0xdce2c6854b014f) (w 0x6960d2830108f5 0x2942d387f3067d 0x79c05943758f16 0x45c148841683cf)) (q (w 0xa0420643a58236 0xf7a230c5ff07bf 0x2e2232c11b022a 0x21e40f6446791fa) (w 0x161447c449189ba 0x7b2262c4dd0c72 0x7cc3d786a90142 0x45c0a5857d0eea))) (q (q (w 0x1b0c26681150232 0x18640f644c5898a 0x45408c81170142 0x131400086ac822f) (w 0x13542ef4117822e 0x149a277c46b098b 0xd722c5c463073e 0x2295c52b097a)) (q (w 0x1ebc35645938672 0x16ae26581f30b26 0x46608d81190c45 0x112c08c85fd0815) (w 0x236a08cc11b022a 0x20740d3864f0626 0x102c27886030d96 0x44c358844b0232)))) (q (q (q (w 0x1b1c08d81150d72 0x6a41344113822e 0x161442d88b70476 0x1ad41d2860f0b52) (w 0x132c08986bf10c2 0x44e0f985ab0d52 0x200208bc63d0afd 0xe041984119899e)) (q (w 0xe9631c84dc834f 0x1b0a2d5c09306b9 0x21ea089c11309ba 0x1bc445887f50eca) (w 0x45423086308bd3 0x44e358811b0226 0x46e21282f90545 0x1f3a230c46b0839))) (q (q (w 0x61422d4619841a 0x18d628780e705c6 0x1432232c4650d61 0x11cc10f463d872a) (w 0x193e17883fc8c8f 0x1192230c42f08c1 0x454419859d0c02 0x2212089c1130d42)) (q (w 0xe4406841158646 0x119611887c281a3 0x1e8a139c2730805 0x6ec46f44038992) (w 0x13e26a804e8b3b 0x14920cec4d10339 0x121c1694655899e 0x121e279857285a7)))))) (q (q (q (q (q (w 0x11a22b9c1f300c5 0x12a42b3446989ae 0x9626680248acf 0x109e21384b50855) (w 0x792215c38511f5 0x8c445541e585a2 0x12d620087d685a3 0x12a423a83cb0a41)) (q (w 0x195c26e466f8956 0x64c16a81488caf 0xb56446813f0312 0x5c01480670a95) (w 0x1dd40ea840d03da 0x15fc2be87c10bfe 0x4b4200803f0382 0x188a00bc113027e))) (q (q (w 0x1fb4197406784e6 0x1eea350c2810d17 0x9b2354c4f5071e 0x20942ee826d8b8e) (w 0x1ac63b6833e8d5b 0xa4405a878310b9 0xd8c1fb46b58142 0x1afe3c280b28d73)) (q (w 0x62c2d0c5a10829 0xa44209418b831e 0x1d6c296875c831f 0x247c38f4413916a) (w 0x1b1e39989228d87 0x1b2e11883950c69 0x161e2c385ef0779 0xd722f7c2910681)))) (q (q (q (w 0x7b2377c4d70652 0x4c2378c0a3038e 0x1ec2bc413182d6 0x2d40b58085010e) (w 0x15e6089814d0296 0x1bce26e86b10c5d 0x14fc3ad46f58142 0x4c31446f78a76)) (q (w 0x197e32f800f0012 0xd72327c64f07ed 0xfe237ec4d7078e 0x21ca37fc31d0726) (w 0xec1aa470184a2 0xed419f4709806e 0x70c289475d8136 0x144e08985428387))) (q (q (w 0x15122a1c1130a99 0x44c2a545458226 0x1536089858c8a97 0x16222c6c1130b1d) (w 0x44c0aa45898226 0x163e08985d282ab 0x1fa22a4c1130a91 0x44c2da45d38226)) (q (w 0x1dbe089881e8b6b 0xaaa14fc113053d 0x44c1b942ab8226 0xdce26787e68227) (w 0x20523c0c35f0f3d 0x13443a347838802 0x28435f4785899e 0x2400786248d7f))))) (q (q (q (q (w 0xada3c5c7250026 0x21c413547c38a86 0x7b425284148f9f 0x18e431785a90faa) (w 0x1f5e26e813f0fa7 0x7523ecc7d109b9 0x191c2ef47dd825a 0x41c08586688c8f)) (q (w 0x6140c180e68cd3 0x1fa643b84088307 0x98e13182a506a9 0x130e25d84c30415) (w 0x132c285852f0ea5 0x1d2c220844704b6 0x1fae2688801085e 0xa8c1af853d0f15))) (q (q (w 0x4d4001880b085a 0x11140b1844302ba 0xb1415f82c909a2 0x29419e8332902b) (w 0x1e2a19ec6970e2a 0xce41af881f8002 0x211616482c5057e 0x94442282810679)) (q (w 0x1fac0df80770eae 0x1d2c40a81db03b2 0x13a421787530d8e 0x111c26588010a16) (w 0x110416482c5057e 0x134412d825d0476 0x70405081ea867b 0x8ec2f085a90fd7)))) (q (q (q (w 0xccc1408732902b 0x1d4a40ac087102a 0x13843a5850b0a7a 0x110c223819d085e) (w 0x1c52422c4450882 0x2114392835f102a 0x211619e86dd04b6 0x1814426c585029d)) (q (w 0x112c140812d1006 0x1b1c21787530e96 0x1b7442284eb0f3e 0xafc0d484d1067a) (w 0xcf612e82c9058a 0xe9409681a91099 0x2116405842c874b 0x1d4a426c12d0e65))) (q (q (w 0x135428587570a5a 0xe9439948518952 0x1d5a1d2c33d0e9e 0x4b40a7485b8a5a) (w 0x109401d842290db 0x1c52439c4450886 0x33614582a1019a 0x49445c87b303b5)) (q (w 0x16140f781490142 0x51426e86390b52 0x6a4066842d0272 0xb2416282bf0886) (w 0x3363a7823b088a 0x76403b886b0d8d 0x16143ce8149024a 0x4e426e86390c62)))))))) (q (q (q (q (q (q (q (w 0xb2416282bf0352 0xd8a0a2c74f0dba 0x3340a2842d0542 0x33636e84450886) (w 0x1c943ab83c70759 0xb14151853b0a5a 0x5163a784cd0ea6 0x774263806f0b6d)) (q (w 0x1be2228447080a 0x58c22181451089 0xcf41d286dd088a 0x97412d80cd00de) (w 0x214419e83a50dba 0x1d3c12d8441088e 0xa8407b406f867a 0xf1c29d878a819b))) (q (q (w 0x1d4c16482c5057e 0x29437940f78e9e 0xe7c34b80f70e2a 0x14b43ab83ad04a2) (w 0x142c3a9833d0e9e 0x1104223825b0962 0x216a037c06f0972 0x133428540f784a2)) (q (w 0xf720a2c441088e 0xb143ab83ad04a2 0x4d40ed41dd8592 0x1374460814c8547) (w 0x142a1d2c13f067b 0x1f8c0ea44058992 0x1fc22dbc1c1027e 0x18e42d486f3827e)))) (q (q (q (w 0xde43e847e389ba 0x20fa3e8c4410a1e 0x3dc34b883f827e 0x8ec26e86390b52) (w 0x137207bc06f0e7e 0x51436e80870fa2 0x20fa428c25b0fa3 0x216e26e86390b52)) (q (w 0x3de42880f70ea5 0x101622084470809 0x6fc36e87a10545 0x15f43ba81e90de6) (w 0x8ec0ae813f029a 0x4b404385b682bb 0x6a40ae84cb0dba 0x1d3c037873f04ba))) (q (q (w 0x1be399825b01ee 0x2d207bc107016d 0x15b405a415d810e 0xa8e267852284b7) (w 0x135c1cf86f50e29 0xa8c3a785230a4e 0x16de223844300de 0xe923d0c13f0299)) (q (w 0x14d43c543a58352 0x1bcc28b888c90a3 0x145e2be87750faa 0xb540ba820f0a99) (w 0x1f540e8840b002e 0x15fc2be87c10bfe 0x7043a9812d0292 0x7cc20286dd027e))))) (q (q (q (q (w 0x100421b81a904be 0x145c3ab40178e66 0x52212fc7330b6e 0x6a4096825f027e) (w 0x1084205425f8e66 0x132c3d7881e85ab 0xafc16282c91172 0x108412f86dc8843)) (q (w 0x5e1d2874f002e 0x58c3a9886f0809 0x5c148830284bf 0x51200bc7330352) (w 0x5160b1875310de 0x742181c5370f15 0x4b40e0814f0fc2 0x97c20286dd041a))) (q (q (w 0x1d2c363852f0ea6 0xb1415f81a9085e 0x1d5c00b873f0592 0x111c221806f0546) (w 0x10944398804874b 0x13442228443074a 0x148a1d2c0170e7e 0x58c405442189aa)) (q (w 0xcc01b8100886f 0x141c1cf8697086e 0x18e431785a90d62 0x136438a80a109ba) (w 0xce21384230272 0xabc21bc2810d8d 0x137431b881d0b6f 0x1d3c16482c5057e)))) (q (q (q (w 0xcc3f0c28b074a 0x1cfc2108757088a 0x111c221806f002e 0xd8a019c3a50e9e) (w 0x53240fc3a50672 0x22e426c842d0272 0x161422281a9103e 0x5c39f84dd0c72)) (q (w 0xb241d2874f0886 0x16da40fc2bf058a 0xa2c16482c5057e 0x137431b881d103e) (w 0x141a2dbc3a50e9e 0xf2421686970272 0x207e222844309b2 0x1db443bc39f067d))) (q (q (w 0xfec05084dd0c5e 0x21ec24a843490f7 0x202a24ac3a50e9e 0x136440f842d0e12) (w 0x58c3f084951172 0x137431c85a9088a 0x5c39f84210eae 0xcc223844300de)) (q (w 0xb1416483a50e9e 0x1d5c42885b7057e 0x1bc00b873f0842 0xe943a784470886) (w 0x5e15f82c50592 0x1422019c8731015 0x1be22084470992 0x202a019c0330849)))))) (q (q (q (q (q (w 0x5d420542bf806e 0x135c0e942c582e2 0x38a0e9c443088e 0x1d4a00ec0e5003a) (w 0xa0425a406f80de 0xde41c0806e8593 0x1f5447a81e880df 0x181c44f43a58b52)) (q (w 0x96429144958fee 0x111c2028443099e 0xce26880328b6f 0x16643ea88350e7e) (w 0x1ccc03f812d03ae 0x97c11886dd0cfa 0x12643a5844502c6 0x8342208443002e))) (q (q (w 0x1d4c2db8757080a 0x58c22180328b6f 0x1f544464033888a 0xb5424185fd02c7) (w 0x4b42258401109e 0xcc39f813f0e66 0x1482019c1f30dba 0x110c22384cf079e)) (q (w 0x1d2c01985b68c0f 0x110422180170932 0x20ac2cc87688067 0x134c38a82910142) (w 0x2104273820d0e7e 0x97c26484050dba 0x1d5a019c0330ea6 0xdd436e425f8546)))) (q (q (q (w 0xe7c11d87150d2e 0xa8c0e986070232 0x1d5c39284cf0a42 0x111c019852f0a7a) (w 0x110c00b84990e96 0x1f3437640338882 0x4b404481d70b3e 0x83433e83790e66)) (q (w 0x111c22085090462 0x101411586dd0992 0x16de19c836086eb 0xcc217853d0e95) (w 0x1f861ba87530e13 0x111c3ab81dd0545 0xf8419c85310886 0x1fde2a785a483bb))) (q (q (w 0x131c34b81bf11c6 0xa8c1a383d90476 0x110c2238757075a 0x1c54140806f088a) (w 0xdd43a984e903ba 0x1b742ff82c880df 0xc1446d80010b86 0x1bc297874b0936)) (q (w 0x5c220844303ba 0x1f8439f83750ea6 0x12d42d186f280df 0xa8c11d81dd8502) (w 0x1cfc22184470eae 0x1bc26586dd0e12 0x1d4c29883750ea6 0x206433e406f86ea))))) (q (q (q (q (w 0x9ac36e80a50452 0xa8c30388150d2e 0x5c22184470eae 0xcc217874b0a5e) (w 0xb2614087af0e2a 0x19f431982290db9 0x9ac1c385c3041a 0xa0400b86ad055e)) (q (w 0x1d4c164873f0522 0x1c943d7871506ea 0x8343ef406f80de 0x103c302855704d6) (w 0x1d2c09682810896 0x1d4c0198017085e 0x1bc26586dd06ea 0xa04096816e8593))) (q (q (w 0x132c36e82c90e7e 0x2074158406f80de 0xc1409f84170c1a 0x110c3a5849b0522) (w 0x14bc20080170882 0x134c3ab873f0e2a 0x1d4c03784cf09a2 0x1b72037c73306ea)) (q (w 0x8ec03781f303ba 0x1d2c399842f0e7e 0x4b40e841dd8066 0x4fc28b88468593) (w 0x1bc0f986dd068f 0xd601a82a4888b 0x111c0ee844504bd 0x1ccc217873f0886)))) (q (q (q (w 0xeb20eec0330e96 0x94434b809910ee 0x1c543f585a70fe6 0x1d4c29e872503a6) (w 0x8ec0ee8259080a 0xcc26f87570a46 0x7cc36e8443088e 0xdd43a9403380de)) (q (w 0xce0ee80330a5e 0xcc3a789010e65 0x1104221849b060a 0x162200bc74b002e) (w 0xdf4197406f8ede 0x1ec05a41d38502 0x4bc143840c83bb 0x1fc42681d684bf))) (q (q (w 0x1f4410682310cfa 0x1d3c27f81450dba 0x4f42a241458066 0x155c0a242878b12) (w 0xcc3a784dd0c72 0x51429c8752828b 0x5e019874f002e 0xce04b809f0a85)) (q (w 0x251a04bc2930a89 0xc8c24d4145872a 0xeac05286b086eb 0x6440c98414875b) (w 0x1016016814c8327 0xa1614282d9065d 0xcc2a184050681 0x8641b385d28067))))))) (q (q (q (q (q (q (w 0xa04412829303ca 0x18c42ff879d11b6 0xbac0428637103a 0xb663ce886a83cb) (w 0x52a202c4dd0c62 0xb604f8341005a 0x101204fc5b3048d 0x28419f885d03ca)) (q (w 0x79626e862f0eda 0x79210cc2810431 0xe5435c4247807e 0x105605080b4881b) (w 0x110626e86390ada 0xcc2a181310059 0x103439c40338af6 0xe22098c6770e3e))) (q (q (w 0x4c21c4c5ed0a5a 0x136c1c48131870a 0xd9c1de839f0672 0xcc2f9834105d6) (w 0x1614317876d01d2 0x2040e784dd0c72 0xada1b3c08500f6 0x1721c4c3b30e62)) (q (w 0x15340d5814f02e6 0xad41b48623038a 0x4ec0268389077a 0x15e42ad85770222) (w 0x2dc13985130a96 0xa4413e82a90526 0x157c2b68367065e 0xbac04086310f3a)))) (q (q (q (w 0x3a401985f30682 0x18bc3b6808500f6 0x73c26e86390b0a 0x1cc409882b6809b) (w 0x3a4019833909b6 0x1d740e786390b0a 0x20426e862f0eda 0x1d4202ec07b010a)) (q (w 0x85428283f7072a 0x544391867b0b5e 0x152c21c843f02a6 0x9f41498363056e) (w 0x1343ae805d065e 0x18fc3ce833909b6 0xbac040839f0c62 0x1ec07480330682))) (q (q (w 0x1614317876d010a 0xce0e784dd0c72 0xb440bd848d0d79 0x13343d182670a4e) (w 0x1a4c39d873904a2 0x5c2a886770d66 0xcc1d483ab0a76 0xe7c22080810142)) (q (w 0x16b2019c2470dea 0x22b2026c21702aa 0x79202ec31b045a 0x21c36b80870d9e) (w 0x1b8a019c0330882 0xf8c10440e98a76 0x112405f41118662 0x188a05fc50f1222))))) (q (q (q (q (w 0x1b8a098c43f087a 0xdf42e841518a5a 0x7f43114153870a 0x944277415583d2) (w 0x5ce36c86df0d12 0x6ae39183950cf5 0x7ac09f851b00cd 0x4fc20c406783da)) (q (w 0x28e05188bc83cb 0x59a0fec0170ec9 0x5c1264167802e 0x85600b88228413) (w 0x892123c0171059 0x5c3fa4225802e 0x9ce00b8870849b 0x21fa13ec0171019))) (q (q (w 0x5c3df42a9802e 0xb4600b88a8856b 0x88a10fc017043d 0x5c4594223802e) (w 0xd0600b88528637 0x1b42004c0170011 0x5c42c4367802e 0xe2600b870a86d3)) (q (w 0x3a1dec0170f79 0x5c009400f802e 0x103600b86448027 0x920b6c01702d9) (w 0x5c4774025802e 0x12600b80488833 0xe8a0cac0170329 0x5c2f443a3802e)))) (q (q (q (w 0x110e00b85468883 0x1f920f1c01703c5 0x5c3884445802e 0x80600b8200888f) (w 0x191a246c0170f9d 0x5ac2a44017802e 0x5560e28154896b 0x52226fc22904c9)) (q (w 0x2431345058352 0x163c11e85868a2f 0xf941b3429f853e 0x151e40382b28a37) (w 0x3c30b455b860a 0x7f22afc0090026 0x3c28b4577844e 0x18a2bdc0130af3))) (q (q (w 0x1b52031c4cd096e 0x6940804587810e 0x59c26a82530a4e 0x95449842538636) (w 0x168e231852684ab 0x224a129c25504a5 0x3c00a45ad8962 0x187a2d7c0090026)) (q (w 0x150a2d9c4cd0456 0xa122e9c07b010a 0x17a62ff879d0802 0x22922f6c31707f1) (w 0x10a22f9c5ef0f36 0x204340411b8236 0x181e04086848853 0x109230fc0810ce9)))))) (q (q (q (q (w 0xe3431d462388de 0x18fe05d83328c67 0x191618c831f0c75 0x18ea323c78d10b9) (w 0xb741fc467d879a 0x1ab62b580b48d2f 0x6fc0ed46b98b4e 0x1f2442f41db83d6)) (q (w 0x116c20146bd90ea 0x174c15b4403890e 0x1b7612d85ea8da3 0x1bd61c683930025) (w 0x1a24384c2510ca9 0x1c46118866c8e17 0xc6a38ac915016d 0xe4c31940f981f2))) (q (q (w 0xf041e5863a8c67 0x140628084088e4b 0x1c9a399c10b1075 0x91a39fc72b0a5e) (w 0x1d2e139822d08e6 0x1c2e1cf83ab0e15 0xe3437a840d0a2d 0x1bd42bc440d8726)) (q (w 0xe442bd4517871a 0x1dc42145798716 0x1d3e14987c28deb 0xcca3a9c6ad0b3d) (w 0x6442da4333880e 0x16d618e83fc880f 0x1da23abc1070cc5 0x20842f0475d841a)))) (q (q (q (w 0x1906320833e8ecb 0x1e3623183ff0849 0x1e6e1c583910c75 0x1323d7c2ab1231) (w 0x107c2d2417182e2 0x14342ab875c883f 0x1e5419f83790bd6 0xf8c20f45a5810e)) (q (w 0x149411d877b0fd6 0x13cc26785a5073e 0xcfa20fc0870992 0xa043e345a59036) (w 0x8c431e475d825a 0x1efe26884e88f7b 0x38207ec20901f9 0x4b43c1401f803e))) (q (q (w 0x18142c282388f07 0x1f0e200812d0816 0x5b23e3c2310f25 0x12943ae448f891e) (w 0x20a409687c98f96 0x1dd40aa47cb8e76 0x148c17e87b882ab 0x223c22d47cf89e6)) (w 0xfa3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12147499094),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,77078356160951919157158050),(13,62871669684270893469147278),(14,990895282651873413),(15,6936718951975306297477),(16,1396172512689307655),(18,76473782548131927001776290),(19,34087410860054),(20,1612345298024325127),(22,1540393806120386567),(23,792725353370058887),(25,991319),(26,126457663250575),(31,67),(34,990891434361176212),(36,9408699766287916875924),(37,22079529030),(38,37480611392548597035008028),(39,9408961006405741690977),(42,9076798003793396162695),(43,1130525566757953671),(44,131401304367238),(46,631423777865780787002555490461),(49,1139511872942407708),(51,1022661794320878137077051834390),(52,15237235799160585879571),(53,999886538451083406),(54,609136020754362200886062203014),(55,32038969451239472898433028),(56,9076798002144061571207),(57,170432825565215),(58,5839044676),(75,14647106646730057334788),(79,14462814841979846115358),(81,170430141284371),(83,170430141186055),(88,360326455244275732),(93,22884302868),(94,132503903371409),(95,881489780646695549701360230468),(97,8191210140077953040531),(100,9076798003793396162710),(101,50579615490068),(102,74357461301979076927676551),(103,1121499673456427156),(104,1139534415280054460),(105,169328817643540),(107,9335174031759163982005),(111,123709823844433),(116,1135006070264832052),(120,238052790550559),(121,196819494412367),(122,2941239),(123,153933708443665),(124,77078097884006442517938335),(126,8191129076934062063766),(136,102769025280826153695092756),(137,51509734987504993403814789031726825476),(138,8892344072205847748753),(139,1337628469735735332),(140,140204444549301),(141,74357498236005668575559814),(152,27716837426),(154,11544076420),(155,12080947332),(162,139104060448925),(168,1135006070667681844),(169,14610384314611744227394),(170,227055728287782),(174,18790916118),(177,227056533954661),(178,1098981675722277045),(179,102266259734690),(182,9408947495607328972962),(183,56631627382820),(184,37480611392548597034950684),(185,77078355863643419344011294),(187,1098979476296278164),(188,9408970012502665863330),(193,1067474069576982676),(196,1612345298225864751),(197,13209264929288661360678),(198,1135043453593067613),(199,1612349146651181143),(201,1612345298024652847),(202,828761848111423633),(203,8892402629995650343087),(206,9187550532977523703905),(207,9076843046387410583686),(209,77078245480486929828659406),(210,131957436235919),(211,186925366124564),(213,1139532208941039644),(225,169328817692725),(230,102266662445202),(233,186925366157403),(236,846777897163456660),(237,767596575768736796380150349846),(238,18790662163),(241,1148550411634221218),(242,196819964190790),(243,66522601144340),(248,463918594536030230),(252,1396149423549333526),(254,140200551743650),(255,1144011620587798544),(256,76473782561661418252648610),(257,1139534415280079053),(258,981889732597473426),(259,76473560916982665657426068),(260,105014904504479),(266,828759099332354205),(268,23891632229),(271,139100905914530),(273,1139514621721690274),(274,1139514621251829917),(282,1148557009375109293),(284,19865067556),(291,9298244511517264707756),(294,103915996954786),(297,77077876437481676621471894),(298,1148539962515513494),(301,29058318356),(303,195719848542213),(304,1265540635704983572),(305,549710667369995814319500083332),(310,233653133828164),(311,9408924972660920205478),(313,103915527094429),(314,1613956),(315,896305396087570564),(316,950348591616016516),(317,124804368744580),(318,9298244511517264969932),(321,69821538762783),(322,1603468391099416653),(323,262463237744553761985037221892),(324,126458200121478),(333,12027736550504854511622),(335,17614218290707897049534109230584676396),(337,1148555360645005502),(338,126457663250566),(339,138554573168844),(340,1085470876638658719),(341,1842008535035191302),(342,27716730967),(346,105015844151461),(347,15053020595190753755202),(349,923326993851793540),(351,11678310551),(352,932334193106534532),(354,1603336999258267693),(355,986377388634980484),(356,1387164214594281522),(357,119860593524899),(359,170427658059807),(360,828759100003467423),(361,37480722203630075017445425),(362,3984951637362918866980),(363,828761848245624980),(364,27985223700),(374,1080983771162443888),(379,12349472831),(385,8265123243004034801777),(389,132503903371439),(397,77078097798411661318832287),(405,24092655684),(406,3088743),(409,1531279405287251988),(410,1261037034802487318),(414,8120565798),(416,855785096418181265),(418,1148538315999994054),(419,69825901404213),(420,2793753),(421,19931594774),(422,549711270947250233615007760526),(424,77078245480483081000902790),(426,999917878962077846),(427,139104060465309),(429,1387141674136125469),(435,139100570427554),(436,1148521271421845649),(441,1148557009912447198),(442,8892402629996791070865),(452,76473561092628549555568802),(460,26390829465622),(465,132503634845858),(466,15976740411108122673190),(470,227055661408287),(471,1884387),(478,102266460979345),(495,195719848542244),(498,1098981675520925859),(500,132503769120913),(513,77078356174464370662146220),(514,8120999956),(515,38085074311364760010285086),(518,631417430341140528743518019636),(521,139654890127481),(522,18791194644),(524,9408947495606255190178),(526,9408961004756541432034),(527,77078356174383546288742422),(528,1148555359906750654),(531,1071984270166769830),(532,136349911810069),(533,229256563826765),(539,119860593524805),(544,1148550408480137378),(545,9408979020801566482594),(546,9408839377875090268317),(547,846778996876394641),(552,13429788193594314162220),(557,131957301805228),(558,138554573168812),(559,138554371571884),(560,1148554810352263394),(562,139104395829405),(563,25300303892),(564,77078356133924276226678990),(573,1080995317645164718),(579,1148557009576632508),(582,828759100137685149),(583,9408947495606993428642),(584,66523809234966),(586,4058747622506614882342),(592,14462706768234515324934),(595,77078208586997683032219838),(602,33853833920188962826395664),(603,1098979476296196124),(609,1022421581635739802),(610,1148557009174192318),(623,104465954152605),(629,136904768684216),(630,140204712886453),(631,1148557009375518910),(638,74357940935341591244529842),(640,13134644785966536695876),(642,162739599491108),(643,170432825442335),(647,139104060407996),(649,1769950938648330244),(651,68010231742057156204273716),(652,1135033556780458077),(653,1139544858761298101),(659,140203706269886),(660,16912449605),(661,631423777755100336306609701014),(673,1842008532686258180),(674,1787965337157812228),(675,180331987206196),(676,33853833920188962826453008),(677,1823994134176776196),(678,1819512527466643500),(679,27985150020),(680,103915996545052),(681,2531609),(682,391851653843959830),(683,3547445),(684,227052506890262),(685,180333934182452),(686,9076798001593969721415),(687,1035947774888738918),(688,307042983687519092713074475052),(691,1139546508028739765),(693,3514649),(694,3547417),(695,9408979022452847386812),(696,3318043),(697,1139547607070425236),(698,229256362475573),(699,1148522921024987298),(700,9335065932723052249140),(701,981897982156111924),(704,3481897),(705,77078245493997728710770894),(706,3547433),(707,123157382692885),(708,1783483730447679532),(709,140200484135007),(710,1842030525603495980),(711,262470492037476332793191841836),(712,13429788193594314162225),(713,14429888609),(715,3350833),(717,2924841),(718,1148550408748392593),(720,13209264933140576059430),(721,140202632265839),(722,423386197084389398),(724,3547447),(725,9076798001593970114583),(726,75566903486297736943493277),(727,981897982155915292),(728,3350845),(729,1139531664353304724),(730,1085491220020134093),(731,15034163287),(732,3252551),(734,80273342496875),(735,15053002578593220976646),(738,3023177),(739,3481929),(740,169328347856932),(742,237502699683890),(743,80273342496868),(744,14610298737421724516418),(745,224854557237254),(746,1134987379439861884),(749,1121531563521802421),(751,1148557009711120574),(753,1148555905367113890),(756,229255087431757),(758,1085491220154384591),(759,188023401275414),(760,1143994578694602878),(761,463926292795146262),(762,9408965512754818957487),(764,1080944183911415920),(765,963850593599782998),(767,3416421),(768,3481957),(771,139648446742549),(773,3481959),(776,186934023405660),(777,1148554810553598168),(779,1035908187637710950),(780,139102985756733),(781,117658348077079),(782,9187586568371142574264),(783,123155772080149),(785,74357830281905344559308966),(786,1008886589873487968),(787,810728206269186100),(788,657604719426961424),(789,1139511872942645421),(790,13135468948546837192724),(793,9150598491985956544632),(794,9335133486166498844820),(797,1117012568181407864),(798,9335178535359395365021),(799,4563582996),(800,423386197889794070),(801,3383679),(802,9150598490336890331256),(803,463924643527966758),(806,131407076188294),(807,123709823844559),(808,9335178535360402260172),(810,1148555360644874430),(811,544968543817842708),(815,981897982155816976),(820,86871887847441),(823,1148552610657870031),(824,8892344075504718643407),(830,74961702855362755492569208),(837,6174670916),(838,711649014467035166),(843,1067476821644902605),(848,6778749008),(851,1148536114828820639),(852,139102919237789),(854,28789882900),(856,227055460081686),(858,6912925716),(860,20871036948),(862,76471494895158857262997572),(863,51682885238804),(865,139653010104420),(867,119860593524836),(869,1139542662220849300),(872,32039854985043497655115782),(878,23018520596),(884,9335043396581295628436),(886,186923755470877),(887,9408839397120100843670),(888,170430141087763),(889,170431215026229),(890,671095724884901956),(891,138554572218465),(892,50582098542612),(893,6510116893),(894,9408852905719624155286),(895,1085491220154261661),(896,1148555360443572383),(897,1116972980930379896),(899,27984953364),(900,1148555360644874399),(901,631424987086559104494945886260),(904,1139514621653581852),(906,43985028775958),(914,9408956494009484279928),(921,414347110113247249),(927,1135039062526124128),(933,631425591254555244393774989469),(935,2150158273491163044394182490865668),(937,20736819220),(939,1116971880478416927),(942,55528894382100),(946,22884384788),(947,423386198426517526),(948,20670021685),(949,9408812373322977894598),(950,3383639),(951,218257487486980),(952,1481735960290443286),(953,56631157776406),(954,3383607),(955,13134644792563942072388),(956,279252316102770708),(957,34088417493014),(958,153937466621972),(959,140203706269907),(960,9335174032859279843512),(961,56631627259924),(962,136905774579814),(963,51682885238806),(964,170428463489046),(965,1008926177124515936),(966,9076843046383383339107),(967,1139546511787262172),(968,1612349146651205702),(969,1148557009576755388),(970,423388948346355732),(971,1121530463808970968),(972,1148555360443490463),(973,9335169517714511872120),(974,3416405),(975,1139547611432943800),(976,19865067568),(977,1148557009576886460),(978,414375150881374228),(979,169328347742228),(980,136905774579798),(981,136905640345652),(982,139104060145843),(983,262472608211071987804453117958),(984,139104999932085),(985,9076901584935490994326),(986,3088693),(987,1148541610709139598),(988,1148557009710989502),(989,1139548159443640477),(990,1139548161054613661),(991,1121530463137759416),(992,3416373),(993,59380540940341),(994,1535760461839351828),(995,1148557009576755357),(996,454900949316829204),(997,139646432878612),(998,3514709),(999,1148557009710866622),(1000,1080994216388559032),(1001,1697917539570728982),(1002,3383655),(1003,66527836299286),(1004,8120926228),(1005,1139548159779184797),(1006,1387164214124494868),(1007,169328817643556),(1009,66527366201397),(1011,1148557009711120606),(1012,486444291670458436),(1013,170430141284405),(1014,22884778052),(1015,1139531116677685405),(1016,170428463489062),(1017,3514711),(1019,20871610436),(1020,76473634987712128990462130),(1021,186923486715933),(1022,139099966333085),(1023,170427859386390),(1024,136905708339381),(1025,1603340847750348853),(1026,11879637126),(1027,12080160820),(1028,69822545395743),(1029,11678310534),(1031,1148557009912316094),(1032,12617900199),(1033,1080962875004821556),(1035,1603340847750209572),(1036,37385475956758),(1038,3514697),(1042,22817841244),(1043,12080873493),(1047,1085498367650930864),(1048,8191210155471250104470),(1049,20669964324),(1051,1040454673789214919),(1052,180326685605958),(1054,18858344468),(1055,170431215026207),(1057,486444291670442004),(1058,74357719596934552016502918),(1060,7674638263315883761806),(1061,186923755470868),(1066,186925365764125),(1067,22818037789),(1069,66527366201375),(1070,22951944262),(1072,1121530463808970936),(1073,8117414164280441471121),(1074,1121520016703291573),(1075,74357239914028594649227462),(1076,9076811514592278274246),(1077,22817841172),(1078,162734499340336),(1079,103915996954748),(1084,3088695),(1086,9261373529272213880982),(1088,186929056743444),(1089,1085491220154351823),(1090,1013428677844271263),(1092,1085491219751690447),(1093,1013430327178879133),(1094,196819964190821),(1097,75564874335441879278280861),(1098,1013431976446255249),(1099,9408911461310067622054),(1100,180327490813969),(1101,8781690634858913120422),(1103,1612349146651205670),(1105,77078245480485829981446353),(1111,5172623587369781914494649096257638),(1112,132503500660909),(1116,981902380337037398),(1121,22818234436),(1122,186923487027268),(1123,1148557007630352543),(1124,1148557008100319422),(1125,76473782561672415382306988),(1126,1148550411030347951),(1127,53330877587478),(1128,140204712845471),(1129,50579682615316),(1130,18790744095),(1133,22012534864),(1135,140200350449823),(1137,170428463464479),(1140,9150553421901131186296),(1142,43985028775967),(1144,180326417162310),(1147,170427591024662),(1153,544994935452770340),(1154,27985223772),(1156,8120434710),(1157,9298163434072474353694),(1158,1603340847884836932),(1161,1139531664151838868),(1163,180326417072145),(1165,1148550411634589886),(1168,10469802005),(1171,162734499299333),(1172,26390695247892),(1173,3088713),(1177,8120729620),(1179,1085491220154384529),(1180,1148555360108077278),(1181,1148548761964372158),(1182,1148550411231813822),(1191,1148550410023714975),(1192,170437120507926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a35ec2810d79 0x18ac104426d84da 0x146e115851a8c57 0x666291819904d1) (w 0xfae35f83eb0f29 0x1afe04383a90142 0x1b7a3f0c10f016d 0x232c1c447e58d7e)) (q (w 0xef40d881b509ee 0x14dc3f247f584ce 0x1b7636e833e8fcb 0x1f92406c0870142) (w 0x1e7c27281f3085e 0xf84264833906c2 0x21c1d483ea8fcb 0x20560f9861c87d7))) (q (q (w 0x205436c80a10ee5 0xea43b9c3e10672 0x1afe3f286bf0992 0x21c05086b90fd5) (w 0x704043875c8fcb 0x2d403385628ebb 0x90c41981270b1a 0x1f9435c8753047e)) (q (w 0x19e04380a10382 0x163609682810f91 0x19e406875d00cd 0x1e7a3e4c1f306cd) (w 0x206e36a836103e6 0x60c0b388110c45 0x51425d84f70c6a 0x209c118863d072a)))) (q (q (q (w 0x13240f984e30d46 0x1b2c413414580ee 0x20403b80630307 0x18e264814510c2) (w 0x13940f9842f0305 0x1dc26480630f3e 0x28405d888080c7 0x5160f9851a8177)) (q (w 0x18c05dc4c90176 0x4fc05085f280c7 0x1af228dc6d90307 0x1dc28d81f30456) (w 0x8ac1f285728be7 0x1dc2f986d703e6 0x1ad436c45738992 0x206c0318573028a))) (q (q (w 0x1afc03384c90672 0x7cc115856680c7 0x146e28d86d68acf 0x19022b9c4d10ace) (w 0x18a2f9c3bb048a 0x442031c0670ae6 0x20cc2cf856b0f9a 0x203420f873b025a)) (q (w 0x18b2033c0870142 0x17842ee85570c02 0x15ce03180668223 0x33a20fc0a1083d) (w 0x12fc27986e50456 0x11f412887f48c47 0x5ce35181730d12 0x5cc31ec109016d))))) (q (q (q (q (w 0x17ac2b687e10ca6 0x7cc372870b067e 0x1dc31184c90142 0x132419c84110c3a) (w 0x1c2c3b9417387c2 0x1dc31181f30dca 0x18c2b981730992 0xf8426483390c3a)) (q (w 0x8c4115882682e7 0x1b343e4417382e6 0x1c2c3ca461d8dca 0x1e4c1bc88150c47) (w 0x13cc1f084c90672 0x19b41c186228c83 0x13cc32082310456 0x15cc03181730c3a))) (q (q (w 0x159c37241738142 0x5cc26780670acf 0x1ee43e5406780c6 0x8ec043880d073e) (w 0x1ef20b9c0630fca 0x209c05d45738992 0x51427986d50ae6 0x19c03184c90c3a)) (q (w 0x1ae40f640bb82e6 0x159c05081c1028b 0x4fc2b986850102 0x12cc26787850e5a) (w 0x18e03380630176 0x19e0eb86190c59 0xfac05dc8150db5 0x1d520b9c3e10672)))) (q (q (q (w 0x18c2648173083e 0x18c26483390176 0xa0442140bb87c2 0x28405d41738e62) (w 0x1af414086f48177 0x8ac21e84390e62 0x2d20ebc6db03e6 0x21c0e081310ac6)) (q (w 0x2040d585b287d7 0x10e40f9817300ee 0xfac36d4173887a 0x18c05d80a102e6) (w 0x15d4304818e8177 0x75c21e843b087e 0x18c05d84d10e7a 0x99c44983a280c7))) (q (q (w 0x5ce29b87588177 0x61a052c0a50be5 0x11dc262418f826e 0x5941d1826a83af) (w 0x73c0fa43eb899a 0x8bc0fe81d6883f 0xde405f41d7843e 0xa043ce85ff104a)) (q (w 0xe7c1fd8728817f 0x236c19f830507ce 0x15942e185e5016e 0xa0431f8077017e) (w 0x1cdc050833906c6 0x21c2c68736817f 0x2fa21cc6e107cf 0xcc03184390456)))))) (q (q (q (q (q (w 0x2fe22a816680c7 0x39c06380470c75 0xe3c288404781c6 0xe543c9443989ea) (w 0x10fe23d85de8877 0xb62bf85e50059 0x30221fc7cf087d 0x49c0e840c186d6)) (q (w 0xdae264848683a3 0x1e02262c3d10ddd 0x1324201451189a6 0x5060a0818a8807) (w 0x8e202ec25100b9 0x8c43a5418b825a 0x143c27b80be8acf 0x142a05fc2250a1a))) (q (q (w 0xf0c33e42258fa2 0x15662ac85628ae7 0x28432384a50aa9 0x15d6040866a8aab) (w 0x19e20f8c13f03e1 0xe54374457f8112 0xc742b9458d846e 0xfe22d9c3fd07ee)) (q (w 0x132430945738ae6 0x186604086788be7 0x18761c583c307ed 0x1432311c0130d19) (w 0x19a286c4bb095a 0x19e09687c10bfe 0xe22316c1d70f25 0x2fa1c4c2670362)))) (q (q (q (w 0x402185c2310616 0x12721e6c3cd00a6 0x9fc3a7463f8376 0x44a158c2b30562) (w 0x42c3294113824e 0xfc0e081128c83 0x90c09d87f08227 0xb260e082c88487)) (q (w 0x191e36f85370dc9 0x4b424a847f05a9 0x154c06942d58802 0x4fc248447f8166) (w 0x1f4c26e44918382 0x55c0ad8256892b 0x8bc0fe80168aa7 0x1f0c24282d4802f))) (q (q (w 0x118435b42d5827e 0x3d444644858246 0xdcc11d846303de 0x35a07ac13f101e) (w 0xf0449c40d783e6 0x19f6128894e8cd7 0x2da35ac24f1275 0x1fc06946bd8216)) (q (w 0x4fc14885548d7f 0x11e623c86b48d97 0x1ad636085330d99 0x133c3c980170ca1) (w 0x98420a46e989e6 0x1bbe0d9821e84c3 0x6a2c5c23b0b15 0x1c4200dc0610302))))) (q (q (q (q (w 0xf9435141818456 0x1bd60d6814e87cb 0x16f2385c2e300c1 0x16f600780090026) (w 0xd4a233c46709b9 0x3bc0594711895e 0xe442de40eb81d6 0x21c05940ef8716)) (q (w 0xa1e09d82868b7b 0x20c143876f03d9 0x16b23a5c1c100f2 0x86c1d145ad8956) (w 0x86e45882a905a2 0xb4614085011049 0x140604487c510a9 0xfda3a7c3cf0889))) (q (q (w 0x2640f347738716 0x1e4e08584668f03 0x11543cfc22f0a1d 0x1f0e03186d28f7b) (w 0x24323e2c2810fd1 0xbe424d47c98502 0x1f2e1e483f885f3 0x10b23e8c0630d55)) (q (w 0x1f4e26c83530982 0x1f9a3f2c8790fe1 0x3c15247f589ae 0x2243ec481585de) (w 0x207e1e288949037 0x1dca3c7c4a90f1d 0x12a43884773877e 0x1c461e480ac8953)))) (q (q (q (w 0x1422410c4b310f9 0x1e3e410878f0f66 0x1afa144c34f0511 0xa642aa434f8426) (w 0xf1c3dc42998286 0x8bc10446bf89ae 0x74610881d08f67 0x208e13b827906a5)) (q (w 0x20a61ea83d10af5 0x226a288c5110fa1 0x46a3e8c123023e 0x46e091811f001a) (w 0x135c17d83010a55 0x1aaa091c101023f 0x13341f243018066 0x20921f2c6a30456))) (q (q (w 0x18c364452b86f2 0x233c00a482b8a7a 0x1a3411882810132 0x1b3436488d10806) (w 0x56423e85370a7a 0x14fc362882b0bf6 0x3400380110b9e 0x566043886a802b)) (q (w 0x21c2ba82070d45 0x81e08e812100ee 0x21c10384cd0d45 0x1a8c0f983e4840f) (w 0x1aac14887c487cb 0x100421884eb06be 0x1c00885cf0822 0xd7c2754291801a))))))) (q (q (q (q (q (q (w 0x1b4208dc4d10236 0x1e7421580b503a6 0x1a942e585c30ada 0x77c35144038d76) (w 0x180405a880300ee 0x20942a785dd0aca 0x77e140811d0242 0x174c313811110d5)) (q (w 0xdf41c382b7096e 0x100c159830d03be 0x28403a828d0526 0x1a941af84e10d56) (w 0x1444364844b0d76 0x1c00a86af0502 0x1412088c011001a 0x22c03e826b050e))) (q (q (w 0x7540e8820d041e 0x16142ab81c10fbe 0x189c09688030c0a 0x46c08884e90996) (w 0xa4435b84d10502 0x112c35d86a508fa 0x5435785110d92 0x3400380110b9e)) (q (w 0x7cc3ae862680fb 0x1c00885cf00fa 0xb6c1fb407d801a 0x21bc04881e08117) (w 0x13fc0af811d0242 0x2460088007099a 0x3403e85390e05 0x1b24088c0070022)))) (q (q (q (w 0x1c0a048c0910237 0x44003807d0066 0x10ec35a411d801a 0x44436484cd046e) (w 0x24400a86af08fa 0x44003807d0e06 0x21e44714091801a 0x1a34088c1c109ba)) (q (w 0x46c35f88d10476 0x244313811d0bf6 0x54357807d0e06 0x1ad40088007001a) (w 0x1c03e870308fa 0xd4a00ac00d0022 0x1c0a03ec4d306be 0x2142a540918a66))) (q (q (w 0x2b41ac411b80f6 0x9dc03e835f0792 0xc0c269801504f2 0x5415d82c70582) (w 0x4242de40918122 0xe6c1188224823b 0x2442f8847d0dd2 0x57e00a82bb058e)) (q (w 0x57c0efc53d0ba9 0x138c1ac415f87c2 0xf6423d80ad033e 0x58412585250546) (w 0x57c26b81f3039a 0x9dc13d847d098e 0x135c00a82c104f2 0x77a0afc0910be2))))) (q (q (q (q (w 0x2442f8815f09e6 0x57c26481de82bf 0x5861e3807c82bf 0x9dc0b0815f0f15) (w 0xaec16382c104f2 0x57e04885f1002a 0xb041e3853f0f15 0x17c400a82bb058e)) (q (w 0x5860af87030122 0x14e42ea88d10159 0x57c381816106ba 0x9dc04885f109ae) (w 0x992048c01504f2 0x57e293826902f2 0x7c4267880b115d 0x57c11d824f0a3e))) (q (q (w 0x28415d82c104ee 0x1ab42d388e282bf 0x5dc2638077037e 0x173c3ae86270996) (w 0x1a34050827904f6 0x8ec0fe84cf0e02 0x14f43c5815f0caa 0x14bc2f885390c76)) (q (w 0x24445c80630baa 0x5416382bb0582 0x5863ae85ce82bf 0x18ec0af81f30c4e) (w 0x22e403185d50a72 0xaec16382c10122 0x21c36e415f802a 0x1a3404d839f02ef)))) (q (q (q (w 0x14bc2f8815f079e 0x18c2ea853d0f16 0xaec16080911172 0xd020bcc015058e) (w 0x3dc03b86290092 0xcfc2f5856d082a 0x26c1cf81790c4e 0x17c40af83cf0d1a)) (q (w 0x175429e878b0a5e 0xb0404888b900c6 0x12600a82c70576 0x1240f981770c4d) (w 0xe7c1e7868d0136 0x18ec29785f102be 0x175429e878b0a72 0xb0404888b900c6))) (q (q (w 0x12600a82c70576 0x1054048c34910d5 0x5de09d829e82bf 0xa34184804b1071) (w 0x5e61e280708097 0x6720cfc3bf00e1 0x1e428941cd8982 0xbb4004804883bf)) (q (w 0x896109850083e3 0x53a13cc42f0939 0x1b2c3c242918696 0x4fc3ff429f8f52) (w 0x9860e082608547 0x17e03282f500bd 0x1960a18559016d 0x2ae05480ab0be1)))))) (q (q (q (q (q (w 0x219a0a1c2fd06a5 0x36a15dc4d9053a 0xefc06442c186de 0xb1e26487368193) (w 0x15ea176c8270df1 0xdb417882f585b6 0xc0e35086d685fb 0x15ea186c52f0dc9)) (q (w 0x15ea1a5c31f0632 0xd661e283bf0b6a 0x11d41b6c38f0af5 0x3d446986d9104e) (w 0x4241b983790132 0x80446886890dae 0xdac41484f3049e 0x1a8c0fe822f0f86))) (q (q (w 0xfea07ac7ab0dc6 0x1b541af857905e6 0xdac414837301ea 0x7f4127822f0402) (w 0x1f0c27987ab0d46 0x58c2b140f58dc6 0x209c08280990166 0x75c11881810db2)) (q (w 0x177c23186d70d46 0xdac4638689099e 0x1f0c07a880f1052 0x3d632380b38dc6) (w 0x58e37183390f85 0xe0c100c6ed0dad 0x19b4413810d0eca 0x10242cd814c845f)))) (q (q (q (w 0x11241ff81a90272 0x125c0ce849d084e 0xe5c1b6436f885e 0x1a8c236846f017e) (w 0x170c2ad836e817f 0xde43f4854f0516 0xffc1ab850d0892 0x2fc36b8807033a)) (q (w 0x8bc06e8181085e 0x2fe07a87ab0dc6 0x194a0cec54f0b85 0x151c48b83050c7e) (w 0x15843e44357900e 0x6742ff837b06fe 0x3cc23183570b86 0x4a423e86cf111a))) (q (q (w 0x3ce36b880702de 0x1f242a3830705a5 0x17fc40e814d118a 0x182430685850f3a) (w 0x138c09f80f30c1e 0x3d405f86d90d9e 0x1a22079c6d7100e 0xe8c1f682150762)) (q (w 0x142c28784f706f2 0x17fc2fb87c90892 0xc4448b85c30b8e 0x3cc1f48653021e) (w 0x1b943d586a30302 0x1b6411780dd0166 0x201c37180f5017e 0x114c3c740f38dae))))) (q (q (q (q (w 0xd541eb857b072e 0xcac20b410f8fde 0x1f840d7419d8802 0x46c08785950126) (w 0x53443586890312 0x16143ce87d50a0e 0x170c2e085a90ada 0x4a423e86cf0b96)) (q (w 0x67414a828b02de 0x3c4344410f827e 0x115420482090c0a 0x15ea078c6a30892) (w 0x10e424d84bd0286 0x6ec13380f10a16 0x151c48b83050ca6 0x201c0ce828b021e))) (q (q (w 0x3cc0c08465027e 0x1b6436b840101ea 0x134c11780dd017e 0x1eac37181630da6) (w 0x15ea059c0b30dca 0xbb205fc317063a 0x24a206ec379072a 0x1902078c12f010a)) (q (w 0xe542bc866d103e 0x1a24083865281e7 0xfdc1fe83c90696 0x1a22079c77301e6) (w 0xff41e4830511da 0x201c07980dd07ee 0x1b5403186d306be 0xd2a059c6e30166)))) (q (q (q (w 0x3761fb83fd077e 0x207c079c3930af5 0xd2a06ec0dd071a 0x145c1fb40f589f2) (w 0xfda087c8890dfe 0xe1c059411b86b2 0x41446a41438cda 0x32405f88850d12)) (q (w 0x45432940bf89a6 0x2dc082810b0d12 0x3ca05fc0bf0126 0x2224087811b077e) (w 0x15943ce820081e7 0x50c079866d017e 0xf1c18640bf81e6 0x1b7c059837907ee))) (q (q (w 0x194c189830281e7 0x3cc36f80dd021f 0x45618283fa81bb 0x1b7c08dc52f0165) (w 0x148407a83fa8287 0x1b5c413815e81eb 0x15ec1a583fd0726 0xf1c1e583c10da6)) (q (w 0x3d614f86e501ea 0xf3c34481070f0d 0xbd20b1c0a1073e 0x1f41fd83f705de) (w 0xf1c290877f09f2 0x1b7c07a810e82df 0x6061bc86a0821f 0x6041fe418987ee)))))))) (q (q (q (q (q (q (q (w 0x6060c483c10696 0x6263cb84ad08c1 0x67618981070e29 0xc1408a840d07f9) (w 0x19b40ce86530302 0x1c04344809b1032 0x1b7c33784ab099e 0x60636b82810312)) (q (w 0x3cc08a88270f49 0xf1c03e828b01ba 0x62425781810da6 0xc9a03ec6d70502) (w 0xfec1a2834b05b6 0x10c423a841b07ee 0x5bc1e38613017e 0x193206ec35f09a6))) (q (q (w 0x12bc03e84a900e2 0x134c0b783c701ba 0x20fc344407186be 0x1b7a03ec23b04a2) (w 0x3761af811b017e 0x1b4a05fc35f017d 0x37636c80dd0d96 0x2ca079c3a90f29)) (q (w 0x93c0cc41158a7a 0xcba08dc4ab099e 0x2cc36a8381100e 0x28419f85e50f3a) (w 0x3dc329416f8da6 0x5bc3a783690d12 0x9cc19f85eb0ada 0x28437086a30236)))) (q (q (q (w 0x28c2a1416f8da6 0x10ac3ba813d056e 0x15942b1802701e2 0x6a4329810701ee) (w 0x123422383b9076a 0x111411d824b0d12 0x2840b7839f0a4a 0x133c05986db0d9e)) (q (w 0x46c13986d70956 0x3c635186e10da6 0x9ac08dc48f1025 0x5be26780b30d46) (w 0x139a08ac1150dc1 0x5be37084cf02de 0x26c36f88070339 0x1a2404dc653091e))) (q (q (w 0x1b543a7836904d6 0x133c27386a302de 0xef404d416f8dc2 0x139c3a782690d12) (w 0x93c10e86e1099e 0x26e351816f04e6 0x139c059811b04d1 0x9cc12786e1099e)) (q (w 0x26c36a86a302de 0x9d204dc6d301e2 0x10c17280e70046 0xf042bd834b0726) (w 0x178c0de845d0a4a 0x133c05984ff0d46 0x22642e2848a8047 0x6d432988070626))))) (q (q (q (q (w 0x11f423184750046 0x6a405986d70896 0x133c253802384ce 0x12c04b815281e3) (w 0x43c03a808500f6 0x1b3c011880702be 0x1b5c36985150db6 0x11f407884e30166)) (q (w 0x1b8404d81150daa 0x1a2408387668047 0x225c1cf83cf0516 0x11dc40886530a4e) (w 0x28413380230362 0x8e08a86d50da6 0x138c07a81630ca5 0x148c29384bb083a))) (q (q (w 0x1a8c011827308ee 0x133c04d86d30a2a 0x8e08a86d50dc2 0x28c025c1c5050d) (w 0x158c097877511c6 0x41c07b8291004e 0x238a04bc0a1035a 0x249a078c1ef0096)) (q (w 0x3c4252812f022e 0x28e05088e30146 0x36c1538005031d 0x39c070838d0726) (w 0x28c0a3881681b7 0x17fc3ba81ef11c6 0x1dc05a85650ac6 0x25c329804101b6)))) (q (q (q (w 0x9440fe868902d2 0x8ec12c825d0496 0x13fc35186db0d9e 0x112c04d86d30142) (w 0x11f408a86d50dae 0x146a04bc6e10166 0x8e36980970046 0x62425d88a304f1)) (q (w 0x1b64230846b03c6 0x1b4c26786a30d96 0x25e01186df0dc2 0xf740c2837101c9) (w 0x237c24c82fd05e2 0x10bc12382790ace 0x1a8c235804f03c6 0x146c36a80b309fe))) (q (q (w 0x1b4c01186df012e 0xf6402e40238dc2 0x10bc417882880bb 0x1a8c235804f03c6) (w 0x152a027c0710daa 0x153448b82950032 0x71c0b58549082e 0x7b411c814d094a)) (q (w 0x1dd43ea85810b8e 0x158c2b4823d0482 0x26409f80b7004e 0x1b6423e86db0d9e) (w 0x1743448109009e 0x8c03886d50d46 0x1b5200cc6e1099e 0x1b7c01180710a7a)))))) (q (q (q (q (q (w 0x6637080b30032 0x1b8403886d5045e 0x8c20a86d28047 0x209c42b85e10ada) (w 0x6433686e10166 0x1b8429880b28033 0x91a011c0190dca 0x9e139822d08de)) (q (w 0x9ca027c2730cd9 0x1c610a82a90366 0x108c212803b1009 0x12944a882668077) (w 0x1b5c27f82d1004e 0x1e742ff88570cda 0xcfc2f585e50b52 0x14bc36f842f0d46))) (q (q (w 0x6437280dd0166 0x28401186d50dc2 0x25e236857a804f 0x38c01d8393071a) (w 0x92406282730986 0x2d43448077104e 0xcfc2f5856d01ee 0x374268842f0142)) (q (w 0x194c35183a30366 0x9c01186d50376 0x1b84059852f0dbe 0x1b52013c0190dca) (w 0x50c3708023017e 0xee37080190dca 0x1b8400c81430dc9 0xe3404b827c8137)))) (q (q (q (w 0xcec05a88270dfe 0xfe42b685c7055e 0x209418285e10bba 0x25e36b839f0d42) (w 0x57c03a82930ba5 0x1b3c04b8385056e 0xecc05984ff0db6 0x9c40386d7076e)) (q (w 0x26c217803b0da6 0x1b8400c86e501ba 0x105200cc0230daa 0xcc00c4023907a) (w 0x7d403e8268804f 0x137431c85a90dca 0xee00c86d909b6 0x161401d81a90f41))) (q (q (w 0x6436c84dd0c72 0x19b423280e88077 0x20a436a88070df6 0x1b4c3728019078e) (w 0x13c135407d804e 0x1a2404c8909020a 0x149c0ab825103ea 0x78c235807d0832)) (q (w 0x1a8c37284d70076 0x9c369801909b6 0xd1402a82a4804f 0x13e40a83548077) (w 0xbcc177877f0ed5 0x86014802080fb 0x6e0d880510035 0x1b92014c3c708d1))))) (q (q (q (q (w 0xf543fa40978a6a 0x135c20c409b88e2 0x2fe0dd83748147 0x36e1df83c50af5) (w 0x77a06ec4f90345 0x1af432940e38106 0x12602485f881cb 0x1fe2074c0150d81)) (q (w 0x11643cf40f18652 0x137449582ae81eb 0x1f44359828b0502 0x5600a86c108d6) (w 0x8ec00a885b0d6d 0x7f418082510d0e 0x3de06280fe802b 0x1e5a07fc48501d1))) (q (q (w 0xe4144410f8992 0x4560f988648073 0x47a08bc395126d 0xca40cf411b85fe) (w 0x1f61ea807c823f 0x48a06bc4c901ad 0x3a4129412387b6 0x19604e80648287)) (q (w 0x19aa0a3c0870dc5 0xc5c363416389f2 0x18c387416f863a 0x2dc04e85d28303) (w 0x84c1ad418f8172 0x6760fd81f88333 0x7b419f82eb02ed 0x1dd43b6885d0fd6)))) (q (q (q (w 0x137a0bbc0a10382 0x21405a419f83e6 0xf240458884837b 0xae402b806c8117) (w 0xfea036c4bd0966 0xb6c1fd41df80fa 0xd240ae41f987ee 0x806231827c83f7)) (q (w 0x1eac109c75d0e71 0x2214045804e842b 0x32434e804f8792 0x572064c0930132) (w 0x7b410ec5a70ad6 0x1b8c0e080c9045f 0x1c6c269835f022a 0x32609f84110d96))) (q (q (w 0x91e05987ab0bb5 0x3243a284d10426 0x59415a81d88193 0x15440ecc19f04d6) (w 0x57c03b80810d06 0x84c05981f30e72 0x3241af871b042a 0x31c1c683768193)) (q (w 0x926019875e842b 0x4b4419424b8192 0x1ebc43542538e72 0x1f043e6802d104a) (w 0x1ce409682530b3e 0x1c143a8880d074e 0xb6371824b0e56 0x91a129c42f1001))))))) (q (q (q (q (q (q (w 0x73c125833906c2 0x9243a284d1005a 0xadc3788542805b 0x17fc2f4877504be) (w 0x100409f85650ac6 0x144c0c9809e848f 0x1f540aa86f103de 0x27e200813f0eea)) (q (w 0x174c19883e30ef9 0x17642fe8285056e 0xe8412381bd013e 0xa6405083ab0752) (w 0x100409f8555052e 0x5242278590813f 0x18542a681290816 0x7bc2a1854b0326))) (q (q (w 0x16a42f4860b037a 0x7142b1857d0bfa 0x17ac2f285e7038e 0x27c19f85a50d62) (w 0x28414c87390802 0x92c39587050ea2 0x182016c02d027e 0x170c44c409f85c2)) (q (w 0xe8c32c871705b2 0x8a40b2826b088e 0x52626582810d56 0x5561b1875d0da6) (w 0x1d7436986ab06cd 0x1d74369871b03e6 0x654347419386c6 0x1be408581050cb2)))) (q (q (q (w 0x7cc0aa8673070e 0xd8c14086ab0326 0x7620aac75d0da6 0x64e11484cb03e6) (w 0x23dc02d8539035d 0x4f40a6814b02d6 0x15143b78597031e 0xabc17485d1056e)) (q (w 0x10ac40e81d311b6 0x16a42b685850f3a 0x137431c86310c6e 0x163438d81930e32) (w 0x1c4c37380010e1a 0x1ec04280770502 0x20433980870da6 0x193c06888b88297))) (q (q (w 0x5543ed84f5031f 0x1b4c11b83950296 0x63a0d7c71b0eba 0x1a3c19b861d06f2) (w 0x119c31881050f3a 0x8ac06b871909ba 0x1c340d786730502 0x5543ae86d30002)) (q (w 0x236a06bc71b0296 0x7cc0a440df81be 0x207431b84dd0e32 0xde41c3867301be) (w 0x1c3406b8281066e 0x5543ae86d30002 0x1a3c0f9821a81bf 0x1aac26e80990e32))))) (q (q (q (q (w 0x16ec04a85128293 0x103c3e4812f0536 0xac0a487170896 0x2d446d82af05d2) (w 0x15b42e386010c62 0x37c2f085dd0f3a 0x1b4c06b82810dce 0x174c2df402b8eba)) (q (w 0xae0a5802a81af 0x37e0c282e308bd 0x35a097c4db0031 0x22340a68881027a) (w 0xce436784810912 0x1e7431c85850f86 0xabc31787d50c62 0x207446d83090502))) (q (q (w 0x2cc37084dd0c6e 0x14e400c40b38dc6 0xa3447840198166 0x25c28a80268167) (w 0x25e09786e10daa 0x25c36f80190dad 0x52614586fc812f 0x19b20a5c3f9012d)) (q (w 0x119423180bf01ca 0x128c371851d08a6 0x91404c88e30a5a 0xe7c1e480db0d12) (w 0x16a42b686430296 0x25c26e86390c5e 0x36e09786e1004e 0x9c06d87c302a1)))) (q (q (q (w 0x151a06dc12f0dc2 0xc1426e8637103a 0x36e09786e101b6 0x2d2072c10503cd) (w 0x209c3ec414b813a 0x36c1bc8097072a 0x9c0a8812f0dc2 0x2422013c12f0dc2)) (q (w 0xb0c06e4097820e 0x9c00c86de81b7 0xbec01a40198dae 0xd6040867e804f) (w 0x220a06ec22b04c9 0x93400c412f8796 0x5563f284dc82a3 0x620c2c02b0e1d))) (q (q (w 0x5e4007418f8456 0x6d41334179823e 0xf4c36341af844e 0x71c02541d387ae) (w 0x71e016871a8097 0x36a0ecc22b07d5 0x3ac20341e787a2 0x3cc0f6833f0262)) (q (w 0x34c05087eb0422 0x15b42d483810382 0x17643b685e10aae 0x2ea075c087034e) (w 0x1c2205dc4b10956 0x26424840f387b2 0x8561e182148263 0x7ac0ce819102e1)))))) (q (q (q (q (q (w 0xcc3ac419183da 0x542f1820a833b 0xb7c22f420b82ce 0x91e019871c846f) (w 0x612012c0250031 0x18c386424980c6 0x9361af87728497 0xff213ac0c90e55)) (q (w 0x1c1c2b24279863e 0x1d74387427d8172 0xa1e3ae8676850b 0x1d8a144c63d0d39) (w 0x382148c5370a7a 0x14c42440e18582 0x1d7434942958372 0xa663ae873a852f))) (q (q (w 0x118423584bb0841 0x11b414e8426853f 0x18c075802c854f 0x7cc26587be8583) (w 0x94e268825285a7 0x57c03b81930c0d 0x5da16fc71d0e76 0x158c093838506fa)) (q (w 0xfc0ae82610046 0x21c0508063005a 0x1c743aa82c102ef 0x45416fc2df0032) (w 0xb7a171c2990032 0x1cb414c80190b26 0xe8419f42df85c6 0xb5e0f982d685c7)))) (q (q (q (w 0x7ba172c3791209 0x12e01f81eb0096 0xd02175c53105bd 0x162176c3690aee) (w 0x40418d8267036a 0xd4202cc27304a2 0x1561a283d100aa 0x186a080c1bd0095)) (q (w 0x3c0f842738142 0x222c40f81f18026 0xc1446d42f584f2 0xb4e169801885f7) (w 0x8e04083870045 0xbf623a83d50fcd 0x49416b807705b1 0x172c2e185850dea))) (q (q (w 0x594223865b1132 0xa0407481f30996 0x6411482530e4e 0xb7c176865a85af) (w 0xb642e1873f1132 0xa0407481f309fe 0x94c39382d70c3e 0x18ac34842d98032)) (q (w 0x9f408280dd04d6 0x19d416c82750456 0x7cc14082d70c3e 0x1c7c00c825301d2) (w 0xad435c81da81bb 0x9ac0b280770476 0x19dc1148193033e 0x45438780a10046))))) (q (q (q (q (w 0xb7a0b2c1f30996 0xc4c297864b05da 0xd433d81530d42 0xa3414981930a8a) (w 0x1d403b808500f6 0x594140803f02be 0x94c074836704ea 0x8c00c80dd03e6)) (q (w 0x94c074836704ea 0x4540c2801903e6 0x406ec01901ba 0xf8416985b70032) (w 0x1dc405940dd81ba 0x62059c3a7051a 0xdac0f841198232 0x374031828482cb))) (q (q (w 0x67e08488088327 0x76e1c7839703e1 0x2e42b2879d0ff5 0xd72115c087021a) (w 0x7340e987fd057e 0x1b1c41b82a708da 0x19dc34984650fde 0x10bc0c9835f09a2)) (q (w 0x374115819f0eba 0x74e3ae871e839b 0x64c1af80dd039a 0x8ae3ae8734839b) (w 0x73406e82538a6e 0x64c1af80dd03a6 0xa9e1af81d2839b 0x37215ac0dd0326)))) (q (q (q (w 0x234434942d38eba 0x19dc08688d305af 0x75c1b586c7071e 0xad4169862d06f2) (w 0x3fc26480dd010e 0x73416f82fd0822 0x1f720e6c4d10326 0x94c16f42b58ea6)) (q (w 0xb4e0e6810f01ba 0xbf402a81d702c9 0xb4c2f984f300ab 0x43c07484d10326) (w 0x1541424165839a 0x18c26885f309e6 0x73408780e901ba 0xde441e80b480ab))) (q (q (w 0xd543288093050b 0xaec14e83c5097a 0xb4e3b9808703e2 0x87604c821d00e5) (w 0x22c16cc75d0d26 0x3740c981d305a6 0x5940e6810f0992 0xad202ac05505be)) (q (w 0x15ac05c40838106 0x1fc0e081990b3e 0x1bea086c10d01ba 0x43602a810d0a52) (w 0x154086822504e9 0x84a086c0dd0382 0x234a087c0dd00aa 0x5961c080870212))))))))) (q (q (q (q (q (q (q (q (w 0x5742b2879d034d 0xbac0874193810e 0xd741508058834f 0xf6425e852704aa) (w 0x1a4c04980f304a2 0x37426881650326 0x43c33b841101fe 0x43406e875d034e)) (q (w 0xd5417786c680b3 0x1a4c1e4808b110a 0x193a0b2c0930132 0x1cc16f4193850a) (w 0x22c1fb8693078e 0x1dd40c986c70726 0x1d740b2815d0ac6 0xd7c44580dd010e))) (q (q (w 0x16406e81d3050e 0x30202cc185021a 0x44c19f806901da 0x1d2c2b882610256) (w 0x1db401f85890a9a 0x1dd40f6813b0fd6 0x70a034c1c10142 0x1f040e88069041e)) (q (w 0x1a60e085650ac6 0x1fe03f87530331 0x28403f806902b9 0x37402c87310382) (w 0x9d2034c0dd0eba 0x1fe02a80690522 0x9fc2e185ff081d 0x15142e882b1089a)))) (q (q (q (w 0x1dd43b680a705c6 0x29e059830f007e 0x6a410688df0511 0x15f42cc886d0592) (w 0x1e403f80a70ac6 0x1ce415a8083025a 0x70403482750ea2 0x164050805501ba)) (q (w 0x1e6298810e80d3 0x10f4043825b0b99 0x16406e80a10382 0x3740bb805880ff) (w 0x1e408784f100fe 0x10bc115407985be 0x37203fc06901ba 0x20e02c810f01d6))) (q (q (w 0xbc419280df005d 0x1274417849907e2 0x9bc0cd880b03c6 0x169c3f983430516) (w 0x24e411d839f0fd6 0x62423584bb053e 0x28402a80dd08c2 0x164208807901fe)) (q (w 0x1d240bb402f80fe 0x1a402c8083005e 0xf24387402f81ba 0x134c43440558d26) (w 0x1a61c9827880b3 0x6203cc45b0a1d 0x7cc00c407f8452 0x29e04087328107))))) (q (q (q (q (w 0xbc26783c101b5 0xf6405480c28167 0x8a40fa40a984a2 0x25a060c26704d2) (w 0x1bbc13240978132 0xccc2e440c384d2 0x1e7431c8557094a 0x19c206ec0870c62)) (q (w 0x65c29140df878a 0xf6407c40eb88e6 0xb0c1e8803a81db 0x3e60e580188077) (w 0x6207fc2330031 0x89c00c410d8266 0x44e0f08018821f 0x62047c08f0031))) (q (q (w 0x133400c408d811a 0x4ee0e480188267 0x4da0b2c2210031 0x1eec00c4137839e) (w 0x64e11180188313 0x620cbc2350031 0x244c00c419b89da 0x60008018834f)) (q (w 0x620cac1950031 0x110c00c41c38882 0x33e06780188393 0x62022c0450031) (w 0x1aa400c41cb8f62 0x7460e78586839b 0x620f0c1cf104d 0x163400c41f386ce)))) (q (q (q (w 0x86e10d801883eb 0x51a08ac1150031 0x76400c4147839e 0x6be0d78018839f) (w 0x620ecc2ed0031 0x3e408940199002 0x824102806102fa 0xf3402980fb04ba)) (q (w 0x3e60b4804a80c3 0x7040f6824300dd 0x4ac09387f1047e 0x34432781f080df) (w 0x3c004862281a3 0x4ec0b28112824f 0x6e00d81508257 0x1b143af81d70a1d))) (q (q (w 0x5f603b80b482cb 0x7b61e0838d126d 0x81631c83a50c5d 0x1482110c7b50591) (w 0x88e26b84f907a2 0x77a016c0630059 0x4fc10241df878e 0x8ec2d181e4840b)) (q (w 0x79631782050faa 0x56c11680e101cd 0x85c2d8861481c3 0x1ecc154420588a2) (w 0x14b439640c38186 0x14ec3b142178e56 0x27a10bc2170a6a 0x54400d81b100a2)))))) (q (q (q (q (q (w 0x14639283fa8037 0x27e07f810d0225 0xd7c02c811f0549 0x1b440a405989a6) (w 0x1b625e835307ea 0x16601782c300b1 0x1e0207fc0770225 0x1ed43d3410d820a)) (q (w 0x16a40c8411f89ba 0x1e0432b8639020a 0x70404c84dd023e 0x24c0fd83308323) (w 0xfdc177837906aa 0x21c1af83c5110a 0x1be03788328363 0x26c349821d0531))) (q (q (w 0xd7c27284310362 0x10440c0873709a6 0xbc3974181858e 0x6063ae81810e6e) (w 0x6c604384050d25 0x566318879d02b1 0xde42f685330e69 0x1e740ac873b0662)) (q (w 0xf1404384dd0c62 0x60412481b111a2 0xc640d583f882b3 0x25c3c0865d020a) (w 0x21c1e281590322 0x60427f83e10492 0x30e20f80c282b3 0x45c0c0c3bf0c75)))) (q (q (q (w 0x41c340866308ca 0x9240ac8809020a 0xf1c0fe88c8822f 0x45c061869a8357) (w 0x1e6c3de81ab0ec2 0x30e12486c502b2 0x1b1a08bc75d02dd 0x80c0ac816f8eba)) (q (w 0x30c1af824d022e 0x78406940c38492 0x114c232850f041a 0x137431c85570722) (w 0x37420441178186 0x18c42ff86930502 0x64410c873081bb 0x13fc287844901ba))) (q (q (w 0x83404386310bfe 0x137431c85570ed2 0x64409340dd8186 0x13fc06e838b01de) (w 0x37604380c302b2 0xde41c58437066d 0x64620f826a81df 0x3bc28783f90926)) (q (w 0x21c10680dd0792 0x155c26d81590ed2 0x1374318879d0c72 0x30e08b82490186) (w 0x1324269843109c9 0x3be1af80dd805e 0x75c08bc17b0321 0x13fc01481ab02ca))))) (q (q (q (q (w 0x5643cd80c301d2 0xa410e87608053 0xa606180ef0d36 0xd7c126808b03e1) (w 0xa40ac80c307ce 0x22e03b886a8053 0xe2c287811700f1 0x136c061815903e2)) (q (w 0x18e42ab8769041a 0xfe203cc02909ba 0xb7439d807300aa 0xe4407a850f0356) (w 0xce406180e900f2 0x155c3b4820d0b52 0x1ce01484dd0c72 0x1e61c886970a1d))) (q (q (w 0x70404387dd00e5 0xa426e86390aae 0x1ac1a640298492 0x1b2030c3cd00c2) (w 0x12f425983c50576 0x1cdc140827c80d7 0x181c299803480e7 0xa40c780d0806b)) (q (w 0x208c38888208187 0x2400982cb04ee 0x1ac061845302f2 0x72c28784b3097a) (w 0x1ae3b98029031e 0x16bc09380810219 0xa408a83c50f36 0x1ac1c883950ee6)))) (q (q (q (w 0xb2c05682628187 0x2b600780090026 0x2b2068c4330939 0xe443b980c31112) (w 0x2043c940ad80d6 0x1e6c2d7865f0187 0x2b444288890646 0xe543b98029022a)) (q (w 0x19da056c06b0722 0x15b405a808111b6 0x137431b881d0c72 0x4fc3e9874281df) (w 0x42c0d683990272 0x3bc34087590cc6 0xbcc17783550126 0xa408a8885060a))) (q (q (w 0x7c440f83c5072a 0x1ac1c88773015a 0x1a6c21480ca81df 0x20432540f58d02) (w 0x15b448480b50cd2 0x24c07a84dd0c72 0x4541fd82ef06aa 0xf141ca83790052)) (q (w 0x1dcc05681f1103e 0x1ae077806b0722 0x20603b81f50851 0x18ec17788e906b9) (w 0xfe425984bd011e 0x6240fa81cd00f2 0x1a6c34083c9072a 0x20403981070216))))))) (q (q (q (q (q (q (w 0x4543318115031e 0x68438540798052 0xf241e282570c76 0x13dc12e864507f2) (w 0x72c287838909ea 0x1b14099818f0336 0x24c03040ad822a 0x15b434d80b500a6)) (q (w 0xcdc34085e1020a 0xe2c1f783f30f36 0x1cc0568379072a 0x1cdc0f980810502) (w 0x4cc0c786c500f2 0x14e0358029022a 0xde441289210661 0x1374318879d072a))) (q (q (w 0x230c0d3406180a6 0x1b1c0048281026a 0x72c27a87bd08a6 0x152035c18f0a1e) (w 0xa0405a83f90132 0x18e42b680631266 0x1e7403581f105ba 0x18428781cb09ea)) (q (w 0x13743188029031e 0x7d401a405580a6 0x66c035805500ee 0x18c43ce802900c2) (w 0x116a01ac05309ba 0x5fc1e282b90bda 0x63c2878077034e 0x15601a802900c2)))) (q (q (q (w 0xfe417785ab0169 0x1840e584bd0966 0x137431c856d0052 0x15401a83c500a6) (w 0xb2014c063030a 0x14b430840358a62 0x15629685f080a7 0x4cc0c7856f0335)) (q (w 0x1e741c3805280c3 0x1d82029c4dd0c62 0x14bc3a3406b8066 0x1e6297868480e7) (w 0x10b2040c2db0935 0x93c25d835d057e 0xa7448d89390efe 0x2b626a846b07aa))) (q (q (w 0x126c19080970cb5 0x94422b869101df 0x78c26a891b0832 0x2b43c5802f0e52) (w 0x3d6357846b0446 0x242408280c10ce9 0x78c01787290132 0x3d41ec86910d5e)) (q (w 0x5422b80ee8183 0x3d41ec86910182 0x11ac11180ad0f16 0x1abc0f1802f0e52) (w 0x2b4019870c815b 0xb12060c02f0e52 0x5c402681d5094a 0xf5c1e9878a809b))))) (q (q (q (q (w 0x10fc229878a81df 0x1ee43d183d10f9e 0x87c25884b90e5a 0x6dc0c340f58242) (w 0x19640198662822f 0x4b4043811e824f 0xa4312411f8002 0x1b143ae83e482b3)) (q (w 0xa431285cf0a6a 0x81c3c041658baa 0x1a3401486250212 0x1820b8c5fb11a2) (w 0x132407882cb0eba 0x48413d81710d8a 0x135c024809b0b9e 0x594366802d0bf6))) (q (q (w 0xb2024c0110baa 0xf2407740f190ae 0x48626b81e681df 0xea0b2c4d505f9) (w 0x93c2fa403b89ae 0x5e6017858282e3 0x35a076c4d701d9 0x1fc00d40d784e2)) (q (w 0x5d60ba82048037 0x1b2011c0230059 0x9b42f7406d8966 0x18c000417b8502) (w 0x17540ac81610baa 0x3fe09280fe82b3 0x25c16781c50a91 0x5fe26e86390b52)))) (q (q (q (w 0x185a0c3c2090175 0x626381802f0d96 0x17ec00081150c49 0x6260b087030312) (w 0xc141fc8379065d 0x18c43ce828111b6 0x64626e8637103a 0x1520cdc1890b9e)) (q (w 0x6240ac819b078e 0xce40b0800080ab 0x62202ac0550c4a 0x15602a85fb0066) (w 0xaca0acc58b03dd 0xcb444f41898a52 0x21120cdc73909ba 0x68649c846b0976))) (q (q (w 0x12fc255808f013d 0x6061e28180813f 0x1a7206fc35f01bd 0xf2407e41ab8f96) (w 0x6c6019818481fb 0x1c820e6c1db0c69 0x75638f802f0f06 0x1c9c39680ad0e41)) (q (w 0x2240e68674815b 0x59438f886b00ee 0x18c43ce86af03ae 0x392044c24b09ba) (w 0x2640ed86750c3e 0x13cc0b280890396 0x14cc39688d10d22 0x1c9c29c872b0496)))))) (q (q (q (q (q (w 0x118c04c87d68113 0x1843c583d50fce 0x92c468869109ae 0x39416a871e81cb) (w 0x224390824b0242 0x14e439585330e5a 0x13432b40898e4e 0x8411e824101c6)) (q (w 0x2640e08789066a 0x155c2b685a90802 0x1f5431885ff0c72 0x13f2010c4dd0c5e) (w 0x72401280e501ea 0x1c7c1d780210266 0x150434881710c92 0x13cc46884d7015a))) (q (q (w 0x1c8c37585150182 0x13fc044847d0d5e 0x3fc1ef40218496 0x6fc252871f10d6) (w 0x16a43ce85ff03d6 0x26426e86390c62 0x960c78133048a 0x1c7a026c2ef05f1)) (q (w 0x143c33a83790dda 0x2b60c7845308ca 0xd4c3c583a30099 0x12cc25e84f509ee) (w 0x69a026c6af0a16 0x103c1bc81250116 0x112438f82810a9e 0x17fc05680ef009a)))) (q (q (q (w 0xd9426e86310f3a 0x4cc0c780250d22 0x1c7a012c24b09b6 0x155c04381c10fba) (w 0x1cb401284dd0c72 0x5a010c0890042 0x187c3c0401789ae 0x3b433a8691020a)) (q (w 0x96357810f00fe 0x8b407681310d21 0x155c012834f0cea 0x1cac35784dd0c72) (w 0x172012c0c10e42 0x5b4133404d89ae 0x1f5c0f784630476 0x4fc26e86390b52))) (q (q (w 0x79425e855c80bb 0x1a441ec82510a4a 0x137402e80930132 0x135c06087210d5e) (w 0x5643584025804a 0x18bc09f87d70b52 0x1c8405084dd0c72 0x85c012870d0182)) (q (w 0x3aa010c0890042 0x121c284819305b6 0x9609984f308a6 0x126003800d0091) (w 0x88202ec3650075 0x19e448184dd02ea 0x540b384ef03ee 0x12409b812d022e))))) (q (q (q (q (w 0xb3427981710cee 0x143c170806108ca 0x1841bc881b08a6 0x12400b84530a1e) (w 0x24e402e406189ae 0x154030801307a2 0x17604d84f309b6 0x1a5408480870f01)) (q (w 0x4fc167869280c3 0x16a42c280610316 0xf640e084dd0c72 0x155c04387dc80c3) (w 0x137409f86390e5e 0x184464823b02aa 0x8403181850382 0x241e880a280c3))) (q (q (w 0x135c0308197004a 0x61402e80490136 0x8429f853b00c6 0x78c040850e80c3) (w 0x24040c453002e 0x174030846b0446 0x18c0c2809b0a7e 0x176010853b0092)) (q (w 0x11ac1118081001d 0x4dc08b40618136 0x1eb406a82e10416 0x114c01284650a1e) (w 0x13cc0b888d1057a 0x212a00bc01709ae 0x131414587910afe 0x1e743ea81eb0126)))) (q (q (q (w 0x18e4318862f0b52 0x1cba012c1c109ba 0xde41c780250fc6 0x118c11d81c90f7a) (w 0xf4411188c90146 0x2c04d8017001e 0x61402e80610006 0x8429d804900c6)) (q (w 0x1d1409f819a8007 0x200bc46308d6 0x242c0848781028e 0x71c01680170a4e) (w 0x2643bd8000802f 0x8ec128869d0212 0x14ec29a802d002e 0x1b0a001c0210006))) (q (q (w 0xc10b8063023e 0x14fc11540038042 0x18c00080210006 0xe00180210dee) (w 0x18e42d4813f0b41 0xa00bc62f0faa 0x1edc34e40218052 0x1d143eb80930132)) (q (w 0x522012c0030042 0x1263eb81e50126 0x9429c874109ba 0x104c1e38463034a) (w 0x1a7202ec0030042 0x1a62030c74510b6 0x18429c874110b6 0x174293823b04a2)))))))) (q (q (q (q (q (q (w 0x8420981b1078e 0xf1c0d184bd0006 0x104c0d884d70006 0x140c198405d8042) (w 0x46a030c08701a6 0x1254012823b0126 0x4fc19e8483002e 0x104c3ad874509ba)) (q (w 0x1a62012c1b10042 0x5ac0a8817f11be 0x6a40a0823900c2 0x16142ab879d0faa) (w 0x18c4317833d0b52 0x1d0426e813f0c72 0x3a401285390e92 0xc010841308f2))) (q (q (w 0x2640ae402580ba 0x1a9c2b6869d00bb 0x107c07484dd0c72 0x136c01084130362) (w 0x15b402e869880c3 0x14e426e86390d4e 0x3a426d841f00c2 0x17601084130362)) (q (w 0x6bc33283130311 0x149c27d847702ce 0x1d6c20980e90a4a 0x26408040618042) (w 0x9440b4869d00c7 0x2074030823b002a 0x18e431b85a90ada 0x135c1e3875109ba)))) (q (q (q (w 0xc01084130362 0x27c066805480c3 0x25c33f86990152 0x59c0d786610186) (w 0x149c25e84fb08ee 0xc1e380e90a4a 0x206010841309ae 0x9440b480630d31)) (q (w 0x15b4040823b002a 0x1d2426e86390b52 0x9402e80610a72 0x9601084130362) (w 0x24f429284f902dd 0x1a5202ec4d7078e 0x94437981eb0132 0x18e42d4805d0476))) (q (q (w 0xc01281c109ba 0x149425e804880bb 0xf1c293846309ae 0xd3c33c40498006) (w 0x8ec02440618e8a 0x155c37f80610de6 0x17426e86390b52 0x940108003078e)) (q (w 0x12426e405d8362 0x24f429284f90abe 0x18600184d7078e 0x20618b847101a1) (w 0x118c049877f0df9 0x79400b81ef0516 0x18e42d483c7027e 0x1cf40318694802f))))) (q (q (q (q (w 0x18e42d4856d002e 0x54128816909ba 0xc01280610476 0xe8c0a8826680c3) (w 0x149402484fb0d6e 0x135c1e38025119a 0x19e2024c00309ba 0x5c34a8619021a)) (q (w 0x1374024823b04a2 0xc1e380610dfe 0x5e0d8805d004a 0x4c007800900a9) (w 0x246c1e381b08013 0x3e0018025002e 0x68421680370df9 0x12ec235877f09aa))) (q (q (w 0x126a009c3c71272 0xa74004831d08ae 0x6dc0d880138026 0x58c0078015049e) (w 0x9400b846b0006 0x1c0068160801f 0x14b40e340158022 0x84a00bc021048e)) (q (w 0x7fc17b40378042 0x1c434f80970222 0x18e42ab81990d0a 0x136c20f84dd0382) (w 0x54007802508fa 0x12a00ac0370a5a 0x12941ef825f0252 0x1d4404c824511c6)))) (q (q (q (w 0x17fc31c85a90e72 0x843b184dd0c62 0xb940d54037801e 0x18c439c88db060a) (w 0xc26e8637103a 0xdc01081c70042 0x1294168873a8043 0x1cea01bc23b11c6)) (q (w 0xdc34f83c90322 0x17fc3ce86390b52 0x8429684dd0c62 0x99c123800f0006) (w 0x84296868500fe 0x8201bc00f002a 0xde01b800f00a6 0x23c00b80ab01f9))) (q (q (w 0xe8c06285ad0256 0x53c09281b302a2 0x137431c85850352 0x7fc04b869f0412) (w 0x6dc00a800308fa 0x14b43668025006e 0x1a12001c00f0042 0xdc0ff80030186)) (q (w 0x84296802508fa 0x19341a94003801e 0x149429384bd00ae 0x3e12883d909ae) (w 0x44003800d00a9 0x36084869c800f 0x22008c0990239 0x77c0044015863a)))))) (q (q (q (q (q (w 0x1c051401783f2 0x11ac0b180128043 0x1c1e380a302ae 0x1bfc04080088027) (w 0x362012c1b903da 0xe415281030016 0x16400a4037804e 0x1f40368178802b)) (q (w 0xe605983c707ea 0x12618c831f0011 0xe61af802f0071 0xe41fa86710029) (w 0x74a00ac35f078e 0xa1a01cc2130702 0x82418540538706 0xb6402bc0070f7a))) (q (q (w 0x14c0e9405d8992 0x94c01c837900ba 0x1c841a3871e8073 0x19da01cc039005e) (w 0x19e2029c73b0f8e 0x14c3c187470f8e 0xbc1bc8383010e 0x1e0c39c40538992)) (q (w 0xbc28c80870702 0x75201cc03900a6 0x1ca201cc039010e 0x15a029c03902e6) (w 0x1c3de8231030e 0x15c0cf869a80af 0xe0c340837900a6 0x42029c0390e52)))) (q (q (q (w 0xb1c34d80670aca 0x14c3b087c711a2 0xde41c180870d02 0x163a008c0390e52) (w 0x11fc3bc820f0482 0x14e04c82b70556 0x14c155821108fd 0x632029c099056e)) (q (w 0x4601c87290022 0x12cc07d802706b9 0x9e1948215018e 0x194058828f00a5) (w 0xe60e081070132 0x541c380790cfd 0xf9c1bc80290192 0x14bc34f40538022))) (q (q (w 0xe433040578d32 0xfc29787410e92 0x199a02ec08706fa 0x1743a387550072) (w 0xfc1be808700ae 0xf240048305059a 0xbd432783fd1116 0xa4064805307ee)) (q (w 0xf9c00a835f005e 0x2200ac01106f2 0xde406f80590b6a 0x441f3801506be) (w 0x5604981448023 0x7f201cc4d70f31 0x1c1044053800e 0x17600385e280af))))) (q (q (q (w 0xe8a030c0070779 0x1c0e14063800e 0x19e00381ce80cb 0x2ea036c00700e1) (w 0x1c0764071800e 0x1f6003819480f3 0x86a040c00703b1 0x1c00d4089800e)) (q (w 0x1e003804c8037 0xa9a026c7ed066d 0x4fc037408b84a6 0xa62037c5570b52) (w 0xb5a045c3e70116 0x1d7441e80b90212 0x14f43a24097810e 0x20f405c409b8e82))) (q (q (w 0x149c091847a813f 0x28e1ec825104aa 0x24c051853d0019 0x21c0e0813f028a) (w 0xbc04d809f001b 0x5405140a9810e 0x2a434c81c1027e 0x21c04d809f0212)) (w 0x18200ac097005e 0xe601c88df09f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6510264372),(1,121),(3,1148550410560331933),(4,14631420108),(6,42374254127145053693974972967244177441),(7,1148544363313946783),(8,118205553811509),(9,9408924972110761877680),(10,77078208559963431823441973),(11,9408852909568451870935),(12,136905708339252),(13,8154397733216635199540),(14,990895282651873413),(15,6936718951975306297477),(16,1148550411030552748),(17,712733),(18,5172628540036928654210186773504145),(19,569520428339969024598281003158),(20,2072801),(21,14362124374),(22,1015895),(23,2040039),(25,991319),(26,8523620439),(27,38219808113555790971913341921861558428),(28,1148536115097231505),(29,1148544363515281623),(31,67),(34,990878240020267060),(35,5030582337589516297595148469174392),(36,123709689569425),(37,11437458741348236705796),(38,50582904143892),(39,69521536644577827296108694),(40,77078171598921847199596664),(41,17114325164),(42,9798992004),(43,12819202207),(44,136904298946775),(46,140204578291884),(47,932341889620869256),(49,16174760113),(50,140203907285044),(51,139104395657268),(52,1013428677172764817),(53,139654620758103),(54,132503500480669),(55,15975452383266176778293),(56,9039990068094098989213),(57,1144040757578834022),(58,5839044676),(60,1148550410560438431),(62,101165741252660),(63,12684861492),(64,140200081760308),(65,16711622708),(68,132503500480564),(69,9372026972666462142517),(70,86321663205428),(71,86321663090740),(72,18858418196),(81,9408920467960707145878),(82,69824827244575),(83,50579481214993),(94,132503903371409),(95,1085498367919530129),(101,50579615490068),(102,74357461301979076927676551),(103,1121499673254854708),(107,3763523143490420776966),(109,9408947495057036656859),(110,1139547611030290647),(112,6383285104566225485964),(120,22817726493),(121,1148555360644817055),(123,8191210155471250104462),(124,11437760506713734299652),(137,9002857882567748780084),(138,136904298913844),(140,140204444549172),(147,136353804320784),(149,9002853371271070253108),(151,1148550411231887567),(154,11544076420),(157,12550823988),(160,1612459097813557295),(161,9408920463559774953622),(162,27490341011476),(165,18790645767),(169,14610384314611744227394),(175,6778707988),(187,58280559435829),(189,56631627538454),(190,18791702550),(192,9150598493086072537208),(193,6913040471),(194,1753174),(206,136355548889175),(215,104465215660084),(222,18790662149),(232,123151745196053),(233,15033172021),(238,18790662163),(256,9298244508217119441007),(266,9224385467181551575197),(277,16107044917),(279,29140413890582),(283,138554371711148),(284,19865067556),(313,14362591255),(314,138555176222816),(321,69821538762783),(328,139654889087073),(330,72845455409656312242610321),(331,10603634718),(333,12027736550504854511622),(337,170431214952470),(342,27716730967),(352,6510272565),(360,1603468392710053986),(367,17047691390),(381,22013419621),(470,227055661408287),(499,16643981365),(500,132503769120913),(532,136349911810069),(592,14462706768234515324934),(602,33853833920188962826395664),(649,1769950938648330244),(659,140203706269886),(661,22818824293),(674,1787965337157812228),(679,27985150020),(681,139650795937950),(694,3547417),(697,74961702841846459052318840),(706,3547433),(718,1148550408748392593),(724,3547447),(729,74962293160181413769896056),(732,3252551),(739,3481929),(767,3416421),(780,126454307012629),(783,123155772080149),(793,9150598491985956544632),(830,140203907473567),(837,6174670916),(848,6778749008),(869,843863),(878,51682885156884),(886,186923755470877),(892,50582098542612),(893,6510116893),(895,1085491220154261661),(906,43985028775958),(939,1116971880478416927),(942,827445),(954,3383607),(955,13134644792563942072388),(966,9076843046383383339107),(970,423388948346355732),(974,3416405),(996,195720318345317),(998,3514709),(1002,3383655),(1019,20871610436),(1038,3514697),(1048,8191210155471250104470),(1067,22818037789),(1073,8117414164280441471121),(1077,22817841172),(1094,196819964190821),(1100,180327490813969),(1140,9150553421901131186296),(1171,162734499299333),(1179,1085491220154384529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x24c04c80a30d21 0x1c840e0813f028a 0x540e94061805e 0xf9c008835f0116) (w 0x22e06e8290802b 0x36084800d0d29 0x1d1434e80990545 0x2e42b1853d0eea)) (q (w 0x22c0078087001a 0x3611580dd005e 0xf9a007c02f001d 0xcc2006c015001a) (w 0x744037c06f0bc2 0x1bac39187210e5a 0x5406e408b805e 0x13c34f409787ce))) (q (q (w 0x4fc0a280930132 0x1cc29780870382 0x9d41158059005e 0x54008808b012e) (w 0x182027c3e7001a 0x13c00683e703a2 0xec1e38016801b 0x54027800d005e)) (q (w 0x1cc4037400d87ce 0x1d743974015807e 0x21c00a4017805e 0x4400b875d0e76) (w 0xdc1ae401187ce 0x9440ad84bd09f2 0xf6433e800f01e6 0x134c017800700f2)))) (q (q (q (w 0x8bc0498099052e 0x4400b81c1027e 0x15ca006c3e7001a 0x218a007c2b9062e) (w 0x20c2008c05304b2 0x1d7a00ac06304ba 0x1cf40bb40178052 0x360068184806f)) (q (w 0xbc00680370582 0xc00686cb07ce 0x19e40368694801b 0xee0068080806f) (w 0x44a027c00d0105 0x3409d4059801a 0x6006800080c3 0x33a032c00d00c9))) (q (q (w 0x34022406f801a 0x1ce0068118808b 0x19a03cc00d0229 0x340464067801a) (w 0x6600680188103 0x1fa03ec00d00f9 0x34047407f801a 0x21e00680888107)) (q (w 0x4aa00dc00d0035 0x340d74089801a 0x22e0978632801b 0x24da02ac08300a9) (w 0x6e19180bd0036 0x53408581410969 0x16143ea80b90472 0x215c2f085d90ada))))) (q (q (q (q (w 0x4fc3a681e9038a 0x23636587188107 0x772047c2750ebd 0x1e43a14095812a) (w 0x149423b805c812f 0x10ca029c0530a4e 0x35c435405d88da 0x15604080548137)) (q (w 0x20600180010e51 0x41c04fc13f0505 0x1b41f486910cb6 0x13c017872100fe) (w 0x1b600080810e4e 0x1a44085807d0cb5 0x1caa03ec0cb0df2 0x1c9c03e838700ce))) (q (q (w 0x187c33a871f0502 0x204000804f00da 0xbc218801880cf 0x204033847d09a6) (w 0x64000870c8033 0x4d201ac0350033 0xcc00c4067803e 0xbc0bd872080db)) (q (w 0x1c7c050806d0e52 0x1cda00cc019006a 0x1c3c00c800300f2 0xd2036c033006b) (w 0x1cdc017872f0d96 0xa4047403580da 0x1b600c83e10006 0x171c15782e90135)))) (q (q (q (w 0x4f42b285690f3a 0xa0c05b809f0e2a 0x2d203ec2810132 0x602047c0990122) (w 0xc8c1fc80e70086 0x17424f404380fe 0x10c3198237017e 0x145403f80bd0aa6)) (q (w 0x10a40dd80190646 0x41c331808f00ee 0x1b427f869b00fa 0xfe2021c003006a) (w 0x15a41bc85c705f6 0x17614080b90df2 0x802023c00f008d 0x35c208888d0866))) (q (q (w 0x153c2e18609055e 0xde431982e7062e 0x541338057008e 0x21c27f8093013a) (w 0x1dc37f807f0502 0x1f629583f8808f 0x1c542b283050f3a 0x172047c281016e)) (q (w 0x1be2023c08f008e 0x11c3408429070e 0x33401340478502 0x74259805511d2) (w 0xca40638215008a 0x1bfc03f800f0012 0x4fc25040098792 0xfc493814d0a26)))))) (q (q (q (q (q (w 0x16c14a8662801f 0x541338057001e 0x2540a582af0126 0x15b42c285c7016a) (w 0xcdc02685e10bba 0x3e173807f0502 0x314044801f11d1 0x99c0388063002a)) (q (w 0x1fdc025401d80fe 0x8ec02b8169003f 0x1dc04280af003a 0xde43198317001e) (w 0xa04043874d0012 0xc52004c3c9008e 0xca42eb839d059a 0x136414d835d0b72))) (q (q (w 0x25c049828b05d2 0x20c05a814b055e 0x16a42b685c70476 0x17842ee801b126e) (w 0x42c376804d0cc6 0x243408429070e 0x10c1e48281008e 0xc01a801907c2)) (q (w 0x1be2004c06d09fe 0x1e4004400f8502 0xe1c00740098032 0xd2007c6810852) (w 0x1d62004c0090056 0x1c5c00c800300f2 0x3e402b40098012 0x2200ec01b0476)))) (q (q (q (w 0x17f416840278066 0x29415684a50bb2 0x2401a869b0776 0x9c00c80290ebe) (w 0xce03380588057 0xe7c00a803101ed 0xcc03b80550dba 0x18c0db8061018a)) (q (w 0x1fc043807104ce 0x2141bc801e802b 0xd8c0af82810b66 0x5411d805702d2) (w 0x2843a68339006a 0x2401380190056 0xe7c0de801c802b 0x1e542d4856d0cc6))) (q (q (w 0x3c41c385e1014e 0xac00a86810852 0x6405080290ebe 0x56013874d0012) (w 0x1fc05281bf00dd 0x13c03b8619006e 0xbc365815f0046 0x560048015006a)) (q (w 0x6600a819d0011 0x6401781830e81 0x2601a8009002a 0x26004852f00d9) (w 0x42405b83ad0ac5 0x5619c82730d36 0x1cb43a386cb0001 0x1a402840198012))))) (q (q (q (q (w 0xc39b401d8006 0x1d8404583fc803f 0xc3b040238012 0x19421840278012) (w 0x1cc0178029809e 0x4017806a8057 0x6004872d0032 0xc4400a859d0cc5)) (q (w 0xe04345875900fe 0x1bec016853d0d02 0x7c39480810502 0x1ca00ac0010006) (w 0xac00a40198052 0x943ab40018002 0x6dc04c8013011e 0xc00380210d36))) (q (q (w 0x401383c7003e 0x4e43c68742800f 0x5343e484090916 0x20742c285ff0c42) (w 0xc4c44c85cb0b86 0x112c21a8281035a 0x400180170eb2 0x1f3403e4013803e)) (q (w 0x1ddc06d86030092 0x7c14080170822 0x198c3ac8001078e 0xc26b80070026) (w 0x2440be4015804e 0x17a010c01f00ee 0x18cc002800b007a 0x104010801101c2)))) (q (q (q (w 0x1d0c029800d036a 0xe434d8099002a 0x1c00986630076 0xf1c26b800300fe) (w 0x50a002c001004e 0x6c00680b50126 0x1a6c2f082510ada 0x42c08283370cc6)) (q (w 0x1a04214800f070e 0x400b83c7000a 0x7c01380030502 0x740098126800b) (w 0x54c35083050046 0x135414682930a8a 0x1d4214807b010a 0xd8c046815f0e86))) (q (w 0x1d341408005030a 0x7c0138003002e 0xb7c000c001007e 0x401780190012) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h36 h41 h42 h44 h52 h58 h59 h64 h80 h96 h106 h114
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1475 85),(R u57 Z2490 57),Z3780⟩,⟨(R u42 (R u12 Z472 12) 42),(R u42 (R u36 Z1726 36) 42),(R u64 Z2867 64),Z3958⟩,⟨(R Z775 u80 80),(R u101 Z2000 101),(R u64 Z3172 64),Z4097⟩,⟨(R u85 Z1110 85),(R u42 Z2341 42),Z3512,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1532,Z2639,Z3831⟩,⟨(R u27 (R u12 Z522 12) 27),Z1811,(R u57 Z2923 57),Z3983⟩,⟨(R u85 (R u65 Z873 65) 85),Z2053,(R Z3258 u128 128),Z4134⟩,⟨(R u85 Z1169 85),Z2383,Z3570,(R u85 Z1169 85)⟩⟩,⟨⟨Z287,(R u27 Z1570 27),(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨(R Z642 u5 5),(R u101 Z1894 101),(R u121 Z2942 121),Z4010⟩,⟨(R u27 Z954 27),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u64 (R Z3288 u32 32) 64),Z4150⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2411,Z3652,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z403 u80 80),(R u96 (R Z1653 u80 80) 96),(R Z2804 u114 114),Z3914⟩,⟨(R Z718 u80 80),(R u101 Z1940 101),Z3092,Z4047⟩,⟨(R u85 Z1066 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3401,Z4166⟩,⟨Z1339,Z2435,Z3715,Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1493 85),(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨(R u42 Z478 42),(R (R (R Z1762 u100 100) u106 106) u114 114),(R u64 Z2879 64),Z3964⟩,⟨(R u12 Z784 12),(R u36 Z2017 36),(R Z3205 u128 128),Z4101⟩,⟨(R u21 Z1130 21),Z2353,Z3521,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1538 96),Z2644,Z3840⟩,⟨Z551,(R u36 Z1819 36),(R u121 Z2930 121),Z3997⟩,⟨(R u20 Z896 20),(R u121 Z2102 121),(R Z3262 u128 128),Z4138⟩,⟨Z1182,Z2388,Z3579,Z1182⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1582 96),Z2753,Z3888⟩,⟨Z650,(R u101 Z1901 101),(R u121 Z2973 121),Z4014⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2198,Z3323,Z4154⟩,⟨(R u121 Z1268 121),Z2415,Z3658,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z429 u41 41),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2830,Z3940⟩,⟨Z724,(R u37 Z1959 37),(R Z3101 u128 128),Z4084⟩,⟨Z1076,(R u37 Z2290 37),Z3436,Z1076⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u64 Z2449 64),Z3722,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1518,Z2594,Z3810⟩,⟨(R (R Z507 u76 76) u106 106),(R u36 Z1773 36),Z2895,Z3972⟩,⟨(R Z801 u32 32),(R u36 Z2029 36),Z3209,Z4126⟩,⟨(R u21 Z1140 21),Z2369,Z3545,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1542 96),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3859⟩,⟨(R (R u12 (R Z587 u4 4) 12) u44 44),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R u121 Z2934 121),(R Z4001 u114 114)⟩,⟨Z908,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R u64 Z3267 64),(R Z4142 u114 114)⟩,⟨(R u96 Z1216 96),Z2392,Z3604,(R u96 Z1216 96)⟩⟩,⟨⟨Z334,(R u96 Z1589 96),Z2777,Z3899⟩,⟨Z660,(R u37 Z1907 37),(R u121 Z3027 121),Z4037⟩,⟨(R u21 Z1048 21),Z2214,Z3331,Z4158⟩,⟨(R (R Z1310 u28 28) u58 58),Z2420,Z3665,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),Z2840,Z3948⟩,⟨Z747,(R u101 Z1986 101),(R u57 Z3106 57),(R Z4088 u114 114)⟩,⟨(R u21 Z1081 21),(R u101 Z2317 101),Z3447,(R u21 Z1081 21)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2466,Z3756,(R (R u27 Z1367 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1526 u32 32),(R (R Z2619 u52 52) u59 59),Z3824⟩,⟨(R u27 (R u12 Z518 12) 27),Z1785,(R Z2907 u128 128),Z3977⟩,⟨(R u21 (R u1 Z847 1) 21),Z2046,(R u64 Z3221 64),Z4130⟩,⟨(R u85 Z1159 85),(R Z2376 u106 106),Z3563,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1546,(R u37 (R u21 Z2710 21) 37),Z3864⟩,⟨(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),(R u101 Z1889 101),(R u121 Z2938 121),Z4006⟩,⟨Z936,Z2170,(R u64 Z3275 64),(R Z4146 u114 114)⟩,⟨Z1224,Z2400,Z3620,Z1224⟩⟩,⟨⟨(R Z349 u69 69),(R u96 Z1633 96),Z2799,Z3908⟩,⟨(R Z669 u69 69),(R u37 Z1913 37),(R u121 Z3039 121),Z4043⟩,⟨(R u85 Z1061 85),Z2220,Z3341,Z4162⟩,⟨Z1335,Z2427,Z3707,Z1335⟩⟩,⟨⟨(R u12 Z462 12),(R u101 (R u65 Z1703 65) 101),Z2852,Z3954⟩,⟨Z765,(R u101 Z1996 101),(R u121 Z3143 121),Z4093⟩,⟨(R u85 Z1104 85),Z2329,Z3495,(R u85 Z1104 85)⟩,⟨(R u21 Z1449 21),(R (R Z2485 u80 80) u128 128),Z3763,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),Z2511,Z3782⟩,⟨(R u12 Z473 12),(R u36 Z1728 36),(R u64 Z2868 64),Z3959⟩,⟨Z776,Z2009,(R u64 Z3174 64),Z4098⟩,⟨(R u85 Z1111 85),(R u42 Z2342 42),Z3514,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1533,Z2641,Z3833⟩,⟨(R u27 Z528 27),(R Z1813 u100 100),(R u57 Z2925 57),Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),Z2057,(R Z3259 u128 128),Z4135⟩,⟨(R u85 Z1170 85),Z2385,Z3572,(R u85 Z1170 85)⟩⟩,⟨⟨Z288,(R u27 Z1571 27),(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨Z645,(R u101 Z1895 101),(R u121 Z2943 121),Z4011⟩,⟨(R u27 Z956 27),(R (R Z2195 u44 44) u59 59),Z3319,Z4151⟩,⟨(R u57 Z1242 57),Z2412,Z3653,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z404 u80 80),(R (R u96 Z1654 96) u128 128),Z2806,Z3915⟩,⟨(R Z720 u80 80),(R u101 Z1941 101),Z3098,Z4048⟩,⟨(R u85 Z1068 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3432,Z4167⟩,⟨Z1340,Z2439,Z3716,Z1340⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1496,(R (R Z2563 u52 52) u58 58),Z3789⟩,⟨(R u42 Z479 42),Z1765,(R Z2882 u52 52),Z3967⟩,⟨(R u12 Z788 12),(R u36 Z2022 36),(R Z3206 u128 128),Z4102⟩,⟨(R u21 Z1131 21),Z2358,Z3522,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1539 96),Z2645,Z3841⟩,⟨Z556,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2931 121),Z3998⟩,⟨(R u20 Z897 20),(R u121 Z2106 121),Z3263,Z4139⟩,⟨(R u20 Z1194 20),Z2389,Z3589,(R u20 Z1194 20)⟩⟩,⟨⟨(R Z323 u5 5),(R u96 Z1583 96),Z2764,Z3896⟩,⟨Z651,(R u101 (R Z1904 u69 69) 101),(R u121 Z2976 121),Z4015⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u52 52),Z2201,Z3325,Z4155⟩,⟨(R u121 Z1271 121),Z2416,Z3660,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2837,Z3942⟩,⟨Z734,(R u37 Z1969 37),(R Z3103 u128 128),Z4085⟩,⟨(R u21 Z1077 21),(R u37 Z2291 37),Z3437,(R u21 Z1077 21)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u64 Z2451 64),Z3724,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1519,(R (R Z2615 u52 52) u59 59),Z3813⟩,⟨Z512,(R u36 Z1774 36),Z2901,(R Z3973 u114 114)⟩,⟨Z830,(R u36 Z2030 36),(R Z3210 u128 128),Z4127⟩,⟨(R u21 Z1144 21),Z2370,Z3546,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1543,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3861⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R u121 Z2935 121),(R Z4002 u114 114)⟩,⟨Z926,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u64 Z3269 64),(R Z4143 u114 114)⟩,⟨(R u96 Z1217 96),Z2394,Z3608,(R u96 Z1217 96)⟩⟩,⟨⟨Z335,Z1595,Z2793,Z3901⟩,⟨(R Z665 u69 69),(R u37 Z1908 37),(R u121 Z3028 121),Z4040⟩,⟨(R u21 Z1057 21),Z2217,Z3335,Z4159⟩,⟨(R (R Z1311 u28 28) u58 58),Z2421,Z3668,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z449 65),(R u37 (R u1 Z1678 1) 37),Z2841,Z3951⟩,⟨Z749,(R u101 Z1987 101),(R u121 Z3132 121),Z4089⟩,⟨(R u21 Z1082 21),(R u101 Z2320 101),Z3460,(R u21 Z1082 21)⟩,⟨(R u96 Z1433 96),Z2472,Z3757,(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1527 96),Z2626,Z3825⟩,⟨(R u12 Z519 12),Z1791,(R Z2909 u128 128),Z3978⟩,⟨(R u21 (R u1 Z849 1) 21),Z2047,Z3227,Z4131⟩,⟨(R u85 Z1166 85),(R Z2377 u106 106),Z3564,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1553,(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨Z618,(R u101 Z1890 101),(R u121 Z2939 121),Z4007⟩,⟨(R u27 (R u20 Z941 20) 27),Z2188,(R u64 Z3276 64),(R Z4147 u114 114)⟩,⟨(R u96 Z1228 96),Z2401,Z3644,(R u96 Z1228 96)⟩⟩,⟨⟨Z373,(R u96 Z1634 96),(R Z2800 u114 114),Z3909⟩,⟨(R Z670 u69 69),(R u101 Z1933 101),Z3052,Z4044⟩,⟨(R u85 Z1062 85),Z2221,Z3384,Z4163⟩,⟨Z1336,Z2428,Z3708,Z1336⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R u101 (R u65 Z1704 65) 101),Z2855,Z3955⟩,⟨(R Z772 u80 80),(R u101 Z1997 101),(R u121 Z3144 121),Z4094⟩,⟨(R u85 Z1106 85),(R u42 Z2330 42),Z3496,(R u85 Z1106 85)⟩,⟨(R u21 Z1452 21),(R (R Z2486 u80 80) u128 128),Z3774,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1487 85),(R Z2537 u114 114),Z3783⟩,⟨(R u42 (R u12 Z474 12) 42),(R u42 Z1729 42),(R u64 Z2874 64),Z3960⟩,⟨(R u12 Z778 12),Z2011,(R Z3183 u58 58),Z4099⟩,⟨(R u85 Z1112 85),(R u42 Z2346 42),Z3515,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z100 1),Z1536,Z2642,Z3835⟩,⟨(R u27 Z531 27),(R Z1814 u100 100),(R u57 Z2927 57),Z3991⟩,⟨Z883,(R Z2059 u100 100),(R Z3260 u128 128),Z4136⟩,⟨(R u85 Z1171 85),Z2386,Z3574,(R u85 Z1171 85)⟩⟩,⟨⟨Z290,(R u27 Z1572 27),(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨Z647,(R u101 Z1896 101),(R u121 Z2944 121),Z4012⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z2196 u41 41) u59 59),Z3321,Z4152⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2413,Z3654,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R Z405 u80 80),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2811,Z3916⟩,⟨(R Z721 u80 80),Z1957,(R Z3099 u128 128),Z4049⟩,⟨(R u85 Z1069 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3433,(R u85 Z1069 85)⟩,⟨(R u27 Z1355 27),(R u64 Z2443 64),Z3718,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1500,(R (R Z2565 u52 52) u58 58),Z3791⟩,⟨Z491,(R u36 Z1770 36),Z2889,Z3968⟩,⟨(R u12 Z790 12),(R u36 Z2023 36),(R Z3207 u128 128),Z4124⟩,⟨(R u21 Z1132 21),Z2359,Z3524,(R u21 Z1132 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1540 96),Z2646,Z3854⟩,⟨(R (R Z559 u76 76) u91 91),(R (R u36 (R Z1840 u4 4) 36) u44 44),(R u121 Z2932 121),Z3999⟩,⟨(R u20 Z898 20),(R u42 Z2135 42),(R u64 Z3265 64),Z4140⟩,⟨(R u20 Z1201 20),Z2390,Z3602,(R u20 Z1201 20)⟩⟩,⟨⟨(R Z326 u5 5),(R u96 Z1587 96),Z2765,Z3897⟩,⟨Z654,Z1905,(R u121 Z2979 121),Z4016⟩,⟨(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u52 52),Z2203,Z3327,Z4156⟩,⟨(R Z1282 u91 91),Z2417,Z3661,(R Z1282 u91 91)⟩⟩,⟨⟨(R u65 Z437 65),Z1659,Z2838,Z3944⟩,⟨Z740,(R u37 Z1970 37),(R Z3104 u128 128),Z4086⟩,⟨(R u21 Z1078 21),(R u101 Z2304 101),Z3439,(R u21 Z1078 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2457 u44 44),Z3749,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1521 u32 32),(R (R Z2616 u52 52) u59 59),Z3817⟩,⟨(R u27 (R u12 Z515 12) 27),(R u36 Z1775 36),Z2904,Z3974⟩,⟨(R u21 (R u1 Z836 1) 21),Z2035,Z3211,Z4128⟩,⟨(R u85 Z1156 85),Z2371,Z3550,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1544,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3862⟩,⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R u37 Z1885 37),(R u121 Z2936 121),Z4003⟩,⟨(R (R Z932 u84 84) u114 114),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u64 Z3270 64),(R Z4144 u114 114)⟩,⟨(R u96 Z1222 96),Z2395,Z3610,(R u96 Z1222 96)⟩⟩,⟨⟨Z343,Z1599,Z2794,Z3904⟩,⟨(R Z666 u69 69),(R u37 Z1910 37),(R u121 Z3036 121),Z4041⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2218,Z3337,Z4160⟩,⟨(R (R Z1312 u28 28) u58 58),Z2425,Z3670,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 (R u65 Z1692 65) 101),Z2849,Z3952⟩,⟨Z761,(R u101 Z1988 101),(R u121 Z3137 121),Z4090⟩,⟨(R u21 Z1085 21),(R u101 Z2322 101),Z3467,(R u21 Z1085 21)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z2482 u128 128),Z3760,(R (R (R Z1444 u76 76) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1529 96),Z2630,Z3828⟩,⟨(R u27 (R u12 Z520 12) 27),Z1808,(R Z2910 u128 128),Z3979⟩,⟨(R u85 (R u65 Z862 65) 85),Z2051,(R Z3237 u59 59),Z4132⟩,⟨(R u85 Z1167 85),(R Z2380 u106 106),Z3568,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u27 Z1565 27),(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨Z634,(R u101 Z1891 101),(R u121 Z2940 121),Z4008⟩,⟨(R u27 (R u20 Z944 20) 27),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u64 Z3278 64),Z4148⟩,⟨(R Z1231 u84 84),Z2406,Z3645,(R Z1231 u84 84)⟩⟩,⟨⟨(R Z376 u4 4),(R u96 Z1637 96),(R Z2801 u114 114),Z3912⟩,⟨Z671,(R u101 Z1934 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4045⟩,⟨(R u85 Z1064 85),Z2222,Z3388,Z4164⟩,⟨Z1337,Z2430,Z3712,Z1337⟩⟩,⟨⟨(R u42 Z469 42),(R u42 (R u36 Z1723 36) 42),Z2859,Z3956⟩,⟨(R Z773 u80 80),(R u101 Z1998 101),(R u121 Z3150 121),Z4095⟩,⟨(R u85 Z1108 85),(R u42 Z2335 42),Z3508,(R u85 Z1108 85)⟩,⟨(R u21 Z1462 21),(R (R Z2487 u80 80) u128 128),Z3775,(R u21 Z1462 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1490 85),Z2551,Z3784⟩,⟨(R u42 (R u12 Z475 12) 42),(R u42 Z1732 42),Z2875,Z3962⟩,⟨(R u12 Z782 12),(R u36 Z2016 36),Z3204,Z4100⟩,⟨Z1128,(R u42 Z2348 42),Z3517,Z1128⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1537 96),Z2643,Z3837⟩,⟨(R u27 Z532 27),(R Z1815 u100 100),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3992⟩,⟨(R u20 Z894 20),(R Z2060 u100 100),(R Z3261 u128 128),Z4137⟩,⟨Z1180,Z2387,Z3578,Z1180⟩⟩,⟨⟨Z293,(R Z1577 u32 32),(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨Z648,(R u101 Z1898 101),(R u121 Z2945 121),Z4013⟩,⟨(R u20 Z990 20),Z2197,Z3322,Z4153⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2414,Z3656,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2829,Z3917⟩,⟨(R Z723 u80 80),Z1958,(R Z3100 u128 128),Z4083⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2278 37),Z3434,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u27 Z1358 27),Z2444,Z3721,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1507,(R (R Z2567 u52 52) u58 58),Z3792⟩,⟨Z502,(R u36 Z1771 36),Z2892,Z3971⟩,⟨(R u12 Z795 12),(R u36 Z2028 36),(R Z3208 u128 128),(R Z4125 u114 114)⟩,⟨(R u21 Z1133 21),Z2365,Z3525,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1541 96),Z2678,Z3858⟩,⟨(R u12 Z566 12),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R u121 Z2933 121),Z4000⟩,⟨(R u20 Z899 20),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R u64 Z3266 64),(R Z4141 u114 114)⟩,⟨(R Z1206 u32 32),Z2391,Z3603,(R Z1206 u32 32)⟩⟩,⟨⟨Z331,(R u96 Z1588 96),Z2766,Z3898⟩,⟨Z656,(R u37 Z1906 37),(R u121 Z3026 121),Z4036⟩,⟨(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u52 52),Z2205,Z3328,Z4157⟩,⟨Z1288,Z2418,Z3663,Z1288⟩⟩,⟨⟨(R u65 Z441 65),(R u37 (R u1 Z1666 1) 37),Z2839,Z3947⟩,⟨Z743,(R u101 Z1985 101),Z3105,(R Z4087 u114 114)⟩,⟨(R u21 Z1080 21),(R u101 Z2311 101),Z3446,(R u21 Z1080 21)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2462,Z3752,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1524 u32 32),(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨(R u12 Z516 12),Z1782,(R Z2906 u128 128),Z3976⟩,⟨(R u21 (R u1 Z842 1) 21),Z2045,(R u64 Z3220 64),Z4129⟩,⟨(R u85 Z1157 85),Z2375,Z3551,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1545,Z2700,Z3863⟩,⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121),Z4004⟩,⟨(R (R Z933 u84 84) u114 114),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u64 Z3272 64),(R Z4145 u114 114)⟩,⟨(R u96 Z1223 96),Z2399,Z3613,(R u96 Z1223 96)⟩⟩,⟨⟨Z344,(R Z1605 u91 91),Z2795,Z3905⟩,⟨(R Z668 u69 69),(R u37 Z1911 37),(R u121 Z3037 121),(R Z4042 u114 114)⟩,⟨(R u85 Z1060 85),Z2219,Z3339,Z4161⟩,⟨(R (R Z1314 u28 28) u58 58),Z2426,Z3691,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z459,(R u101 (R u65 Z1698 65) 101),Z2850,(R Z3953 u114 114)⟩,⟨Z762,(R u101 Z1995 101),(R u121 Z3138 121),Z4092⟩,⟨(R u85 Z1103 85),Z2325,Z3470,(R u85 Z1103 85)⟩,⟨Z1447,(R (R Z2484 u80 80) u128 128),Z3761,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1530 96),Z2636,Z3830⟩,⟨(R u12 Z521 12),Z1809,(R Z2911 u128 128),Z3980⟩,⟨(R u85 (R u65 Z868 65) 85),Z2052,Z3252,(R Z4133 u114 114)⟩,⟨(R u85 Z1168 85),Z2382,Z3569,(R u85 Z1168 85)⟩⟩,⟨⟨Z284,(R u27 Z1566 27),(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨(R Z640 u5 5),(R u101 Z1892 101),(R u121 Z2941 121),Z4009⟩,⟨(R u27 (R u20 Z945 20) 27),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u64 Z3281 64),Z4149⟩,⟨Z1235,Z2409,Z3651,Z1235⟩⟩,⟨⟨(R Z400 u80 80),(R u96 Z1643 96),(R Z2802 u114 114),Z3913⟩,⟨Z707,(R u101 Z1939 101),Z3087,Z4046⟩,⟨(R u85 Z1065 85),Z2255,Z3399,Z4165⟩,⟨Z1338,Z2432,Z3713,Z1338⟩⟩,⟨⟨(R u12 Z471 12),(R u36 Z1724 36),(R u64 Z2861 64),Z3957⟩,⟨(R Z774 u80 80),(R u101 Z1999 101),Z3158,Z4096⟩,⟨(R u85 Z1109 85),(R u42 Z2340 42),Z3509,(R u85 Z1109 85)⟩,⟨Z1470,Z2488,Z3776,Z1470⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
