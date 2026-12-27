import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940022812) (lf 57349) (lf 57349)) (lf 8486285992611741450374) (lf 117111747289221) (lf 8121032805)) (node (node (lf 92918464454789) (lf 126455917625396) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 5436465223) (lf 1153051262549885104)) (node (node (lf 99516339626131) (lf 15772467302) (lf 99516339626131) (lf 99516339626131)) (lf 32988906012692) (lf 51682885550102) (lf 1153058960070918334)) (node (lf 122058542629006) (lf 103915996946589) (lf 14967038159) (lf 3244337))) (node (node (node (lf 1335443) (lf 11275624488) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 118211393151111) (lf 909419)) (node (node (lf 918828892453707908) (lf 13087801408) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 8781650092566125265038) (lf 2023603)) (node (lf 1252030384766599174) (lf 34088551858214) (lf 15101272277) (lf 3195139)) (node (lf 1351717) (lf 106115691372719) (lf 1013431976714764496) (lf 3211591))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (lf 876603) (lf 647245) (lf 1957999)) (node (node (lf 97316510998665) (lf 15302418532) (lf 97316510998665) (lf 97316510998665)) (lf 12953460911) (lf 6107603027) (lf 16712130775)) (node (lf 120407060603027) (lf 8254906427) (lf 9224371956933029675162) (lf 3227925)) (node (lf 125905424130181) (lf 35738221944865) (lf 128108474179749) (lf 3342691))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 1679437) (lf 17248936169)) (node (node (lf 945853788618653843) (lf 123159664394326) (lf 945853788618653843) (lf 945853788618653843)) (lf 3557187603) (lf 46734747664404) (lf 1153058410180968664)) (node (lf 121506572230797) (lf 35738221977629) (lf 1576312652513886286) (lf 3260709)) (node (lf 56628540203047) (lf 680003) (lf 135805324288199) (lf 10939924496)))) (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (lf 22542605918217) (lf 1026932878448541828) (lf 15638257893)) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 7449731143) (lf 811091)) (node (lf 12147990677) (lf 99517816152213) (lf 999917878962176198) (lf 2105593)) (node (lf 53330676293661) (lf 864795044384964764) (lf 53332689952801) (lf 3244349))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 963883583311200390) (lf 1958123)) (node (node (lf 11745239183) (lf 125357211287616) (lf 11745239183) (lf 11745239183)) (lf 26941189333009) (lf 6510223437) (lf 1859795)) (node (lf 14496727176) (lf 105015642841255) (lf 1794139) (lf 3293443)) (node (lf 55528894308389) (lf 1581247) (lf 1153045214430691536) (lf 3260747))) (node (node (node (lf 13221798021) (lf 15436374118) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 745551) (lf 16040911055)) (node (node (lf 936845489248256136) (lf 1925187) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879686313) (lf 14430150867) (lf 2023607)) (node (lf 981886983818403986) (lf 12685107355) (lf 123709890928845) (lf 3162391)) (node (lf 125906229436549) (lf 35738289045536) (lf 9003056068993060733092) (lf 3342701))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 7315496973) (lf 17248936113)) (node (node (lf 46732801122323) (lf 15772336214) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 9003002018649834406084) (lf 2056411)) (node (lf 846763051944411276) (lf 4362575901) (lf 15101321435) (lf 3227943)) (node (lf 88859811120685952352403462) (lf 1728707) (lf 9076870068535266394278) (lf 105562780467216)))) (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372964) (lf 6912860231) (lf 15638257833)) (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 16040730831) (lf 2023669)) (node (lf 14295670933) (lf 1098977826827436180) (lf 1108007568553951430) (lf 2105537)) (node (lf 303139) (lf 11732417495893935570990) (lf 6510215200) (lf 3277119))) (node (node (node (lf 2483200005) (lf 1597475) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 4765294601) (lf 7315693645)) (node (node (lf 13892968591) (lf 136352327729216) (lf 13892968591) (lf 13892968591)) (lf 35737416605713) (lf 123709085573265) (lf 16712114405)) (node (lf 14496727176) (lf 135252212596902) (lf 14967087323) (lf 3178761)) (node (lf 88253503491431971867082756) (lf 12819292335) (lf 15504023779) (lf 3244383))) (node (node (node (lf 2617319431) (lf 1925283) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 1794253) (lf 16040911055)) (node (node (lf 1812111379) (lf 16644595832) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 14430134419) (lf 2039929)) (node (lf 33537319477269) (lf 9224227824150620029082) (lf 1008927827197329612) (lf 3326231)) (node (lf 8412526040113556504708) (lf 106115624304816) (lf 56631493189671) (lf 3285391))) (node (node (node (lf 1140924421) (lf 100067638165556) (lf 1140924421) (lf 1140924421)) (lf 11611185293) (lf 14027432077) (lf 17248886993)) (node (node (lf 46732801122309) (lf 15033262176) (lf 46732801122309) (lf 46732801122309)) (lf 12282388627) (lf 9003002017000365523092) (lf 999532)) (node (lf 990895282651824268) (lf 4094009373) (lf 15101321431) (lf 3162411)) (node (lf 100616656707719) (lf 6778626117) (lf 9076870067985174806694) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 10469859356) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 56630687948871) (lf 16712016041)) (node (node (lf 112711552868493) (lf 12214689846) (lf 112711552868493) (lf 112711552868493)) (lf 11745419407) (lf 13893165199) (lf 2007219)) (node (lf 117110136283269) (lf 34638307680295) (lf 136904298930391) (lf 141303956119745)) (node (lf 1351843) (lf 1432179320012849198) (lf 123709890961617) (lf 3178821))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 43985163288584) (lf 15906676909)) (node (node (lf 44533509398537) (lf 14362894422) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783081) (lf 15101206673) (lf 16443547829)) (node (lf 10537361555) (lf 4228358203) (lf 14967070931) (lf 3293453)) (node (lf 95119098552453) (lf 1581121) (lf 59930162274341) (lf 3342687))) (node (node (node (lf 4765048839) (lf 100066832859176) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 1925327) (lf 16040960233)) (node (node (lf 5570224147) (lf 126458065109076) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 46734814781461) (lf 1153058410315284712)) (node (lf 86322065875085) (lf 33539064504349) (lf 1008927826794610844) (lf 3293473)) (node (lf 56628003282983) (lf 140750441906352) (lf 495453140528185382) (lf 3187075))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 15906218125) (lf 15906611405) (lf 1153052362330144944)) (node (node (lf 10182981059645083369476) (lf 15301697636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 33538661834773) (lf 52232641372183) (lf 884796)) (node (lf 14966841487) (lf 103916399665309) (lf 14967070935) (lf 3309867)) (node (lf 127005338427527) (lf 55531042086981) (lf 57731273498665) (lf 9664552976))))) (node (node (node (node (node (lf 155653) (lf 92369446043676) (lf 155653) (lf 155653)) (lf 8486322024707295297670) (lf 125907840311429) (lf 66527500738601)) (node (node (lf 11342520453) (lf 12080472116) (lf 11342520453) (lf 11342520453)) (lf 7449485359) (lf 6376005711) (lf 1007715)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 29140413874196) (lf 122610110881991) (lf 1153058959534047422)) (node (lf 14899724430) (lf 864795044787683500) (lf 1827031) (lf 3277107))) (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 127007486173319) (lf 876643)) (node (node (lf 1215997189231337478) (lf 116561118134336) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 8781505959783715618958) (lf 1712209) (lf 2056419)) (node (lf 1252047976952643590) (lf 34088551858198) (lf 16711885013) (lf 3227907)) (node (lf 29140078370853) (lf 12953575607) (lf 1153045214564942040) (lf 3162443))) (node (node (node (lf 11074117765) (lf 15301640227) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 630851) (lf 1648378493627318318)) (node (node (lf 792713258540826760) (lf 15435874371) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879702673) (lf 5704933395) (lf 16712130743)) (node (lf 12550627475) (lf 4501284810151336230938) (lf 123709890978005) (lf 3277077)) (node (lf 99517413499013) (lf 35738289143856) (lf 9003074085041039229124) (lf 3178861))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 5436448837) (lf 16040927441)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 5704810516) (lf 2056315)) (node (lf 121508719730843) (lf 4362575925) (lf 1576312652513853518) (lf 3309861)) (node (lf 56628540137479) (lf 811075) (lf 128108608413863) (lf 92368640737296)))) (node (node (node (node (lf 548871) (lf 10469531676) (lf 548871) (lf 548871)) (lf 26940786663433) (lf 1026937276495052932) (lf 136904835916005)) (node (node (lf 9887797121270329483268) (lf 12214362166) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243471) (lf 7449862223) (lf 811059)) (node (lf 14295474325) (lf 846776247694688404) (lf 1108007568621101266) (lf 17249018081)) (node (lf 53330676293649) (lf 1564735) (lf 6510329936) (lf 3162431))) (node (node (node (lf 2483101701) (lf 12885426211) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 1035941177349128326) (lf 1925347)) (node (node (lf 13892722831) (lf 126456722931776) (lf 13892722831) (lf 13892722831)) (lf 35737416622097) (lf 53331750395921) (lf 1859763)) (node (lf 1769620) (lf 104465887019174) (lf 6376087635) (lf 3318163)) (node (lf 55528088969221) (lf 12819325111) (lf 1859683) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 876579) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 12175328519692063703106) (lf 16040911023)) (node (node (lf 936845489248239752) (lf 1597547) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751766673) (lf 14698586323) (lf 16577781975)) (node (lf 1286173) (lf 16845873339) (lf 123709890928797) (lf 3211543)) (node (lf 6641602578041397330052) (lf 35738154827808) (lf 9003074083391570215076) (lf 3211631))) (node (node (node (lf 22541129293831) (lf 11275165736) (lf 22541129293831) (lf 22541129293831)) (lf 11879686285) (lf 14027432133) (lf 16040730801)) (node (node (lf 29139004465157) (lf 136353804124246) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 8117540287063797563540) (lf 2056379)) (node (lf 990878240020267148) (lf 33538661785629) (lf 15101321435) (lf 3260711)) (node (lf 100617059377319) (lf 1859779) (lf 8781695141208057757862) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 468396903785332744) (lf 6912925767) (lf 16712016101)) (node (node (lf 112709673787525) (lf 123157516910646) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 14027448463) (lf 2056437)) (node (lf 99516339626117) (lf 9002857884217955877012) (lf 123709622509781) (lf 17248821441)) (node (lf 319523) (lf 1432179870104240182) (lf 141302345490653) (lf 3309887))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 7047094341) (lf 7315693613)) (node (node (lf 927837190414786694) (lf 14227767363) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 14027448465) (lf 16712114389)) (node (lf 1269787) (lf 135252682399910) (lf 14832853203) (lf 3211529)) (node (lf 88255274378863047984037892) (lf 12819292335) (lf 8634112179769926238370) (lf 3277151))) (node (node (node (lf 4764803079) (lf 16643981347) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 1925325) (lf 16040911023)) (node (node (lf 3422724115) (lf 117661971955796) (lf 3422724115) (lf 3422724115)) (lf 12953460905) (lf 14698569875) (lf 141303956299993)) (node (lf 270233571774644236) (lf 1548349) (lf 1008927827197329564) (lf 3293467)) (node (lf 1368103) (lf 140750441922748) (lf 495453140528414790) (lf 3309935))) (node (node (node (lf 2751537157) (lf 105565196386356) (lf 2751537157) (lf 2751537157)) (lf 15906218149) (lf 14832738501) (lf 17248886961)) (node (node (lf 10182836931262867980292) (lf 15772418144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824083) (lf 9003002018649834291348) (lf 8188166204)) (node (lf 12819062927) (lf 95507501207548606221221916) (lf 15101321423) (lf 3195179)) (node (lf 127005875314855) (lf 6778691653) (lf 1908841) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 15771861020) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 56630687883271) (lf 1117020816129425576)) (node (node (lf 112711552835717) (lf 15772074038) (lf 112711552835717) (lf 112711552835717)) (lf 16040452263) (lf 16040845519) (lf 2056439)) (node (lf 7822230220957683957892) (lf 34638307680279) (lf 15101272279) (lf 17248821441)) (node (lf 1368227) (lf 106115691405495) (lf 141302345474265) (lf 3227973))) (node (node (node (lf 10000343173) (lf 14362001443) (lf 10000343173) (lf 10000343173)) (lf 385059) (lf 57179302821896) (lf 15906480301)) (node (node (lf 114908697059469) (lf 15033172035) (lf 114908697059469) (lf 114908697059469)) (lf 97318524493969) (lf 1008921229322190992) (lf 16443416757)) (node (lf 12550643867) (lf 4094124083) (lf 14967070875) (lf 3326221)) (node (lf 125905692598437) (lf 35738356260913) (lf 486445941139456068) (lf 3162467))) (node (node (node (lf 9597689991) (lf 105564391079976) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 1794243) (lf 17248936173)) (node (node (lf 10403094675) (lf 14227955796) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 5704925252) (lf 1153058410315284696)) (node (lf 103914386186389) (lf 4094124085) (lf 1826911) (lf 3178789)) (node (lf 30239321546759) (lf 1597507) (lf 495452590436827174) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 15906480269) (lf 1071986469257216176)) (node (node (lf 10537312403) (lf 15772450916) (lf 10537312403) (lf 10537312403)) (lf 29140480991253) (lf 51682885648454) (lf 17248805055)) (node (lf 12751945870) (lf 106115557138605) (lf 14967070935) (lf 3326251)) (node (lf 127005875298439) (lf 55531042021381) (lf 8121032807) (lf 15771762704))))) (node (node (node (node (node (lf 548869) (lf 98966515908636) (lf 548869) (lf 548869)) (lf 1384489) (lf 125908377182341) (lf 7047258153)) (node (node (lf 11342585993) (lf 15772057652) (lf 11342585993) (lf 11342585993)) (lf 4228243495) (lf 7449747535) (lf 1007699)) (node (node (lf 117110136283283) (lf 16643981419) (lf 117110136283283) (lf 117110136283283)) (lf 270245118056103956) (lf 135804250415303) (lf 1153056760510791870)) (node (lf 35736342732817) (lf 864795044787683484) (lf 1827023) (lf 3309875))) (node (node (node (lf 873787397950718084) (lf 12080930868) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 127008023044231) (lf 1007723)) (node (node (lf 9731956871) (lf 117660629778496) (lf 9731956871) (lf 9731956871)) (lf 1450033) (lf 6510223439) (lf 2056403)) (node (lf 14563844233) (lf 30239925518358) (lf 16711950553) (lf 3252619)) (node (lf 55528357437477) (lf 12953575607) (lf 1153045214564942032) (lf 3195211))) (node (node (node (lf 13221601413) (lf 15302156388) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 745549) (lf 1648378493627121710)) (node (node (lf 936828446616682632) (lf 15436636262) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751766697) (lf 6107619411) (lf 2023655)) (node (lf 14698111123) (lf 12819341499) (lf 123709890977949) (lf 3293461)) (node (lf 125906229502117) (lf 35738289143840) (lf 9003074085041039229092) (lf 3244397))) (node (node (node (lf 13356032135) (lf 123156577386536) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 7315529805) (lf 16040927409)) (node (node (lf 29139004465171) (lf 126458199326806) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 121510599237843) (lf 1007707)) (node (lf 121508719730837) (lf 35738221912093) (lf 1576312102422495310) (lf 3326245)) (node (lf 88858040197222780681601030) (lf 1614019) (lf 131407143297191) (lf 98965710602256)))) (node (node (node (node (lf 286739) (lf 13087506460) (lf 286739) (lf 286739)) (lf 26940786647049) (lf 1630279) (lf 128108608659625)) (node (node (lf 9887797121271134814221) (lf 13087719478) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7449600047) (lf 14027448519) (lf 679987)) (node (lf 12147925125) (lf 1098981675319574692) (lf 1108004270019068102) (lf 17249018049)) (node (lf 1297071879269613584) (lf 35738356244535) (lf 6510329888) (lf 3211583))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957412) (lf 5436399685) (lf 2056427)) (node (node (lf 11745222791) (lf 12885778496) (lf 11745222791) (lf 11745222791)) (lf 35737416605737) (lf 6510223377) (lf 1728691)) (node (lf 14496727176) (lf 1107989974220161190) (lf 8255168603) (lf 3326211)) (node (lf 55528894341157) (lf 12819325111) (lf 6913040483) (lf 3342667))) (node (node (node (lf 1105927) (lf 1925155) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 1695949) (lf 1958095)) (node (node (lf 1204243) (lf 1925315) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 14295916691) (lf 16577781943)) (node (lf 33537319477275) (lf 12819325083) (lf 123709890863261) (lf 3277079)) (node (lf 8412526040113757855906) (lf 141300197744829) (lf 9003074085041038983332) (lf 3244399))) (node (node (node (lf 2751537159) (lf 15771959336) (lf 2751537159) (lf 2751537159)) (lf 15906250925) (lf 14832771277) (lf 17248919785)) (node (node (lf 46731190509573) (lf 125359358771296) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 9003002018649834406036) (lf 16846119099)) (node (lf 990895282651873428) (lf 4094074925) (lf 123710025162959) (lf 3309863)) (node (lf 96218610196615) (lf 1613893) (lf 9076843046387410583718) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (lf 468400752277372936) (lf 5839052807) (lf 15638241449)) (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 14966972615) (lf 2007267)) (node (lf 117108525670533) (lf 1098981675319459988) (lf 136903762043093) (lf 17249018081)) (node (lf 417827) (lf 1432179870104240174) (lf 123710025179345) (lf 3326271))) (node (node (node (lf 4630814725) (lf 1597603) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 5436383241) (lf 13429720636300764741676)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 15101206733) (lf 16712114357)) (node (lf 1270046982634954770) (lf 1107989974220161190) (lf 16846135515) (lf 3293449)) (node (lf 88255274414894044026257412) (lf 1564855) (lf 1876069) (lf 3293535))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 1695939) (lf 131407143362735)) (node (node (lf 5570207763) (lf 123159530176596) (lf 5570207763) (lf 5570207763)) (lf 11879653521) (lf 8043744303020015894674) (lf 141303956283609)) (node (lf 270231922305826828) (lf 35738222026805) (lf 1008927827197264028) (lf 3326235)) (node (lf 30239724216359) (lf 1153027620231151792) (lf 495453140528414758) (lf 3342703))) (node (node (node (lf 2751602697) (lf 12080144436) (lf 2751602697) (lf 2751602697)) (lf 12684992653) (lf 15906480325) (lf 17248690353)) (node (node (lf 10182981046450943836164) (lf 136354475212896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 6863008549520194945170) (lf 1761367) (lf 999484)) (node (lf 14966546575) (lf 106115557187765) (lf 15101321423) (lf 3244331)) (node (lf 127004935774343) (lf 5704818693) (lf 66527500755045) (lf 125353990062096)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 98531217821735768159698950) (lf 1925227)) (node (node (lf 112711552966797) (lf 136351656640566) (lf 112711552966797) (lf 112711552966797)) (lf 12819226767) (lf 14966972559) (lf 2023651)) (node (lf 47832446984211) (lf 30239992635415) (lf 16711885015) (lf 3162371)) (node (lf 1466531) (lf 12953575611) (lf 141302345474257) (lf 3293509))) (node (node (node (lf 11074084997) (lf 14362632278) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 57179973926920) (lf 130307497500845)) (node (node (lf 97316511015049) (lf 15033983072) (lf 97316511015049) (lf 97316511015049)) (lf 11879702697) (lf 1728595) (lf 2040055)) (node (lf 14698127515) (lf 8254890043) (lf 14698569883) (lf 3211535)) (node (lf 99517145063557) (lf 35738356260897) (lf 486445941139456036) (lf 3228003))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 1925339) (lf 16040960209)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 5704925204) (lf 1121531563521933528)) (node (lf 121506572230805) (lf 4094124061) (lf 53332690034775) (lf 3195173)) (node (lf 56628540153895) (lf 565315) (lf 131407277777095) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 123157382692916) (lf 11342520455) (lf 11342520455)) (lf 1433647) (lf 8707854109071898083468) (lf 1153052362329948336)) (node (node (lf 12147925139) (lf 136354743648356) (lf 12147925139) (lf 12147925139)) (lf 33538661720085) (lf 51682885648406) (lf 1153058960071049438)) (node (lf 14899429518) (lf 106115557138589) (lf 1827035) (lf 3178801)) (node (lf 6715398561535624495238) (lf 97926681115943859833552900) (lf 66527500754985) (lf 136349106503696))))) (node (node (node (node (node (lf 155655) (lf 100066027552796) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 954875284410613892) (lf 8121032745)) (node (node (lf 756683911430455428) (lf 136351522422836) (lf 756683911430455428) (lf 756683911430455428)) (lf 3154436111) (lf 6375989319) (lf 1007667)) (node (node (lf 10537312389) (lf 16644923512) (lf 10537312389) (lf 10537312389)) (lf 32988905898004) (lf 9076798002144061571270) (lf 1126035162746568894)) (node (lf 53328528777233) (lf 864795044787617948) (lf 1843297) (lf 3178813))) (node (node (node (lf 1089541) (lf 12214255651) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 1035945575865442498) (lf 1941739)) (node (node (lf 113809185431687) (lf 123158187999296) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622121) (lf 53331750412305) (lf 2056371)) (node (lf 1212552) (lf 34088551759894) (lf 1117015867454570708) (lf 3260675)) (node (lf 29139809902597) (lf 12953575599) (lf 1153045214564909264) (lf 3244363))) (node (node (node (lf 13221666949) (lf 15435874339) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 647235) (lf 1958119)) (node (node (lf 936845489248256140) (lf 876611) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318390276241) (lf 5839151123) (lf 2023639)) (node (lf 14698373275) (lf 12685107379) (lf 121510733455517) (lf 3326229)) (node (lf 125905692565637) (lf 292768064666468384) (lf 8707908163813707907236) (lf 3309933))) (node (node (node (lf 891803995215036551) (lf 125355600674856) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879686309) (lf 7315497029) (lf 17248936145)) (node (node (lf 46731190509587) (lf 14362173526) (lf 46731190509587) (lf 46731190509587)) (lf 92484965266054652776169490) (lf 121510599237829) (lf 1007675)) (node (lf 121508719730829) (lf 4362575917) (lf 123710025195735) (lf 3211559)) (node (lf 88859811084653856798556166) (lf 1630403) (lf 9076870068535266394310) (lf 100065222246416)))) (node (node (node (node (lf 548883) (lf 116558702215196) (lf 548883) (lf 548883)) (lf 216195324652584968) (lf 5839118407) (lf 16712016103)) (node (node (lf 86321394720901) (lf 116560447045686) (lf 86321394720901) (lf 86321394720901)) (lf 4058562945784431820814) (lf 14966989007) (lf 67076786634802)) (node (lf 14295408773) (lf 1098981675319574676) (lf 1108007568621101254) (lf 2105569)) (node (lf 1335331) (lf 35738356211759) (lf 53332622835744) (lf 3244351))) (node (node (node (lf 2483134469) (lf 548899) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 7047012421) (lf 1941613)) (node (node (lf 13892706439) (lf 15772155968) (lf 13892706439) (lf 13892706439)) (lf 26941055115281) (lf 15101206735) (lf 9224480056518695862450)) (node (lf 1769608) (lf 135252682399922) (lf 549490837693284378) (lf 3350935)) (node (lf 55528894275589) (lf 1564859) (lf 106993846205060452603936802) (lf 3211615))) (node (node (node (lf 1543577607) (lf 1335403) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 1679555) (lf 1958063)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 14698602707) (lf 16577650871)) (node (lf 33537051025429) (lf 16845889723) (lf 121510330736797) (lf 3293463)) (node (lf 8412490009117514285188) (lf 141300197728433) (lf 1892455) (lf 3260783))) (node (node (node (lf 22541129293829) (lf 136350717116456) (lf 22541129293829) (lf 22541129293829)) (lf 12684992677) (lf 15906513101) (lf 17248919761)) (node (node (lf 46732801187861) (lf 126458870415456) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 9002984002601856041108) (lf 8255283261)) (node (lf 990895282651873420) (lf 4094074909) (lf 15101321431) (lf 3326247)) (node (lf 127005338443943) (lf 5704884293) (lf 9076870068535266164902) (lf 116557896908816)))) (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (lf 468400752277356552) (lf 6912794631) (lf 136904835899561)) (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 16040714439) (lf 2007251)) (node (lf 117110136348821) (lf 1499191) (lf 14564384981) (lf 17249018049)) (node (lf 811043) (lf 1432179870104207406) (lf 141302345490649) (lf 3350935))) (node (node (node (lf 2508919334607006007301) (lf 14227767331) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 385069) (lf 57179973926980) (lf 15906676941)) (node (node (lf 44533509398541) (lf 14362001475) (lf 44533509398541) (lf 44533509398541)) (lf 11215908654132681342992) (lf 14027432081) (lf 16443547861)) (node (lf 1270064576834265106) (lf 1531963) (lf 14832853147) (lf 3178765)) (node (lf 99517413531813) (lf 1564847) (lf 59930162520133) (lf 3318163))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 1794255) (lf 16040714415)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 12953460881) (lf 1744981) (lf 9445854497302812360920)) (node (lf 270233571774595084) (lf 4362575931) (lf 995415378645057692) (lf 3178785)) (node (lf 25841275035655) (lf 140750441922736) (lf 468430992672604198) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906349229) (lf 13758931085) (lf 1153052362330144976)) (node (node (lf 10182981059645553156114) (lf 126459138850916) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 52232641470487) (lf 8188166204)) (node (lf 14966841499) (lf 106115557187741) (lf 1843423) (lf 3260715)) (node (lf 127005875364007) (lf 6778560517) (lf 7047274597) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 11274616867) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 127008023109831) (lf 893035)) (node (node (lf 918828891648401540) (lf 12885450816) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 16040714383) (lf 2023635)) (node (lf 47832446984199) (lf 34638307581975) (lf 136904298930389) (lf 3187075)) (node (lf 1859747) (lf 12953575611) (lf 9445746397716005191888) (lf 3342661))) (node (node (node (lf 13221568645) (lf 15033172003) (lf 13221568645) (lf 13221568645)) (lf 483363) (lf 57179973910536) (lf 1067481769849749676)) (node (node (lf 114908697059465) (lf 15301640259) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783057) (lf 5839167571) (lf 16712130791)) (node (lf 102814874558611) (lf 4228341787) (lf 16846119067) (lf 3178773)) (node (lf 125906229469349) (lf 35738356162593) (lf 468429893160960036) (lf 3309923))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 1053962173398220994) (lf 16040960177)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 46734747664404) (lf 1153058410315186392)) (node (lf 103914386186381) (lf 35738221977645) (lf 53332690001999) (lf 3227941)) (node (lf 56627600613383) (lf 581699) (lf 131407277777063) (lf 9663963152))) (node (node (node (lf 9731907717) (lf 125356405981236) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 1695823) (lf 1153052362061512880)) (node (node (lf 14295408787) (lf 15435915366) (lf 14295408787) (lf 14295408787)) (lf 32988906012708) (lf 47834259308566) (lf 1153058960071049406)) (node (lf 14899724442) (lf 106115557073053) (lf 14967038159) (lf 3211569)) (node (lf 8486322024707362447522) (lf 125908377247941) (lf 7047274537) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ea484c41309f5 0xcca485c4190abe 0xc52195c32b0d42 0xcba185c30b0d32) (w 0x6f4185431585d2 0x12fc27e43338226 0x9bc1388168921b 0x1bc434284da921f)) (q (w 0xe7c1d382549223 0xe9e23b809e873f 0xc92489c37d061d 0x140248ac5d70d16) (w 0x1a542e649178826 0xa8405945c78b8e 0x1a8435585e88543 0x1a7c35286fc8b9b))) (q (q (w 0x246e34383229233 0x24762ba856b08bd 0x13aa48fc68d09f9 0xc8a275c4f30d2e) (w 0x12fc26e44f385ba 0x248e363850a9243 0x249609c810102d1 0x1426284869f0a1d)) (q (w 0x143e17882ef0291 0x174a3b5c7d10ed5 0x44427649278b5a 0x24ae25f84fa9253) (w 0x1b7a151c64f0545 0x1e92370c6e10d22 0x1484432492d8fb6 0x1acc36b492f90c2)))) (q (q (q (w 0x24ce38985a29263 0x248a49ac3b704a9 0xed419549378b06 0x24ee34485be9273) (w 0x24f636483b5065d 0x216c45886171151 0x25062b8850a927f 0x952494c6bb1251)) (q (w 0x6640db81bf11f6 0x25160f682549287 0x203a4a3c74b0241 0x48a4a4c8050222) (w 0x424093494b8e96 0x253e1628254929b 0xa1e14582870641 0xc0a145c2d307b1))) (q (q (w 0x44442b495185ba 0x1b0c36e495390c2 0x221c08888de92ab 0x1cae395874e92af) (w 0x112c3bc87b70f55 0x1b0436d474f8486 0x256e0f8833092b3 0xc3a4aec6c30db5)) (q (w 0x2586082895f85da 0x1dea4b1c3a907ad 0x13b23bdc2430e5e 0x1b2419749658992) (w 0x25a60f8832a92cf 0xea40c1496b8746 0x25be178832e92db 0x21e24b8c68b0b7d))))) (q (q (q (q (w 0x25264a481090216 0x1aec4b9c2e9061d 0x1d46397875092eb 0x924bbc26704a9) (w 0x952468c85511a2 0xb4c11a43ad875a 0x12fc26f4979837e 0x25f62bb818292f7)) (q (w 0x25fe34f86ad0661 0x137a4c0c6c90661 0x1de412149838d1a 0x261635e86da8ef3) (w 0x117a4c3c5770b4d 0x16a424a853108e6 0x5042a049898b4e 0xb4c1eb414189a6))) (q (q (w 0x25b62bb896c89a7 0x20a44c5c6cf0661 0xc024c6c19b033a 0xdbc37a498f86c2) (w 0x264e16e83009323 0x1cfc4cac7d90ee1 0x1cda4cbc0f50486 0x1cde0458243132a)) (q (w 0x1bd24cac6ed0d5d 0xe2c19049998d0e 0x267638486d69337 0x163a4cfc3610795) (w 0x1f5c39149a18316 0x269600887751347 0x1e9a4d3c40d086d 0x268e22580111346)))) (q (q (q (w 0x1c1a4d4c0350425 0xb7417f49ab8d4e 0x26be34185bc935b 0x136a4d8c2e90621) (w 0x62c2c849b387e6 0x26de1a9830e936b 0x16fa4dcc2dd0641 0x1cbc39649bb8352)) (q (w 0x1cbe17680e08e5b 0x1bc24dec0e309c5 0x1a421c49bf8c5e 0x136c34485ba9383) (w 0xeac13782549387 0xba418a8311061e 0x2716080895e8757 0x9524e3c1a90421))) (q (q (w 0x34409a49c985de 0x1a2426f413589ba 0x273607784dc9397 0xf2a4e7c1a10605) (w 0x18142df49d1854a 0xe6c1e949d38352 0x275e1f988a893ab 0x19e4246863b08bd)) (q (w 0x19da4ecc3e70cfe 0x1bfa136c67f04da 0x9b431f49db876a 0x1bac12a49dd8cee) (w 0x27861b183ca93bf 0x142a4f1c48d0cfd 0xdfc1cf49e58af6 0x84a4f3c3d907ae)))))) (q (q (q (q (q (w 0x128c2c849e98c0a 0x27b635a86d893d7 0x1c8e39287230021 0x170a392c68d09b9) (w 0xfcc27149ef8d62 0x27ce25d867693e3 0xcba392c7250605 0x11bc31f49f58746)) (q (w 0x24424fbc6790cfe 0x17142e4862f07da 0x27ee09d817e93f3 0x26524fec3f30875) (w 0xfcc43f4995899e 0x28061f9889493ff 0x19ea501c4670de1 0x27241974a0593d6))) (q (q (w 0xc32503c19b03ee 0x7bc12a4a0985d2 0x26964d282429417 0x1bc2506c1c51411) (w 0x12b42c84a0f8dc6 0x1bac17986ae9423 0x1dd63ba82429427 0x1bc250ac68b0641)) (q (w 0x1bc250bc4dd0d0a 0x1a0c2dd4a198d0e 0x1e9e3d3844a9437 0x95250ec37504a9) (w 0x1bd250fc38106f2 0x288e26d8a218d0a 0x1ba42be813d0a81 0x289e4c18302944b)))) (q (q (q (w 0xc4a514c26f061d 0x1c740084a2b85b6 0xed4383471d8e3e 0x277a516c55b0e3f) (w 0x15f438349df8c5a 0x1632518c6e9145f 0x12fc27f4a338ab6 0x28de16e8324946b)) (q (w 0xc924f4c1a913d1 0x172251cc4ff0d1a 0x1a3427f4a3b880a 0x28fe34c832e947b) (w 0xc02520c095018d 0xb3c0634a439332 0x291e256858e948b 0x1aba4d0c4ad1341))) (q (q (w 0x382524c4cd05e2 0x29360818a4b8272 0x216a527c3af0e0d 0x312528c88903e6) (w 0x1acc36e4a5380fe 0x147436e4a558a46 0x296604280c894af 0x1b8252dc13902f5)) (q (w 0x3bc1804a5d8a3a 0x13242854a5f86de 0x298e15983ca94c3 0x1eba532c069024d) (w 0x24b62b2844b125a 0xe0a529c08f14a5 0x1bac5274a678692 0x29a614c80b2949f))))) (q (q (q (q (w 0x13ea535c36f1011 0x26ac49e4a6d8d0a 0x1b72537c3b51357 0xdec50e4a718d6a) (w 0x29ce31786f8943b 0xe2252cc2d514b1 0x27721c2c3850492 0x10a422c844d091a)) (q (w 0x1b6436f86b10a3a 0x178c03283e70d7e 0x24c21c4c7090bca 0x149437046df8a46) (w 0x29d62bb86fc9263 0x29de2e484750b89 0x248253cc48d0b41 0x11bc33c4a7b81de))) (q (q (w 0x1a242e9446f8cfe 0x184c36c4a7d89fe 0x256628c895894ff 0x602540c2c107ad) (w 0x2a40644a838162 0x1acc28f86da950b 0x2a2604a8170950f 0xf4a545c65304a9)) (q (w 0x141a546c3d704d2 0x99c1854a8f8ada 0x177c3404a9187b2 0x15bc3804a938cfa) (w 0x95254ac6cf074a 0x1c021bbc37706fe 0xfb42e54a978aee 0x2a6e16682549533)))) (q (q (q (w 0xcc254ec2cd07b1 0x9c40b84a9f80ca 0x2a8e34485d69543 0x802552c5b10bd1) (w 0x1740974aa7852e 0xcbc54f8aa69553 0x1b82553c50d0662 0xe841bb4aab8e2a)) (q (w 0x2752556c3d707b2 0xb34160825506ee 0x19042ec49d5955a 0x2ac61608a1c955f) (w 0x225254ec37b1539 0x221448e4ab38c26 0xb341cf491d90ee 0x169a55ac3d307b2))) (q (q (w 0x15c42d34ab7895e 0x2a9e4c68aa69573 0x2aee257856d0b4d 0x159c55ec5450b45) (w 0x2b0620685f0957f 0xe9437f85df0659 0x14342f183308bbf 0x4bc01d812a8bc7)) (q (w 0x2b1608784ec9587 0xf5a563c6b10db9 0xe8454d4ac98522 0x2a6e1e983d90736) (w 0x952565caa309fd 0x4ec1a84acd8736 0x1b241d2832c959f 0xec01e830a95a3))))))) (q (q (q (q (q (q (w 0x2a563898a948077 0x2392569c13b02d9 0x13fa56ac8d9097e 0xa4c4bb4ad78826) (w 0x2b6607184dc92ef 0x13ba56dc0ad0305 0xe7c5404add8222 0x1a54355830c95bf)) (q (w 0x2b8e32386fc95c3 0x2b9634a86ab0621 0x2b72573c6cb0be1 0x1bfa574c6bb0992) (w 0x2bae1cf83d7052a 0x42576c47b0141 0x1b142f4472d8e5a 0x182436585ec95df))) (q (q (w 0x1d421f4af18b62 0xe84564832c95e7 0xf5c1d08a1c9593 0x104c2ec4af587b2) (w 0x2be6054818295ef 0xeb257dc0a50191 0x72418843ad8766 0xa5c1984afd8d72)) (q (w 0x19f257fc2e9062a 0x16b42ea4b018c5e 0x2c1636683149607 0x1aba514ca290621) (w 0x104c455434b8696 0xcac14c8182960f 0xeb418a42998762 0x2c2625c80ca8763)))) (q (q (q (w 0x104c585c5ad0bad 0xeae57f83aa961b 0xc521d8c6c90761 0x10ea587c3a50d92) (w 0x277c37f4b118826 0x2c5638c895c9627 0x1840614b178d6a 0xc5c4c64b1980ba)) (q (w 0x2a061d08a80931b 0x1bfa58dc29513bd 0x16c42f34b1d8d4e 0x4c401f84ee963f) (w 0x2c8e1d1832a9643 0x277a592c369100d 0x2c9e38287010c9e 0x24f2594c369102d))) (q (q (w 0x24d45934b2b85d2 0x2cb63628647149e 0x2a6e57a8ab11535 0x1c02558c6a30b95) (w 0x2bd64ef8255075e 0x1c0e381869b0e09 0x1c160218271039d 0xe9a150c49f0541)) (q (w 0x18453443a7808a 0x1c160cc870494d3 0xbd20ffc19b03fd 0xf9c21342f5833a) (w 0x10ae1f3842a884f 0x10a22d9c3eb0b65 0xfa426a442987ce 0x101e1f2840689ab))))) (q (q (q (q (w 0x102a204c3e50811 0x66c0fe440b87ca 0x80e0cd820283fb 0x18fa100c19b0401) (w 0x6640e7463f8c4e 0x72e0cc81ca839f 0x7320e8c19903a1 0x1ad44d841cd8332)) (q (w 0x2cbe36189ec9363 0x25da574c51715d1 0x42448949778332 0x18d630f86349227) (w 0x7a20f2c19303c9 0x64c0f341e98326 0xb9e0ca82e683cf 0x10721fec3dd07f9))) (q (q (w 0x6440d8441d87be 0x191631086448363 0x16ba321c6210c85 0x6440d945af8c46) (w 0x6d60c881b48367 0x28ea598c6c3065d 0x1b0c51f4a3b8d6e 0x2b7635d8adc947f)) (q (w 0x2622599c5f71619 0x1b34503498987ca 0x276612589d8940f 0x177a2f1c6cb0bc5) (w 0xc5c55345df8d92 0x1ca63948010954f 0x42390c7210021 0x1dc412140118e4e)))) (q (q (q (w 0x1dc63b982428e4f 0xb9a121c7770485 0x1e1417347738f06 0x1dde3d1844a85cf) (w 0x112a3c1c7a50895 0x1eac22547858f52 0x112e3d6844a8f47 0x16ba3d2c7bd0b5d)) (q (w 0x1efc2d747a98f82 0x16be3dd85ae8f57 0x1d223c5c7d90f15 0x1f6439347498fb2) (w 0x1dde3ec87768e4f 0x1d722d7c7d90b5d 0x1f6c390475d8fb6 0x1dc63ed87708e43))) (q (q (w 0x1d023c1c7db0f05 0x1f5c3af47418fae 0x1da63eb87688ebf 0x1e923cdc7d70f35) (w 0x1f443b047a58fae 0x1eb63e887ce8ec3 0x90a008c7d10021 0x1f443c242438fa2)) (q (w 0x1cd63db87348f0b 0x1d1239cc7b70e71 0x1edc3a947458f6e 0x1d663db87588ea7) (w 0x1ed23cec7b70f39 0x1edc39447b58f6e 0x1e8e3db87a28e53 0x1d923cac7970f29)))))) (q (q (q (q (q (w 0x1e5c3aa47658f2e 0x1dbe3cb876e8eab 0x1cea3a3c7970e8d 0x2334012473b8f2e) (w 0x115622a80248f2f 0x921f4c3e90049 0x20c401243e587ca 0x1eee46580248f6f)) (q (w 0x921edc3db0049 0xfac01243e787ce 0x113e227802487d7 0x9222dc45b0049) (w 0x230401247bd90be 0x1f0645a80248f7f 0x923e7c8a10049 0x223401247d19172))) (q (q (w 0x1f6646280248faf 0x923edc8bd0049 0x1fb4012483190ee 0x9640680248fdb) (w 0x117a011c02308bd 0x6422f480d906a 0x7e00f845e8033 0x1e5a22fc8511019)) (q (w 0x67c2d9479790a2 0x1ede0c787b68b67 0xf6a3ddc84f0f75 0x67c1f543db9066) (w 0x1ea60cb87a887d7 0x16ba3d5c1970f55 0x65c3d245af832e 0x1ef641087bc8f4b)))) (q (q (q (w 0x1f023dfc8450f7d 0x20b43e747c19072 0x1f4641e87d08f9f 0x1f623ebc8290fad) (w 0x21043ed47d99092 0x203641288308fb7 0x923f0c7e10fd9 0x281c19540259002)) (q (w 0x20c63678aa68fdb 0x20d60d4897105fd 0x217e17082df1349 0x21de1838301034e) (w 0xc44514803d039d 0x7c01188d0911b 0x17b2450c9070032 0x22e60f988b58d9a))) (q (q (w 0x17141758639070d 0x1ae4572830b0622 0x19da45ec615037e 0xc3a460c637096a) (w 0x1a9c3758a29070e 0x6fc1768310918b 0x23361d689669197 0x1c8a503c4131101)) (q (w 0x13f428084c7082a 0x2cd63008894954f 0x2012462c6931189 0x167a59bc36306d2) (w 0xf9259cc573095e 0x2cee2758929099a 0x17a259ec60110fd 0x2d063238b3f83e6))))) (q (q (q (q (w 0x2d0e36486150b62 0x2b3258dc2691635 0xf641e982bf0596 0x1b3c58c8330959b) (w 0x2d1e34186f0968b 0x13044d14b498b7a 0x6842df49a38986 0x136c07186890616)) (q (w 0x260c1804b4b89c6 0x1acc28a86da9307 0x77c4d24b4d8d82 0x74c1084b4f83b2) (w 0xafc12a4b518342 0xe2c1e842cb8596 0x2d560ee85d496a7 0x2c0a5abc1010f81))) (q (q (w 0xbac5674b5983ba 0x64c0c8821096b7 0x2d7e26880e096bb 0x40409c8b6185da) (w 0x2d96172832296c7 0x2d9e36782e913e9 0xe5a5b4c0e309bd 0x228211ec393047a)) (q (w 0x2940c143938af2 0x2dae0ee85d6872f 0x1f3a1c9c5810725 0x2db600c801f0046) (w 0xc925b7c08f0195 0xea41ea4b7183b6 0x2dd604a80c296e7 0x2dde30f86250de5)))) (q (q (q (w 0x1e423c3c78706e5 0x2de619c83950486 0x13c423b80450811 0x2dee35d811702e2) (w 0x1a3a5bec6250de1 0x1b9c37a4b7f85c6 0x1c1a5c1c35d1703 0x153c4504b858d8e)) (q (w 0xf841ee84da970f 0x2e2e3888b729713 0x1df25c6c1a10425 0x28aa15bc2b70e4e) (w 0x188c2de477d8342 0x2e3e34585d69457 0x2e46140827f064d 0x2df25c9c2810641))) (q (q (w 0x6441094b7d8c3e 0x96c37c4b958326 0x18c41fc89c2972f 0x2e6e1ab8b809733) (w 0x18c42318a1b0de1 0x2e7e02b85d6973b 0x2e86141827f1605 0x174a5d1c5ad0b79)) (q (w 0x2e7a5d2c4870916 0x160c3804b9f80aa 0xd061a08394974f 0x16ea5d4c6470cfd) (w 0x1b3c19a4bab8b5a 0x2ebe3238702975b 0x28aa5d8c5ad173d 0x96c3794a2b8c3e)))))))) (q (q (q (q (q (q (q (w 0x286c3794bb38c66 0x2ed6252843c9437 0x10fa5dbc04907c9 0x26bc5d94bb9895a) (w 0xc41094bb38c66 0x8c00f87be9777 0x9745cb4bbd8032 0x2efe3238706972f)) (q (w 0xf525e0c6cf0629 0x6645db4bc38e22 0x2db64578b6c976f 0x270a5e2c7110e01) (w 0x1c1a5e3c46308ca 0x188c2dd4bc98dc6 0x11cc2aa4bcb8c3e 0x12cc0634bcd89de))) (q (q (w 0x107c2504bcf8156 0x160405584b30c92 0x2c9c16683d48943 0x18d25e8c7110752) (w 0x1a025e9c7a30f8e 0xd9c4d24bd58c5e 0x2f6637286f497af 0x1de25edc6470bd1)) (q (w 0x17a25eec2a7055a 0x1f425efc64b03ee 0x23a40118019003e 0x2f8e3c8839897c3) (w 0x2d2a5f2c4a90b21 0xe3c1e44be787e6 0xd5c1c683c497d3 0x2fb6351870697d7)))) (q (q (q (w 0x136a5f7c4c90a21 0x2fc61f9850b097a 0x136a0a7c14f0a5d 0xe7c5934bf38982) (w 0xea43814bf58e22 0xb041cf8b1297ef 0x10ea589c711059a 0x16b42df4bf987ee)) (q (w 0x2ff623286f097f7 0x17e45ac84890bad 0x10225ffc1dd0b5a 0x300627684ef08e6) (w 0x312601c015020a 0x852602c0ab0966 0x1a8c2f441d783ae 0x183c38486470dfa))) (q (q (w 0x1bf435185e6980f 0x301c32383891813 0x2c9a603c7090c1e 0xda437a4c0b876e) (w 0x303e252858e981b 0x1c1a608c2e30641 0x12ac2c84c13892e 0xb3416082548957)) (q (w 0x305e31686fc982b 0x30660ce81990619 0xc4260bc629182d 0x10342884c1b8d4e) (w 0x307e1a98a22983b 0x4640124c219696 0xdf41854c23822e 0x20041be8c18984b))))) (q (q (q (q (w 0xc4c3828168984f 0x30a616180c68e0b 0x308a615c6e50de1 0x18ac2d94c23820a) (w 0x30b608284ee8b67 0x30be0d081dd0421 0x2772618c4d107d1 0x25c0b84c338c9a)) (q (w 0xb0c05480c6986b 0x193c1db86fe986f 0x45c50f830e9873 0x30f605280c29877) (w 0x163a4cec6bd1339 0x30fe2528437090e 0xf22620c3670795 0x18c42dd4ba19742))) (q (q (w 0x2e244594c4387e2 0x311e2c18706988b 0x2e92624c4750811 0x104421b4c4b8b5a) (w 0x313e5d2858e989b 0x24423cec79d0f8d 0x8ba1fcc63107f2 0x78419047c78406)) (q (w 0xc92629c38f18a3 0x12042e94c5583c6 0x313e6278c57890a 0xc2a62cc7cb0c89) (w 0xf7421b4c5b822e 0x191c33d4c5d87be 0xfcc5114c5f8c22 0x141e2bc850698c3)))) (q (q (q (w 0x2d02631c2610361 0x19042ea4b418c22 0x1bd437186830e0e 0x179c1c485e898cb) (w 0xd8c37943898d7a 0x177424b842a98cf 0x1b0428e86da8bbb 0x1564228855298d3)) (q (w 0x32401c80a088a3 0x6242c64039818e 0x1566084830e8aa7 0x5fc0be829d0165) (w 0x31b6385898498d7 0x2a42637c6b309dd 0x2a46389839f06f6 0x13ea638c4d50d5d))) (q (q (w 0x191c5894c738ab6 0x17c2154b138d8a 0x31de28d894098eb 0x31b263cc6370b8d) (w 0x31f62928c7b8d62 0x8024c2c70d1309 0xa6e032829b0bca 0x5ea2f2c07f0261)) (q (w 0x1c243704c7f8152 0xdfc57583769903 0x320e2ad858a95d7 0x4ba642c07f0f79) (w 0x184c3704c8780f2 0x2a741cf83d29913 0x17141a98a729917 0x2bf40e486ab0616)))))) (q (q (q (q (q (w 0x17ec4344c8d8d72 0x32360868c8c991f 0x170602485c1039d 0x258a648c61314a9) (w 0x1c441e94c938e22 0x325e57285c8992b 0x1c1a64cc7110e05 0x28a40e74c9b8542)) (q (w 0x327e04a80ca993b 0xc3a64dc6a71935 0x2a8c4844ca18d76 0x18e40e285c49947) (w 0x329e2d885c4994b 0x1294654c7470895 0x32b63848a7e9957 0x49a657c4bf1211))) (q (q (w 0x32ce0838cb180fe 0x27be30585b113dd 0x7f405482910185 0x32de264850c996b) (w 0x7dc3298b1d15a1 0x32e60e9832a963b 0x32b635e86b11959 0x170253fc6b114fd)) (q (w 0xfcc2df45c19452 0x32f62d685f71977 0x1c0265fc2cb07a1 0x15742c64cc18e1a) (w 0xd9c5cb83ca9987 0x14ae29584dc998b 0x331e0c981950641 0x2b12664c5b10d5d)))) (q (q (q (w 0x7741924ac58d66 0x333609e880a9997 0xf6a667c4a30871 0x2dac42e4cd181b6) (w 0x17cc30786191186 0x3342669c3e307be 0x148c35984ed158a 0x2b1662285370a7a)) (q (w 0x334266ac64f0e05 0x17d42e94cd1821e 0x1bf432086471186 0x335e45f83e307be) (w 0x1c445c488b30d6e 0xfc0934cd98d22 0x3344278814507b6 0x14dc66c8b891166))) (q (q (w 0x233c29f853d0a76 0x25e445f4cd9958a 0x181c300806910ba 0xf7c21b84390be6) (w 0x1484494443987ba 0x336e0c48ccc92f3 0x14dc29e8cd109d9 0x337e25c85a499bb)) (q (w 0x1adc4598a5f1999 0x1a4429d853f19ae 0x233c387888b05ba 0x1aec622453f958a) (w 0x337229fc53f10ea 0x14fe29f8c450a42 0xe3c05bc0b70e6d 0x2e6c66283c50796))))) (q (q (q (q (w 0x202c1b4859102a6 0x14fc45d8cdb027a 0x231c4178cd9113e 0x4cc4458443000a) (w 0x331405b83ca8a7f 0x6241b4859102a6 0x110c00288c7105e 0x110e3628bbe816f)) (q (w 0xf7c32285db1186 0x1dec3ea83e3088e 0xe2c463882f198a 0x11f239bc38d071e) (w 0x642a78401096e 0x1be404780ab0c5e 0x1cdc0c583bd0fd6 0xf6c1c581831192))) (q (q (w 0x1b8c05b880b0272 0xc6c18f855b0d1e 0xf841ef84ff09f6 0xe341c7813307c6) (w 0x60a05bcb891166 0x180c2df47378162 0x33360df830a958b 0x265a571c6c515c5)) (q (w 0x1b9c0c48b9704fe 0x1a3c1e283c30602 0xf8416e83631372 0x3c00288c7105e) (w 0x32c41ed499787c6 0x62c40587eb0272 0x62658ccd10312 0x30c06580ab096e)))) (q (q (q (w 0xacc3f5807f011e 0x217266bc2a51192 0x4e41ed8cd70666 0xf141a983691016) (w 0x265c43a8cb10792 0x14fc05b8c4509ae 0x2dfa05bc89f1116 0x145c49b4333867a)) (q (w 0x2e24459833d8992 0x311266bc8b71963 0xb743474cd98a2e 0x335a66dc3e307c2) (w 0x31da05bc8bb016e 0x132466884ed0d22 0x15b453c4cd78a36 0x16840348cce8adb))) (q (q (w 0xf741ef85710252 0xf741f08b690a36 0x4a253cccd71166 0xf7c4bd80e31382) (w 0xfc09449c187ba 0x27044598cd109d6 0x21724e0c5a10946 0x335e21d8ccf8c0e)) (q (w 0xf741ef80690106 0x22cc4bd80e3024e 0x13ec2ad89c10a42 0x22dc1ee83e107be) (w 0x4aa4e0c0b714f2 0x36c6228a798a42 0x270605b89c107b6 0x1c0a66ec5211889))))))) (q (q (q (q (q (q (w 0xf6a670c64d0ae6 0x12bc671c0230032 0x339e464846d19cb 0x339c674c70f130d) (w 0x14fc05b89c119ba 0x2706077898e816f 0x335a673c6b91195 0x1fac0938069010a)) (q (w 0xf741ef8439095a 0xf7c303843a8873 0x1b2c2864cd787ba 0xf740d48ac499d7) (w 0x174c4614ac587c6 0x1c4438186410c8e 0x181c27d855b0752 0xf841ef8517116e))) (q (q (w 0x38c0934ced87c6 0xf7445984df19df 0x181c21d806907c2 0x33b667683dd07be) (w 0x1c44678c2d312c5 0x33b6676885d19e7 0x4c267accd10255 0x33e621d8cf780d2)) (q (w 0x2daa67acced19e9 0x24ca67dc3e307be 0x33b40954cfd8ade 0x33d44598b69016e) (w 0x2de05b83dd07c2 0x230a672c4b519c9 0x15dc3814cf59616 0x19342c2870299ff)))) (q (q (q (w 0x340e371868e9a03 0x36e06d811507b5 0x26ea682c3610789 0x1432683c3e307ba) (w 0x142a684c50b092a 0x14644a04d0b8a2a 0x343604281269283 0x343e276847309dd)) (q (w 0x1faa5e6cbcd09d9 0x4c4034807f1772 0x148c1ee8a550be6 0x1fc50887ea9773) (w 0x37c5dc83e89a23 0x33442918bcd0d3e 0x37e35988bb1066 0x1fc688818b0fd5))) (q (q (w 0x1a7c6698a549773 0x2c8405b88cf1116 0x2dc46786b30a46 0x233c06f83db01b6) (w 0x37c09c853f016e 0x36e05b88cf0a7e 0x311206fc5ff19f5 0xacc1e440db81b6)) (q (w 0x334632085d29643 0x261c672c8c919c9 0x22da4c3c70b0a4a 0x156c2b88d1189f6) (w 0x1b82689c3e107be 0x261a68ac5250e32 0x36c05b88cf0a7e 0x36e2a484ea816f))))) (q (q (q (q (w 0x22fc683861910b9 0x261e30986d68a7f 0x1422669ccd31115 0x132468544218842) (w 0x1a5c36e4d078d82 0x345e38a86d69a17 0x16a268cc4070b91 0x1afc6034d1b896a)) (q (w 0x347629288ba980f 0x1b6434a86470711 0x347e38486bf0c1e 0x14ec24784b5003d) (w 0x60a29dc5a30b52 0x5242ba80af069a 0x22cc2a4854b003e 0x6c46485371712))) (q (q (w 0x232429d4d219176 0x347445d87151a42 0xb5457d453b816e 0x1f425184ad0fd6) (w 0x1b6435888be95f7 0x2bec21b85f30bee 0x21741ee83df0d7a 0x230c44580b701be)) (q (w 0x14ee384853b1a3e 0x324135834d1269 0x1fac05280c50306 0x10ec25184ad00d2) (w 0x232441983df18ba 0x7d4552493587ba 0x230c45f86c50c8e 0x181c2fd860110ba)))) (q (q (q (w 0x13ec2ad89350be6 0x4a249ac3e107be 0x2bee1ee83e116d2 0xf425b4c1110255) (w 0xdbc1804d1d873e 0x14f429b84ec9a43 0x32c449a88b68a7b 0x24d629d88cf016e)) (q (w 0x22da658c4a30b15 0x31cc2d14d238b06 0x31ce1f083df19da 0x349634d86a50a15) (w 0x42c43a8b371325 0x2bec07188b30222 0x335c42e4afb8252 0x335e034807d166f))) (q (q (w 0x33bc4bd4afb95f6 0x22dc29088b307ba 0x14ec4678afb0a36 0x24d445d888b016e) (w 0x14ec46780b719ae 0x42c1b7880a926b 0x4ba4bdc2dd0602 0x348266bccd719da)) (q (w 0x335c44f4d2785ba 0x2dc29d88cf126a 0x14ee0718a64816f 0xf841ef84df0876) (w 0x6fc188493587ba 0x34a638785a899af 0x15ac672c01f19c9 0x16a42d184b5095e)))))) (q (q (q (q (q (w 0x41459d4d2b9192 0x2bec0e48bb7080e 0x12d433785c50b86 0x1c6c44f88331a52) (w 0x337444586b91a56 0x34a42518c5c8cdf 0x230c66e85fb1a57 0x2172337c66f0b62)) (q (w 0x18544618d2d81be 0x222c3378d2f8c12 0x2d8607e8b608cdf 0x34aa698c4cd09d9) (w 0x337433788bf0c02 0x338e00f8ce28cdf 0xaf4116829707ad 0x34ce0c283ca9a57))) (q (q (w 0x339625788c919c9 0x339269ac5431889 0x13ec6914d3788da 0x34d469b8ce89a47) (w 0x338a337c66f19ba 0x15d42d34ce39192 0x34e62d885c89a6b 0x34ee1ee83df0875)) (q (w 0x34f625a854d1a51 0x15042ad85671a21 0xf841ef8cdb0dc6 0x34a467284cb016e) (w 0x19bc43a8d3d0a96 0x34a6622888b19ba 0x34f62b486e90a81 0x31ce6398cfd116d)))) (q (q (q (w 0x15d467ec56b19c5 0x38c275846b0b46 0x31cc44f83610602 0x31aa639c5a905ba) (w 0x4a402d8493017e 0x344c2d08c6b82fa 0x227c1b0830101c6 0x337405b8c730e26)) (q (w 0x34a44058c4505ba 0x19be445866f10ea 0x15cc69b870f0b4d 0x19bc2a1854919c6) (w 0x202a337ccdd188a 0x1c542d34c7394be 0x344e16e8a5e99bb 0x3442694c6190dc1))) (q (q (w 0x344c43a86b512b2 0x15342c988b31016 0x156c1f083df0a92 0x1c542d4459399ba) (w 0x19bc467888b0b26 0x202e2a28c728b27 0x338c405856b0b3d 0x22cc4ee82dd0c92)) (q (w 0x1ad435986b110ea 0x232435f860f0dae 0x1b8430c8d2c8b3f 0x233c445859f1186) (w 0x233c38a85930cde 0x133c28545938cde 0x27762f98d168b3f 0x3172639c0ff07b5))))) (q (q (q (q (w 0x128c33788cf13ba 0x37c46149dd8b26 0x19bc467888b0d7e 0x22cc16e880a81bf) (w 0x1ad4359854110ea 0x37c4ee86930d2e 0x233c05b888b19ca 0x33f206fc5930cde)) (q (w 0x37e2c980df091e 0x233c06f8d2910b9 0x19bc46787150cde 0x233c2928593096a) (w 0xd8c17f40df8cde 0x19be1c5817e8b27 0x31ca405c1090255 0x334c64049dd821e))) (q (q (w 0x31cc2918c4498e7 0x334e04b80ca98e7 0x1d043c44cdd896e 0x3396071899299c7) (w 0xf1267ec2050c35 0x265c44f4d118312 0x13ec19e88b69a2f 0x248a696c3e107be)) (q (w 0xea468b4d378992 0x222c06f88bb0716 0x265c18f85da9a2f 0x1904323889f1186) (w 0xf7c38087070e22 0x222c06f88bb07c6 0x345c0bf45db8ab6 0x2dc69689978ab6)))) (q (q (q (w 0x2bec44f4d1789ae 0x222c20283db0872 0x31cc46780df1176 0x2dc5b085170222) (w 0xfc2044afb95d2 0x2ba46878afb0252 0x13ec45b85170992 0x1aec08883e107be)) (q (w 0xf6c266872e9a5b 0xea402d889f1772 0x2dc0bf817d0252 0x156c08880df1176) (w 0x16c0934d3f9a5a 0xf6c5dc81269a83 0x10e444f872f1a82 0x156c69f84e502fa))) (q (q (w 0x345c43a81111a5a 0x233c06f88bb016e 0x20c1ed443998e6 0x136c45944e580fa) (w 0x10e61ee83e10872 0x1ae411a88cb09c9 0x18044674bb9837e 0x25141ed4d1798e6)) (q (w 0x139451d82eb0462 0x232c572831104d2 0x22fc0df8ccd1772 0x22cc08886bb1a2e) (w 0x17cc46488331712 0x251663988cf199e 0x2a46a081fd0bd1 0x156c0be86c50c8e))))))))) (q (q (q (q (q (q (q (q (w 0x2bec2d888b709f6 0xf8442e8cfb1186 0x1fac6978111016e 0xf744458437095a) (w 0x2bee06f88bb07be 0x1fac57d82d51771 0x4446978437095a 0x22ec44583dd07be)) (q (w 0x16241e247eb81be 0x1c9c44f8c5d071e 0x1bd449486e719da 0xc443ad83530d5a) (w 0x20bc10281b10616 0xbdc21c8005118e 0x16fc0d086bb0222 0xf741f185bb0c66))) (q (q (w 0x222c69687eb117e 0x31cc46780df1176 0xf2221ccb891166 0x34ec2c4820d0cde) (w 0x34fc676889f18ba 0x34b42ad843910ba 0x37c45d85bf016e 0x1fac45f83dd07c6)) (q (w 0x31cc4678b891166 0x38c4bd40df928a 0x37c43a8b891166 0x33dc69d44399116) (w 0x265c27d44398872 0xf7c21c8517116e 0x2e2445980b707c2 0x1c1a05bc0df10ea)))) (q (q (q (w 0xc941c585db1a46 0x191c2f481d31372 0x22fc37185b10d8a 0x17ec3008cdb1186) (w 0x2e2416e83e107be 0x233c44580df10ea 0x2de05b85f318e6 0x37e088851712c9)) (q (w 0x25da21cc4cf13c9 0x8cc198832b05de 0x230c42e81f30462 0x2dc46485fb0c0e) (w 0x19be17883308bb7 0x230c42e81f309ca 0x1fae05b85fb0c0e 0x22cc07f84e5166d))) (q (q (w 0xf8409580e309be 0x1396097806907ba 0x139446786c3158d 0x1a409744e5816e) (w 0x13942f9888b9a76 0x231e1c583c289cb 0x1fb2494c18b0795 0x2dc4648833075a)) (q (w 0x259631c85c6928b 0x1a4c1d686390b85 0x1c3c32386fd0e06 0x2dc36688c91066) (w 0xf7c27d855b0b62 0x146c45b860907c2 0x9524bbc4e51176 0x17a4527863903ee))))) (q (q (q (q (w 0x149c35b86470b86 0x2dc36688c91066 0x139430486d10b62 0x156c27a89770b0e) (w 0x25ee66c84e492ef 0x25ec45b897709f5 0x17224bbc3e107be 0x182c4f7894504e6)) (q (w 0x16c44bb88cf0d62 0x176e3f585da8c17 0x79403b87350ed9 0x2c002820b0172) (w 0x24d2002c0b7062e 0xa2432240b98bf6 0x1eb42eb85d30fd7 0xf7c27f81210e9a))) (q (q (w 0x3c00583e1088e 0x17ec05b831707c6 0x2e44598517116e 0x3e364871e8017) (w 0x1c04383865b0b85 0x24f435386990d56 0x13ec2ad86c9076a 0x2e605b83e107be)) (q (w 0x182c461800b09c9 0x22dc30980b8888f 0x139422388cf0a3a 0x74c0f98cf48173) (w 0x156c3238a6e888f 0x230c27d80b70d9a 0x182e1f083df09cb 0x2c2c3d6c1d31271)))) (q (q (q (w 0x182c2fa80b707be 0x1acc29186da8c17 0xf7c3d685d6926b 0x25162fb80b707c6) (w 0x230c3078a551889 0x182c46786c3128a 0x2e605c88bf016e 0x22dc4a2c5170255)) (q (w 0x17c09749778172 0x1324286897713ba 0x22dc05b86cf0a2e 0x14fa05ccc450172) (w 0x7cc198453f8be6 0x44435d831092ef 0x265e38a8a8692f7 0x233c361853f14a9))) (q (q (w 0x14fe2da80b7158a 0x2796361861914a9 0xa2400288c70655 0x174c2eb8c5d03a6) (w 0x17cc30888c31a76 0x1605b83e307be 0x111e05b83df088d 0x8b41c582a50785)) (q (w 0x16fc0d084470656 0x180405b83e307ba 0x21744f288cf000a 0x22da002c0b70a7e) (w 0x1b3c46783dd8c16 0x1240e783ab13ca 0x44435d897b1452 0x227c002887505d2)))))) (q (q (q (q (q (w 0x2e405b88c91066 0x25ac4ee40058b6a 0x22dc28b812b016e 0x2dc4f288cf0c16) (w 0x111e3678a608173 0x14fe36187171269 0x14fc46786031115 0x1405c885d016e)) (q (w 0xf7628b83dc8c17 0x1429f88cf0c16 0x2b1443a4005816e 0x2e442e812b0222) (w 0x25244ba40b987ba 0x2dc1b1836910ea 0x233a1eec35309ae 0xf7444f853f0172))) (q (q (w 0x3242002c0b7000a 0x2c44540b98d86 0x17cc30488c307bb 0x22fc05b80b9119e) (w 0x2c272460b800a 0xf841ef8517116e 0x1445f80b9119e 0x233c2ed888b016e)) (q (w 0x1445f80b70172 0x17ec1ee400b8c16 0x233c00586cd1186 0x2dc00288bf0172) (w 0x11ac33d4005988a 0x2e635c83108017 0x3f418843dd85d2 0x1bf2272c6b9037e)))) (q (q (q (w 0x9c40e545db8ade 0x222e2fd85d28c17 0xf72461c6390b89 0xd8c1e24975837e) (w 0x11342578c3293bb 0x247c19249e58e1e 0x6401187c093df 0x2d6a530c8dd003e)) (q (w 0x277c50f8a6f875e 0x2a1e16782c304aa 0x2b1607e810d0f81 0x142428584251861) (w 0x41c3e04ac78d96 0x33c4d24afb81f6 0xc846298325071a 0x6fc175830c966f))) (q (q (w 0xae615c894e96b7 0x179a4a7c6cd0659 0x1b2c2144bb98d8a 0x17ba618c5e90bd6) (w 0x30ce32385ef8d8a 0x792622c0490395 0x31762e985d70512 0x1cb2639c5b11171)) (q (w 0x1cba648c0e901e2 0x522082c4cd020a 0xd1412a4ccf869a 0x336e534832a99b3) (w 0x141a42fc85f0601 0x5f2283c6c7099e 0xdb437a4ccf999e 0x107c24e851099db))))) (q (q (q (q (w 0x149c0954cf58166 0x13ec216858a99ef 0x345e25f8a2319f7 0x31ca691c51b0a11) (w 0x2dc40d94c738c1a 0x1dd4394875f023e 0x98437c4d2d8ef2 0x34ee1b682ff1a5f)) (q (w 0xddc57586a71591 0x1b241d2871307a6 0xc9402c84fe9593 0x6542c94aeb823e) (w 0x83c40f4d3f8322 0x350669f8822841f 0x1eda6a1c4bf0d1d 0x232e03e80831196))) (q (q (w 0x2bf26a2c40d0a01 0x104c2eb4d47821a 0x352e1c583c49a93 0x35260cb81931a91) (w 0x20c26a6c52315b9 0x2b7441b45e38bc6 0x6442df83ed07e6 0xfcc41b4d4f832e)) (q (w 0x354e51483b09aa3 0x348a6aac7110dfd 0x64465d4d238ade 0xda45114d57832e) (w 0x3f408687b69ab3 0x3576389883e9ab7 0x207a552c1f71549 0x12e40644d5f8c0e)))) (q (q (q (w 0x358e21884e29ac3 0xc426b2cd49108d 0x356c0954d678d5a 0x35ae097807d1ad3) (w 0x211a6b6c5fd1a91 0x1ad46344d6f8bfa 0x19042ad87029ae3 0x35d638486d89ae7)) (q (w 0x11d42034d778c32 0x35ee35285109af3 0x1c246b84d7d8e0e 0x65c0ca8d429aff) (w 0x35963078d649a87 0x35fe2f98d7f1076 0x35d26b2c5f31ac9 0x35fc35a8d758d7a))) (q (q (w 0x44449088369aff 0x4e43974d8181c6 0x36160c58a109b07 0x1c1a3efcd0d0fbe) (w 0x6542ad84f71a06 0xefc323858d032e 0x181c6b68b5d108e 0xc946c087df103e)) (q (w 0x64c663838b032a 0x2cac4138d7f10a6 0x1b146b688469a07 0x340e6bf88531a06) (w 0x360468187df103d 0x20c03e87b68fbf 0x1b143804d03824e 0x1b8c6b6870f108e))))))) (q (q (q (q (q (q (w 0x15dc663838b1a86 0x2cac4138d7f10a6 0x210a6c3c7df107e 0xbb42728d899366) (w 0x12fc6c3881f1a06 0x14846b54d039b02 0x1f7c41f8d03106e 0x1c3c5d788469a07)) (q (w 0x331c1c58d6d0aee 0x35fc4298d03103e 0x1f7c41f8b2b104e 0x1f7c2b7883a8fbf) (w 0x35fc2fd88529a07 0x160c6be4d6b908e 0xe2c320840d0d8e 0x35ac66385d50bae))) (q (q (w 0x209c0cb8193108e 0x35ae3ef883b1656 0x16342c884830ac9 0x1a3c37a84c1077a) (w 0x20dc3dc8bbf0dc6 0x48c19e85830ea2 0x20fc1928cc70716 0x3400481950326)) (q (w 0x1b2c5958827032e 0x263ef883b1ad6 0x35ac0c78ac3158d 0x340c3ef883b0a36) (w 0x180461040098012 0x7bc50e400d87e6 0x33340df88cb0462 0x3442186b90c1a)))) (q (q (q (w 0x63c6b48517106e 0x20ac6bf8853109a 0x15962128d5b0012 0x357c3efca651729) (w 0x10946ad8565103e 0x20fa2b2cd7f10a6 0x156c28d84350b16 0x20dc288850d09c6)) (q (w 0x1f7c5ca80e30222 0x2efe6bf88530c0e 0x17142e48637080d 0x18342d881bf191a) (w 0x20dc6ab88430d72 0x210c1be8ccc991b 0x343c6a785310aaa 0x1aec088851701be))) (q (q (w 0x207c004882b191a 0x161c3658565177e 0x20fc36585650a22 0x232a06fc6cb18ee) (w 0x8d40fa883f9ab6 0xb4c57886b9037e 0x37c2f986011086 0x35fc4298bbf103e)) (q (w 0x1594004882b0d96 0x1f7c0df881e81bf 0x210c26e80e30622 0x15966bf8853001a) (w 0x8b418881f51ab5 0x181c40f82d3037e 0x3442185650be6 0x1ab425e84c9106e))))) (q (q (q (q (w 0x35fc42980df0d2e 0x95206fc0091056 0x7bc31c8a1d16b6 0x16c40df822d0b8a) (w 0x210c40f82d30d72 0x63c2f986010c0e 0x20ac6bf8853109a 0x1c441eb45658012)) (q (w 0xb4c663838b1197 0x244158b2b104e 0x15946c087de977f 0x2efc40f80df1076) (w 0x17ac2468c3081bf 0x1ae41ba8b5a8acb 0x1ae403e883e8bd7 0x17ac15c8615046a))) (q (q (w 0x20ac426818f037e 0x17f43ef40098012 0x35fc42980df108e 0x4446b188368fbf) (w 0x2e542eb87df01c6 0x207c2fe81970326 0x214c06f88470012 0x2b7c50e40099afe)) (q (w 0x35423efcc8b153a 0x6442df83ed15d2 0x2442185f5032e 0x35fc42980df108e) (w 0x20fc209883a907f 0x2442185f50bae 0x35fc42980df108e 0x1ffa004c1970326)))) (q (q (q (w 0x38c085830506de 0x244118191032a 0x65e1d284d281bf 0x125e2f484970851) (w 0x1eda41fc07d024d 0x49c198808305e2 0x1ede36681f3107e 0x83a54ec5fb1a91)) (q (w 0xe2c1e882a505a6 0x64c0938069198e 0x84a107c82b0322 0x1edc034881f0c0e) (w 0x211c0c88193024e 0x14fc4294193953a 0xd4c10788270326 0x37c69f82ff1056))) (q (q (w 0x2441188370322 0x246a040df832a 0x20c0dc82348327 0x2c4c6b7881e841f) (w 0x1ac46c4453f85a6 0x1c2406f84bf0db2 0x2e2a3dbcd650d7a 0xbfc41583530a7e)) (q (w 0x21340c781950326 0x14fe00488230322 0x156c2af8d5d0e01 0xfbc3c2840f09f6) (w 0x211c26d86c50f22 0x1b946a4882b072a 0x14fc6a181930dc6 0x1edc4298cc70716)))))) (q (q (q (q (q (w 0x212c417823f0476 0xcb206fc0df097e 0xe8c64a423b85de 0x20ac29fc353047f) (w 0x6440ca819305fe 0x37c41380091046 0x1e1616983d081bf 0x2a923dbc2bb1509)) (q (w 0x147449b482f8d9a 0x212e3028d56908f 0x210a49bc1f30855 0x2972421c6131096) (w 0x1c5c06f883b0c32 0x20ea425c1931056 0x20ac38b80df14ba 0x1a644184a5d8326))) (q (q (w 0x210c52e48318d2e 0x20da421c84b103e 0x20ac38b8843169a 0x37e06f883b0326) (w 0x20aa024c049080d 0xd4c15283bb07aa 0x12e42d348378716 0x64c145882a9077)) (q (w 0x21340c789d49087 0x2d720c7c1931056 0x209c66388370c0e 0x1ffc421881f031e) (w 0x65417f835306de 0x208c06f88530322 0x1a421f40098012 0x63e233843e81bf)))) (q (q (q (w 0x240c987111055 0x6461f187aa8013 0x1ea20c9c3e30f49 0xf8c2d7419587c6) (w 0x16be0888ac487c7 0x2c2a3d2c70f1671 0x17d458147a98bea 0x1ffe2fa8bb08f57)) (q (w 0x2d0240fc2d71715 0x1b044a048238d8a 0x20ae35e8cc0904f 0x256a41bc6cf196d) (w 0x17d45d148438d9e 0x213635d8c029097 0x2cea429c45913c9 0x1aec61d49418222))) (q (q (w 0x1f7e38887de92b7 0x33d24f2c6cd1639 0x17e45ac4a5d8d96 0x2a9612c8bb2953b) (w 0x1392562c6cf0a21 0x133442644e585da 0x27961d989e4909b 0x2b7e2fe860311ed)) (q (w 0x26ea585c1a912a1 0x181c64749bb8b5a 0x2cee2fa89ba963b 0xce40678b9f1349) (w 0x84418182ff0502 0x77416e89b9064a 0x96c17f49a58012 0x77416e89a50422))))) (q (q (q (q (w 0x96c014830284b7 0x84c18b80b705ba 0x16b40ee85f904b7 0x269654e86210352) (w 0x26ca5a0c1af0605 0x1c3c66f4b59897e 0x2d760ee8b3296b7 0x1a8456e85c112f5)) (q (w 0x148c08886db0d3e 0xce419d83208b83 0x285650a85d4972b 0xfa25d1c2830502) (w 0x1ab401e888d00fa 0x104c2e9488d8332 0x2ef25d9c5ad1763 0x146c41d4bbd91f6))) (q (q (w 0x1a2426e4bbf8ade 0x30ee02881e49807 0x322e00d80130235 0x32363c187af0ac1) (w 0x323e36384cf0a21 0x32de08e82e50649 0x2f5a660ca0309b5 0x137426d86f50066)) (q (w 0x1cfc0794bd78012 0x10f2663c0090e3a 0x337e207892b0906 0x6d267ac2590369) (w 0x3f40954d038eb6 0x1aec64e897a9a7f 0x14840984c9d8222 0x12b40c385909a83)))) (q (q (q (w 0x352604181269a87 0x15542784d4f8222 0x3546227845b07ca 0x35426abc2d30455) (w 0x6743568d51907e 0x1aec27281bf0622 0x356e1be8d4f0222 0x67435682ed1aa1)) (q (w 0x353c08886bb0622 0x22340934d5186fa 0x10242aa84f1099a 0x44435d845308ba) (w 0x444093488d86fa 0xae41cf88ca9abb 0x356c6a88199111a 0x22366a7837b06ea))) (q (q (w 0xa2a6a7c6530e0d 0x2a2a145c88d0e22 0x223636285f10c52 0x7c00c80230fc1) (w 0x47c6634a8b8ff6 0x15bc2884d51823a 0x15342d24d5b8d8e 0xea454b4d5f896a)) (q (w 0x35961b386f49ac7 0x3362541c3b71505 0x5ac0b6829d04ea 0x48a13ac17f02fa) (w 0x3366191832100aa 0x13c26b4c05f0a11 0x270a6b5c6950d52 0x2443b49c38bea)))))))) (q (q (q (q (q (q (q (w 0x2d3e0048b4e90ef 0x4238ec0090e39 0x2439040118012 0x268e00489a28e43) (w 0x1c8a396c0090e59 0x2439447238012 0x1de600487788e53 0x1dd23bdc0090ef5)) (q (w 0x2439347758012 0x1dc600487708e4f 0x2a9a121c0090485 0x243a74aa78012) (w 0x2f760048bdc8e9f 0x2de215bc009056d 0x2459b4b798012 0x217e004885e966f))) (q (q (w 0x34b2648c0091921 0x145c47540098012 0x7c41194d2d8a46 0x14744694d6d80fa) (w 0x3ec08388d09adf 0x1ca43b681e69aff 0x361e39487789b03 0x2e7c394876d03c9)) (q (w 0x105c2eb4d89819e 0x363639187cc9b17 0x35be3688d2d1add 0x8aa6c7c5cd0661) (w 0x99c33d4d91810a 0x1ca43b14d9384e6 0x1da40f24d958366 0x1f409741e58eea)))) (q (q (q (w 0x6400f87da9b2f 0x112a6ccc8f30046 0xe345ee4d9b8e5a 0x10da6cec3c50796) (w 0x17526cfc4a5081e 0x142a6d0c3250d16 0x6a41814da38d9e 0x1b94318874e9b4b)) (q (w 0x369e37a86f90dce 0x36a6119803d0459 0x5c26d5c51b0b51 0x282a6d6c27904ee) (w 0x36be2f78a0b8336 0xcba6b4cd690251 0x14226d8c6ad0d3e 0x36526d9cac70856))) (q (q (w 0x365617f83010062 0x104c20a8c910329 0x251e39089469b6b 0xbfa5f1c24317c5) (w 0x10942f64db7835a 0x331a6dcc6cb03ea 0x12944d14dbb819e 0xfbc1fa859109ba)) (q (w 0x157c2ae87a69b7b 0x27260f589c89b7f 0x3706361832b065e 0x272619589c91199) (w 0x1c1a6e1c0ef1485 0x1b1c60b4dc5875a 0x39c1f78d9a9b8f 0x12fc49084db01da))))) (q (q (q (q (w 0x25da6e4c415081e 0x46427849778d9a 0x1a2c4e94dcb8d76 0x7cc2f849d38606) (w 0x373e169886c9b9b 0x114c2e180490b89 0x17c2024c62b0c4e 0x181c6e74dd183a6)) (q (w 0x37561b7881a9ba7 0x264a6ebc05f0851 0x171c47d4dd99baa 0x2cfe3668b3e9bb7) (w 0x23ec6eec6090bd1 0x37860d482169bbf 0x378e2f480650bcd 0x226a6f2c62b0c52))) (q (q (w 0x248446e4de796ba 0xc826f4c0e30222 0x37a40954deb83ba 0x37be0ee82149bdb) (w 0x27ca6f5c2dd1bd5 0x1164229862905ae 0x17f46e749f38c4e 0x37c634b85109b9f)) (q (w 0x1b844f9851f0091 0x27ce38b86b10c26 0x226a54cc1a11531 0x74c0ee8df38656) (w 0xea41528075042a 0x116416b8a8b10da 0x241c6e7845308ba 0x15440b849f393e6)))) (q (q (q (w 0x37d6196889a9b9f 0x33fa4f9c9f311f5 0x37a41884df78c52 0x8440d081a9110a) (w 0x3fc3cb4df9854a 0x226c0ee8df89bf7 0x1a8436386c911d2 0x21b42fc86ff0d22)) (q (w 0x27cc31686290752 0x43c6a049f38e22 0x27ce16989f29bf3 0x101a6fec6c50dfd) (w 0x1ae418585cb008e 0x37fe315862708a6 0x3782700c1a91109 0x17cc3048bbd00ea))) (q (q (w 0x380e22e845908a6 0x17a447d86910b89 0x85c0e981a10352 0xa946e98075042a) (w 0x21b416b8a8b0c4e 0x24041c4890705a6 0x116422e862b13e6 0x170a6e9c62908a6)) (q (w 0x1a3a622c5c5188a 0x380c5454e05898e 0x116422982a505ae 0x380e4f9890108ba) (w 0x49a703c13302fd 0x25bc3cb4e09820e 0x374c701886c92df 0x380e08e84fc9ba7)))))) (q (q (q (q (q (w 0x8526e9c2d31ba5 0xea45824e0b80ea 0x374c44289f31202 0x3f408687969c1b) (w 0x384603181829c1f 0x522709c0610305 0x2f4093810901fa 0x93c0bf81830166)) (q (w 0xea422e845904a6 0x2b0c69f83e6817b 0x10a442880bd0a06 0x3fc09540bd88b2) (w 0x2f46e988849c2b 0x24ac2ad8e10817b 0x1094474840d0752 0x385e4f98901017a))) (q (q (w 0x17c6e98d5d1109 0x2f670b88dd017a 0x8840fe805d024d 0x93c31485f10bce) (w 0x2f44f989010c56 0x374c44281111c1a 0x35764f989010d8a 0x37fc70bc3f311f5)) (q (w 0x17cc10881a109c6 0x179c110886d054a 0x237436285f103a6 0x18a44f989011aba) (w 0x221407180bd0c56 0xf3c6fe4d5d9ba6 0x18a41d4862d1aba 0x17409389f31202)))) (q (q (q (w 0x17c42f3822103fa 0x93c3148e0d0d8a 0x2f44f989010c56 0xf3e07f812c817b) (w 0xe2631586290711 0x12fc35786bb11b9 0x27ce315862d097a 0x189c25c870f0ced)) (q (w 0x2f416c8d5d8c52 0x10a26e9c24f0496 0x376a706c45909ea 0x376e31383ed07e6) (w 0x18b421485030e3d 0x28b238fc4590c52 0x7f2516c6290c5a 0x18a42f48de50e3e))) (q (q (w 0x1c7e362824f0c56 0x386631586291771 0xf9a706cde51c19 0x386e094810701f6) (w 0x62470ec3690795 0x8540348e1b1036 0x17a46f281d30c0e 0x23cc70c871f0d8a)) (q (w 0x18a41c489071ba6 0x22bc152862b10a2 0x38721c4c0bd10da 0x1c7e05e88af054a) (w 0x62447985711075 0xe2433982d90e3e 0x2f4457824f0496 0x134417885e28e3f))))) (q (q (q (q (w 0x206c70d807f07ce 0x92c16c88510e3e 0x10941c480bd049e 0x12944d184da8bc7) (w 0x10dc03680730952 0x145c46e83f30876 0x10342f1851b11e6 0x17cc43688c90c3a)) (q (w 0x178e1c4860911f6 0xf0c1f983531695 0xcbc4bd838b11ba 0x6840d4888505d2) (w 0x2f445782a50422 0x178c2f881d311f6 0x1824366862b0c52 0x178e43683890be6))) (q (q (w 0x237438fc2e91939 0x10ec0d483f3110a 0x2d2e47d886d042e 0x1a34170894709fd) (w 0x1c7c442836305fe 0x1c7c70083171192 0x2d2c0398b5911ba 0x10342148013009a)) (q (w 0x2f445782a508b2 0x1c7e47488fb10da 0x27cc4bd89b311b9 0x6840d4888505d2) (w 0x1c7c2f881d30422 0x18a436685e311d2 0x17cc43682a50c56 0x178e1c4860911f6)))) (q (q (q (w 0x37f238fc3631069 0x26cc34683210716 0x23a436585f103a6 0x18ac314862d16b2) (w 0x23ec2f1889b0ce6 0x23ea5a5c3890c12 0xe243048c9d9366 0x12945df88f29ba7)) (q (w 0x1b4464861d1346 0x2d644748dd300e6 0x103421d8437178e 0x17cc16c83f31696) (w 0xe2430488fb0ce6 0x21b412780bd0496 0xb740d485929697 0x13ec2ad86fc978f))) (q (q (w 0x18a4316840d0bc2 0x231c6fe45e191d2 0x19cc15286290c5a 0x374e05e8389115e) (w 0x19c3a784c50bc1 0x2e7425281d303aa 0x23c2c583210f2e 0x23a447982db0182)) (q (w 0x15dc382810502d2 0x156c0bb81790b06 0x1b146fe86fd0716 0x232430e86290c5a) (w 0xd9c35d85f305b2 0xda440d811706ae 0x2f1c4428dd306a6 0x178c44d8b4b11ba))))))) (q (q (q (q (q (q (w 0xe24339860911f6 0x22bc436824f0496 0xe2630880c1817a 0x17860c582d50ff5) (w 0x93c47d89430b89 0x178e315862704a6 0x1c163158629167d 0xc2c59fc1091035)) (q (w 0x4043cb4b4b910a 0xda4185881b0226 0x1c1c1c583c306a6 0xa94314862d0d8a) (w 0x8640fa80bd115e 0x18ac3148aef0182 0x38061b183c29ba7 0x386605e88af054a))) (q (q (w 0x18b41c586c50e0d 0x38644424e1b8c52 0x3043088e1b1ba6 0x1941c48aee9ba7) (w 0x374a70cc62b0c52 0x116470c84290b06 0x18a43668dcc9ba7 0xe242f74dcd8c56)) (q (w 0x8845dc43898c52 0x30431586290712 0xe260878dfa8183 0x23ca060cdd30181) (w 0xda440d4dd38bc2 0x22bc2acc3530ab2 0x2b5c4804dfb817a 0x1a846fd8a210182)))) (q (q (q (w 0x386634886c711d2 0x23a470c831f1665 0x178c364889b0d8e 0x386606089010d22) (w 0xa9470c85590785 0x2f445786910d42 0x13fc20c8da68ab3 0xc940f18723098e)) (q (w 0x106630e87751192 0x106408f831f166d 0xc041c681ad035e 0x232430e83c305fe) (w 0x240416e8c53054a 0x106605e88af0182 0x386605e88af06c6 0x23ec2e281a10b25))) (q (q (w 0x156444282dd1c32 0x1b1c36488e91136 0x22bc31586270d22 0xb746fa4559817a) (w 0x37d60d082ff05b6 0x1adc1f68a2311b9 0xe2c6fa85c50b8e 0xa9431586270786)) (q (w 0x15641b180bd115e 0x23726fac0bd115e 0xd8c4574e199bb6 0x128c4da4e1d817a) (w 0x38861c7874e9c3f 0x388e314862d188d 0x15bc3834e258716 0xf0a713c6290c5a))))) (q (q (q (q (w 0x15641528e1d1c4a 0x1bfa714c0bd115e 0x18b41c58e2b8e1e 0x22bc1528e010c52) (w 0x17841e44e2d817a 0x2f445782a50bc3 0x37ca716ce2d11e6 0x38b41c58e1d0832)) (q (w 0x37d447d8e2911d2 0x42468644198ab2 0x6240c5881b0ff6 0x2f445782a50796) (w 0x18b4383857711e6 0x106444285590c52 0x2f445782a5118e 0x23ec35c85e2918f))) (q (q (w 0x1ea427c83268bc7 0x1a3c1728bd69be7 0x2f445788c90c3a 0x30448081e303c2) (w 0x16f41fd81b097af 0x1d7c5eb86ef1386 0x18746f981e10eea 0x30448085f50b5a)) (q (w 0x2f4457835706ce 0x30448082051212 0x15dc2c688f29387 0xe2c1de87070ab6) (w 0x22bc314862d1386 0x2374198889b017a 0x221434c86bb13e6 0x2f5e17483309387)))) (q (q (q (w 0x37ec09383090461 0x23a42f188c71386 0xc262ac8419110a 0xc2401d807d0f2d) (w 0xd4c4e18dfb05da 0x178c2ac88e9118e 0x206a01dc419110a 0x1fec0c28309929a)) (q (w 0xa9471283c905aa 0x156444280bd115e 0x1fea463c03b0832 0x42440d8185010a) (w 0xf0c1e483530616 0xec46382251c4a 0xa942ac8419110a 0x389201dc0bd115e))) (q (q (w 0x1b1c2ed42258d8e 0x380220cc6290c5a 0x27b437f88850716 0x1af415286290c5a) (w 0x1c242acc0bd115e 0xe1a01dc03b120e 0x176e18683110212 0x231e16f82e1169d)) (q (w 0xbfa4e1c6b70b89 0xd9c3a74df3834e 0x37ee1f989ba9beb 0x23ea714c7211295) (w 0x17144748e2d9666 0x18ac31386910d8e 0x1c84209894a9c5f 0xc8434582e50bae)))))) (q (q (q (q (q (w 0x2404464838b064e 0x328a4a5c89b0182 0x160c4744ca38826 0x252c383855b1946) (w 0x68403680731c5e 0x226c0ee8211042a 0xa94314862d1272 0x304480886d0bfa)) (q (w 0x47c5654e2f8076 0x320c37e4acb8836 0x128c314862d0d7a 0x18a431387090cee) (w 0x35744798e2f120e 0x93c125803b05b2 0x1cc4a5403b817a 0x226c0ee8def00da))) (q (q (w 0x30448082a5076a 0x35760ee8ca29297 0x1b242ad88e91136 0x18b437f87030d8e) (w 0x24044a58e2f8c52 0x252e01d85f30182 0x221259fc189167d 0x23741e1836312f6)) (q (w 0x328c280892b063e 0x156c474889b0826 0x1c0c35086c70d92 0xa94314862d0dfe) (w 0x2f445780c11202 0x38c41c585e09c63 0x17cc05e88af054a 0xec4a5886d044e)))) (q (q (q (w 0x252e07d87968bc3 0x1782718c0fb1a19 0xea2f0c03b0ce6 0x185401d4e338ce6) (w 0x1b241da8a969c6b 0xd8c1b48b4a952f 0x22bc15283c306a6 0xe2c67f4b4b817a)) (q (w 0x2e3c1904e378c52 0x240444d8b8f83ba 0x13ea71cce370182 0x1e43cb4e3b8d1a) (w 0x14845248ac3025e 0x13ec25f88dd0d6e 0x1bf42ad862b0c5a 0x18a43168e390d92))) (q (q (w 0x240420c88e90826 0x38d443682d90182 0x17cc05e824f0496 0x17844798e330076) (w 0x1b44060861a85b3 0x221462d881a9587 0xf0c1a9836306d2 0x2f44578e37054a)) (q (w 0x316c5ac88dc98b7 0x23a401d8ac3044e 0x17844798e330832 0x29d201dc2d911f6) (w 0x38cc01d89070d7a 0x18a431685e111e6 0x1a44350830c8077 0x143463a8128844f))))) (q (q (q (q (w 0x1786074894685b3 0x80220cc70f0831 0x20da10fc05d043e 0x20de10081ff00ca) (w 0x2b1253ac0650a19 0x29d4101842b0b06 0x30401d8459049e 0x29d628b84c90d8e)) (q (w 0x28b4383899b1135 0xec0e986290c5a 0x8642e24ac38ab6 0x1b240ff8c5b8442) (w 0x23ec34586b71586 0x93c6518b330bae 0xec0e9862b0c4e 0x30448084130bf6))) (q (q (w 0x18ac3138c5a9587 0x2b0c4744c5b8076 0x1942154a7594ea 0x88410c85c69587) (w 0x38ce2fd890098eb 0x38d628d841311d1 0x6843878e371695 0x74c15285fd0422)) (q (w 0x38e606089010076 0x38dc09885970e0d 0x137c1e180e30716 0x18a431684bf06c6) (w 0x87c05e88af054a 0x29d446e80c1049e 0x31d41f68c5b0d22 0x189c01d8e3910da)))) (q (q (q (w 0xf0c1c58e268b2f 0x1a442cb836311d2 0x8842f18c5b110a 0x22bc1528e3910da) (w 0x165e47d803b017a 0x10342098d2311d1 0xec0e985970f52 0x165e47980c11202)) (q (w 0x6845a5838b1c5d 0x88443682110ce6 0x17ec01d81d3054a 0xbfa5a5c0c11202) (w 0x1a1c6ed8c758342 0x22141b186f51446 0x23745a580490d72 0x2d2e05e88af14ea))) (q (q (w 0x10fc399818b00ed 0x387425487210796 0x26cc0d789a30986 0x8141f984170b7e) (w 0x237415288c90c3a 0x2c0c24485ad14ea 0x22bc2cb85f50f52 0x24045a588fb017a)) (q (w 0x21b401d81d30182 0xec0e982a5138e 0x24045a588fb0bea 0x29d470c4e1d8182) (w 0x386601d82210432 0x237418580e313e1 0x22145a588fb14ea 0x389e01d82191c3a)))))))))) (q (q (q (q (w 0x389c1a98e191445 0xc2253aca7511ba 0x87c05e88af0312 0xc2612780c10076) (w 0xce43bd87d50c89 0xc241e583c9051a 0x29d44368211034a 0xa9430e8e1d110a)) (q (w 0x17d43d48b030912 0x23ec05e88af0b2e 0x74c06089011696 0x274445743098076) (w 0x22bc59f8353017a 0x24c44834489817a 0x1c5401d82210612 0x27b22cbc309120e))) (q (q (w 0x122411389318e12 0x88410c859711e6 0x89e18489070076 0x89c18886a11261) (w 0xec11086b50432 0x31c2113c309120e 0x1b5436985230a3a 0x80c00d82f51552)) (q (w 0x94c127862d062e 0x241c060862b08ba 0xbd6113803b0612 0x2f445785251ba5) (w 0x87c0978309120e 0x122601d824f0182 0x30410f851d025d 0xc24483803b049e)))) (w 0xb2f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1182075622925584638699248678375628351238979588),(5,8781713156154913759408),(6,99513923313749),(7,137454927200439),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(28,62871669684270893469147278),(29,15772033190),(36,1099007517265797332),(91,1491011),(92,1031423832416878740),(94,15772164273),(96,15772475569),(109,8302007727800557535380),(111,75323526479940),(130,117110136324243),(154,10404346508624382885915),(160,9224371956933029240979),(167,36875705896004697385574421),(199,490949539357368328),(200,222108194734179),(201,218259904036963),(202,224307217989731),(203,140750441865385),(216,10773132750418941878276),(217,10773348923201055662084),(218,10773348927599370608644),(229,810742502202318980),(230,1026919682631073957),(231,1026915284316102788),(232,1026919682631049348),(235,3837138965954975301639),(242,262460819745340580137078677510),(243,10847144907794660253702),(244,10847144912193109417990),(254,819750800968704134),(255,1035927981531660455),(256,1035923583082487942),(257,1035927981531652230),(263,1044931882184417413),(271,1035925232752582793),(274,15772344383),(275,129204764418217),(285,1107989974488637606),(286,174826644299830),(287,12953551031),(289,1806001728584532012),(301,2150192940648704088677855290245156),(310,1153052362061512877),(314,70730351792705522761941140),(323,30239925592079),(325,1008923427472842921),(332,14899667119),(333,131404995559591),(336,131401304367238),(337,855780697969049742),(347,32038895664264827462058000),(348,8633945523490613698722),(357,8633945523490613641361),(364,74357424381469331744735380),(371,14905230450026009223186),(378,1157554308730134583),(388,15772033145),(389,103366241058964),(394,135252682399925),(405,12752183462),(409,441397847553171511),(414,1761493),(416,1432212305764409390),(421,74357940935336641697374386),(443,8633945525139679756445),(450,105565801316508),(452,129206911672454),(457,1117015317564457080),(459,122058542555271),(463,1053948428495978658),(467,108313439240333),(469,74357940971350594772287636),(470,1053947328447479970),(472,1053942930266751138),(487,118761551192200),(493,80273342496835),(494,1031424932129833108),(497,213861857525859),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(508,6778691661),(510,11953940565911115702276),(515,116561924366468),(516,125358017388676),(517,125358554259588),(524,15772426455),(526,12027736550504854511622),(528,999917878962151559),(531,126458200178887),(532,117661570228358),(533,126457663250566),(540,135254628827351),(545,137454457438398),(547,999917878962200759),(549,15053020595190753755202),(551,923326993851793540),(552,123160135106716),(554,932334193106534532),(557,986377388634980484),(559,119860593524899),(567,1153052362061488304),(580,129204495917089),(587,609136625549358436973200851078),(592,127008023109777),(597,53331481591825),(617,140750441922729),(618,981902380739747986),(626,125906229469331),(629,990910679573102740),(633,34088551882774),(643,120411020517574),(644,122060287959238),(647,981885336094474395),(661,52232909922324),(669,172041),(670,9002997515050206584980),(671,12953509949),(681,53332622712861),(684,1153058409576988849),(690,71939646596776409890603142),(694,8302025743849005637831),(713,35737685082148),(715,15772344497),(719,1108007568822436055),(727,99515802632276),(729,15436906723),(736,77380440032891391016607912),(739,1062977070777794724),(742,1071984270166614182),(749,73751559383985732564910244),(750,131407277514886),(751,77380476876838841680847026),(752,210469755947025351500909035524),(753,1058473467928977508),(754,118757189099653),(757,1031430430090764457),(759,1071984270166769830),(773,810740302977540228),(794,1639370194458083372),(799,130307430383788),(801,201218077802542),(802,201218077605934),(823,135252212498579),(879,1153058410315186389),(880,140754200363224),(897,140753462083774),(898,1058473471284535465),(910,1751936540138848260),(911,3837377668281709010985),(912,1769950938648330244),(913,1787965337157812228),(914,46732801245204),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,945855437886095507),(922,3318025),(923,122059683774639),(924,3318029),(925,3350797),(928,3252501),(930,3318037),(931,3350805),(932,3186967),(935,262470492037476332793191841836),(936,3350807),(937,3318043),(938,3350811),(940,3318049),(942,3219749),(943,3252517),(944,3285285),(946,3350821),(948,3252519),(949,3285287),(951,3350823),(952,1769972931565568044),(953,14757656497436332810258),(954,1783483730447679532),(955,14352044320389790793794),(956,1819512527466643500),(957,1842030525603495980),(958,9002857884215941685285),(961,14499618272979467206722),(962,106115624304809),(963,117268165960611931365933084),(965,3187007),(970,3350847),(971,129202415255684),(973,3252549),(974,2990405),(977,14942340130748496445506),(978,123709823844559),(979,14610298737421724516418),(980,544992186539229222),(981,544996034964398118),(982,1499175),(986,3318111),(987,936844941103079560),(989,80273342496875),(990,756685010740740136),(991,1026900988382969956),(992,954843394345042004),(995,4706088535477877643381044008779910),(999,864771401797632064),(1000,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1007,128655813943458),(1008,657604719426961424),(1013,201218077605927),(1014,1053969319149887660),(1023,544992186538844167),(1029,14496997533),(1030,810728206269186100),(1039,12953550993),(1041,127008761110697),(1043,136904298914002),(1045,1126036810940031166),(1047,8781695141208258961583),(1048,9039940542793661210792),(1050,3837377668281373466665),(1051,69521204589672049623236775),(1053,1153045214564909201),(1055,11342610567),(1057,968374537145360519),(1059,16711868626),(1061,544994935452770340),(1062,1026939476591943827),(1065,127558651486415),(1071,2150098844208105591415719610859524),(1083,2150098844208105591415721020260358),(1093,544996034964373574),(1094,69823804902881143901438114),(1104,1117012568181407864),(1114,8560329705973257527462),(1116,8560329705973257527465),(1118,8449473576404574765204),(1120,9445804950009323200717),(1121,9003056068993060544676),(1122,1130509071734243476),(1123,2150190453584401461496005454520324),(1125,12953567408),(1126,1053942930065424546),(1128,1116972980930379896),(1156,56631157776466),(1157,463924093772251215),(1158,51682885672982),(1159,779213455781740692),(1160,7248453700),(1161,1098984424098644125),(1162,3837386676579804168214),(1163,56631157776406),(1164,140753462083795),(1165,67624126308374),(1166,1013432525396541492),(1167,51682885394454),(1168,5839167508),(1169,122060287959250),(1170,846776246285262988),(1171,495453140528439366),(1172,436884902009765905),(1173,51682885673030),(1174,32040039506532928642973762),(1175,977373484559269928),(1177,1013431976714764481),(1178,140754200477909),(1179,7600954875310838702214),(1180,1499302),(1181,468429892154327076),(1182,1499314),(1183,8597047495454515265576),(1184,66498890031610684440100996),(1185,6863004042621361627236),(1186,14430150804),(1187,2435213424755130548228),(1188,81919253839900),(1189,1058432234095165572),(1190,12147990664),(1191,1040435979809603750),(1192,30240126828564),(1193,756686656652083240),(1194,1121530463204868279),(1195,1116974629257904180),(1196,1153058410180911319),(1197,70730019575680607756501149),(1198,1153058410180837559),(1199,1098981675319328915),(1200,1098995419684708499),(1201,17181450416),(1202,1044961020786090148),(1203,12752183474),(1204,104465886945415),(1205,106115154387079),(1206,15101075598),(1207,9076856534643418120324),(1208,468429891147554852),(1209,1098981675453816980),(1210,1031424932129874068),(1211,127005875388585),(1212,1013430876733325493),(1213,117110136520868),(1214,15101051022),(1215,14161469606),(1216,12282380454),(1217,382843355748802580),(1218,136905573990593),(1219,9445854497302812336344),(1220,77379886544991440625787077),(1221,118209782366374),(1222,14429905059),(1223,292763116192899092),(1224,8187715613),(1225,32989040254996),(1226,74357940935341591244529842),(1227,136905708282069),(1228,491571),(1229,105007051849766),(1230,136905574121688),(1231,292763116058705949),(1232,53332622712849),(1233,262468981064678267941168398340),(1234,463926290647785513),(1235,109408386940996),(1236,3837233538248413872133),(1237,1108016365116571831),(1238,32989040255012),(1239,554002134774620196),(1240,1121496924677243028),(1241,6778691666),(1242,53331683188753),(1243,1098977826827305021),(1244,34088551882790),(1245,3837386693623106936873),(1246,9999917124),(1247,1941626),(1248,382841706011574301),(1249,8707908163813708046500),(1250,1098981675319402643),(1251,3837377660034230853670),(1252,8633932011042128601250),(1253,54431530385428),(1254,46734747541533),(1255,90713266470932),(1257,3726548576803800514580),(1258,9445786914167249453213),(1259,1026926273861558336),(1260,77380034150470326601253037),(1261,1153058960071049399),(1262,35738289086496),(1263,138000387637410),(1264,35737685065760),(1265,9445804950007846592688),(1266,1153048511153365167),(1267,9445786914166779691165),(1268,454892702174330888),(1269,14026547232),(1270,1153058410315186357),(1271,423386197419933718),(1272,6778691604),(1273,9076856529695279865939),(1274,135252883726514),(1275,77380034159485224383545516),(1276,9003056068993060470869),(1277,122058542899357),(1278,468429892288561160),(1279,1026919676791791668),(1280,1026920776303419446),(1281,8187912261),(1282,8781713156152966783008),(1283,1035926876180766772),(1284,1098981675453816996),(1285,8634116660276118233255),(1286,9003042535651304448173),(1287,2056300),(1288,6509821969),(1289,9076897086833086128275),(1290,4058752127206357917734),(1291,7248453652),(1292,884787),(1293,486445941139210300),(1294,8633945525140149616802),(1295,8633927506343123763357),(1296,679996),(1297,5704810556),(1298,120960977617053),(1299,382843355278901268),(1300,1098977826827509908),(1301,58830852235300),(1302,135255702298719),(1303,1126035162746544318),(1304,135255903920318),(1305,14966071328),(1306,47834460635158),(1307,30240126844950),(1308,391851654179504150),(1309,8560320698775009263749),(1310,47833453846550),(1311,136905640886455),(1312,7674638263315883761806),(1313,4026966036),(1314,936843839980814476),(1315,53332622442513),(1316,75566940623001156706558099),(1317,945853788819980435),(1318,959382181297496211),(1319,135255903944891),(1320,8523260544995784310824),(1321,936835043887792261),(1322,136905708339413),(1323,1121531563521933527),(1324,114360551874702),(1325,104464141934734),(1326,69823399128548118870745222),(1327,46732801359901),(1328,981901280825409620),(1329,292766963879641105),(1330,1212425),(1331,864795044384964763),(1332,113260906021007),(1333,864776894657568821),(1334,67626274054214),(1335,1126003273486475421),(1336,1121531562716496053),(1337,1941564),(1339,9003056068993060806820),(1340,15101239444),(1341,47834460495901),(1342,4058752127208035762198),(1343,140754200477925),(1344,140750441865391),(1345,122059683651738),(1346,936845491261546632),(1347,8633891475346276196497),(1348,8117414164280441471121),(1349,981897982155816976),(1350,140750441922733),(1351,74357239914028594649227462),(1352,70730462351588719609528468),(1353,9445795942258902958247),(1354,1126023616330735799),(1355,140754267414711),(1356,9003074083391569174565),(1357,9445786914167249608866),(1358,495452590638030889),(1359,1107994922022486151),(1360,8117414164280978415764),(1361,468430991665971238),(1362,57181383041069),(1363,14647138180723541983236),(1364,14496882823),(1365,136904768757976),(1366,77379886400858108460286109),(1367,1076417492458979366),(1368,9261364533069014925476),(1369,1121524412534521910),(1370,1153050160420847778),(1371,1153045214564909263),(1372,1153045214162247888),(1373,1153045214162247887),(1374,9445746397715938082973),(1375,9445746396066469306525),(1376,9076870067985174544455),(1377,126457663250599),(1378,999917328870719671),(1379,8523395679932774629508),(1380,8634089642527382847645),(1381,3837386685925653004295),(1382,77379886400860857709117585),(1383,9224227824150620029085),(1384,106115154460838),(1385,990895284665163924),(1386,1035945576267300947),(1387,56630687973398),(1388,9999917138),(1389,122058542801031),(1390,972894631594852533),(1391,1035953266741813289),(1392,124807187701924),(1393,140754267463902),(1394,124806717800596),(1395,8781690634858913120422),(1396,118211795779765),(1397,391858251249369095),(1398,1067447680156934276),(1399,1071984270166999206),(1400,1040457422433992870),(1401,468418346275381265),(1402,77380329307384902554321058),(1403,495453140528324646),(1404,122058542801041),(1405,954849442665644116),(1406,1031423832416747653),(1407,135252212621487),(1408,1153052360450637933),(1410,127006345191605),(1411,1035933473250533440),(1412,1013406682913538184),(1413,454893802491289620),(1414,468430992874070054),(1415,12953510069),(1416,468430991934390280),(1417,1053969319351165090),(1418,9187577550725990326455),(1419,9187491977383724376245),(1420,792725353370058887),(1421,1130534910794539170),(1422,126455112474729),(1423,9076870068535266418886),(1424,292768063391268881),(1425,12953510054),(1426,819740898450972726),(1427,9445840973306166345890),(1428,1035913683047817277),(1429,1499317),(1430,9445786935060587708578),(1431,1153058409375260853),(1432,136901949841586),(1433,56631627538470),(1434,1026920778719633462),(1435,144296838723723621971026709771024144056324),(1436,1153045214430691535),(1437,4464575992129231691817),(1438,1026919679208005684),(1439,8670784948096169680929),(1440,454892702778163205),(1441,127008962437289),(1442,64986515114354796263473287),(1443,884835),(1444,59380608049188),(1446,140754200223957),(1447,2150190453584585897409895756611588),(1448,752191854459879465),(1449,106115489988671),(1450,4058752127208773836841),(1451,64079746868077093224218708),(1452,6778708053),(1453,123709958094993),(1454,463926292795285545),(1455,968371786755506323),(1456,118209647952019),(1457,118209647976595),(1458,34088551628819),(1459,118210453495989),(1460,14497259701),(1461,3837386691973973729321),(1462,981897982156210240),(1463,7674638254518985359493),(1464,247725470047715335),(1465,140750441906352),(1466,6494033123002691993736),(1467,876604),(1468,3910998008641286946860),(1469,68916889244808477129744541),(1470,107),(1471,549493036112371767),(1472,491579),(1473,483357),(1474,1126030763626258622),(1475,74961555258889419034435704),(1476,696387),(1477,12953551024),(1478,743151115872550920),(1479,3837386676580274069545),(1480,30239858483222),(1481,247725470584791078),(1482,33539064520742),(1483,401453),(1484,57181383336013),(1485,532539),(1486,57181383303245),(1487,468430992672219143),(1488,31435871794158843363450912),(1489,3837386668333064380454),(1490,468430992672809039),(1491,1153058960070860990),(1492,1153049063459520688),(1493,486445941273698372),(1494,968378385771675814),(1495,140752992321726),(1496,495453140528414807),(1497,495453140528439383),(1498,468427692862652424),(1499,108312969494662),(1500,1071984270166999238),(1501,3837107435808439205893),(1502,1026940575633997924),(1503,140752589611153),(1504,118210252169397),(1505,106115624304816),(1506,1126035161672589502),(1507,454899300183744553),(1508,1108016365116571771),(1509,58830852235332),(1510,604182447060917304153515196564),(1511,113811265822860),(1512,1108007567077376162),(1513,269902968788186869195566759980),(1514,1153049061915754605),(1515,135252212621478),(1516,745532),(1517,1108013067185963174),(1518,14905446628855839596585),(1519,9076843046387410460847),(1520,981902380337037398),(1521,3910993502292410744876),(1522,6510190624),(1523,846776242728116309),(1524,292764215570456608),(1525,35738087776288),(1526,1108016365452378302),(1527,1108007568553976006),(1528,9076798002144060678229),(1529,6107603012),(1530,9076852048636648194210),(1531,140753462083777),(1532,468429891281420293),(1533,468430992873914404),(1534,8187945037),(1535,463926292258414633),(1536,73752887684684622807072900),(1537,6644473876),(1538,113809185407112),(1539,16711999710),(1540,77380329325404802447556806),(1541,9445840973305159712930),(1542,8187813917),(1543,53332622827552),(1544,34088820334630),(1545,9224480044422792798398),(1546,1053948428160475298),(1547,140753999061214),(1548,134153036538019),(1549,1130537659036631188),(1550,1108007568553951303),(1551,12684271684),(1552,815208713937395780),(1553,959366236432547868),(1554,869294244891959444),(1555,1098984424098521116),(1556,936844939492442252),(1557,884827),(1558,73752444949314404689027219),(1559,6087893975313938776105),(1560,71939646596776409689276550),(1561,127558852591782),(1562,8117490733720443977873),(1563,114360954527884),(1564,140754267586735),(1565,10846928735012546469897),(1566,792713258406576263),(1567,468427692862636064),(1568,35737349496864),(1569,57181383442509),(1570,604186074354943536044875022504),(1571,1126035162746511550),(1572,130307430326404),(1573,468430992874135631),(1574,468430991464718404),(1575,3837386691975785865248),(1576,463904850171019311),(1577,463906499438460975),(1578,463901001544548359),(1579,468430992672694351),(1580,215511728767022),(1581,1099007517064044713),(1582,727940178971584252433408524294),(1583,1062976519612530857),(1584,6778691644),(1585,10773389459995748507652),(1586,74357129116409532003090470),(1587,67077457584181),(1588,140754200461527),(1589,999917878559064212),(1590,136905574064344),(1591,9187451443338951557268),(1593,1040457421293019305),(1594,90713736257586),(1595,135255031472338),(1596,1044961021390258340),(1597,136904567431384),(1598,16711983329),(1599,104465349951633),(1600,16712007896),(1601,14966071376),(1602,6198763614035793461288),(1603,14496702599),(1604,140754200338648),(1605,954862087519248519),(1606,32040076422541273222185026),(1607,122060489285830),(1608,15089819494550180372486),(1609,1581232),(1610,12953567420),(1611,73753035317174659844440212),(1612,130856783454398),(1613,74357129116450766441275526),(1614,129207917781074),(1615,7674638263315883761800),(1616,959370086871089300),(1617,468430992404308006),(1618,9003056068993060610221),(1619,9003074085041173471396),(1620,10219973647878851231810),(1621,83722024154955344087973954),(1622,2040037),(1623,56631157776469),(1624,14026547294),(1625,10537279621),(1626,55012323650655255618715782),(1627,47832447107091),(1628,12752183335),(1629,468429893161099300),(1630,56631627522084),(1631,70729281746455554384216209),(1632,67075914219597),(1633,53332421566496),(1634,4362444832),(1635,19949194611137382822494212),(1636,75566940623003906559590578),(1637,463901001544704022),(1638,1031427680908943508),(1639,8191336258459638317198),(1640,1076417492459208774),(1641,7674768869354344947848),(1642,140752388079791),(1643,9003042531802678108308),(1644,10256777048639016419346),(1645,927845989125062799),(1646,923334691171475592),(1647,468422195707240456),(1648,140752589545662),(1649,2597141),(1650,81917643251765),(1651,1031423831812767891),(1652,15101264080),(1653,1040450275608510662),(1654,8187715629),(1655,1114133),(1656,17181450409),(1657,1581225),(1658,10773348927599706152964),(1659,1117015867253227668),(1660,972858890352377924),(1661,436900846740586565),(1662,1117020816129425449),(1663,140753462108350),(1664,17181565118),(1665,14315123789751604518916),(1666,292768064196575261),(1667,136904097587413),(1668,1108004270019068111),(1669,1121531562716496083),(1670,11342610577),(1671,9002984002601856114836),(1672,436884902144081949),(1673,46732935602205),(1674,136904768757953),(1675,436900846740611132),(1676,604184865318429938479590047876),(1677,1153045214430691533),(1678,8633945524590058242210),(1679,2040039),(1680,29140413816852),(1681,15101255878),(1682,138003609223383),(1683,30240126771220),(1684,140754200232105),(1685,9445777906967457898660),(1686,119311306784854),(1687,4026900517),(1688,9003002018649833898131),(1689,292766964349378577),(1690,1153045214162190543),(1691,122060287959253),(1692,9003056070092773687460),(1693,3557179437),(1694,1013430877135978650),(1695,14496997523),(1696,123709353525384),(1697,6509797393),(1698,109407715909654),(1699,125906229543045),(1700,11342610565),(1701,105007723020320),(1702,1121513419298078901),(1703,9224480049371601682607),(1704,215421516141055859897210675204),(1705,73753108896977125285052564),(1706,1126035162746331326),(1707,869287647956467848),(1708,46733808115741),(1709,123709488251078),(1710,3837386689776091324457),(1711,1153045214564819101),(1712,1013406682913554568),(1713,1153058960070942913),(1714,8187813933),(1715,1098994319703179412),(1716,999917878961668231),(1717,1022438075987951764),(1718,1044935730676441223),(1719,136903760986196),(1720,140754200223925),(1721,140750239948895),(1722,16712106216),(1723,136905708437673),(1724,130306356584580),(1725,1130538761300140230),(1726,9076870063036634284222),(1727,1116979029250982008),(1728,252559716987521837668862312452),(1729,945855438087422099),(1730,6510092305),(1731,262463237744553761983627837444),(1732,141574580437395697157872690368336248348676),(1733,468430992672342023),(1734,1652857348336697348),(1735,9076870068535266042022),(1736,792726454291169425),(1737,1071984268623061157),(1738,2028404386586195586886435954900998),(1739,14496899207),(1740,1008926177124515936),(1741,262470492037476332790507159556),(1742,122105418783588137889505312),(1743,468427693399597124),(1744,4058752127205888016406),(1745,999917878962176183),(1746,454892702778335252),(1747,32040260813407621304664108),(1748,1044931881915957381),(1749,1153045214430683344),(1750,1067474069576982676),(1751,589330189420618157237992784041),(1752,14161526967),(1753,67103352950438942177542276),(1754,247617931981227830882779701269),(1755,454896551270432813),(1756,8560329705974398263431),(1757,19949194611138482535448580),(1758,262472607915883550227044663302),(1759,119687567288493311217205314),(1760,75264266203021708254060706),(1761,46733271146525),(1762,619044377362300580600430821538),(1763,140753260757207),(1764,32039855025580842439688221),(1765,8117526774614708363397),(1766,1058472919314129065),(1767,554663031879357685386292920460),(1768,9076870067985174806567),(1770,129203085746229),(1771,117661570228361),(1772,1058431678030454804),(1773,1058473466787438661),(1774,9076870067985376362662),(1775,74357719614951701184036964),(1776,3837377660034230853640),(1777,9076870068535266394247),(1778,1108014716520554631),(1779,8670789426407298228265),(1780,129204764188759),(1781,463904850171043881),(1782,129207113261143),(1783,3837386668332997222408),(1784,1108020213407473862),(1785,270245118056144901),(1786,2150158270771006118245676865765422),(1787,140753260781758),(1788,123709353427077),(1789,3837386693624247787561),(1790,1153058959534121150),(1791,8671001155519007596708),(1792,35738289086512),(1793,423386199232012307),(1794,549493036447842323),(1795,14899724315),(1796,10537205893),(1797,468400752277372945),(1798,9076856557736384061527),(1799,129204764188806),(1800,122059146903687),(1801,122058542735495),(1802,14497259667),(1803,129207917781061),(1805,129208120229951),(1807,114905475194897),(1808,17614096554156082120668585983862038572),(1809,135255702560958),(1810,135255702560831),(1812,3173137230899041058820),(1813,1126035162746593470),(1814,1058471263670558758),(1815,9445791416112307298345),(1816,92919269843089),(1817,129208052293737),(1818,1058469622053658695),(1819,140753260781631),(1821,51682885550131)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9451f838b078d 0x8844aa83630912 0x241c17a889b0076 0x22bc11388850612) (w 0x316c71640bd817a 0x165c47480bd0daa 0x241c0e980c11202 0x136a05ec03b0612)) (q (w 0x237447484bf1bb6 0x2f437085230a3a 0x8641108309120e 0x37ec47d40bd8076) (w 0x30448085f30c26 0x2f44368309120e 0xc2438489068443 0x23a45ac88fa844f))) (q (q (w 0x1b8436c851d0d62 0x7fc3618221044e 0x30401d824f017a 0x1352110c309120e) (w 0x18b417486af1ae2 0x1ad40ff86c30c56 0xc244838221110a 0x93c05e82010036)) (q (w 0x135c22e80c10076 0xbd43398a5685eb 0x1ad417486af09aa 0x18b426b8221110a) (w 0x80400d862b08ba 0x93c05e81ff0d86 0xc2448380c10076 0xc242ac89068443)))) (q (q (q (w 0x145441b4227844e 0xbd459988e885eb 0x2374113861311f6 0x2f40e989010442) (w 0x241c060803b049e 0x18a433c403b8612 0x2f6384803b0c4e 0x21b2060c1a905fd)) (q (w 0x17cc30c83f31376 0x2ec2110c901017a 0x136a113c9090d12 0x1b943a742f5897e) (w 0x31bc08585548613 0x186443643c789d2 0xed46f34489817a 0x18a431686bd0dfe))) (q (q (w 0x23a430988fb0912 0x122605e860f1202 0x183c6b882211109 0x23ec2448b4d11ba) (w 0x16fa05ec0bd0c26 0x4aa110c1ab07ee 0x1c2405e44898216 0x13a6031842a817b)) (q (w 0x23a228ac3a307ad 0x178c436455996ce 0x16fc63185ba8b2f 0x178e16f82fe8b77) (w 0x1ca2339c6c7188d 0xfcc5f946d38ffe 0x20de39387c28dab 0x2f72498cb4f0bad))))) (q (q (q (q (w 0xab410b49558e52 0xbc452649d1834a 0xfec2df4a3f899a 0x106c3d443fb8356) (w 0x1c843bf4a4d83be 0x29d6144877a94af 0x2c0e3ba81db0e45 0x18a431683b51c55)) (q (w 0x7cc1954b4b8d92 0x18a431689da988f 0xfc421b49db8d92 0x28b63648a2c98b7) (w 0xf12631cdcd1201 0x23ea637c7fb030a 0x7c43d48e0f12ea 0x25d605e890703a6))) (q (q (w 0x85408f802b0e45 0x3302638ccb70422 0x385c21d4dcd897e 0x1e40944dd38c12) (w 0x1141d387971bb7 0x13ac0b681710272 0x5b6125854b0216 0x4ac097807d1c1d)) (q (w 0x103471a8c629bcf 0x1c3c25c8a9298c7 0x85410082b30ff6 0x189c127806900ba) (w 0x2a4e43681d30076 0x318c4bb89751201 0xba419881271526 0x2e3a4bacde90d92)))) (q (q (q (w 0x1b1448089778826 0x18b471b85770dfa 0x21b4387889b0c52 0x128c387867c9527) (w 0x139447d83f3087e 0x1a403e80830f2e 0x49c01d86270c52 0x23744ba8de91526)) (q (w 0x24024bac8af0a42 0x2a6447d4c639bde 0x104c59982130876 0x375c2f8890103ba) (w 0x18ac31384590c52 0x37b254cc06909ea 0x19f24bac8f312ea 0x1c4c4b14dd78b2a))) (q (q (w 0x23cc01d89751bdb 0x1c3c6eb8c1692eb 0x1b2401d86270c52 0x3652549ca93182f) (w 0x2a4c1028b591a76 0xb744c98aeb01d2 0x22bc1b18c171136 0x12fc4ba88851192)) (q (w 0x2a4e479852111ba 0x305e38983a91bed 0x19f2549c8f31526 0xacc3fd870f0972) (w 0x375e01d86270c52 0xf0c0348e1b18c5 0x22bc4368dd70262 0x221444d899301c6)))))) (q (q (q (q (q (w 0x19e430a8c9c98c7 0x189c31484bf0e1e 0xd8c2bb8c630076 0x2a4c5a58885115e) (w 0x31ba5a5c8f312ea 0x1c3c33e84b91c6e 0x2d2c46e816d1036 0x92c457838306c6)) (q (w 0xec31382530c52 0x2a4c4ba888511e6 0x23a20b6c8f3182e 0x23cc0b684198832) (w 0x181c300859682db 0x165e2f980bd120e 0x25d605e8607120d 0x5b405e85fb120d))) (q (q (w 0x1b147068bb89527 0x18a454989010c56 0x23cc20c816d0be6 0x10660848cf682db) (w 0x267a479c3f31069 0x1a0c2ea4a938566 0x25bc659850e9697 0x18410086cd065e)) (q (w 0x60c0bf832b19b6 0x117422c824f0746 0x305e0ee8cb68a1f 0x2a9a631c9010012) (w 0x31be0048775023a 0x251a66dc0750879 0xb8471d891f082a 0x6a441a82ff07ee)))) (q (q (q (w 0x247e51683171192 0x1a342638df3128d 0x242448b8ca303be 0x375e51683171192) (w 0x37ce2f38de50851 0x23ec6eb89010c12 0x18ac4368363123e 0x18a43648b2b110a)) (q (w 0x247e45784f508b2 0x208c48087ad1945 0x208e516862b123e 0x208a48fc0831c11) (w 0x2402411c9db0e22 0x1a843628313185e 0x276e411889b0d22 0x74c18f8d451119))) (q (q (w 0x18ac12988510496 0x23ec30485c4945b 0xac3948779034a 0x84410a811f0342) (w 0x18745168cb713de 0xe34464862b0c4e 0x28b6411889b071e 0x28b4617cd5d1201)) (q (w 0xefc68b88dd0d76 0x16340b688231136 0x9846c34a2d82da 0x37bc10886f90056) (w 0xe34464861d077e 0x386c48081dd071e 0x119437c4d458ab6 0x35146ce87a30b22))))) (q (q (q (q (w 0x24040ee8acb196e 0x156c2af855d1c36 0x226c464861d145a 0x322516c16d1046) (w 0x10a403186718ce2 0x92c44685e91532 0x116412988510c52 0x226c27a803b0c56)) (q (w 0x19c2428c6c51046 0x7f402e8de500c2 0x93c362867190a2 0x214643688230076) (w 0x345c46e86bb185e 0x28b41e182b30ff6 0x21b4411889b02da 0x82c01b8728911b))) (q (q (w 0x47451180f7040e 0x11a43a2832115d6 0x1d3c343891b08ce 0x288437a86f917ba) (w 0x18742af855d1736 0xf0c15382ad1192 0x208c44d83c50312 0x32c433e4a9982da)) (q (w 0x28b454c888d1a8b 0x21b401d86270c52 0x1c1a446c88502da 0xeec1de89db1466) (w 0x37a4314862d0716 0x2372516c35302da 0x1aec35c89f3193a 0x21446a249f38d32)))) (q (q (q (w 0xec313862913e6 0x1fec4ed8c2f02da 0x208c44d818b0782 0x21b41a9816d1bd2) (w 0x19c2428c16d0b1a 0x21b4411803b049e 0xc843be82108ce3 0x27cc338890103ba)) (q (w 0xf043fd89db0dfa 0x226c314862d0316 0xd4c0b68de91046 0x21442ad886d145a) (w 0xa9c5f2874e8ce3 0x157c2ae86710792 0xd5c1b38a2d10a2 0x2214464861d111a))) (q (q (w 0x1d3a338c86d02da 0x34343fd477d8aba 0x22360b6818b10a3 0x1d3a4edca4702d9) (w 0xf1414082b1071a 0x226c464861d0796 0xaac5f449f39046 0x27cc1ab83670ef6)) (q (w 0x157c2ae84ab0896 0x223468687fb13b6 0x187445786711bd2 0x208c44d816d1192) (w 0xec6494671910a 0x31ba338c671111b 0x6a40d1838d071e 0x187417f83c3034e))))))) (q (q (q (q (q (q (w 0x208c44d82dd1192 0x157422549db8ce2 0x28b608f872293e7 0x1dd2523ccb713de) (w 0x291c4dc8a99871a 0x69c0d182a7040e 0x232430e82ff13b6 0x19c4411889b05ba)) (q (w 0x19c443688af06c6 0x37f4717890093b7 0x18a431683a90e22 0x386c6314a4790da) (w 0x232430e838d071e 0xf0c10389b897d3 0x6a40d18be9185f 0xd8c16e82ff034e))) (q (q (w 0x291c45789db0ab6 0x19c4411889b10da 0x18443628df293b7 0x291e31584590c52) (w 0x1dfc12c818b0569 0xc7c39083c3078a 0x328c0f18917023a 0xc4523890118a6)) (q (w 0x13d4464830105fe 0x19c4411889b05ba 0xd8c0b689db040a 0x2234457477f8ce2) (w 0x78c565477f8efe 0x1d7c6d381b2911b 0x34ec464861d0eea 0x2b2e16e838d071e)))) (q (q (q (w 0x47c08e8a570569 0xc8c13f82590316 0x2b2c1e183c51372 0x232418082ff0062) (w 0x19c4411889b05ba 0x1dfc2af89db040a 0x22bc1b1816d115e 0xa342ea46718ce2)) (q (w 0xea464c4823850a 0x18a43bf855b0ce2 0x1dfe5b187968ce3 0x206c3fd805d00fe) (w 0x6240c58b3f024e 0x77c6c549db82da 0x23a43678e2294af 0x160c2214acb8ce2))) (q (q (w 0x2b2e1da8aca97d3 0x23a4314862d0ce5 0xfbc184462d8ce2 0x18745118b9b0dea) (w 0x23742c584a51192 0xf0c15682a7067a 0x19c4474822502da 0x81c17f4309915e)) (q (w 0x19ce16e83c31372 0x318e66c80110e99 0xbfc02a80cf0062 0xb744c984f31372) (w 0x2144a6888518df 0x6240c5881b0ff6 0x8940b688c9078a 0x21b464cc67111d2))))) (q (q (q (q (w 0x22bc565889b0612 0x145c01f84068613 0x2b2e229812b024e 0x6840d488fb0b96) (w 0x189c18082ff01c6 0x1a6433888e90c56 0x2f04197888505b6 0x21b433888e90d9e)) (q (w 0x296e52d881a9783 0x1b1c3388e2511d1 0x296a64ec67111d2 0x2374059879701de) (w 0x145c041808500fa 0x1164127812b024e 0x12b44284a5b81c6 0x18b41d2830890a3))) (q (q (w 0x17a42068dd29a8b 0x77448086cb0be2 0x23a4315862903a6 0x26641904d8b8ce2) (w 0x109470781269b4f 0x240403486cb0be2 0x369c0e981dd1b16 0x226c64e862b0c52)) (q (w 0x351633888e91a8a 0x369e57481111595 0x23a46d38d4511b9 0x250a6a2c86d0ce2) (w 0x38c092822b13e2 0x250e01d8253049e 0x12b42728e17087d 0x21403e87fb0f2e)))) (q (q (q (w 0x369e0b680690106 0x163458c81870ff5 0x383c4a1881b0142 0x369c093810d0212) (w 0xec229824b1bce 0x5b42c3828b11ba 0x377a0c3c3091a8a 0x74c48081a90d96)) (q (w 0xb744dc8deb05fe 0x19c4474862b0c52 0x226c1d28bc09633 0x21b464e83091632) (w 0x27d258cc187110a 0xe8c52d4bc185b6 0x23744f888fa94b7 0x25bc023810f0b96))) (q (q (w 0xcac19781f10d32 0xe8c367862b0c4e 0x7c46a4896e9a8b 0x35141d186cf0656) (w 0x2f0452d83050342 0x31bc44d43058d9e 0x19c447488c9060a 0x2c640c38885193a)) (q (w 0x276c2c641878612 0x5b436782e90662 0x5b459f858c860b 0x25be2c6816c8613) (w 0x1e5c0478cb10195 0x10940c4881b16c6 0x1b2c2f883c90ff6 0x2404034820b00ea)))))) (q (q (q (q (q (w 0x18a40e981dd1b16 0x21b40b6803b0c56 0x23a4182889b044a 0x1cc7144a5b8ce2) (w 0x25bc1e0821500da 0x296c193832105ca 0x89443681871192 0x23a444283051136)) (q (w 0x1e43bf43058ce2 0x4a440d87fb007e 0x2ba42c681890316 0x23a418288dd0a2e) (w 0x2214184816d0ce2 0x2ba400688dc860b 0x2f448384530812 0x6f447d867111d2))) (q (q (w 0xd4c1848ccd0616 0xc164428305030e 0xc260d483f313a5 0x22bc1828363030d) (w 0x8ac16d89ce830f 0x1f401d81f11086 0x1dfe1788a4a860b 0xfd4271484389a2)) (q (w 0x61c1d4862c92df 0x6a42d6825a830f 0x383c0508b4484b7 0x114c125810d0212) (w 0xba433888e90076 0x1ae45f388fa939f 0xacc3fd89cf061e 0x276c1e283c906a6)))) (q (q (q (w 0xba418a83310716 0x21b433888e90d9e 0x26cc1f9893a939f 0x331c6dd8b649277) (w 0x84a4e9c4db07ea 0x274c26e49db9b16 0xda468849d39192 0x274c02a832094b7)) (q (w 0x1bd451086871236 0x5b41a983c50312 0x274e33888e9044a 0x255258cca651b15) (w 0xb945a2c06d00e6 0xc84109821105c6 0x187418581a11632 0x19c447482251192))) (q (q (w 0x1346de84e29783 0x38c7078b3f17cf 0x273c44d89d31782 0x21b4464861d110a) (w 0x373a4e7c16d115e 0x2cc08389d3811e 0x1164229824f0f2e 0x4e426b858708ba)) (q (w 0x156c1c5818302fe 0x1442127c16d030e 0x38445d68b3f8d5a 0x23a4367855b1c26) (w 0x93a5d6c1870ce2 0x92c1c58bad0706 0x252a127c2f704a6 0x62c590494b820e))))) (q (q (q (q (w 0x210c4e987969643 0x161c22e84531296 0x274e33888e902da 0x5f40618159024d) (w 0xec4e98079014a 0x1fec26b81870ab6 0x22bc4e7824f1642 0x92c1c1816d10da)) (q (w 0x5664e782f704a6 0x92e4e0868d1399 0x252c36584250be1 0x37ac0e98b191202) (w 0x56444d82251372 0x22bc4e7824b1036 0x19c4474862b0c52 0x19c42ac415990da))) (q (q (w 0x383c4af8796849f 0x130c1fa8c628ab3 0x232426e84e30d1a 0x1a44ed495f8ce2) (w 0x1344af80e3024e 0x37fc0d081c90ab2 0x135c00688fb0d72 0x93c44d862d0716)) (q (w 0x371a127c0bd120e 0x23a4316824f079a 0x21b40c3855b0ce2 0x156c287424f82b2) (w 0xc0c0748c62879b 0x76c6c580730412 0x19c4464838b1372 0x2214436862d05ba)))) (q (q (q (w 0x5641e6889b049e 0x35a42154159830e 0x142428586cb08b2 0x56446e84c90a2e) (w 0x61c33888e90ab6 0x524031817c849f 0x93c08580ff0712 0x56446e85170a12)) (q (w 0x19c4474845d04a6 0x49a031c1870ab6 0x18c08481599b4e 0x38c182894a849f) (w 0x2146c287fa860b 0x23a4182816d024e 0x3262182c0630ce2 0x2214182889b06c6))) (q (q (w 0xc164578063049e 0x18740718be71c1d 0x1644428816d1192 0x206c457818900c6) (w 0x22121c4c16d060a 0xc1440d83890496 0x74c4dc424b915e 0x6841e8822b0716)) (q (w 0xb74180895106a6 0x252c03e896b1136 0x172a182c03b01c6 0x23ec34880490452) (w 0x10fc20683f30a22 0x1e5c25684d1087a 0x20c042807d0ff6 0xc14565812700d2)))))))) (q (q (q (q (q (q (q (w 0x18ac313824f110a 0x61c2ad867111d2 0x18c125816d09ae 0x250c030817c8093) (w 0x18c0c3855b1bce 0x94c07e81491c1e 0x18c0ac804908ba 0xcac49b851082b3)) (q (w 0x1b3c4e684bd0746 0x156c33888e908b2 0x206c031824b030e 0x93e0ac88850092) (w 0x56444280ef1bb1 0x93a024c0491036 0x92c024889b12d6 0x1164215404980c6))) (q (q (w 0x142428586cb1b2e 0x12446e84c90a2e 0x156c33888e900c6 0x181c4364049830e) (w 0x18e05e89070092 0x1242f987051c65 0x56603180bd120e 0x61e16e83630601)) (q (w 0x33dc0718109110a 0x226c0b6858709ae 0x2812125c0bd02b2 0xec31386290312) (w 0x93e0b680490be6 0x1c8a129c5970091 0x36e4618438981e2 0x26e40e985fb1202)))) (q (q (q (w 0x92c1128253110a 0x56444d824f1036 0x18ac22c862900c6 0x2f448380490be6) (w 0x21425d867a80c7 0x8964ba804882b3 0x22141828159024d 0x1164229862904a6)) (q (w 0x5b42c3803b0c4e 0x89443680490be6 0x22146ea8dc28077 0x22bc01d881b0b2e) (w 0x21b201dc04900c6 0x17ec4808225148e 0x18e05e89070092 0x17145db821b079d))) (q (q (w 0x180447d86b70b86 0x18c6dc85171862 0x17ec480822510da 0x1242f9803b11ba) (w 0x189c31580bd120e 0x36ea01dc62908b2 0x243427d804980ae 0x85a031c005097e)) (q (w 0xd410b40bd8356 0xf240a883c282b3 0x89624384fe82db 0x28d2125c1db0e41) (w 0x77c20d8215009e 0x94e2bb8b5a849f 0xed4182c70f0e05 0x1bca1e6c6470aee))))) (q (q (q (q (w 0x2c3c40443cf8c66 0x9fc0f44453900e 0x2db222cc213042e 0x84a22ec5450a9a) (w 0x1e341ca450f80b2 0x165e37386f28ab3 0x6d410a823703d1 0x164230ec45919ea)) (q (w 0x1d8c30e462788c6 0x18a639087290ece 0x852315c3ef0895 0x22b2316c21319ea) (w 0x19c630f862518ce 0x2c9a173c72905cd 0xc1a382cbd106fe 0xf3a3cbc35f035a))) (q (q (w 0x2cac44943cf86ce 0x206e17187788ff7 0x6543ad876f0c39 0xba46a9485187c6) (w 0x114c44486b90212 0xec439882d1152 0x21b61ab859688a7 0x22161fa840f1b35)) (q (w 0x84a0acc02d02b1 0x7ec2f6489b8862 0x23260148bba915f 0x23760148031042d) (w 0x1a3a474c2e91301 0x136a47dc6250c46 0xaa43ba49018862 0x1407885e0920f)))) (q (q (q (w 0x24de00289468bc3 0x18a601983f30c51 0x11624a1c3a307a5 0x2ee222cc4310826) (w 0x252e30486470b62 0xcd24afc6c913e9 0xabc48349758d92 0x205456488a8855f)) (q (w 0xec44a88ed108a 0x178e1ad85e2920f 0x18a620984310c51 0xd76373835d0ded) (w 0x15c4e7c0cf126d 0x243425f89d389f6 0x112c3b781e893b7 0x136a3b7c40f0826))) (q (q (w 0x24844ed8a058066 0x75410849db897e 0x3c40d38950948f 0x1b9431584da9597) (w 0xb7447d8db50d1e 0x12fc4d9840f097e 0x47c4908acb0e5a 0x119c37c4b19823a)) (q (w 0x2c660028b1896b7 0x1dd25d6c6c51ac5 0xb8c18d831d051e 0x2eb63898bac863b) (w 0x12fc5ec86e5029d 0x24840318b7d1b92 0x1425f84fb1632 0x248450289db121a)))))) (q (q (q (q (q (w 0x33ec26d4063897e 0xcc024414f897e 0x12fc48684db09f6 0x1841004049800a) (w 0x193c323897513b7 0x1b2438087030d4e 0x2816027843c92eb 0x2c661f784151109)) (q (w 0x2eee0c1849f0e0d 0x25d61da89750305 0x84a287c0530a1d 0x143c27f8055009e) (w 0x182e021860a8a1f 0xc1a5e0c0690429 0x13fa5e8c1a306d6 0xa343224be7823a))) (q (q (w 0x6440ee8deb0bb2 0x1124296868f1b6a 0x6463ea84bf05ba 0x136a224c6471bf9) (w 0x2f740eb4c3187de 0x75e3d1874f00da 0x8543e182a70e4d 0x13fc02780550c6a)) (q (w 0x13fa0ebc1d7090e 0x28162438483140a 0x1d9c4a3845909fd 0x12fc17d850f0e42) (w 0x136c00280e901e2 0x18d222cc921097e 0x326637c8c6f88ce 0x32763e483631a76)))) (q (q (q (w 0x36d4658c52d0d1d 0x144a384ff1632 0x12fc47d80e901e2 0x16c43238ddc99f7) (w 0xe943804d458d8a 0x116467d4d498d92 0x119c0eb4cfb9242 0x12fc5cd8bd90df2)) (q (w 0x354e31a86f883af 0x146b1ca051919 0x2f645ad84bf11f6 0x116467d850f05fa) (w 0x35a60318921097e 0x157437c846717a5 0x68c17e8d690abe 0x24840028cfb0a1e))) (q (q (w 0x12fc031845911f6 0x121c09084fe88b3 0x3244008844b0e9a 0x3a40788005097e) (w 0x1054036843a99f7 0x12fc22c84da9ad3 0x176222cc4bf1366 0x120c21b4d8b83ba)) (q (w 0x1ca40c84d97890e 0x24846488acb01d2 0x64625f82dd15d6 0xd6c1578a470ef1) (w 0x34ec37c818d05fa 0x158423184670b22 0x1ee416e80050896 0xbfc0d18d52855f))))) (q (q (q (q (w 0x8423dcc44105ba 0x1de40ea89b90502 0x1b9c3dc82fd06da 0x122c6c581950d1e) (w 0x32740c882af090e 0x1c8c3e4875709b6 0x3a4648871d0e52 0x273403180051242)) (q (w 0xb7457588fb1596 0x26e20c8c459097e 0x1de40ea89c70502 0x3a41ad836d0e52) (w 0x6440d4895105fe 0xb7456588fb15d6 0x64600284bf08b2 0x13fc56b84310c39))) (q (q (w 0x18b402a84fe855f 0x1e8c3b1841500da 0xaba22cc001140a 0xabe06787630eda) (w 0x12fc4a3862909fd 0xabc30ec033000a 0xcc1f784590f46 0x143a157c005097e)) (q (w 0x34c17383dd0342 0x1412088fb11f2 0x18242e1424181c6 0x18a608e8b6485cf) (w 0x1cb401a802d0425 0x351444047b9996e 0x2a441e9494790fe 0x14c3164a478076)))) (q (q (q (w 0x1c8408f81db09fe 0x266c3814b658eba 0x362c2eb86410d16 0x74c6a24c9d83ba) (w 0x16c41734d53996e 0xe7e01d839e85cf 0x262212ac03b04a9 0xec3f649898076)) (q (w 0xeae01d83aa8fdb 0x27da4f3c03b13cd 0xec50f49f78076 0x287601d8a1c943f) (w 0x2ab21bbc03b06ed 0xec55a4aad8076 0x2cb601d8b2c956b 0xeb254dc03b1535))) (q (q (w 0xec57a43ad8076 0xec601d83b095eb 0x62466c03b1199 0xec56640198076) (w 0xb2e01d82ca959b 0x8a00fc03b003d 0xec5fa40238076 0x256e01d895a97eb)) (q (w 0x3052548c03b1521 0xec3ef4c158076 0x2c4e01d8b128fbf 0x32fa4eac03b13a9) (w 0xec5644cbf8076 0xae601d82b89593 0x9d2543c03b150d 0xec68e42758076))))))) (q (q (q (q (q (q (w 0x369e01d8dc09a3b 0x36ba6dec03b1b89 0xec5054daf8076 0xee01d89c89417) (w 0xc821a0c3410d1d 0x175c322868b051a 0x112a4e4c1dd1b16 0x331c39681890c4e)) (q (w 0x1f7a313c033000a 0xd043144dc18332 0x1ee439681d501a6 0x64c22c87950066) (w 0x15742af844b1b7e 0x64403184bf07de 0x6d21a0cb7d000a 0xaba3dcc7430ec2))) (q (q (w 0x157c0c88b7d0682 0xc2a1a0c0630aba 0x9840da4dc19b82 0x12fc1a084da9b8b) (w 0x18d41ae87728683 0x1d143e4868f01e6 0x1d943b0825907c6 0x18b410a875b0ec6)) (q (w 0x105403684ff00aa 0xd76019850f000e 0xd74312852d055d 0x64403184bf140a) (w 0x1a3c218885086bb 0x187406780d309fe 0x14b40198191097e 0xd740c88063055e)))) (q (q (q (w 0x220c120889887c7 0xf8c4e782248483 0xcc120806306ba 0x18b2112c4bf0322) (w 0xfbc112435d809e 0x21146a28848844b 0x89426d43e38336 0x105427f4773897e)) (q (w 0x371e25f8851823e 0x1bc45ec82630c69 0x1f2422580630a5a 0x37260028dc70e5a) (w 0x39c6e48a6519bd 0x2996019877301c6 0x8e419c86350ded 0x64c3ca87c5072a))) (q (q (w 0x3234296868f032a 0x34c65b862903aa 0x13fc2438dc7198e 0x18c25f8a651aa2) (w 0x1dcc1a080050322 0xd061f78b7d0066 0x28723b9cd4511dd 0x1c4c52383d7052a)) (q (w 0xb6c35c89b6852b 0x220c47d88f90dee 0x2dfa37bc61f0c4a 0xd0426d47958dce) (w 0xdc431a4341897e 0x2e7c34186f10dea 0x1ddc3968ad70f86 0x54437c49b78896))))) (q (q (q (q (w 0x26dc23184670b22 0x15742af800501ce 0x12fc26d803300c6 0x2b5c06780f2936f) (w 0xcc002844b0e8e 0x21cc388897494cb 0x93c3b08cf496ff 0x3cc66387430a1e)) (q (w 0x93e0028191097e 0xf440d082a50421 0x370422947618616 0x33d45bf887099eb) (w 0xd4c1278c17040a 0x26dc53284670df2 0x12fc26d86f70066 0xd04071855b0322))) (q (q (w 0x26de031855d0abe 0x2f62532cb2b1111 0x1d861d4876106a6 0x32343b081df0c39) (w 0x38c002819100c6 0x1d8625f84db01ce 0x106c0ef835d09fd 0x1d820efc75d0e42)) (q (w 0x1ebc0318561088a 0x1407380ed03be 0x13fa0efc4bf0322 0xd762438a05139e) (w 0x26dc1a081df14c9 0x12fc03180ed06ba 0x21cc389897483bf 0x6440ef887d10e2)))) (q (q (q (w 0x26dc10280630ab6 0x204c1be897283bf 0xa54381435d9126 0x309c1ae87131522) (w 0xa5648384530d72 0xe946a486a7065d 0x21c443987130d92 0x2a6a14ac29510fa)) (q (w 0x77c14a435d8e36 0x38c031855b0322 0x122c4e441df936e 0x2d943e584131b16) (w 0x64400288c900c6 0x77c1a081dd196e 0x64425f86f7097e 0x77e25f84dd01c6))) (q (q (w 0x203214ac7fb10f9 0x1ae448943418032 0x157c0c882ae8837 0x136c5be80630aba) (w 0x33140eb42af897e 0x39c0c483690c4e 0x15742af80050322 0x136c0ef8b7d00c6)) (q (w 0x305c12741d7897e 0xc9c0ed862688a7 0x371437c46278c52 0x2f742188367042e) (w 0x36fc3d1874f0ebe 0x1bde5cd855d0abe 0x119c2c883bd0df1 0x189c1c786f708c6)))))) (q (q (q (q (q (w 0xabc0eb8d5109fe 0x157426d8b7d0066 0x64403184bf0abe 0x18720ebc1df000a) (w 0x2f6437c846708b2 0x3b41b4824109b6 0x64403184bf01ce 0x3ca120c1df000a)) (q (w 0xabe003850f0f72 0x89412780cf15ad 0x12fc26d80330482 0x5b418f8210844b) (w 0x13fc3ad8bdd1b8a 0x2bac243871d0e52 0x1be43d786870ac2 0xda45b28bd90dea))) (q (q (w 0x12fc07380ed1706 0x77c002819100c6 0x15820b6c22503ae 0x1dd43d981931962) (w 0x34c65b81d50486 0x13fc24382af198e 0x32320c9c0051aa2 0xd9c5ec86f908ce)) (q (w 0x114c5cd81d70326 0xcc6a884ff090e 0x140b6819109b6 0x18c25f81df044a) (w 0xe3c3bc406396fa 0x2b41db818282db 0x12fc03184dc8323 0x64e3238bb880c7)))) (q (q (q (w 0x18a0ebcad10fad 0x1e1a031c4bf1366 0x1a1c37941df8e4e 0x37e06f8126844b) (w 0x64011801f0fb1 0x93e50e83d28483 0xae2157c3b5129d 0x1c4c1eb83d306ea)) (q (w 0x20843ef43758752 0xb74575445380c6 0x187616989e688b3 0x6fc30a86b9192d) (w 0xd0600f83408c4f 0x6ec46146f78046 0x170a3c3c6150ec3 0xddc5c5865f0cca))) (q (q (w 0x1c0c348869d0c9e 0x156c38883a90e0a 0x3bc40183ed1042 0x137426d845310ae) (w 0x2d6403184bf10ce 0x66405c884488a7 0x1f410140b9833a 0x114e67984528ccb)) (q (w 0x1ebe30a81bb12c9 0x1ece0df8d2b1439 0x5c00e819b03ad 0xea0ebc021033a) (w 0x3244315403b876a 0x12fc01d888908b2 0x189c439882d113e 0x216c45480e307da))))) (q (q (q (q (w 0x24f435387008077 0x1ee636483b50c57 0x136c1f687af0075 0x216c25f855f0aba) (w 0xe0a01dc8a900c6 0x4e40bf8169068a 0x21403e87cf013e 0x20246af81270106)) (q (w 0x156c313887301de 0x1ebc453870f01c6 0x216c25f84db07da 0x2d6401d88a900c6) (w 0x20c11a403b88a6 0x326c0c1409f880e 0x20fc1da893d1a1a 0xec26e44538d92))) (q (q (w 0x8c3de403b897e 0x30e457a47fb8032 0x244e1db8cd49187 0x60a4a7c3b704a9) (w 0x2e424b2c0af199e 0x18a41e48723023e 0x33143bc4973871e 0x31d42e349759736)) (q (w 0x26de37a862f0d0e 0x31724b9c97312e9 0x18cc37c49c9973e 0x2a46047804a940b) (w 0x38c27a84d719ed 0x2b463688a9b9242 0xa041e24b658b0e 0x1be24bac9750796)))) (q (q (q (w 0x2e464388b7f86c6 0x373437c83bd1235 0x309e3138894982f 0x12fc26d8467182d) (w 0x30e634382fe982f 0x18c42c83f3184d 0x136c1f6892101c6 0x1dc66f4c27897e)) (q (w 0x1ca43988975030a 0x354408f83690e3a 0x1cc624384ff019e 0x136c01982f700c6) (w 0xc9a4bac921097e 0x1cfc02c8727071e 0x65262ec0f3198e 0xe3c2db85d10ef6))) (q (q (w 0x34c3148cb70d1e 0xda46a884ff18ba 0x14b46158bd91aca 0x309c4ba80d3991a) (w 0x2dc5b2803b1736 0x12fc26d803305ee 0x1ed44b945b79242 0x35442b08c170f62)) (q (w 0x110401986f906d2 0x12fc26d8467088a 0x16dc25f8c308ac3 0x1ec63068d388b6f) (w 0x171c2e9860d112d 0x323444a84870916 0x1a0c17f81a10b72 0x18bc37a8bd90d0e))))))))) (q (q (q (q (q (q (q (q (w 0x21644388b9106c6 0xfb405b8b6500c6 0x12fc01d85b709b6 0xbfc2dc8d9492e7) (w 0xb745bf83631a76 0x136c26e80e908b2 0x12fc3984975897e 0x25cc4ba80d300c6)) (q (w 0xcc05b8b6500c6 0x2e6c25f84dd09b6 0x2dfc2b040d38076 0x2d9406984671722) (w 0x16dc26d84dd016e 0xf0a069c4bf0076 0x158617f8d9504b2 0x34a2dbc3691005))) (q (q (w 0x1f2431a47319656 0x2e4661c86f492e7 0x119c5ec8d6319f5 0xc5c42b8b7f06c6) (w 0x12fc26d87311712 0xec5b280d31242 0x156c229403b80c6 0x34c01d892101c6)) (q (w 0x249c3f587a88077 0x6740cc831081a7 0x1b141db8d4e88a7 0x1fae08f8ad68e63) (w 0x1ec20c8c19104a9 0x275c3d8c6b9037e 0x1c4c30e4b6587da 0x3ec08387da8c3b)))) (q (q (q (w 0xaf41648254982f 0x31763ad81b2984f 0x2164403861d1111 0x2b2442d461d9052) (w 0x282263ac8211006 0x33da504c6b9037e 0xec0a74c8d81c6 0x65e3898196829f)) (q (w 0x15dc1d48913049d 0x216c42b824f8e26 0x325e031882110ca 0x136c1ba83f30171) (w 0x135c49080e319ee 0xdd636884bf09ea 0x136c27d8b65160d 0x9d21bac375097e))) (q (q (w 0xdd464b4b078272 0x33c21bac03b029e 0xdd4439887d0e26 0x20a21bac14f192e) (w 0x2d960ce819b1302 0x1bd423386e51109 0x33c02483690df2 0x15c00284dd09b6)) (q (w 0x12648684bf09f6 0x22162be85851b31 0x12601d804906e9 0xc0426f82e11631) (w 0x17821bacbd9097e 0xdd61b1837512ea 0x2b222f0c35f1b6d 0x31cc45588171092))))) (q (q (q (q (w 0x103420989b3120e 0x187463a84fb097e 0x53c01d8063097e 0x53e568804901de) (w 0x2c646da86e50d1d 0xb7427d84db1366 0x1401d84bf029e 0x53e490804901d2)) (q (w 0x15c002806306e9 0x187600f87fa86eb 0x53c486837509f5 0xee01d84bf0092) (w 0x79a024c39b04a9 0x32dc314814f850a 0xf64162839e86eb 0xe8402442c587a6))) (q (q (w 0xe6e12c83ca8093 0xcaa3fdc021160d 0x12bc2d24907875a 0xeb44fd8254921b) (w 0x7cc2ea88fe92eb 0x2b46311862103a6 0x23fc1f987b111f1 0x21ac31186211762)) (q (w 0x1ec61f680630076 0x137c47c80e319ad 0x1ae447c4b079796 0xb6c3d88bcb160e) (w 0x21ac31186250d1e 0xec44184bf00c6 0x2b4416d89808f63 0x189434782dd1132)))) (q (q (q (w 0x21ac3d88623097e 0x23ea01dc03b00c6 0x125c2f6406385ba 0x1ec613181de892f) (w 0x2282325c64b0bd1 0xa5c0c148fb8a8a 0x9544ef8a6e95a3 0x2c1e2ba88a094df)) (q (w 0x27a58cc57d1141 0x287c2e28475057a 0x4241858ae50c4e 0x189e30a81bf0d72) (w 0x135c3138ad91179 0x23f41dc8855097e 0x20c46846278076 0x189a45ec83f024e))) (q (q (w 0x185411a462796b2 0x434468807d1797 0x17ac15c84e5117a 0x6fc42a86271162) (w 0xae601d8b5911fa 0x17ae29286191555 0x35da313c55b1211 0xae435a88bd8d7a)) (q (w 0x42450f830a8573 0x17140238d7898e7 0x1a8418880478b92 0x2d6443f4c758d3a) (w 0x8a64dc2b9192f 0x326a658c5450a9a 0xec15c8887195a 0x326e1d4882a8573)))))) (q (q (q (q (q (w 0x2812667c13d1141 0x195c3834a0586ce 0x302e6058af48caf 0x185c0df8c7513d9) (w 0x269e25189a693db 0x2c6247dc54d11f5 0x1ad44f64b198b0a 0x1514658834093db)) (q (w 0x954505864a8683 0x335e20a8d9a9417 0x260a66fc3ad1b4d 0x1a742e44cf5806a) (w 0x36143fe4cfb8d22 0xd8c6468a429a73 0xae427a84d7191b 0x358e384870f1a9f))) (q (q (w 0x38826bcca9f07cd 0xa441014d9b871a 0x36de0e983249b6b 0xec47a871b1161) (w 0x1c5438b88a69b83 0x2de26b1cd631b82 0x371e1928dc1850a 0x2a6e6b185871535)) (q (w 0x2a6a41bc8370c69 0x15dc3dc4a9b8e12 0x27ee1d789fa9ac7 0x1ebc6e4c9b311f9) (w 0x12fc26b891f080e 0x373601d88f51abe 0x9526e7c4af1141 0x15dc48989fb1b9a)))) (q (q (q (w 0x2a6c01d885511ea 0x12fc15c89cd103a 0x161c6a74dcd8076 0x353e01d88b11b9a) (w 0x2ce42b584b51141 0x207259cc5a90b46 0x227416e8a5f13ce 0xec16988550a2a)) (q (w 0x353e6a78a9b0572 0x5aa6e6c5770b45 0xed45984dd3827a 0x375e1b18c609bab) (w 0x1af436c4dd98572 0x292c3df4ddd8d62 0x1a5c34c883f123e 0x1af46568d77102a))) (q (q (w 0x38c25f89cd1a9e 0x376415c83631486 0x24fc6ee88a8907f 0x2a6c102803b16b2) (w 0x27da41fc83f1a9e 0xddc1ec493f853e 0x35de3b48dbe9a9f 0x91449f4dd99392)) (q (w 0x6640cd822c927f 0x2a6c678883e9bbb 0x2a6e0f18d86907f 0x9526efc6ab0be1) (w 0x5fa15dc2c70576 0xe3c6c342c7999e 0xe340b64ccf871a 0x3796256843c82db))))) (q (q (q (q (w 0x101a6f3c5250b4d 0xa945e04de98026 0x12b45794df3824e 0x183c30988f69bef) (w 0xb2e16583d49bff 0x226243bcbd110ed 0x2b412a406380c6 0x37ee2ff8dfa815b)) (q (w 0x282a704c5fb0075 0x180401d4e0d8d8a 0x38462fd88aa9c1f 0x2a12709c6070075) (w 0x1b346c74a858586 0x385e07783069b1f 0x171265cc3ad1971 0x24c2133cc4504ce))) (q (q (w 0x24c634582e105be 0x9521d7c3af129d 0x1824653494f97be 0x329e13c8168988b) (w 0x187270cc4a70b1d 0xb7c3a74e1b8afa 0x9541778b309c3b 0x194c4174e21875a)) (q (w 0x388e04b847c8ca7 0x852712c1a305fd 0x1e44684e2780da 0x87e148821e9c57) (w 0x323a57dc10b15f5 0x145c2234c8f8af2 0x351e1748d46888f 0x2a0a2fcc5f91375)))) (q (q (q (w 0x1c3c5df49bb8b0a 0x2efe3668bde9507 0x331a4d1c3e11345 0x1acc2e04bdf800a) (w 0x331e2fe8dee8b83 0x36ea6dec6c91b79 0x287c5374dbb800a 0x38b622983aa94df)) (q (w 0x291a717c6030421 0x6c4b24a478e26 0x31d63488c7492cb 0x1c125d1c1e11745) (w 0x1c1ba47058752 0x1dbe20a876e86eb 0x370a5d9c5f71765 0x115c4b24e3386de))) (q (q (w 0x1fee07d87fa92cb 0x1dba382c7110e09 0x32b443343df87be 0x38d60e98ca28edf) (w 0xcd271bc38b1bd5 0x2c1a71cc69b0d4e 0x2be44ba4b078ad6 0xebc3814975875a)) (q (w 0x38ee09e817e95f3 0x195e2c283b70cad 0xec271ec2971a89 0x38fe42a82e91452) (w 0x205a720c0ef100d 0x17d44344e4381de 0x219a56fcadf10ce 0x101a722c6070c02))))))) (q (q (q (q (q (q (w 0x1aac1974e4788d6 0x27647064e498d3a 0x51c2a04e4b984e 0x393e2fd88f69c9b) (w 0x2202728c5fb11dd 0x17ec44b4e538bf6 0x395e30088ec9cab 0x2bba727c6011c9d)) (q (w 0x2bbe0cd819f0c8e 0x396642b860510fd 0x217a525c4cd1495 0x1e5e3cb8307035e) (w 0x60a0f4c05103d1 0x123c0644e5b8156 0x95272ec0ab0306 0x70451d42938526))) (q (q (w 0xf9c45c4e5f8b62 0xdac3bc48b987d6 0xfdc4b8435986b2 0x10221b5c1af1682) (w 0xb7c180497188d6 0xd7c1cd83069cc3 0x398e230874e8737 0x47c19280590a01)) (q (w 0x3996159821680b3 0x117c00f802307c9 0x335a733c40507fe 0x335e21f843d07e2) (w 0x22734c79907f9 0x2dc16e81a90346 0x131427e4009862e 0x1c7439f80f49cd7)))) (q (q (q (w 0xc417f4e6d800a 0x131c7014e6f9cda 0x273c26384fc9c07 0x43c3ed4e719cda) (w 0x2940624e7381fe 0x2dc608f8b709ceb 0x39473bc0eb0e51 0xb74060435986b2)) (q (w 0x17062e086e09cf3 0xa8a5a0c0eb1681 0x125421442a38152 0x740cd819f0be2) (w 0x39f634484fa9cf7 0x357262dc4a918b5 0x181410b4d5d8bfe 0x12b466d4e7f8352))) (q (q (w 0x3a0630c86de99b7 0x17b2741c27f056d 0x148c2e045ed9b6e 0x3a162b48ae28b83) (w 0x2422110c6050441 0xea46804e87898a 0x7e421185f09d13 0x148c4ae41f98caa)) (q (w 0x195622f83e88847 0x3a2e6ea82db0181 0x96a69ac4af1a69 0x19045d9425b83ba) (w 0x6a4515825a9d1b 0x3a3e254878284b7 0xe2732c0751cc9 0xe2c68840398156))))) (q (q (q (q (w 0x3a4e0e98e389d23 0x95274ac4a90e9d 0x32dc73642c38586 0x232416e8b7103ba) (w 0x39b274bc1dd1326 0x30644124e999c06 0x90e12187909833 0xeaa74dc11109e1)) (q (w 0x194443443ab8222 0x32fe1248cbe9d3b 0x18a274fc079024d 0x131c27f4ea18716) (w 0xd9415683ca9d47 0xe8c65f87ec86cb 0x32fe03982128fdb 0x264a1b5c0eb06d5))) (q (q (w 0x36443f04e6f9cde 0x5c00e81990336 0x4745164d918042 0x18845d988fe945b) (w 0x1e0c1448c589d4b 0x3a967528bb31666 0x10f421b802d07f9 0x3aa61c687709d4f)) (q (w 0x3aae753879b1b7d 0x39b45f3c4c717cd 0x1c82756c413111a 0x1cce03b873317ce) (w 0x17b620684f90bd9 0x10dc21e802d0e65 0x1cce0028413111a 0x311a5f3c6a30be1)))) (q (q (q (w 0xb747374c47876a 0x3abe30088a89cdf 0x289249bc4c7126d 0x28b462a4eb18996) (w 0xe340b687750e52 0x29f418f85d89d67 0x3ade3418bb09d6b 0x179c2f480650851)) (q (w 0xde0d580369d73 0x10ea75dc0cf1cd9 0x10142e54ebd9582 0xd640604ebf8392) (w 0x62c3ee4da59b4a 0xd5417f4ec18312 0x36043b381af0ee2 0xc8c08f85e103ce))) (q (q (w 0x6be16e89b90c52 0x16640f3c5370aa1 0x32c0b8816908da 0x179c4ec825486ab) (w 0x1a8c37486eb177e 0x1c443238b131bfa 0x6a45154bbf874a 0x62c5314a2b91f2)) (q (w 0x18842fe85d494c7 0x192458f4d818c46 0x188c310888a963f 0x2c0e0ea8b029117) (w 0xbfa761c6e71372 0x22a762c2dd0012 0x120c73e446988d2 0x16042154e7d98ae)))))) (q (q (q (q (q (w 0x18646404ec78a1a 0x127402d80b29d93 0x7f2765c17f02f6 0x3b362f485e700ca) (w 0x3b3e1f985f71755 0x1aba549c1851525 0xcd2768c19d033e 0x15a46a44ed380ca)) (q (w 0x3b561f98baa9a93 0x238a76bc98d1079 0x3b6643188eb0c06 0x3b6e246801f0855) (w 0x36aa76ec4b50ded 0xdc45bc4dab896a 0x199c3804edf86d2 0x151c7584ee18e0e))) (q (q (w 0x194420f8bb89d63 0x31061568c408ca3 0x3b8e4a580651a89 0x343a712c36d1c49) (w 0x39c2772c6990d5a 0x50c1c34e719d32 0x3b9e1a483869d33 0x2e6c6fa4ee982c6)) (q (w 0xbc40704df59446 0xec4524eeb89a2 0x3bbe1748dd49ddb 0x9544ef83470bbd) (w 0x27941eb83d304d2 0xbbc60a4347874a 0x27962ad87b88bbf 0x3bbc43c83631d15)))) (q (q (q (w 0x3bbe38489e49d17 0x3a2c778ccad11ad 0xe8c5468e209d17 0x3a2c45187171502) (w 0x83c3e04a819072 0xcbc6d382f10592 0x1864361883912d2 0x35b46d487c0841f)) (q (w 0xbc41778329184e 0x9c406543299072 0x12b43f78085046a 0x3bbc2c749698946) (w 0x2a04430861912d2 0x203c71887ee92d3 0x337a546c1890316 0x247c3e04c279072))) (q (q (w 0x247e0c48a8d101e 0x309c48f82c912d1 0x83c194833103e2 0x2a0443086c30c32) (w 0x247c4fa88a2923f 0x218430c820f0652 0x802107c6c31502 0xcbc19882971552)) (q (w 0x1c542f5895d0d32 0x2352194c6c30a4a 0x83e68f8329041e 0x1bda194cc430e9d) (w 0x377248fc57f0af2 0xb4c6ee49698c32 0x67c0cd8ae693eb 0x91c35a85da9503))))) (q (q (q (q (w 0x176e1288199033a 0x32b43de80c10f7d 0x7400b80211d92 0x1f5c40682dd06c6) (w 0x14743e7898d0bb6 0x2636010801d002e 0xfcc41f88350f79 0xd8c49a88390bee)) (q (w 0x8400b801d101a 0x26b241fc7090d7a 0x20fc3e74a8d86c6 0x742ed898d107a) (w 0x125a2edc021002e 0x176c42486bf0c1e 0x21544c6819f0336 0x295420345db803a))) (q (q (w 0x17242e28475002e 0x67c35881990c26 0x176c23ac8450d7a 0x146c2d345db90aa) (w 0x1afe57788488c1f 0x67c0cd801d092d 0x252435d8312892f 0xd4c1b18369104a)) (q (w 0x5c3e08199033a 0xf8a41fc01d0042 0xc8413f874f1886 0xf0c12e800f0fae) (w 0x1a0c37287070716 0x1bd437c86870dc6 0x1b1442788331736 0x212400b801d0042)))) (q (q (q (w 0x29564c087d6931b 0x5c0ce8021071a 0x2632554c19b003a 0x66c36285f1092a) (w 0xec41f8849033e 0x1f3c35f847f0be6 0x263600e80170042 0x263421486c50be1)) (q (w 0x21240cf819b107a 0xcf43e0498d803a 0x2b9e00e8021002e 0x1cc03684a51345) (w 0x2e644fe89b3086e 0x18441f187bd07e6 0x2a04573840d109e 0x7400b898d1092))) (q (q (w 0x1afe35f85f30042 0x210463b870f1231 0x212436585830d7e 0x11b422f46bf931a) (w 0x1afa4c6c5a70b46 0x25ea35fc8490c8e 0x2092540c199033a 0x6644e14ae792f6)) (q (w 0x8bc41049c3833e 0x128c21e80690416 0x66c0cc82a50cf6 0x2e9418f89168417) (w 0x1f543c686450732 0xf0c554877b0ee2 0x213c31786330416 0x16b401d883f0826)))))))) (q (q (q (q (q (q (q (w 0x2ecc59982890c82 0x28b44e4420b8bf6 0x1d3c3d3876d034a 0x2b5c27d848b0f46) (w 0x16f41fb86850dca 0x82c5d586f30b2e 0x2ecc5998c430512 0x104c42788330b5a)) (q (w 0x82e2fd803b107e 0x82c4228a731385 0x17ec01d883f0f82 0x82e00b8021003a) (w 0x18543de81dd14a9 0x2114105819b033a 0x5c2ed87cf0d7e 0x1bd21ccc021003a))) (q (q (w 0x104c1cc85d70d06 0x1afc2fd803b107e 0x5c01087cf0bb6 0x1b947524399803a) (w 0x39f437a876d8b9e 0xec41f84131066 0x27262fd85ad1886 0x6b439485970ef1)) (q (w 0x3ab44d680e50b72 0x20343cb8437005a 0x272421e80511502 0x20fc42787c10826) (w 0x2ccc14488330076 0x1afc2fd83991766 0x7400b80210f9e 0x131c39045978bb6)))) (q (q (q (w 0x30ec6c4876709fe 0x2a0440687970b2e 0x10f421b802d00a2 0x186c14482051392) (w 0x16d42d68bb31666 0x1f0441f820b0732 0x20cc20985fb0076 0x5c01087cf109e)) (q (w 0x1afc2e786d1003a 0x3b1c223420b8bb6 0xe6628b84c90d9e 0x3132223c5b90df1) (w 0x1b943a7859798ae 0x6b42238b9b0dea 0x20cc41f8c43135a 0x17d462985ad109e))) (q (q (w 0x1f041cc87d705ba 0x7400b85cf0fa2 0x8400b87cf0042 0x3b423cbc6bf003a) (w 0x20fc37a86e30d8e 0x8400b87c10992 0x1e5c42286b7003a 0x843e787d10f82)) (q (w 0x1f04573801d002e 0x5c0108199033a 0x91c1c34797803a 0x114c412425184a2) (w 0x4241288c1888a7 0x343df4251904a 0x1e5c128883f8d72 0x8400e8017104a))))) (q (q (q (q (w 0x94441f845284a3 0x1e5c00e80170042 0x9462ed88250416 0x114e2bc857f08bd) (w 0x7400b83630f9d 0x1214322483f8042 0x15c3ea8d8b087a 0x49c59b877b00d2)) (q (w 0xc944d6838d0346 0x38c0788deb18a6 0xb7442788331326 0x1ef441f81dd0bfa) (w 0x1f5c3cb87cf0d7e 0x8400e80171dae 0x3a40788c62890b 0x78c0c3883f85ba))) (q (q (w 0x1e5c35f88330642 0x3b5c1c587d705ba 0x1f3c2ed820b04a2 0x272600e80170042) (w 0x7400b81870fad 0x1ffc1924a558042 0x1d7c39181b303c6 0x2aa642788330eea)) (q (w 0x2b9e4dc81e3107d 0x20cc12c8aa9071a 0xd8c4d68485040a 0x314c52a80e901e2) (w 0x1e5c3e786bf05ba 0x82c1288ed70fae 0x8400e80170bb6 0xb54042822e9757)))) (q (q (q (w 0x60c42280b30c2a 0xe3455485e10b06 0xd8c4d68bab0786 0x314c52a80e901e2) (w 0x113424282051392 0x1afc126819b0332 0xb743cb87cf0fa2 0x176c1058ed70fae)) (q (w 0x944010801d002e 0x126424f8d7c890b 0x10ac647449f8d8e 0x60a4e4c01d08be) (w 0x114c4e4849f893e 0x2b9c4c944538716 0x121422987971066 0x1f441288ed70fae))) (q (q (w 0x176c35f85cf0416 0x82e00e80170042 0xe22242c4c319b1 0xd8c105438981d2) (w 0x5c01087cf04a2 0x12b406f420b803a 0x78c20b85d881bf 0x3a426184dc84a3)) (q (w 0x114e2e784528bb7 0x2cc2568c830305 0x7400b80210fc2 0xb5c46546bf849a) (w 0x11341c586bf0f2f 0x8400b87d108a6 0x10aa229c20b003a 0x15c40c185090932)))))) (q (q (q (q (q (w 0x2ca35fc01d0a36 0x740bd817f0b02 0x114c42040b3849a 0x1f442e7838b0d7e) (w 0x93600b801d0042 0x10f2229c7850415 0xfcc3df45818bf6 0x1a5c36e84e30c2e)) (q (w 0x160442a86c10a16 0x10ac2b68841095a 0x114c0bb8509081a 0x742e7815d02b6) (w 0x5c01084d70236 0x209a08dc12f00d2 0x2ca0adc9590d2e 0x82c3e8811b0752))) (q (q (w 0x5c010801d0fc2 0x4946ab40b385ee 0x82c0cd81990166 0x1d6c19987268167) (w 0xfbc1f981b31346 0xc0c06f825f07ea 0x12b42c085d11326 0x1a446888410bf6)) (q (w 0x4ac093851d0a36 0xb7442787e10166 0x1f4441081e103c6 0x2ce010801d002e) (w 0x2cc05a82d11b21 0x26e441081e3107e 0x82c419824d1bd6 0x37e16989688167)))) (q (q (q (w 0x4ac01280e31a41 0x7400b80210912 0x1f0416e85170237 0x5c01087d10166) (w 0x348401240b3803a 0x2e0c0728aa882ef 0xdbc4c989ad1a76 0x16020f1c2dd1682)) (q (w 0x49c3f08069095a 0x200457d824d9a1a 0x104c59981e103c6 0x208408d85211082) (w 0x7400b802104b6 0x46e2fd84d705ba 0x7400b80210499 0x38c57d817683c7))) (q (q (w 0x5de00e80170042 0x1de434188231d85 0x34ec5c186f51b2a 0x3ac39482dd109e) (w 0x20cc1b7899301ca 0x7400b8021004a 0xfb4588424d8bf6 0x152c09484eb00d2)) (q (w 0x104c0f1425b8a42 0x362c1468b7883c7 0x37ac7128e970826 0x96c42081e30f7a) (w 0x46c0bb824d0296 0x5c01085fb111a 0xb741dc884f003a 0x5da08dc4d70416))))) (q (q (q (q (w 0x148c09584d705ba 0x2cc08dc11b10aa 0x78e5ac847482ef 0x215405981771072) (w 0x2cc0bb88391c12 0x5de38b8d288167 0x9360cd81991aad 0x10aa12dc42b0a21)) (q (w 0x2c8c3eb42d1891a 0x7400b80210166 0x2882059c20b0336 0x38c60c84dd06a6) (w 0x3442280b90d72 0x664412897b1072 0x288426e40b9833a 0xcce05980b88607))) (q (q (w 0x1c346b881e31079 0xccc42a897b1072 0x2cc412819d0416 0x2ffc23a40b38332) (w 0x78e10581d70166 0x82c0f180df1041 0x1f841c5879681bf 0x9343de80751bd6)) (q (w 0x37c468858100d2 0x129400e80170042 0x82c0eb80b30822 0x32b45ac87be83c7) (w 0x1c346b8883d049b 0x5c01080b910aa 0x25ec41c820b003a 0x6740cc81e3104a)))) (q (q (q (w 0x15bc283898c8173 0x46c40641e38a36 0x20f470487c112f6 0x6740eb871303c6) (w 0x82c05c88410332 0x8400b80df11a2 0x74059847f0856 0x15bc30740b38b9e)) (q (w 0x66453b40b98e26 0x152c27540df833e 0x67623685a28237 0x101c23b846b0195) (w 0x75e2a185a2833f 0x66410581091849 0x15242a1845e83c7 0x114e2c185108667))) (q (q (w 0xf4a22fc70d1699 0x11d638183d71636 0x802283c09502d1 0x9bc55045818532) (w 0x25722e8cdad0b96 0x148c1e3460f8a4a 0x148408d43c78d66 0x185e35d8e9a8237)) (q (w 0x2ee22bac57512c9 0x1a8c37486eb1c96 0x1c3c57186470c22 0x1bae34289b28d7f) (w 0x1bc23c2c16d0791 0x4343e846eb8dd6 0x444650479781fa 0x1fc03c87d0904f))))))) (q (q (q (q (w 0x1f404187d09067 0x16b44118ba0909f 0x25664cc80c09197 0x25961ba8d771c05) (w 0x2c7a4b4c6e31819 0x124c061498d883e 0x1c5c53f49998196 0xafe15f83769347)) (q (w 0x26b24e4c2b102d9 0x151c00c4a558342 0x107c5474a778a9e 0xdbc5c84a7f8d96) (w 0x2a8635d8c2c951f 0xf2a554c5491a35 0x1632573c26304ba 0x133455049f393e6))) (q (q (w 0x2c461ad8b029543 0x2f8a58dcd8d0c89 0x299c0b84b1f850a 0x371c1914a6782d6) (w 0x2d366a182b69683 0x16a2231c46307f9 0xda46994ba18e36 0x159e2b3859e9757)) (q (w 0x13b2538c51d14e1 0x10145484c0d8a8e 0x46e085811a9523 0x2ea260cc5230255) (w 0x53437a4c258e1e 0x163426286e50a5e 0x21c20a6cdbf0f4e 0x21cc1a988810fda)))) (q (q (w 0x154c51087ff023e 0x1f9441284fb0a02 0x21ca20ac4151a86 0x1fb61a98369103e) (w 0x54c37c82650115 0x1d5439d81370fda 0x10542ae85890896 0x2e0c6a187e50e46)) (w 0x21d444184a5029a 0x1d5409b81548117 0x16fc2258031005e 0x17c3f71b3e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,17614035657403322253988199937570127876),(5,8781713156154913759408),(6,99513923313749),(7,137454927200439),(8,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(23,79328117748186453378063264898794654263377284093329413),(27,30527885887121991804190725),(28,62871780490838325389918353),(29,66527433515093),(35,73753035317191154599231637),(36,869299743725289634),(44,423386197420032007),(49,100062739447861),(69,245023410805275497179772755484949088452612),(79,70125519875978382674305188),(86,837764099563708551),(89,1335399),(91,1491011),(92,123709488234689),(94,3837377657284981751813),(96,454896551270432809),(105,110621177075235400071102534),(109,8302007727800557535380),(111,1099005867796832419),(130,117110136324243),(141,123709353918621),(154,10404346508624382885915),(160,9224371956933029240979),(166,980480551227301171746524643357),(167,10847144917140509089798),(172,468412297619251205),(173,140754200305879),(182,14905446628856175190060),(187,136903694753961),(195,35737819324436),(199,490949539357368328),(200,999901383401685127),(201,127558852821190),(202,224307217989731),(203,123708011634857),(206,9445746397715736699085),(207,7822306793146197016708),(215,144296673280162957671179105701973771796520),(216,10773132750418941878276),(217,10773348923201055662084),(218,10773348927599370608644),(229,810742502202318980),(230,1026919682631073957),(231,1026915284316102788),(232,1026919682631049348),(235,9445746397715938083029),(239,262462633392378466706752110620),(241,12148039837),(242,262460819745340580137078677510),(243,1008927826794610843),(244,10847144912193109417993),(252,9076838540037728886919),(254,819750800968704134),(255,1035927981531660455),(256,1035923583082487942),(257,1035927981531652230),(261,1573027),(263,136903426236500),(271,126455716831369),(272,55531914207237),(274,7248248883),(275,495453140528382039),(285,1107989974488637606),(286,174826644299830),(287,12953551031),(288,1035947774888738918),(289,1436706559140151340),(293,118779396995075568186834948),(294,9187136147929090941013),(295,123708011618466),(296,495453140528062471),(297,15101296785),(298,102266259734690),(301,74357424408490929508958342),(307,604186074354943536044875063464),(310,1153052362061512877),(314,8191345249716041629844),(323,30239925592079),(325,1008923427472842921),(329,860289795288826018),(330,123151745204276),(332,14899667119),(333,131404995559591),(336,131401304367238),(337,855780697969049745),(343,127005875388582),(347,32038895664264827462058000),(348,761165517469425716),(349,837766848812695697),(351,7121294490099111927953),(353,837766849014022289),(354,1153027620096778402),(355,74961592098329422049026168),(357,77378373754336014845100177),(360,126457864577158),(364,74357424381469331744735380),(371,1099008066954502340),(378,5839167556),(385,5704744980),(386,130856985018558),(388,454910295165706260),(389,103366241058964),(394,135252682399925),(398,8032106581893267862889342724923406),(404,17614380564842425028692158333682303020),(405,12752183462),(409,1013431426489106595),(414,1761493),(416,68010231742057156204273716),(419,9445782431459014271138),(421,74357940935336641697374386),(426,4401807827395076966181142820651144),(428,262463237855265752723526688774),(430,1013416031312847010),(434,292758717542432797),(437,468429890140741637),(442,10847144930335655264275),(443,869298643609600157),(450,105565801316508),(452,14647097636781151133702),(457,1117015317564457080),(459,122058542555271),(460,1035946126090887302),(461,292763115857379348),(463,106115691282594),(467,108313439240333),(469,9076897079684448559266),(470,105015642783906),(471,12819202210),(472,100617462055074),(483,75263897394257518854242500),(486,15503990967),(487,67076987822125),(493,80273342496835),(494,1031424932129833108),(495,262470492369517728868474404903),(497,10939580516),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(508,6778691661),(509,3837377684775725506565),(510,11953940565911115702276),(515,116561924366468),(516,125358017388676),(517,125358554259588),(524,9150593984538441326749),(525,1031430429688086685),(526,12027736550504854511622),(528,999917878962151559),(529,1153058410180812983),(531,126458200178887),(532,117661570228358),(533,126457663250566),(540,135254628827351),(545,137454457438398),(547,55529968205861),(548,140754267463870),(549,15053020595190753755202),(551,923326993851793540),(552,123160135106716),(553,135254360342726),(554,932334193106534532),(556,391858251249393671),(557,986377388634980484),(558,8302030241949530955840),(559,136903627808961),(561,11953940565911451246596),(564,9887945740058032709636),(567,1153052362061488304),(570,9445863491304504672418),(578,84023517686049007905202226),(580,14497259677),(587,1108013067185864867),(591,122060220784830),(592,127008023109777),(597,53331481591825),(617,140750441922729),(618,981902380739747986),(626,125906229469331),(628,126457663250575),(629,990910679573102740),(633,34088551882774),(643,6936754980772325261457),(644,122060287959238),(647,3837314625581896466439),(650,140750441865392),(661,52232909922324),(669,172041),(670,9002997515050206584980),(671,12953509949),(681,53332622712861),(684,1765446242529656878),(688,16616688747296235092697038377055305734),(690,71939646596776409890603142),(691,1108009218089877719),(694,8302025743849005637831),(698,123708950937735),(704,8486502173640259592326),(713,35737685082148),(715,468430992672677956),(719,1108007568822436055),(727,99515802632276),(729,15436906723),(731,756690503667785768),(733,722988418740655753939327975428),(736,1153058408100176040),(739,1062977070777794724),(742,1071984270166614182),(744,604183958513357732669514031252),(749,5704687635),(750,131407277514886),(751,869295345410384034),(752,454899300049502253),(753,3959857188),(754,118757189099653),(757,16711950505),(758,4990047236500343779694526687797298),(759,1071984270166769830),(764,463926291520200745),(773,98967322140813),(775,1153058410180911287),(779,990909030104334517),(782,981897982156013608),(787,122602459422802),(788,47832917008403),(789,1153056759436787895),(790,722988418703555085364703068164),(794,1639370194458083372),(799,130307430383788),(801,201218077802542),(802,201218077605934),(805,9076843046387410395302),(808,1044962122311327951),(809,1044962122512392367),(810,65894242622850078675615876),(811,137455463948463),(818,8486322024707429556361),(823,135252212498579),(824,12885778485),(825,2398355985748178935849),(863,1040455223880261794),(873,1002768005627685544232784904196),(874,6778740821),(879,1153058410315186389),(880,140754200363224),(885,7248584789),(891,981897982156111924),(897,140753462083774),(898,1108007567077163165),(910,1751936540138848260),(911,3837377668281709010985),(912,1769950938648330244),(913,1787965337157812228),(914,46732801245204),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,945855437886095507),(920,137454457438383),(921,31435871731116694447652880),(922,3318025),(923,122059683774639),(924,3318029),(925,3350797),(928,3252501),(930,3318037),(931,3350805),(932,3186967),(935,262470492037476332793191841836),(936,3350807),(937,3318043),(940,3318049),(942,3219749),(943,3252517),(944,9003056068993060544681),(946,3350821),(948,3252519),(949,3285287),(950,37178269437340427645190210),(951,136900472766504),(952,1769972931565568044),(953,1031447471111061600),(954,1783483730447679532),(955,14352044320389790793794),(956,1819512527466643500),(957,1842030525603495980),(958,17614238573116594006839822205619388460),(959,945856537599049875),(961,14499618272979467206722),(962,122105418783585388640698400),(963,1099004218327802025),(965,3187007),(970,53881573171255),(971,963869836059918422),(973,3252549),(974,2990405),(977,14942340130748496445506),(978,123709823844559),(979,14610298737421724516418),(980,544992186539229222),(981,544996034964398118),(982,1499175),(983,125907236135081),(984,269902967459890680502558244892),(985,633895426261130433643538620578),(986,3318111),(987,936844941103079560),(988,17181687991),(989,80273342496875),(990,756685010740740136),(991,1026900988382969956),(992,954843394345042004),(995,4706088535477877643381044008779910),(999,864771401797632064),(1000,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1007,12953493666),(1008,657604719426961424),(1013,463918595878346759),(1021,122060555919507),(1029,14496997533),(1030,810728206269186100),(1037,14905446623357811671084),(1039,12953550993),(1041,468430992672546863),(1043,117110606307506),(1045,1126036810940031166),(1047,8781695141208258961583),(1048,9039940542793661210792),(1049,963850594338021462),(1050,3837377668281373466665),(1051,32947139744644019507281964),(1053,1153045214564909201),(1055,212951378866001689299296362502),(1057,968374535735902355),(1059,16711868626),(1061,544994935452770340),(1062,1026939476591943827),(1063,963863238788849750),(1064,47834259185671),(1065,127558651486415),(1071,2150098844208105591415719610859524),(1078,7248289851),(1083,2150098844208105591414070947512326),(1090,123160269258848),(1093,66527634972742),(1094,468430991934283783),(1101,3837242560841032974372),(1104,1117012568181407864),(1111,74357498236005667501957255),(1114,8560329705973257527462),(1116,574474000446768720772995268740),(1118,16712106153),(1120,9445804950009323200717),(1121,9445859000900962844834),(1122,1130509071734243476),(1123,2150190453584401461496005454520324),(1124,468396903785209861),(1125,3837386693622905561120),(1126,100617260728482),(1128,1116972980930379896),(1134,468400752277233669),(1140,12282405030),(1145,3837377677627222302761),(1149,9150598491985956544632),(1152,46734747688969),(1155,100616858026146),(1156,56631157776466),(1157,463924093772251215),(1158,1153045214564942031),(1159,779213455781740692),(1160,7248453700),(1161,17181687983),(1162,3837386676579804168214),(1163,56631157776406),(1164,140753462083795),(1165,67624126308374),(1166,1013432525396541492),(1167,1004420928095289396),(1168,5839167508),(1169,122060287959250),(1170,846776246285262988),(1171,495453140528439366),(1172,436884902009765905),(1173,51682885673030),(1174,32040039506532928642973762),(1175,977373484559269928),(1176,17614380569785721819540063253036343300),(1177,1013431976714764481),(1178,140754200477909),(1179,3210107297282891235332),(1180,1499302),(1181,57181383335972),(1182,1499314),(1183,9445777926209985183919),(1184,66498890031610684440100996),(1185,140750441906359),(1186,14430150804),(1187,810739199237718068),(1188,81919253839900),(1189,15504023750),(1190,12147990664),(1191,609136625549358421578964369570),(1192,30240126828564),(1193,756686656652083240),(1194,2150098845719447346883892655210500),(1195,1116974629257904180),(1196,55529364168745),(1197,7859128224801036189853),(1198,1153058410180837559),(1199,12953510066),(1200,1098995419684708499),(1201,17181450416),(1202,2150187987074752483947930261454867),(1203,12752183474),(1204,16844857373),(1205,106115154387079),(1206,15101075598),(1207,5704417285),(1208,125358352932996),(1209,1837528578062385196),(1210,8191178622027722629265),(1211,3837386685926122905641),(1212,1013430876733325493),(1213,117110136520868),(1214,15101051022),(1215,14161469606),(1216,12282380454),(1217,382843355748802580),(1218,136905573990593),(1219,9445854497302812336344),(1220,9445746394416664862917),(1221,118209782366374),(1222,9076843046387612049615),(1223,292763116192899092),(1224,8187715613),(1225,32989040254996),(1226,74357940935341591244529842),(1227,136905708282069),(1228,932341889620869256),(1229,105007051849766),(1230,136905574121688),(1231,292763116058705949),(1232,53332622712849),(1233,136905708314817),(1234,463926290647785513),(1235,114912320618564),(1236,3837233538248413872133),(1237,1108016365116571831),(1238,32989040255012),(1239,554002134774620196),(1240,1121496924677243028),(1241,6778691666),(1242,53331683188753),(1243,8560320682275354673205),(1244,34088551882790),(1245,13892968602),(1246,9999917124),(1247,1941626),(1248,382841706011574301),(1249,1062977070777933987),(1250,1098981675319402643),(1251,3837377660034230853670),(1252,122105418783589787157012497),(1253,54431530385428),(1254,46734747541533),(1255,243207025671061508),(1256,3837377666631099293704),(1257,28412966863737468869582852),(1258,1153027619761176733),(1259,1026926273861558336),(1260,77380034150470326601253037),(1261,1035923583082487951),(1262,35738289086496),(1263,138000387637410),(1264,35737685065760),(1265,9445804950007846592688),(1266,17181368415),(1267,1153027619291414685),(1268,454892702174330888),(1269,14026547232),(1270,9445854487954815623337),(1271,423386197419933718),(1272,6778691604),(1273,1010191112170150298344103624736),(1274,127556302217379),(1275,9445804950009255690412),(1276,9003056068993060470869),(1277,14899699869),(1278,468429892288561160),(1279,1026919676791791668),(1280,1026920776303419446),(1281,8187912261),(1282,6778527789),(1283,1035926876180766772),(1284,1031427681043259561),(1285,609136625549358421578226147490),(1286,9003042535651304448173),(1287,2056300),(1288,6509821969),(1289,9076897086833086128275),(1290,4058752127206357917734),(1291,7248453652),(1292,884787),(1293,486445941139210300),(1294,869298644079460514),(1295,851279847053607069),(1296,679996),(1297,5704810556),(1298,120960977617053),(1299,382843355278901268),(1300,1098977826827509908),(1301,1026879545892315177),(1302,14647106643980540108804),(1303,1126035162746544318),(1304,135255903920318),(1305,14966071328),(1306,47834460635158),(1307,30240126844950),(1308,391851654179504150),(1309,8560320698775009263749),(1310,47833453846550),(1311,117110270566547),(1312,7674638263315883761806),(1313,4026966036),(1314,936843839980814476),(1315,8301904131263621775508),(1316,75566940623001156706558099),(1317,959364587702091923),(1318,4464575992130506661895),(1319,135255903944891),(1320,8523260544995784310824),(1321,936835043887792261),(1322,90713736273973),(1323,468430992672366599),(1324,114360551874702),(1325,53330676531229),(1326,69823399128548118870745222),(1327,46732801359901),(1328,981901280825409620),(1329,436884902009708561),(1330,105565263495222),(1331,66498004439271410540642444),(1332,113260906021007),(1333,864776894657568821),(1334,67626274054214),(1335,815247201609728157),(1336,1121531562716487861),(1337,1941564),(1338,15089936610131060293671),(1339,995412629462950021),(1340,15101239444),(1341,47834460495901),(1342,4058752127208035762198),(1343,8523409190731657134287),(1344,14295670947),(1345,15101255825),(1346,114360954527880),(1347,815248850206040209),(1348,8117414164280441471121),(1349,981897982155816976),(1350,35737819324452),(1351,3557064733),(1352,567040919343837847599174451333),(1353,292763115588919313),(1354,1126023616330735799),(1355,140754267414711),(1356,119687567144360528807575596),(1357,17614360195764928077432756408097587204),(1358,495452590638030889),(1359,1107994922022486151),(1360,972894630655205523),(1361,468430991665971238),(1362,57181383041069),(1363,14647138180723541983236),(1364,1153045214162231501),(1365,136904768757976),(1366,9445602261084499361949),(1367,1076417492458979366),(1368,9261364533069014925476),(1369,1121524412534521910),(1370,140750441906338),(1371,1153045214564909263),(1372,1153045214162247888),(1373,1153045214162247887),(1374,9445746397715938082973),(1375,9445746396066469306525),(1376,9076870067985174544455),(1377,126457663250599),(1378,999917328870719671),(1379,8523395679932774629508),(1380,1013416031312691357),(1381,382836208453361669),(1382,9445602263833748193425),(1383,9224227824150620029085),(1384,122057536102542),(1385,990895284665163924),(1386,1035945576267300947),(1387,56630687973398),(1388,9999917138),(1389,122058542801031),(1390,972894631594852533),(1391,1035953269896061033),(1392,124807187701924),(1393,140754267463902),(1394,124806717800596),(1395,59927746158624),(1396,118211795779765),(1397,391858251249369095),(1398,1067447680156934276),(1399,15571148963),(1400,1040457422433992870),(1401,468418346275381265),(1402,9445840973305092604066),(1403,495453140528324646),(1404,1153052361390129314),(1405,86321663098964),(1406,1031423832416747653),(1407,135252212621487),(1408,1153052360450637933),(1409,2150098843603716459575852614696964),(1410,127006345191605),(1411,1117016417612955768),(1412,1013406682913538184),(1413,454893802491289620),(1414,468430992874070054),(1415,12953510069),(1416,17613609734229285804612571495567343620),(1417,127006546469026),(1418,9187577550725990326455),(1419,9187491977383724376245),(1420,136354408792184),(1421,33550569483644323670048772),(1422,126455112474729),(1423,3910993502292410728487),(1424,436884902143926289),(1425,12953510054),(1426,819740898450972726),(1427,9445840973306166345890),(1428,1035913683047817277),(1429,1499317),(1430,1153048513099432098),(1431,1153058409375260853),(1432,136901949841586),(1433,56631627538470),(1434,1026920778719633462),(1435,144296838723723621971026709771024144056324),(1436,9445849982156702154872),(1437,4464575992129231691817),(1438,1026919679208005684),(1439,1108007568553853107),(1440,32038895677778925147488278),(1441,127008962437289),(1442,262463238002862224961412677641),(1443,884835),(1444,59380608049188),(1445,554003234286264358),(1446,262472607141070750190433304605),(1447,2150190453584585897409895756611588),(1448,752191854459879465),(1449,106115489988671),(1450,4058752127208773836841),(1451,64079746868077093224218708),(1452,6778708053),(1453,5167947836),(1454,463926292795285545),(1455,968371786755506323),(1456,118209647952019),(1457,118209647976595),(1458,1335350),(1459,118210453495989),(1460,14497259701),(1461,3837386691973973729321),(1462,981897982156210240),(1463,7674638254518985359493),(1464,391843407506776071),(1465,140750441906352),(1466,6494033123002691993736),(1467,876604),(1468,3910998008641286946860),(1469,68916889244808477129744541),(1470,107),(1471,7248289845),(1472,491579),(1473,483357),(1474,1126030763626258622),(1475,74961555258889419034435704),(1476,696387),(1477,12953551024),(1478,743151115872550920),(1479,3837386676580274069545),(1480,4026966052),(1481,247725470584791078),(1482,33539064520742),(1483,401453),(1484,57181383336013),(1485,532539),(1486,57181383303245),(1487,468430992672219143),(1488,1013430876934635713),(1489,468430989786751023),(1490,468430992672809039),(1491,1153058960070860990),(1492,1153049063459520688),(1493,35737349365777),(1494,137454457462977),(1495,140752992321726),(1496,495453140528414807),(1497,60480052568151),(1498,468427692862652424),(1499,108312969494662),(1500,1071984270166999238),(1501,1126035161672704190),(1502,1026940575633997924),(1503,9076843046385195868322),(1504,617050326775963686),(1505,106115624304816),(1506,1126035161672589502),(1507,454899300183744553),(1508,1108016365116571771),(1509,1031421083033829512),(1510,604182447060917304153515196564),(1511,113811265822860),(1512,238715522013962260),(1513,269902968788186869195566759980),(1514,1153049061915754605),(1515,135252212621478),(1516,745532),(1517,1108013067185963174),(1518,14905446628855839596585),(1519,1918587496001439842308),(1520,981902380337037398),(1521,3910993502292410744876),(1522,6510190624),(1523,9261373541367915528358),(1524,137454457381054),(1525,35738087776288),(1526,1108016365452378302),(1527,1108007568553976006),(1528,9076798002144060678229),(1529,6107603012),(1530,1108007567077245090),(1531,140753462083777),(1532,468429891281420293),(1533,468430992873914404),(1534,8187945037),(1535,463926292258414633),(1536,73752887684684622807072900),(1537,6644473876),(1538,113809185407112),(1539,16711999710),(1540,77380329325404802447556806),(1541,1153056759436640418),(1542,73752555643291296035217556),(1543,53332622827552),(1544,34088820334630),(1545,9224480044422792798398),(1546,106115355779234),(1547,1008892638194090080),(1548,16711852180),(1549,1130537659036631188),(1550,1108007568553951303),(1551,12684271684),(1552,815208713937395780),(1553,959366236432547868),(1554,1044962122244161712),(1556,936844939492442252),(1557,884827),(1559,19647332235249081842475045),(1560,5704925261),(1561,127558852591782),(1562,8117490733720443977873),(1563,114360954527884),(1564,67623992074276),(1566,792713258406576263),(1567,468427692862636064),(1568,35737148137504),(1569,57181383442509),(1570,1099008066954502308),(1571,15503646889),(1572,130307430326404),(1573,468430992874135631),(1575,3837386691975785865248),(1576,463904850171019311),(1577,463906499438460975),(1578,463901001544548359),(1580,215511728767022),(1581,468429893093924934),(1582,14315123785353289572356),(1583,1062976519612530857),(1584,6778691644),(1586,74357129116409532003090470),(1587,67077457584181),(1588,140754200461527),(1589,999917878559064212),(1590,136905574064344),(1591,1639370194458026028),(1592,8052374130474456311964522525278231),(1593,815247201072857245),(1594,9113736533434378395812),(1596,1044961021390258340),(1597,136904567431384),(1598,16711983329),(1599,104465349951633),(1600,16712007896),(1602,6198763614035793461288),(1603,14496702599),(1604,140754200338648),(1605,954862087519248519),(1606,9150593984538440376373),(1607,14698602694),(1608,15089819494550180372486),(1609,1581232),(1610,12953567420),(1611,1026919676926140468),(1612,1639365244575252524),(1613,137455665397953),(1614,77379443278135985015545897),(1615,7674638263315883761800),(1617,468430992404308006),(1618,9003056068993060610221),(1619,8744603462786566275220),(1620,10219973647878851231810),(1621,83722024154955344087973954),(1622,2040037),(1623,56631157776469),(1624,1013431426018943123),(1625,10537279621),(1626,55012323650655255618715782),(1627,47832447107091),(1628,100616857993255),(1629,468429893161099300),(1630,56631627522084),(1631,468396903785332741),(1632,67075914219597),(1633,53332421566496),(1634,4362444832),(1635,4464575966839121977352),(1636,75566940623003906559590578),(1637,463901001544704022),(1638,1031427680908943508),(1639,2150098845719631841347876782391300),(1640,1076417492459208774),(1641,7674768869354344947848),(1642,140752388079791),(1643,144297005587169337887797071298041693143044),(1644,10256777048639016419346),(1645,468427692258435089),(1646,923334691171475592),(1648,140752589545662),(1649,2597141),(1650,81917643251765),(1651,1031423831812767891),(1652,15101264080),(1653,1040450275608510662),(1654,8187715629),(1655,1114133),(1656,17181450409),(1657,1581225),(1658,3136216737647807332357),(1659,1117015867253227668),(1660,972858890352377924),(1661,1112516666678870180),(1662,1117020816129425449),(1663,140753462108350),(1664,17181565118),(1665,14315123789751604518916),(1666,292768064196575261),(1667,136904097587413),(1668,1108004270019068111),(1669,1121531562716496083),(1671,9002984002601856114836),(1672,436884902144081949),(1673,46732935602205),(1674,136904768757953),(1675,436900846740611132),(1676,604184865318429938479590047876),(1678,869298093988085922),(1679,2040039),(1681,15101255878),(1682,138003609223383),(1683,30240126771220),(1685,9445777906967457898660),(1686,119311306784854),(1687,4026900517),(1688,9003002018649833898131),(1689,292766964349378577),(1690,140752589619407),(1691,122060287959253),(1692,1116971880478941249),(1693,3557179437),(1694,1013430877135978650),(1695,14496997523),(1696,123709353525384),(1697,6509797393),(1698,15504023718),(1699,125906363785349),(1700,9445858989355889598647),(1701,105007723020320),(1702,1121513419298078901),(1703,9445602257236074447005),(1704,215421516141055859897210675204),(1705,1040457413842886675),(1706,1126035162746331326),(1708,46733808115741),(1709,123709488251078),(1710,463922444504588329),(1711,1153045214564819101),(1712,1013406682913554568),(1713,17181712567),(1714,8187813933),(1715,1098994319703179412),(1716,468422194566078471),(1717,1022438075987951764),(1719,136903760986196),(1720,140754200223925),(1721,140750239948895),(1722,16712106216),(1724,74356280534697629862477956),(1725,1130538761300140230),(1726,9076870063036634284222),(1727,1116979029250982008),(1728,544994385696464934),(1729,945855438087422099),(1730,6510092305),(1731,262463237744553761983627837444),(1733,4058752127206894788649),(1735,1071984270166646950),(1737,1071984268623061157),(1738,2028404386586195586886435954900998),(1739,57180980633668),(1740,1008926177124515936),(1741,2150158270771006118245676999958572),(1742,122105418783588137889505312),(1744,4058752127205888016406),(1745,999917878962176183),(1746,2150185501824244315472405742198790),(1749,1153045214430683341),(1750,1067474069576982676),(1751,71939646596761015184359593),(1752,14161526967),(1753,67103352950438942177542276),(1754,1035927981732978822),(1755,91812912316438),(1756,8560329705974398263431),(1757,1918587497101152796676),(1758,9224444015624163000482),(1759,119687567288493311217205314),(1760,3910998008641286930471),(1761,46733271146525),(1762,10773389486384832880644),(1764,1117018059967209554),(1765,8117526774614708363397),(1766,140752589652184),(1767,9150598490336890814584),(1768,9076870067985174806567),(1769,990912325082054796),(1770,16711606450),(1771,55531041988661),(1772,9683608126280175607506750499066012999159835328535),(1773,118757189099655),(1775,9076870067983295602854),(1776,3837377660034230853640),(1777,9076870068535266394247),(1778,468427692258238472),(1779,1153058408905818320),(1780,116561924366471),(1781,463904850171043881),(1782,15101075632),(1783,3837386668332997222408),(1784,1108020213407473862),(1785,797218504884690982),(1786,2150158272886700134585218636455982),(1787,468427692124217361),(1788,123709353427077),(1789,463926292661051433),(1790,1153058959534121150),(1791,136904834859108),(1792,35738289086512),(1793,51682885427219),(1794,549493036447842323),(1795,14899724315),(1797,468400752277372945),(1798,70126220951326327857029282),(1799,66527232188501),(1800,1035933475532513344),(1801,66526292647977),(1802,14497259667),(1803,382838957232390173),(1804,436900846203306001),(1805,1004415980292866088),(1806,2150158270771006118239079124811820),(1807,114905475194897),(1808,1121496924207546530),(1809,71334740861516989099909265),(1810,29140413947945),(1811,468400752277372935),(1812,3173137230899041058820),(1813,9150242665829321703544),(1814,1108019661034135700),(1815,4464566955791106752548),(1816,92919269843089),(1817,5704687645),(1818,752158319288500311),(1819,860244157368016937),(1820,138001461469350),(1821,122060489080989),(1822,127008962502831),(1823,9150684039486477860984),(1824,6715317451105015078933),(1825,8486204891529061244949),(1826,125355600846953),(1827,116562259910788),(1828,15235268791),(1830,9224371956933029675195),(1831,126459139006569),(1832,1035951067718557792),(1833,1035926878462746676),(1834,1035927977974374454),(1835,1026943868463816800),(1836,1026919682362122292),(1837,122059683774609),(1838,932349588282679432),(1839,8560329707623531487365),(1840,32989308690452),(1841,507587455961990950708201242668),(1842,468410098126192657),(1843,1031444175731146949),(1844,14315123807345938309124),(1845,51683154124822),(1846,3099179116718851145732),(1847,25389656068923176257732614),(1848,28412966872730374338822148),(1849,1008923424519667808),(1850,936828446482432135),(1851,122406174444905658178486278),(1852,454896551404675113),(1853,9076870067984973611171),(1854,3837386685927398170694),(1855,454892702644117512),(1856,1153058410315030697),(1857,32038895664264827327799312),(1858,1153058959064309979),(1859,56631157809239),(1860,17181565121),(1862,131398552559703),(1863,118780872923779590154469442),(1864,860240859504279581),(1865,138001461469223),(1866,2150175605558518093897895155974188),(1868,7084400999202511085715),(1870,1076474121670148136),(1871,9933299847),(1872,105009199374355),(1873,47833453608979),(1874,569483551637777677844629520450),(1875,97926828761958442332684358),(1876,118780872779649556926545964),(1877,144297005566904261862805316873531551170626),(1879,1026926276277772352),(1880,14698586269),(1881,1182079706313987707294388824990926874981056516),(1882,33249297426088228964261943),(1883,554003234286264407),(1884,74357719601440902302318798),(1885,3099179117818564100100),(1886,609138438938087832522307698696),(1887,73753182891143744342892677),(1888,702640713217089569),(1890,17614035662355989179312936250324959236),(1892,16711876777),(1893,855779597047955593),(1894,609138438975003871658447847592),(1895,59380540940373),(1897,9076694405056833142919),(1898,486445941273698389),(1900,9150611998933997396054),(1901,1035947775090065607),(1902,8302016732800855998516),(1903,477416199211565085),(1904,1126035161672720574),(1905,15504023687),(1906,972894631259168916),(1907,864795043847962779),(1908,995401083450130587),(1909,968374535534575763),(1910,7896071221203576725568),(1912,136903425556564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db43888ae31101 0x6242ad855f10e6 0x1b8c43a85910b16 0x21d4017808a826f) (w 0x3440a9402f9106 0x273c0aa408b82ae 0x16245538e0301ae 0xc00384690116)) (q (w 0x534225873b005e 0x18c43198137094a 0x1bd437c86830dca 0x21d459e8d431706) (w 0x1bda001c87f1106 0xbe298848f08da 0x1bda045c3ff01b5 0x168c25780d18a86))) (q (q (w 0x1494554891d1bce 0x2d6443d40d78e2a 0x31ec0ad887f01b7 0x35e29280d710f2) (w 0x35a09bc64119fd 0xae443c40d78e2a 0x37dc3f2414d9d02 0x1acc4c2887282ab)) (q (w 0x35c43e415b8a46 0xae625986f684cb 0x105604b84b7186d 0x3b72234c46b0ded) (w 0x15c42d1473b895e 0x357c1a085a28eab 0x2aa406843419576 0x34628987551576)))) (q (q (q (w 0x3b523aac075198d 0x1db632086790c5e 0xf4a3f6c2d712c5 0xb8c58147ff8752) (w 0x309e2c18704954f 0x30b6443851d1d91 0x27fc0aac7ed02a9 0x215c3868cad1cb2)) (q (w 0x21f422f8879185a 0x325a22fc88701ae 0x21e444387ed995a 0xee40ad845f10f6) (w 0x1c5c4c3415b910e 0x4f437b445f8d62 0x30b625b86f6930f 0x279c55a82c106ed))) (q (q (w 0x2ab415f8acc956b 0x2ab6709815a857f 0x1f92566c0b910f9 0x2c4c16b88810eaa) (w 0x1d560ad8825054a 0x30ee43e84b51599 0x1f946a18c271009 0x31363638825096e)) (q (w 0xcfc29780cf0a55 0x96439387770e3a 0x331c109875b1746 0x21d41fa84310c5a) (w 0x10440ee86071106 0x23240678722867f 0xcfc5f984df0f4e 0x1a0c34484110642))))) (q (q (q (q (w 0x36842ec82510d16 0x191c44081dd0baa 0x21fc31b867d0c82 0x1184303888310ea) (w 0x9441f9815484a3 0x2ab443d8c3b189a 0x21c40ad86070eaa 0x186c3b68a9c82ab)) (q (w 0x9462da82051102 0x1bdc2598b010dd5 0x9443238ae30dd2 0x1b441f98df70fca) (w 0x182433c433f8c0e 0x3b6c288461b8c8e 0x1bf448c867d0dd2 0x1034647462d8d8e))) (q (q (w 0x190432685d90dee 0x186c44081dd0c5a 0x186e48f86070c72 0x21f456686e90e75) (w 0x21fc128833f15c6 0x55448f8bf50c36 0x209443886070eaa 0x21ec363815b0da2)) (q (w 0x1a9c5d34155955a 0x1b1c0aa83a5065e 0x3820aacaad10f6 0x1b2c4c6425185e6) (w 0x186e31b82e6867f 0x284c706462d9cce 0x36e472f880d0ec2 0x1b2c2d886b710ae)))) (q (q (q (w 0x20947298b3d0c0e 0x248a375c5f30992 0xec43c476d923e 0x247e28d852110f6) (w 0x5f40a281390aa9 0x2fc03f8079101a 0x21ca05fc46d005e 0x1a346db498d8316)) (q (w 0x181c5a188569427 0x952556ce53167a 0x1ebc07d80e105e6 0x2b364128407101a) (w 0x41c047835306a9 0x1a1c3b68acd0dea 0x19d40e981ef0642 0x3514771838b10ae))) (q (q (w 0x2fc770860715c6 0x1b1c25d8e53167a 0x2ab44388537005e 0x154422b85350a66) (w 0x10a233ac45108da 0x2cf43b6c94b1dc6 0x115c33a8aad9ca6 0x215a33ac46d0aa2)) (q (w 0xbc41286070d7e 0x19d633a8acd9ca6 0x6025a1c5430e75 0x20344398139073a) (w 0x36bc3f281f5136a 0x123424984b30bde 0x128c37b85550922 0x2b3443e846d005e)))))) (q (q (q (q (q (w 0x397c2d886b70ec2 0x394c33a860710ae 0x2ab21cec5f3167a 0x19d4375839d08ae) (w 0x130c5818324873b 0x14d457144918d1a 0x124e017859d0e76 0x32d233ac71115c5)) (q (w 0xfcc4ff89470f5e 0x109405d843707da 0x323c0be8255081a 0x2094527800f0e62) (w 0x2fc29b86cb0b9e 0x12ec251839d10f2 0x154429a864708ae 0x2ee017846d0926))) (q (q (w 0x2fe36585170b3d 0x1b2c017848d17dd 0x2fc37b46eb8176 0x11b401780bb0dd6) (w 0x19d40c488728177 0x2fe2a38535100a 0x12cc382898d0fc9 0x1b1405f86f70aaa)) (q (w 0x21ec01d88790b22 0xbc25188250176 0x124c43e839d08da 0xb44052817c8177) (w 0x14dc05d802f191e 0x2fe23684b30dee 0x12342a885170a11 0x161c05f84bb08ae)))) (q (q (q (w 0x31aa05fc46d005e 0x14dc69182d11916 0x16641a080d10e76 0x2fc43e859d005e) (w 0x3ac415c40bb8176 0x62c0c487e5100a 0x21e423684a30b22 0xe7405d887b0076)) (q (w 0x1c0c33583d6817f 0x2fc43983a90e22 0x21e40178b4310fa 0xe7405d887b0076) (w 0x2ec13288868177 0x1af4017859e817f 0x34606d80bb110e 0x21e435986630dad))) (q (q (w 0x221c35e86fd01a2 0x34629a802f0176 0x36e35e86630df9 0x221c64480d110fd) (w 0x1fb443d40d18176 0x221c1a0c51d04cb 0x1b6435988790176 0xbc35e80db01a2)) (q (w 0xbe29a80bb110e 0x346360851d0b3d 0xbe236802f0571 0x2fc0ad8e1f10e5) (w 0xbc3f240bf8176 0x1c24443402f817e 0x3152017c02f0176 0x2d442e240bb973e))))) (q (q (q (q (w 0x36e1718342817f 0x137a0adc0ab0ded 0xae60da83f50062 0x39d219fc609067d) (w 0x12942c5434380f2 0x2060408b6e873b 0x124e2d3802f0b45 0x2fd225dc7110d01)) (q (w 0x109467545358d8e 0x198e50887e48b3b 0x2aa2335c9490251 0x151c6e946eb8e36) (w 0x1d8624c81828e77 0xe8c4b581f30856 0x2ac4c347ed9646 0x31a4b5c18302fe))) (q (q (w 0x1b1c6134987814a 0x26d63888bae931b 0x140e28185050e0d 0x1160228477080d) (w 0xa4a282c4811cf9 0xc9a149c34504d2 0xefe66381dd077e 0x16e4637879d08c5)) (q (w 0x3a923cec03504c2 0x125460949ff8b9e 0x24c23e4a118852 0xd141874aad8802) (w 0x1ae406e8b0505d2 0x1abc1a78b0481bb 0xba42d886cd01ba 0xda440740dd8d72)))) (q (q (q (w 0x329412a434f9146 0x8435c85b103ee 0x3763668bd701ba 0x7142e282770625) (w 0x13541a546af8d72 0x18e422b831304aa 0x7242e28429008e 0x7ec1f386b90026)) (q (w 0x17a42f3882f0336 0x37417485b10d9a 0x71402386ae8697 0x10a635c82e90b62) (w 0x1b340fd8a9f1169 0x234226ac2e90b62 0x170c32d8b2f1c26 0x1f043e887bd07ca))) (q (q (w 0x1ae42d884d51172 0xf8c6a3834b01ba 0x32921a5c5cf0b6a 0x28ec1f244d58d72) (w 0xf9c0e486af8b92 0x16c42f485e703f6 0xd2c24b80dd0d72 0x2ba21a5c6470d9a)) (q (w 0xd2c06e86af176e 0x351224bc6b90b62 0x22ba24bc4970336 0x179a357c6cd084a) (w 0x20be2d886cd0c8e 0x100c00c8995129d 0x10a41f381c90b92 0x37435c82e90d9a))))))) (q (q (q (q (q (q (w 0x107c2d886af092e 0x346206ec34b105e 0x37400b819901be 0x16c41a586af092e) (w 0x283206ec6090d72 0x12635c8049143a 0xf4206fc3690605 0x1f24637434b874a)) (q (w 0x125e73385c28853 0x234c43d8a5f1021 0x20be48f88868d5f 0x21e4443803b10f5) (w 0x125e35b8496915f 0x22d62a185490c39 0xeaa45cc2b31755 0x11943a743ab8d76))) (q (q (w 0xf2c1e286f90502 0x1ec248fccc51736 0x14451c47b18672 0x1a34428405180a6) (w 0x18042fd83e2929f 0x283635b8cc8932b 0x53e191814f0649 0x1b8c3418cd10e0d)) (q (w 0x2b36268880c9473 0xd9c1e1825d0de5 0x2d0e3888e88965f 0x2212211c6b30845) (w 0x1b0453848858aee 0x258635d896094e3 0x3afa068c57b01a1 0x1ba46a44b518d72)))) (q (q (q (w 0x1261d0804896df 0x27f206bc0d7105d 0x1b245df43a18c02 0x127e2c2849e905f) (w 0x1ec24fec1151521 0x1ae471f47b18c3e 0x2e9e2fe8d8a9523 0x20fa16ccd0905b1)) (q (w 0xf84248483f800a 0x12465be891e87c3 0xd8c1f689b716fd 0x299c1378170923f) (w 0x18bc173460b8c16 0x641f3894a936f 0x3b325d7c023003e 0x2efe33d85e90522))) (q (q (w 0x2f5e38786e91d09 0x8ea5f7c3ad164d 0x1b245f7423b875a 0xea410583ac97df) (w 0x277c14885e897eb 0x2ef2609c6c50d46 0x12bc25a8baf0c02 0x17cc3238bd704da)) (q (w 0x27a123c2470e1e 0x1ebc0dd8681096a 0x2c7472782c90c72 0x27e38785f3048e) (w 0x2654123c57717dd 0x135c01d809f0e1e 0x391471e89de975f 0x191c35f8ae30e06))))) (q (q (q (q (w 0x90235fc70f132a 0x265457c42418bf6 0x135c04f85770e1e 0x17ec40b4af98076) (w 0x27c4ca83ae984f 0x309a61dc03b09ae 0x34f42a2895101de 0x6840df8e53028e)) (q (w 0x2ebc72a8e4f163a 0x1934120864f04aa 0x2c9c34f86bf15f2 0x15dc26b809f1876) (w 0x906387803b132a 0xfc32f80130f8d 0x90467d85c5080e 0x30ec59386910d3a))) (q (q (w 0x2ebc38789950be6 0x15dc35f8e4f163a 0x193c01d84d7013e 0x12d42d2424195f2) (w 0x101e2bb82410e1e 0x6fc72980ef12a1 0x11cc61385c70342 0x90431b84070a9a)) (q (w 0x1afc58e8e4f1caa 0x135c04f8baf0aee 0x215a04fc03b0be6 0x906303885901ba) (w 0x96a203c2590b79 0x229212dc6cf0036 0x197e45888a3013e 0xc8a35fcb930421)))) (q (q (q (w 0x34c219dc33b0672 0x391c5df47c78206 0x16c436581c9037e 0x1ae430482e7188a) (w 0xc645978b0295f3 0x2cbe17282e30d0e 0x2e4e2b8819d1571 0x9525d7c4b91851)) (q (w 0x30a635582ef0f0e 0x30ee142828d0bb1 0x118e21e84630875 0x19042eb8e93001d) (w 0x2b5c53e855b0d12 0x29f620983b5122e 0x75a626c57d1c75 0x11b42d341d78ad6))) (q (q (w 0x77448a4c558b46 0x15142a049158bfa 0xbc45984541827a 0x315e178893c9663) (w 0x952631cc531d65 0x15f43804c6b812a 0x13c0284c778dd2 0x26b41ac895080a3)) (q (w 0x2ea63888ba886b3 0x31ee265854312f1 0xba408680fd1af1 0x2f2e1528bca9907) (w 0x359a60dc6931835 0x23401b4c898d2e 0x1d4302843e806f 0x140a046c4ad07e6)))))) (q (q (q (q (q (w 0x1ea443f429b8536 0x9e423d863e8a07 0x322e1d489b488f7 0x2f4a53aca750fa9) (w 0x1f4e3d187d301a6 0x1bc443886e3001d 0x10dc0168467145a 0x1f343c184a9087a)) (q (w 0x156c43a88830f96 0x276a3e6c55d0abe 0x277c71c81830f0e 0x1bc23c3c3b5001e) (w 0x21c451687c518de 0x10f421b802d0f0e 0x22042098875104a 0x1bc2016c87f0ab6))) (q (q (w 0xb601684a90fa6 0xa242eb86830b56 0x34c322827d046e 0x21d444186410f9a) (w 0x22042ae855f0826 0x21d4441802c8f0f 0x104c2e7855d0abe 0x16ac341823704fa)) (q (w 0x99c33c402d8b5a 0x184c0a68af50c72 0xb444386bd0e12 0x16ac13e855b104a) (w 0x221a016c5ad10fe 0xb47298267995a 0xb62e785ad10fe 0x17dc729826710fd)))) (q (q (q (w 0x7642eb42678b9e 0x1c240a688570f9b 0x99c20988870d7a 0x1e1c5d8414d805a) (w 0x99c2e7802d029a 0x22bc35b8502805b 0x21c438481e1110e 0x1a44349800f0dfa)) (q (w 0x156c27a8267005a 0x30a2016cad70826 0x21fc19a88570d6e 0x17645d981d303b2) (w 0x209413e802d0c82 0x1b4427a88af0826 0x124a016c6c90bf6 0x5363878aa9123a))) (q (q (w 0x2202133c7c318dd 0xcd632086471766 0x140e1f88b9d087d 0x84a207c40f1769) (w 0x8840d585ab1ba2 0x28f419147d38c0a 0x276e20084ea923b 0x1bf2161c2cf0585)) (q (w 0x2fc443c4a3d8d26 0x1b04309887f067a 0x342c2854af58b06 0x2bd657a85830d82) (w 0x115e22684570aa1 0x2672132caf504c9 0x164257ac6b10c26 0x1c2449a4b9d8312))))) (q (q (q (q (w 0x99443c4bb58d7a 0x2fc638486da84cb 0x1af45f886b304c9 0x148c1a0887884cb) (w 0x1dec214426584ca 0x10a62af8c0e8683 0x1f2422586351855 0x303e35b8c4497e3)) (q (w 0x3ca522c0951489 0x1cc5fc4c298986 0x21f406b814c97f3 0x1cc20687d281af) (w 0x1aac4c047d397f2 0x12a5fcc6cd0be2 0x23c72e80cb08d2 0x28fc758880d00fe))) (q (q (w 0xa234c8051292 0x994443887b06d2 0x32c017860a8007 0x1fc4a48c4708d2) (w 0x201451f880d011e 0x299c273804a88d3 0x19ac23482cf039a 0x2524623807f011e)) (q (w 0x7364028a3f101a 0x1f94234c2b31c15 0xee40e981fb039a 0x13ea0e6cc4710ae) (w 0x156c0268501126e 0x2fe43838a11081a 0x1f4c00181cd1c72 0xec2da86cd062e)))) (q (q (q (w 0x22bc32380d710f6 0x221c62388570c06 0x20941a340d784ca 0x21cc388882f10e6) (w 0x2dba06bc82501ae 0x364c2e241cd8e26 0x284424689df0c72 0x18244a5876d03ee)) (q (w 0x16c43668d451dc6 0x90445786b7104a 0x9946238317110e 0x35e32380d710fe) (w 0x7ee36686471355 0x7ea0aac71102a9 0x35e1da80d70b06 0x7ee56286ad1279))) (q (q (w 0x9062c1864d0856 0x10ac38386a51589 0x1f940528241093e 0xed436781831b0a) (w 0x124a120c0d70b06 0x160c38783478a36 0x124c120887c8927 0x90613284d7115e)) (q (w 0x902083c1070bc9 0x35c13288871ca6 0x221c7298a7c8483 0x21ec06b888104ca) (w 0x124e1208879067a 0x164466184a50921 0x21ec43a818906d2 0x139e1208879067a)))))))) (q (q (q (q (q (q (q (w 0x12a427b802d0e9d 0x1644661858d198a 0x35c44088751106 0x140613288871736) (w 0x1d4402a84c70241 0x16242258ca31212 0x153c27841218952 0x10dc2ad83ed12d6)) (q (w 0x3a1c09045e58b16 0x21d444185010b12 0x21ec06b8881062e 0x12941208879067a) (w 0x21fc1e78e628a03 0x1adc51c896b005a 0x156c2af855d09ee 0x21d4441858b0bca))) (q (q (w 0xed424986c91102 0x21ec5038e53100a 0x221c6c287e51736 0xcf4273894904ca) (w 0x140406b824110f2 0x221c72983b50926 0x112a016c0d704ca 0x12442c844938a0a)) (q (w 0x21f2273c3690923 0x14840a6402d805a 0x9fc14185d8829b 0x140661d83c909ef) (w 0x90443c814d0059 0x3c0e98aae805b 0x104c484855b1302 0x1a9406b88810bf6)))) (q (q (q (w 0x132443d84bd0d5a 0x221c1208879005a 0x2ff42c5402d84ca 0x368c353829a8483) (w 0x36c44af8b230a22 0x1ee214dc3a50d9e 0xb443985898e22 0x182e2c685e58ab6)) (q (w 0x144403087ed0401 0x1b3c6d8832b0532 0x21cc06b83a30306 0x48214cc583005a) (w 0x242448b8505098a 0xc5c43a88830b16 0x182c06b88810bf6 0x994443829910f6))) (q (q (w 0x65c43941218bca 0x22042fe8857005a 0x65e132888701ae 0x4bc1eb821f0655) (w 0x13d445783a30a42 0x48443e871b032e 0x99406b802d10e6 0xb414c887a805b)) (q (w 0x215c0aa8878805b 0x48630388ae81af 0x55651a81891aa1 0x99442b8121110d) (w 0x99430388868243 0x30742eb419790ae 0xefa10fc4bd0d12 0x10c42c881891b76))))) (q (q (q (q (w 0xb44388417085a 0xd0214cc265110e 0x1a0c62986f11aca 0x232414c85d70d16) (w 0x87c26e89b309b6 0x21e45cd888303ba 0xb9a14cc02d10e2 0x1c1c34986e3137e)) (q (w 0x18242d88ecd052e 0x136c43f894707da 0x191c01688791366 0xe3c39342e79102) (w 0x2c0c3e183210683 0xe8e1fa83f318de 0x16c44a589a7177d 0x1d3a1dfc6470c12))) (q (q (w 0xc841c783bd187e 0x21fc1fc87d31606 0x359431783a3077e 0x13042618a210de2) (w 0x191c173868d0d0a 0x160c0cb82991102 0x48443a88830d8e 0x215c43888791736)) (q (w 0x21f406b8873005a 0x486346848481af 0x22045038641174d 0x2d0c1d4876d0e06) (w 0x221c01688710ab6 0x65e388887b04ca 0xa66206894b140d 0x2204173cb430ed9)))) (q (q (q (w 0xa6427d868916d6 0xb442b8871032e 0x65e43f833d10f6 0x1c445b983530de9) (w 0xea46fe83bf8dc6 0x215c43887550e22 0xcd45ae8881005a 0x35c19e887b032e)) (q (w 0x65e016885710e2 0x1a44e88b9b1605 0x140a216ce03024e 0x28b40938dbf00d2) (w 0x10347518b02890b 0x1a8c37185f1079e 0xc8c1c5838d0886 0x2cbc216855b090a))) (q (q (w 0x10b636287d303a6 0x1a1c34583cf0651 0xc9c192838d071e 0xca62af855d090a) (w 0x854242cb9b17b9 0x47c093872900d2 0x10b465b832913de 0x220436287d31292)) (q (w 0x16d45ae83350006 0x21ec26b88751106 0x65c43980d7067a 0xb4438885710fa) (w 0x12645688ecc8007 0x16c44a58585032f 0x191c3b686c50c12 0x1a245b58881128e)))))) (q (q (q (q (q (w 0xb4438885709f6 0xca643d887f0532 0x16c44a581971a89 0x65e3b686c50c12) (w 0x221c4408787174d 0xcd6016887104ca 0x215c19a8647032d 0x156c43d8299005a)) (q (w 0x13fc5098946832f 0xa641948197122a 0x21ec001887f0d6e 0x21f444380d7067a) (w 0xb4132885710e2 0x99444388570c0e 0xb631b867a8007 0xa06bc4b31859))) (q (q (w 0x35c669419799e6 0x62c3f282d5010a 0x3ac425286f70b1e 0x11fc001887d10f2) (w 0x24ac240858a8533 0x21cc2a988050532 0xa6643e855f032e 0x1cb42638ad712c9)) (q (w 0x25c0ad4329945a 0xb5404280cb0192 0xc75880d781ae 0x154c2ae84e682b7) (w 0x1f940ad88050312 0xa6443e88751b0a 0x16145278a0a82b7 0x16c432386c50f5e)))) (q (q (q (w 0x2cf472983ed0eda 0x22bc25f84db0be6 0x65c439815b10f2 0x221c27a8003104a) (w 0x624273415b84ca 0xcd667988728533 0x128c06587b718d5 0x160c4fd82bb0b16)) (q (w 0x1f940018085104a 0x21ec2a988051342 0xc19a887d02b6 0x29c56685108577) (w 0xaec2ad86c70932 0x24b2053c15b10f6 0x25c05386f70a52 0xb5452c80810196))) (q (q (w 0x120c25687e5010a 0x20145f285910946 0xc43e88751106 0x2bb2040c15b0576) (w 0x13a4647427984f2 0xcd60ad887b0dee 0xda41d78e0702a5 0xcd404c853510e6)) (q (w 0x2094053827918be 0x2040a582bb0ab6 0x22452c815b10f6 0xc04282d50196) (w 0x20402081268103 0xc16a80850196 0x21f44f5887d0cc6 0xebc0178c9e8083))))) (q (q (q (q (w 0x35c2678c4d144a 0x1f94402808505aa 0x65c439818b0312 0xc0ad887b0082) (w 0x534001c82510fa 0x21ec2b78346805f 0x221c0178879013e 0xe001870f04ca)) (q (w 0xb12017c49909d1 0xa7c1eb4041907a 0x186414589ed13ee 0x27da040c2d30bd6) (w 0x29e1bd82d30f66 0x3504290884d109d 0x3446981110516 0xa7c053861511c6))) (q (q (w 0xdec04088eb07ae 0xb4c41e8041143a 0x1c5c00688ea8083 0x10438d828b11a6) (w 0x185442782348083 0x10447184e5037e 0x7740ca404185a6 0x33c06a83250d1e)) (q (w 0x29e0ea86be8103 0x243206bc7df0005 0x1824766414d8ae6 0x56e36286470b62) (w 0x6561eb85df065d 0x2f820cbca1d0005 0x2f82132c5690ae6 0x168c2d38543095e)))) (q (q (q (w 0x182426a428b9552 0x253c5b8429f8b62 0x1a5c34f8e2c8577 0xcd60858a78858b) (w 0xe8a1a3cce50255 0xe3c66c437b85ba 0x6cc3ad87490e4e 0x22fc47c84f506f6)) (q (w 0x1a1426d86e7151a 0x2dfc16e8d3b0dea 0x2bac3038d9486f7 0x34ec1bd88e30076) (w 0x3a407886f50d0a 0x23da1bdc2dd117e 0x2040ee86e30886 0x39c43bd8cb70ab6))) (q (q (w 0xe2c1c7838d1cda 0x23e46178e2516e2 0x264c4d6803105ba 0x18a41c78a988103) (w 0x1d8c3af874501ea 0x39c21d1c0310366 0x34ec1d1405980b2 0x23e41bd80810747)) (q (w 0x52c4c989ad05ba 0xdec4a288d68103 0x10b61b18ce51326 0x60c09e85851779) (w 0xeba274c09702f6 0x31fc1bb4529908a 0xc1b18d168bbf 0x235c47188ed0832))))))) (q (q (q (q (q (q (w 0x14e407d82508833 0x5d45de82550f7e 0x211405580a9014a 0x14e60478097012a) (w 0x25429c852909d1 0xbcc0b38ace89d3 0x9543df86ed0282 0x2ac05480a5177a)) (q (w 0x23c04b8095108a 0x14a4274818309d2 0x301c47b4141812a 0x21443918dbf195e) (w 0x59e45f88f9097e 0x59c471851d1b65 0x290c078837b11fa 0x2114230854f11ae))) (q (q (w 0x32c447680cd0036 0x34421688fc8037 0x12fc618816685e7 0x20447e8a4301e2) (w 0x3ac446b82f311c6 0xed444a801b177a 0x32c400188a911da 0x5ac1a98a1f06ee)) (q (w 0x2a40bc80fb02d2 0x3340a088450156 0x123c5de401b8272 0xa4c29880c708da) (w 0x3ec422816902d6 0x4e40a0801b02fa 0xe341c78ec48037 0x219c3398a4301e2)))) (q (q (q (w 0x20606688f91c62 0x206040858311c5 0x22547758b310831 0x2ef42a788d70102) (w 0xd4c0b285311962 0xc055817f0ab6 0x4e40bd80a9143e 0x3ec0b54081908a)) (q (w 0x6c09c81410102 0x2042ef88a88103 0x20600d8139108a 0x235c2c1892111c5) (w 0x5a40bf80e30206 0x50409c801b0102 0x1adc3168b6c8037 0xc06e88a88103))) (q (q (w 0x59e2a489da82cb 0x2a9a0bcc8c50005 0xba44bd42f385ca 0x106663784e286f7) (w 0x1502216c5831935 0xd6c5c0448f8ad6 0x14a65f3870689d3 0x13cc19282851535)) (q (w 0x1b1c21c453185ba 0xea44ef83508a73 0x12740bd435184aa 0xb84702449d82fe) (w 0x15262b78bee8a83 0x203a2efc4790c7d 0x29822f2c811013e 0x2362305cbe1013e))))) (q (q (q (q (w 0x2aa231fc8e5013e 0xa331c71b0a42 0xeac001466b96ce 0x1afe13083068757) (w 0xb0460a837715a5 0x1bde01d88d48d9b 0x243c2e28277194d 0x1d4620180188e93)) (q (w 0x1dea3aac68718cd 0x1d54180478786ce 0x147c3598b148eab 0x126e24d85ee8f5f) (w 0x385a2f7c3f30e3d 0x5c238fc1a906de 0xd8c4ac47b3943e 0x1f4e2f189548f6f))) (q (q (w 0x1f7e407811316ad 0x139a0f3c1e702d1 0x1e41f444e797b2 0x39aa083c129020e) (w 0x29dc4ed47e58aba 0xdd407a47ed8032 0x6be13f81ae86eb 0x5b408f80310e51)) (q (w 0x32dc17f83010bc2 0xc5c05b89b9064a 0x3454470480585ba 0xc8402a883e901b) (w 0xc9a412c2dd0646 0xc5c05b832305e6 0x14940ce8de685e7 0x20fe35a86da833b)))) (q (q (q (w 0x168a422c3630ce5 0x369222ec80908ba 0xc5c05b80a716e2 0x2c42426c1a905ba) (w 0x215e18b80b706da 0x21c60d486051275 0x215a439c7171569 0x303242bc0e901e2)) (q (w 0x19a406548758996 0x54e09981528cd3 0x2dc3398b71199d 0x319a43cc2dd062e) (w 0x2c0c190487b935e 0x300243ec68d0986 0xfcc430487f8d52 0x2a41db81809103))) (q (q (w 0x29bc50f85069107 0x40608081391106 0x220c0b4809514dd 0x195600c86548a0f) (w 0x20422dbc5b710b5 0x282443c8a506d2 0x9ae06480c504d6 0x39a232ac01f0ca9)) (q (w 0x152c3e348af8eee 0x2316268850a917f 0x2af21a0c38d0681 0x12bc30e456b8ad6) (w 0x24ac2ad819d1bce 0x21a420985250ad6 0xa0cec7151a3e 0x67441f8803139a)))))) (q (q (q (q (q (w 0x39322b5c4bf0a4a 0xa2bdc4cf0af6 0x1a4c216437d86fa 0x219c44082f4885b) (w 0x218c49a89a310c2 0x31a2486c6bd0e2e 0x10b638b890d085a 0x1872486cabb0c39)) (q (w 0x243e0eb86eb1a6a 0x34da49acb690005 0x18c43d349378b06 0x3ac57587231b2a) (w 0x1be434286e501ca 0xdbc69d86f51326 0x1a14485494585ba 0x242e1b789450dea))) (q (q (w 0x7144338adf17f5 0x287418983510342 0x14f41f6890b0006 0x1a7c3508bcd09de) (w 0x2b8c66a870110d2 0x2084435885d0e22 0x10b4437814b0b0e 0x1ba45e6435181c6)) (q (w 0x161c07183510d4a 0x35a1a8c3a90296 0xd4641083511a4e 0xd4434886931789) (w 0x120453643518752 0x14f61b789450dea 0xd442ad858b01ae 0x21ac42e893710c6)))) (q (q (q (w 0x38cc06b43519042 0xd4443089379042 0x217448580d686a3 0x258a485c82110d6) (w 0x242c43489479626 0x145c43188210e22 0xd461a8893710c2 0x1bf433e86e3137d)) (q (w 0x24de60a8b8a9217 0x1a6c3508377159e 0x156c38887051226 0xd4440183a91042) (w 0x1be43278b00929f 0x207c16b835306ee 0x128c25687e30e22 0x200c410894f0b16))) (q (q (w 0x20bc58e435186a2 0x160c14d494f8be6 0x161470d429b90b2 0x25ae353895e92cb) (w 0x1a1407589d309f9 0xdbc16d86f50602 0x156c595800312be 0xa6c43188590b12)) (q (w 0x20844a7803a8b13 0x10b4437886310b2 0x3a7438349a78536 0x162c21e855b0826) (w 0x1f8c27884ad14ee 0x253c3de8cb3007e 0x1ab4178806900ba 0x2c8c09386a70d32))))) (q (q (q (q (w 0x1b24410810b12be 0x21bc4318859074a 0xa6c2c48803085a 0x2eea01fc9a710c2) (w 0x161472d429b8b0a 0x1a4c35284ee8b13 0xfe1a8803e929f 0x169c2d485731169)) (q (w 0x135c01f892e86a3 0x18742b485a2925f 0x2aa41a884af116a 0x1c4c497890e86a3) (w 0x187245ac03f10ca 0x2e455d84b50b3e 0x218c2b786c70a36 0x21bc45a8861013e))) (q (q (w 0xfc4328713085a 0x167e2dc84e2807f 0x2904061805f05a1 0x218a168c02f012a) (w 0x32a45ac8610076 0x347c437490f896e 0x30e4633492f90d2 0x45c00149a786c6)) (q (w 0x26be385883e9357 0x211a4e9cbcf0c39 0x220451148478d2e 0x147436b861310ce) (w 0x1b04216885b06c6 0x160c60546d790c2 0x27ae6b8800293b7 0x1b5e38488470dae)))) (q (q (q (w 0x1b5e36b85831a0d 0x170600187090b81 0x108a4f6c3631485 0x27b442d49ef8e12) (w 0x38c09449f7885a 0x27de03489f70a46 0x1c8c6ea87eb10b1 0x21ac42e858d1b7e)) (q (w 0x3940758d1f10d2 0x219c2fb843a940f 0x13ac1f683ff0826 0x12f450388030a9e) (w 0x11840718ee51a1e 0x148c3598d1f10d2 0x10b442d89ed13ee 0x1f1c08344eb90c6))) (q (q (w 0x1f8c085854f1a1e 0x13ac0c4818b1006 0x208435985c10a46 0x13ae36b842d10b6) (w 0x36543f5893910b1 0x26cc37c82fb04c2 0x3a425f885d1722 0x347c43483631486)) (q (w 0x1dba17dc42d10b6 0x218436b886316b2 0x1fac1c444eb89d6 0x170625f858d1b7e) (w 0x216402685811271 0xd8c52185c10712 0x347c434886b10ba 0xa2c0c42d10b6))))))))) (q (q (q (q (q (q (q (q (w 0x38c49041098212 0x17044f689528b83 0x1dbe071842d10b6 0x14e430e857f0841) (w 0xc08680fd0f7a 0x1dbc431851d13da 0x38c275842d10b6 0x1dbe3848c768843)) (q (w 0x1f1e28884bd09b9 0x3062176c2ed0005 0x387418049538842 0xf141e582810736) (w 0x27de27589648737 0x1d3a43ac52310e9 0x30644304a0790da 0x1f8c74f87bc9417))) (q (q (w 0x284e216885b0316 0x1fec50984b314a5 0x161c055895308ae 0x624401842113ee) (w 0x10b442d818b0fc6 0x60414980c292a7 0xd1435e876e8303 0xbd23b7c82104aa)) (q (w 0x1dbc137804b07da 0x23c0b481810152 0x4f43f1882100fe 0xa0c0c8631006) (w 0x1ef41008d8305f6 0x9d405280a90a66 0x2084430818102fa 0x4f40c587e31a3e)))) (q (q (q (w 0x216c0c488030c3a 0x21d20c0c863085a 0x18740c082758d66 0x216c0c4880312a6) (w 0x1b5c21084eb085a 0xe04283418193ee 0x160438480031186 0x36145f287e31b7e)) (q (w 0x1af4410886b10ba 0x1ba4216885b0b1a 0x218c13a8861027a 0x2a1c33e42758c3a) (w 0x160425187e30006 0x33046df85911b0a 0xebc3718dad0b1a 0x19343848d010dfa))) (q (q (w 0x216c410886b10ba 0x115c35e84bf085a 0x9d4431858709ae 0x108436b89f70302) (w 0x6062108a0b09d6 0x193438489690df9 0x9d6216885b0d7a 0x1ba43848e910e01)) (q (w 0x1874216885b0d7a 0x6042db880304ea 0x60621684eb13ee 0x1ef208bc1170f65) (w 0x9dc5208aad014a 0x4ec1bb838304d2 0x20840b581710272 0xa4c0bd4269812e))))) (q (q (q (q (w 0x31c161813b02de 0x45408187bd014a 0x25c4108c3704d2 0x9a63498ab08207) (w 0x59a13ac6b70c59 0x31da0b3c521021e 0x96461c4293876a 0xd7c57383cb18ce)) (q (w 0xbee1c0800284b3 0xa0e1c1c30005 0xc3400141b7836e 0xc461888002861b) (w 0xa18ac3150005 0x444001430f861e 0xc4e18980028223 0xa185c30b0005))) (q (q (w 0x44c001435f924a 0x3f607e80028227 0xa086c10d0005 0x1ad400141198232) (w 0xe0e35d80028703 0xa210c6b90005 0xba400141bd837a 0xbae175800285d3)) (q (w 0xa1bcc3790005 0x71400141bf837e 0x7260e48002838b 0x7420e5c2f70395) (w 0xbdc1c241d185ee 0x13ae7168002870b 0xa299ca1f0005 0x2c5c00145819362)))) (q (q (q (w 0x1ad658780028c5b 0xa35ccb2b0005 0x2ba400146bb95ba 0x1dbe51480028daf) (w 0xa1d8c3b10005 0x2bf400147b395fe 0x230e570800290eb 0xa492cae50005)) (q (w 0x2504001495396c6 0x25a667380029283 0xa4d8cb7b0005 0x308c001495b92b6) (w 0x282e666800293ef 0xa4bcc9790005 0x16bc0014a1396c2 0x25ee4bd80028b5f))) (q (q (w 0xa397c72f0005 0xf740014105820a 0x1396272800287bb 0xa50eca870005) (w 0x340014a1f9a7e 0x28966e58002801b 0xa514cd470005 0x23a40014a47948e)) (q (w 0x294e532800291d3 0xa20dc41b0005 0x28240014a5994de 0xd761ae80029413) (w 0xa530cc730005 0x27140014a6598ea 0x29b65488002938b 0xa413c8270005)))))) (q (q (q (q (q (w 0x93c0014a6f96a2 0x29f65828002849f 0xa540ca810005 0x29c4001494d929a) (w 0x299e17b8a6694e3 0xa30bc6170005 0x78c0014a879a9a 0x2a46550800283c7)) (q (w 0xa4b0c9610005 0x12400140dd81ba 0x135626a80028093 0xa357c2f70d5d) (w 0x2be40014a9998f6 0x2a8660d80029537 0xa553cc890005 0xdec0014aad9906))) (q (q (w 0x1e5e3cb800286f7 0xa020c0410005 0x1f7c00142c5858a 0xa7e14f80028fbf) (w 0xa41fc83f0005 0x4040014aaf9842 0x141e28380028203 0xa405c80b0005)) (q (w 0x45c00149af935e 0x40e17b81028007 0x45e46f8d1f11b1 0x239217bc51b0871) (w 0x1c6c55a415b82b6 0x20f402082dd0d5e 0xfcc4714ab19122 0x24da55ac8d31a8a)))) (q (q (q (w 0xcde1a9883d066e 0x138c26180ed1605 0xee40ef8ab509b6 0xcdc46988b711ce) (w 0x23940ea81d304c6 0x2ac4431889103ba 0x215c09084dc81db 0x1de439588d301da)) (q (w 0x2244558886303aa 0x3b619b826311ce 0x1a3426e80e3148d 0x20f407689b90642) (w 0x3b61a988d31122 0xc840ee8bad11c9 0x3b43788a190dc6 0x3b655888631122))) (q (q (w 0x2c0a090c83d01ad 0x3c40748e251702 0x48416e89b91326 0x224445b88e701da) (w 0x3b6558886311a6 0xc940ee844911c9 0x224437a86870dc6 0xe2c3898ab110c6)) (q (w 0xd4c1e941df81da 0x3b41c5871303be 0xcde6f983d683bf 0x27ec15083770595) (w 0x15dc4b687031226 0xb2e389883d009a 0x77c07480d909b9 0x38a206cc8d30242))))) (q (q (q (q (w 0x1abc16580d91596 0xe2c0ef831b0242 0x2244558886301da 0xc1a06cc8d3116e) (w 0x1792076c0f119ea 0x3641ae8e331592 0xa2a06cc83d11a6 0x1c6c06c852104ca)) (q (w 0x77e47080d90cc6 0x218c4ea871f1021 0x83c35888e30c32 0x1ebc38c860f0c5a) (w 0x77c4758525101a 0x162a0efc8e1107a 0x18944a2855f0a7a 0xdbc18b80b70dea))) (q (q (w 0x14cc5448a588517 0xbac1bc83128597 0xd7649285c88637 0x14221bcc3570f0d) (w 0x220c299453d8b06 0x389c39445078a0e 0x1a2c5b5460f9606 0x7742fe84130642)) (q (w 0x97612e84068c4b 0x1b1c37485790df9 0x18b638a89ea880f 0xc42331c2c51b45) (w 0x38a2357c6910d42 0x1a3426183250176 0x1c662f2881c8177 0x199611a86650459)))) (q (q (q (w 0x15bc05c846d1265 0x181403980bc8173 0x1c7e1b186f4817b 0x2aba090c1211149) (w 0xe0445e478787e6 0x35bc76447af91d6 0xd0462e480d91d6 0x3c441289ad10af)) (q (w 0x32b463088e29107 0x22943d78363101a 0x23ac4d187af91d6 0x353c49f84d2901b) (w 0x34ac33248bd85a6 0x204407784e28ccb 0x10438b8619117a 0x1ebc41e8d6f07e6))) (q (q (w 0x5dc020c8eb11c6 0x20363d788eb101a 0x199402081bb073d 0x1c5c30c817709a6) (w 0x1ebc68f883d05a6 0x106475880d0d86 0x23942118dfb11a5 0x1c2402088631a3e)) (q (w 0x39e4448439f91d6 0xd8c43188e3073e 0x247c511439f8082 0x35bc332c36309a7) (w 0x1ac435e86130dba 0x24d21cfc8eb073e 0x1b7647588d31ade 0x238a3d7c709107d))))))) (q (q (q (q (q (q (w 0x218c2ff8cad0f0e 0x23ac68f88e50082 0xe7e1cf80418dba 0x1fc236ec1a10621) (w 0x203615282b30186 0x234c3598d6f1309 0x38cc475839f114a 0x20f443940418082)) (q (w 0x2044475839f114a 0x56c76c40418082 0x56e43186d10bfa 0xe7e144828d1371) (w 0x38c0858d271021 0x7740718336907f 0xd4c0ad88e51326 0xf5c1e982c11626))) (q (q (w 0xea418b883d0e22 0x35c679804110c6 0xbb4525415b907a 0xf4e08887d1066f) (w 0x3a7c3f886071cc9 0x25840d081c90fa2 0x10409081110616 0x1334773872e917b)) (q (w 0x1fc474f83d30fa2 0x24d429088e114c6 0xee4088826f0392 0xf4e45e83530242) (w 0x4ac290892911c1 0x1f4474f87f10566 0x3ba44dd8a769253 0x289413b8255070e)))) (q (q (q (w 0xbb4494840514de 0x2494553831105d6 0x20f445e835307a6 0x4841dc81110842) (w 0x139442781268243 0x486088812110c6 0x4c21e9c2ed061d 0x39943f841318212)) (q (w 0x72417687d11d3e 0x1084185830f0342 0x22f6020860706a6 0xee445e8109110d) (w 0x24a66b08526917b 0x282c4618615008d 0xd4c45e8863037e 0x25f245ec1210842))) (q (q (w 0xe2c3f888e1014a 0xf2c1e181850312 0x4243cb88111796 0x139442781bf117a) (w 0x1396272884f024e 0x20cc10982ed0db9 0x24a236ec12700d2 0x1e5c0528c8700f2)) (q (w 0x181c47281dd0dba 0xe2c3f885890eda 0xf2c1e282a50566 0x10409084210da2) (w 0x213e2728863117a 0xa440c185950191 0x109c03381ff052e 0x7142e541ff814a))))) (q (q (q (q (w 0x67c23882790142 0x28621080c30192 0xa941e1838b12f9 0x15d40ff85b10142) (w 0x424408818911c2 0x29464380791d3e 0x139445e81210026 0x7746a288e48143)) (q (w 0x108430386dd03a6 0x30e02084e510c6 0xc5c06180a10f2d 0xa8418240a1909e) (w 0x15dc4a6818300b6 0xf0c47088110716 0x1fc41598a63030a 0x218c45e884f0142))) (q (q (w 0x2f044a6405b89ca 0x614195881103a6 0xacc1e183cb0716 0xcac14e8bae8143) (w 0x1cbc299815f03a6 0xb1418786dd1066 0x20f4084812719ee 0x2843f882e90842)) (q (w 0x224406e88e50bfa 0x22f4272886300b6 0x30e02086d10242 0x1e5c3b78cb90db9) (w 0xba4210883d00f2 0x23942fe80a10fe2 0x218c02d889101ba 0x57e02088bd09ca)))) (q (q (q (w 0x67e22684b104d5 0xe2c0d08e490b95 0x11413c83c30422 0x12e406480c5054a) (w 0x67c213806703a6 0x19e02088e50bfa 0xf2c0ab80891019 0x29403388e10312)) (q (w 0x57c09380e30f2e 0x2843f88a290842 0x224406e88e50bfa 0x22f4272886300b6) (w 0x30c40880410242 0x16c0ad88a480b7 0xba4024896680cf 0x12602d88a5107a))) (q (q (w 0x12602480671121 0x224402dc6c90329 0x1c4441e83a902b6 0x139a050c8a500cf) (w 0x16dc401858d0abe 0x201a061c86310ca 0x1b1450640c586de 0x133426586548243)) (q (w 0x31dc32d8a2e82af 0x18e40e285c682b7 0x65634e8bec82bf 0x1bfa0cfca730b8d) (w 0xd8c3aa41ff875a 0x62442e80c284d7 0x30e432885b1006 0x18aa13cc5870296)))))) (q (q (q (q (q (w 0x15dc36483b50e1e 0xb163878350853b 0xb12182c70f19c1 0x70c18942c58a42) (w 0x71418941c385f6 0xe0c3b788cc86a3 0x216417488210222 0x12c601f885a884f)) (q (w 0xb2c04a854f13a5 0x208452c8eb1143a 0x21944d084b08997 0x105430e44e5858a) (w 0x3ac426583b70b12 0x200c08884e50fc6 0x12c427a83b904f2 0x214220ac2c510ca))) (q (q (w 0x10041948617097a 0x1ef2194c461004e 0x112c3fd832915b6 0x21ac230854f1b7e) (w 0x15742af855b10ba 0x28740478bce8653 0xca439b861c897b 0xca62ad8eb1076e)) (q (w 0xf141e482ab06f1 0x12ac3d1844b02da 0x132c12b87e30316 0x157c2ae832914b2) (w 0xee413c8803082a 0x21ac08884270962 0x219427a885d1042 0x28b43f24329858a)))) (q (q (q (w 0xc425387750f46 0x264c2c8838d02da 0x278414084ab151a 0x10561b1818b078a) (w 0xa0420a8b9b17c5 0x62c12c89e1078a 0xb14432885d10d6 0xca401f885b06c6)) (q (w 0x153c25b8102882b 0xebc1618a408207 0x2ac259858913f6 0x1f8c081861d12ca) (w 0x3ac41948821082a 0xfc13c41039006 0xb1443284f50206 0x40c19e88628207))) (q (q (w 0xb1628b89348207 0x154a194c54f1869 0x1b942c882990906 0x60443244158dea) (w 0xd0c64280ca884f 0x2540c887bc894f 0x27ec16184a7011e 0x64641085830ff6)) (q (w 0x1f8c0c88b1d1169 0x162c2c684a30316 0x216c2a988030b9e 0x21ba265c103007e) (w 0x1872265c4cb0302 0x1b1c28d82f70f4a 0x1396432870f1b56 0x15ac43744cb8996))))) (q (q (q (q (w 0x139e0818861013e 0x21842658caf10c5 0x230430e44cb8206 0x18243238bd70e1e) (w 0x218404f8863067e 0x15ae68f886f0206 0x162c43184a30321 0x16340c488031256)) (q (w 0x3720c8c10310c2 0x6443f145758cca 0x216c20688651342 0x21a401f894b0ad6) (w 0x120c5f841918996 0x40c2ba88608997 0x2f24378456b90b6 0x16563178a9a8aeb))) (q (q (w 0x3b3414b86650aea 0x216c32385e90ad6 0x1b2c2d881910ab6 0x15ae01f810310c2) (w 0x15aa2bac51b1b45 0x14642b3456b8c12 0x12a421b462b8d82 0x30c45e9465587de)) (q (w 0x28845c88bd904c2 0x2174435836316fe 0x1a7608188610b6a 0x16dc41b827d0595) (w 0x2f646158d6501c6 0x21ac496852d0a56 0x216c5cd885d1042 0x14ae0818861007e)))) (q (q (q (w 0x130c20b802917bd 0x195414c843f09c6 0x11141f78c310952 0x36143f1869d0a56) (w 0x21740c0886f0bf6 0x21a427a81910b6a 0x218401f885b0ad6 0x14ec60142998206)) (q (w 0x21bc2fd85d3087a 0x122c24384a50302 0x64408188610532 0xa66272856b10d2) (w 0x40c45a85cf1639 0x28642f68a34882f 0x170c42c862f1aa2 0x21a42d886c501ba))) (q (q (w 0xfb40198421082e 0x9e417a89210cca 0x17cc432803f10b6 0x64442e88b5013e) (w 0x40c430829910c6 0x1af438584e68323 0x21bc0c0886510c6 0x200a0c8c2990322)) (q (w 0x12c4081886101be 0x146c071812a81bf 0x21bc04f886301be 0x37e081886118fa) (w 0x218404f819d10dd 0x1c3c55d419d8206 0x18740ce88630a36 0x64406f854d0a8a)))))))) (q (q (q (q (q (q (q (w 0x26e402a84f281bf 0xb7469d888280ab 0x25ca13cc36313da 0x30c45bf81b30eca) (w 0x16d437a86851722 0xa664f680f106c6 0xa6420bc6871a75 0x216c14cc3630dea)) (q (w 0x11160818861007e 0x288c37c83ed136d 0x111408188610842 0x14dc50987bc890f) (w 0x15440e48eb91bc6 0x182430d85c90c8e 0x37c081819108ae 0x12c62d884450842))) (q (q (w 0x1144022847303cd 0x79c36284b083cf 0x1114084848706a6 0x40c06f819108a2) (w 0x141c0b084a6890f 0x128c50e89530b06 0x1f8c08488210b16 0x287425344b19b0a)) (q (w 0x58430e846d12a6 0x21bc45a88210a6e 0x208428381030302 0x156c6c287e30212) (w 0x60443788b50962 0x11442438b1d0206 0x40c222819108ae 0x37c432818110de)))) (q (q (q (w 0x71460a8d1c82c3 0xdf420d830b05d6 0x1114084816110b6 0x40c0c884511042) (w 0x26f418940df81be 0x1de4d0807682c3 0x1d6c3bb8d970739 0x24ec1b380310362)) (q (w 0x375c51183f909c6 0x6044378e4517e6 0x2174435803f10b6 0x218406f88671102) (w 0xfe4430403f8206 0x64606f88670206 0x219c72285f7125d 0x357c48641b181be))) (q (q (w 0x18ac38a839d8ae2 0x106e01f88650a32 0x288a222c3631305 0x348a222c44505fa) (w 0xac1d08451881a 0x2fcc22587650b76 0x21bc5fd8597088a 0x217443585ad0836)) (q (w 0x219c081888110c2 0x6c401f886501be 0x10741d0441b8322 0x1e842dd80010056) (w 0x130422587830eca 0xe8220ec6891976 0x4c21d0c43f0902 0x10741d080690a36))))) (q (q (q (q (w 0x13d4430885d10d6 0x37c43381031102 0x21bc0c8803f10ca 0x6c420d88691a3e) (w 0x64648c8d5a8263 0x4c426d441b8c8e 0x219c081888110c2 0xd8c511413181be)) (q (w 0x219c081888110c2 0xe72098c13101be 0xfc432871b157e 0x2194098885b0a36) (w 0x674431403f807e 0x391445a4131807e 0x4c4432818110de 0xfe08180df007e))) (q (q (w 0x1494719838118d9 0xee4061809f10de 0x200c081886109ea 0x6c445a40c3807e) (w 0x30c42d842d10de 0x2702061c4f50206 0x218431684e10d1a 0x10b442d803f1006)) (q (w 0x37c43381031102 0x27aa098c0c310c6 0x218438a813101de 0x218c01f88030206) (w 0x32061c4270186 0x37c43381319c66 0xfc401810310c2 0x389a01fc0c310de)))) (q (q (q (w 0x183c3bc40c38c0e 0x3aa206fc317016e 0x53c2798767071e 0x40e16e8007019e) (w 0xc7c0a7c4c715ad 0x60618b80b718c6 0x6763c081850569 0xf0c3148a2d1cda)) (q (w 0x104c0c0891d078a 0xc5c05b8c53111a 0xe3c1c680de8363 0xad605285ae81bf) (w 0xfa1cec6c713b5 0xd4c461441d9412 0xa40298bde884f 0x2d7a216c43f086e))) (q (q (w 0x79c0b844578272 0x223c04f889083cf 0x1d4463c44819126 0x146c22e44878032) (w 0x1274534817a88bb 0x129e38689ea893b 0x35a11ac235007d 0x2cc3ec44b1802e)) (q (w 0x15bc06b83a9136a 0x23b2270c51b143e 0x181c300803f12d2 0x138442080d689cb) (w 0x2e3a270c0670962 0x1aac18744e78bf6 0x7406b45198d2a 0x14b60d0830c8a57)))))) (q (q (q (q (q (w 0xfa169c2d3007d 0x14ac27041bf837e 0x1a5c356830e89c3 0x14de3508b3e8a57) (w 0x1bec09286971245 0xf441ec830b061a 0xb6c34386f506a6 0xa0410983210342)) (q (w 0xf46152806904fe 0x2d321ecc80101ad 0x2df41dc83d91706 0x35a1e8c3d1172e) (w 0x78e01f83d103c6 0x19a1e8c0b31091 0x235a0f1c4e103c6 0x2c0c46e81ab0606))) (q (q (w 0x1bd437c86e704c2 0xc441a9842116ee 0x3f417682c50616 0xf660d08005019a) (w 0x14ee3578aa708a5 0x17c29d81250a79 0x1efa29dc4b1010e 0x1f643e0800d1a8a)) (q (w 0x14ec03c83d9058a 0x331c0d081d30962 0x19c0f18217042a 0xc420f1c03f00d2) (w 0x78a162c0fd05da 0x35a0f1c03f0c0e 0x19c0f1866b1052 0xf662c1806683c7)))) (q (q (q (w 0x38c3678aad0f8d 0x99c37844b1803a 0xfd434284c30e3a 0xdc427184dd13e2) (w 0x13425888070606 0x4240718067000a 0x43433587d684cf 0x99e033826701fa)) (q (w 0x1d34091833b07c1 0x1402683f50022 0x137426184e30c3e 0x207c3f0433b84c6) (w 0xd4c19d80251a86 0x285c26e86850dea 0x434071826709c2 0x35a133c10901fa))) (q (q (w 0xf6413381111072 0x33cc0f18127007e 0x99e1a98d1c83c7 0xf4a19dc00d0f81) (w 0x215406b43d381fa 0x78e03381e3094e 0x4b402f852b0a19 0x34e21ecc0410d8e)) (q (w 0x146c47a88b11d3e 0xf660f1804107b2 0x2a1450e8c9f14b1 0xc2c0cc80d687c3) (w 0x65c1608962894f 0xb062538855032f 0xb0401d899501ad 0xf440cb42c183c6))))) (q (q (q (q (w 0xb0625382c11a3e 0x129a258ca811071 0x1c4416084b1032e 0x1f603e803e832f) (w 0xb060f185c1032d 0x93e16084b1049d 0x23546a18c870fdd 0x252427a824f0a4e)) (q (w 0x65c08885af03c6 0xf4406b41978582 0xfa06bc1971a3e 0x26cc47b419799e2) (w 0x78e25f8d1f195a 0x20aa127c619007d 0xea4313870d08ea 0x78c25f8d1f07a2))) (q (q (w 0xb062f5803e83c7 0xb7452f88731029 0x21c401f44759566 0x31a4370883108ea) (w 0xf4438b817708be 0x1b0428e80d71a3e 0x5de36881e30082 0x31a20f1cb5d007d)) (q (w 0x1b44020845f908e 0x33cc0f144758e2e 0x83c44786d1022e 0x5dc778817708ea) (w 0x1acc291898482ef 0xdbc37c417782ee 0x11d631c867c83c7 0x23ba118c231007d)))) (q (q (q (w 0x129e20684131296 0x23ba258c1a911da 0x229c4da8711193a 0x8344dc80df0716) (w 0x1c743cc84630412 0x13ec27f855b023a 0x2dc0d381a90962 0x2dc430388f1062e)) (q (w 0x28b2270c2dd1c4a 0x2dc0ee8ccb1192 0x2c4c4f144fb862e 0x1c444a586470eda) (w 0x2c4c5c5452b8c12 0x1dd427d88ef1082 0x26b42f188a706a6 0x23c42c98951014e))) (q (q (w 0x13ee16e8e250c0e 0x26e406f852b114d 0x118c4778209041a 0x1c74258879916d6) (w 0x13844768689098e 0x389427d81a70352 0x2dc27a803b16e2 0xb7442088f1062e)) (q (w 0x1a8c33a44b18c0e 0x322a270c57f0ca2 0x21044a344fb8b06 0x6bc4dc453b8e22) (w 0x14f60d4887a835f 0x3aea2a2c2cd04f5 0x13cc02a856b8062 0x1ff404f87ee8aff))))))) (q (w 0x14840eb45af8fe2 0x16ee1f38d228b6f 0x2624723865d181d 0x1c6c3658af10bd2) (w 0xfac10583d10a36 0x17061f2819b176e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66498779175495411019382836),(2,67),(4,17614035657403322253988199937570127876),(5,8781713156154913759408),(6,66527232172084),(7,137454927200439),(8,1805979735667294212),(12,119860593524869),(13,8412422443576889213028),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(22,8781695140107338227888),(23,15436669071),(27,364799480384324320418199528555119802122245),(28,62871780490838325389918353),(29,66527433515093),(31,1376296),(32,14362280022),(34,14228693133),(35,73753035317191154599231637),(36,125908443381812),(40,47832446869511),(42,34088551882759),(44,232759024621528839717965176836),(45,1153027620231110818),(49,100062739447861),(51,14362878038),(59,653661660662087081728235585540),(62,9195020328),(64,69823915673432424395046976),(69,8449622214436684669076),(70,454916894382956561),(79,123703179010133),(80,14362001472),(83,3837170492802037260324),(86,837764099563708551),(89,1335399),(91,1491011),(92,1013428677844246721),(93,17282053276055325211179734345282011140),(94,55528558764037),(95,4949492321115697447272464794386473),(96,454896551270432809),(97,544961945942671367),(98,819740898182479925),(104,16711901399),(105,110621177075235400071102534),(107,1581108),(108,8301998720050741059670),(109,4501284810151336271898),(110,127008962437172),(111,17614380475700162807815945291407966212),(118,46733271146501),(126,10000425012),(128,8191084038188203909172),(129,2150187977402165231815292388286483),(130,117108324327476),(131,65289779514858542095024273),(132,10537312308),(134,10000310324),(136,14295408692),(137,86321663090740),(139,116556286443604),(140,117107988668468),(141,123709353918621),(144,9224412494277075681458),(152,66527232172061),(154,10404346508624382885915),(155,140752589406319),(160,1026907036435193956),(166,140752589652175),(167,56630687481875),(169,698090929738981388),(170,132044015443956432649473463956841498320900),(171,117112150016204),(172,468412297619251205),(173,1126035162679435454),(175,1044961020786090036),(176,73751411773994993778720820),(178,8523260553794293334068),(179,123709353992325),(182,14905446628856175190060),(187,2040001),(188,1130509070056456244),(192,17614360247760525642791494429786300420),(195,35737819324436),(199,490949539357368328),(200,9445804946160562659526),(201,127558852821190),(202,130857119236286),(203,17181450280),(206,980468157966578024442530897949),(207,1044961020786016316),(215,144296673280162957671179105701973771821096),(216,79328117770472223991946746502248826492623998163263492),(217,10773348923201055662084),(218,10773348927599370608644),(219,95119098552372),(222,92919806599220),(223,125905154768936),(225,73751042816591677388529716),(226,125905692565556),(228,125905155432500),(229,774711505958502453),(230,123709756547255),(231,1026915284316102788),(232,1026915284114505781),(235,1153045214363582677),(239,963876435411075158),(241,7248191517),(242,262460819745340580137078677510),(243,67707668205218977855733900),(244,10847144912193109417993),(252,9076838540037728886919),(253,122060220711095),(254,819750800968704134),(255,77380476935389484456181922),(256,1035923583082487942),(257,1035927981531652230),(261,1573027),(263,136903426236500),(271,74357129228999522687541286),(272,55531914207237),(274,7248248883),(275,495453140528382039),(280,1044926384022028328),(282,1044931881580167208),(285,9076640358012275703970),(286,174826644299830),(287,12953551031),(288,67076719624269),(289,1436706559140151340),(291,1153045211947303074),(293,118779396995075568186834948),(294,9187136147929090941013),(295,16712015912),(296,945858736420978835),(297,15101296785),(298,102266259734690),(300,35737685041184),(301,69521425950599287018021011),(302,468429893160804397),(306,1013432526067826774),(307,869291496649801789),(308,1130533264211607716),(309,59377990410260),(310,1153052362061512877),(314,8523427206229543993549),(316,262473514647213806392170684456),(323,30239925592079),(325,3579060193707361107997),(329,140753998930103),(330,123151745204276),(332,1031371048274534440),(333,137455463948478),(334,1843383),(335,127008962355252),(336,131401304367238),(337,855780697969049745),(343,127005875388582),(346,671116068668473396),(347,32038895664264827462058000),(348,88255274563533723457126437),(349,47832447131655),(351,9445602261083559796881),(352,16711950376),(353,102266460979345),(354,134151425646644),(355,74961592098329422049026168),(357,66497340275411716762902580),(360,8486398587000874836113),(361,12953460776),(364,9076834030941080535188),(371,127008962691265),(372,12282388532),(373,12550823988),(374,12013690932),(377,32038821863774984626946052),(378,5839167556),(379,135255031505111),(381,103915459944500),(385,5704744980),(386,15101190334),(388,454910295165706260),(389,103365100077108),(390,1098981675118133300),(391,1098981675118002228),(392,1098976176620339252),(393,9002857882567748780084),(394,135252682399796),(397,9002853371271070253108),(398,8032106581893267862889342724923406),(404,7859236316688510255249),(405,12752183462),(409,1013431426489106595),(410,15101239453),(411,959353042226012212),(413,64078455492399795404578868),(414,1761493),(415,127008962699471),(416,14352044306644888641580),(417,114358941220999),(419,118751282782261),(421,106115490046128),(423,954868684588482621),(424,73752924452052736723288116),(426,4401807827395076966181142820651144),(428,262463237633904823839481896966),(430,73753035317174658703458356),(431,846763051474583604),(434,292758717542432797),(437,468429890140741637),(442,48854727042712331440346837525450629124),(443,869298643609600157),(444,1842030526073380910),(445,117110270623796),(446,106115556941876),(448,16712114228),(449,16443416628),(450,105565801119797),(452,14647097636781151133702),(457,1117015317564457080),(459,122058542555271),(460,1035946126090887302),(461,17614096554156082120668584334258864148),(462,140751918170274),(463,61026586763311),(464,36573843421020161032355848),(465,1182075622925949739403275069137059892093485077),(467,108313439240333),(469,1108002618603749428),(470,105015642783906),(471,12819202210),(472,100616857993268),(479,16845906096),(483,75263897394257518854242500),(486,15503990967),(487,67076987822125),(488,1884323),(489,134153036259380),(492,74960337458485693562667060),(493,80273342496835),(494,1031424930988851252),(495,262470492369517728868474404903),(496,7674575204124202172468),(497,10939580516),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(508,6778691661),(509,3837377684775725506565),(510,11953940565911115702276),(515,140753462059223),(516,125358017388676),(517,125358554259588),(519,468427693399597064),(522,3578965623613214162973),(523,8254824493),(524,13429720633001222963220),(525,9445773420963171066054),(526,1031427681042202664),(528,16443547700),(529,140754200207543),(531,124805576106036),(532,53332153065504),(533,126457663250566),(534,31435023095305515913355282),(540,135254628827351),(545,137454457438398),(546,382843356084346917),(547,55529968205861),(548,140754267463870),(549,15053020595190753755202),(551,923326993851793540),(552,15101255751),(553,135254360342726),(554,932334193106534532),(555,968371786956832915),(556,391858251249393671),(557,986377388634980484),(558,633893310382790779548937486364),(559,17181909207),(561,97926828761958441661038596),(564,468410098126209041),(567,1153052362061488304),(570,9445804948358646071469),(573,15906668685),(576,7896161326732369723446),(578,1819512527936430121),(579,8560320694376492990597),(580,14497259677),(583,1126023616599310493),(584,29319771890905084387098656),(585,8275485593014081778220100504617026),(587,71335183677961896652873934),(589,8560329704324594188454),(590,104464813080720),(591,14430101694),(592,127008023109777),(595,1031447466413318215),(597,53331481591825),(600,67704310442878468169834537),(605,1062977069368484016),(606,7637681715976783044660),(613,1010191112280866793232647340076),(617,8560320621249506541621),(618,1044961022799355956),(624,1044962121573064897),(626,67705306796760724534984756),(627,4464575975086398824489),(628,483381),(629,1108019661033865268),(633,34088551882774),(635,468430990793383983),(637,15503909057),(640,3837386676580475330592),(641,57181383270408),(642,468430991934496847),(643,67101360440841614916722740),(644,122060287959238),(647,3837314625581896466439),(650,140750441865392),(652,124807187431476),(660,74357719596932352993378470),(661,1040457422366843042),(662,1098981675117215781),(664,17614360195764928077464281604348329988),(665,851275997957562420),(666,999917327729655970),(667,122060220711091),(668,14698610903),(669,127008626974816),(670,3984965149812209393705),(671,12953509949),(672,549493036447866899),(674,8707732500884695056524),(676,9445746393865231106210),(681,53332622712861),(684,1765446242529656878),(688,16616688747296235092697038377055305734),(690,71939646596776409890603142),(691,1108009218089877719),(693,3099219652964123844614),(694,8302025743849005637831),(698,1013431976379170999),(701,1126020867820282043),(703,25389729855899471700000789),(704,1121496923536261172),(708,13893091473),(713,35737685082148),(714,589329282615500931926128959540),(715,468430992672677956),(718,1040450275608510599),(719,490947890425143316),(727,9150598488138068394000),(729,15436906723),(731,140752589643989),(733,8302003196159423725700),(736,574473397533592600474322780292),(739,1062977070777794724),(742,1071984270166614182),(744,604183958513357732669514031252),(749,5704687635),(750,131407277514886),(751,130307430523052),(752,454899300049502253),(753,3959857188),(754,8301998720048258031644),(759,3837377677627557847081),(764,463926291520200745),(773,68010121097625910757654649),(775,551275048792398485342395976227019240390660),(779,990909030104334388),(781,1099005318041018564),(786,4464575984432247660585),(788,47832917008403),(794,1639370194458083372),(799,8486515701484524347494),(801,201218077802542),(802,201218077605934),(805,9076843046387410395302),(808,1044962122311327951),(809,1044962122512392367),(811,137455463948463),(815,9150598488138068787264),(817,8191327264456335065140),(818,1044961013336121397),(820,9482702928556592300168),(823,135252212498579),(824,12885778485),(825,2398355985748178935849),(826,137454457438401),(858,12953509940),(860,1499188),(861,972894631594852404),(863,490925348289355796),(870,8117436684477937197204),(873,1002768005627685544232784904196),(874,6778740821),(875,118211795779636),(879,1153058410315186389),(885,1013428677710028993),(891,8265096174670315257943),(897,140753462083774),(898,1108007567077163165),(908,9150598488138068492316),(910,1751936540138848260),(911,8187813941),(912,1769950938648330244),(913,1787965337157812228),(914,46732801245204),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(920,137454457438383),(921,31435871731116694447652880),(922,3318025),(924,3318029),(925,986405426919800972),(928,3252501),(930,3318037),(931,3350805),(932,604184865318429917035959107732),(935,262470492037476332793191841836),(937,3318043),(940,3318049),(942,3219749),(943,3252517),(944,122059683848382),(946,3350821),(948,3252519),(949,3285287),(950,127008962691278),(951,1098976177224319028),(952,1769972931565568044),(953,1031447471111061600),(954,1783483730447679532),(956,1819512527466643500),(957,1842030525603495980),(958,17614238573116594006839822205619388460),(959,945856537599049875),(961,14499618272979467206722),(962,122105418783585388640698400),(963,57181383335988),(965,3187007),(970,53881573171255),(973,3252549),(974,490938544308133925),(977,14942340130748496445506),(978,123709823844559),(979,14610298737421724516418),(980,544992186539229222),(981,544996034964398118),(982,1499175),(983,136905708208180),(984,32945590051500394952376348),(985,135252212572212),(986,3318111),(987,55529699713065),(988,17181687991),(989,80273342496875),(991,1026900988382969956),(992,954843394345042004),(998,3837386691973973663785),(999,864771401797632064),(1000,963850593599782998),(1001,17613609744132201508398340241426006020),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1007,7822090597270244720668),(1008,657604719426961424),(1010,53332421566486),(1013,463918595878346759),(1014,65894427121817113412665477),(1021,122060555919507),(1023,17181450428),(1026,262473816915472123455556984870),(1029,14496800820),(1037,14905446623357811671084),(1041,468430992672546863),(1042,3173222820734921252885),(1043,117110606282804),(1047,1044962120096473250),(1049,963850594338021462),(1050,3837377668281373466665),(1051,32947139744644019507281964),(1053,1153045214564909201),(1055,7896165812187706089525),(1057,968374535735902355),(1058,292768064330965033),(1061,544994935452770340),(1062,262474724126444744934194225181),(1065,127558651486415),(1067,2150183025642303247206571399487492),(1071,2150098844208105591415719610859524),(1078,7248289851),(1080,55531041890345),(1082,1031422181135917108),(1083,2150098844208105591414070947512326),(1084,17614035674735994035076545214391926788),(1086,17613995154484441793015750237605928964),(1087,73752887734225868176916612),(1090,14966947936),(1091,963875883843239997),(1093,66527634972742),(1094,468430991934283783),(1101,3837242560841032974372),(1104,1117012568181407864),(1111,2150183033198864486649485104529412),(1116,35736879603729),(1119,9003024536647970824339),(1120,9445804950009323200717),(1122,1108007568621101203),(1123,2150190453584401461496005454520324),(1124,468396903785209861),(1125,3837386693622905561120),(1126,100617260728482),(1128,1116972980930379896),(1134,468400752277233669),(1140,12282282036),(1145,3837377677627222302761),(1149,9150598491985956544632),(1152,46734747688969),(1155,100616858026146),(1156,56631157776466),(1157,9445840982104407146672),(1159,923334690366128264),(1160,7248453700),(1161,17181687983),(1162,4464575975085928947734),(1163,56631157776406),(1164,140753462083795),(1165,67624126308374),(1167,1044961012262379573),(1168,5839167508),(1169,122060287959250),(1170,124805576818740),(1171,495453140528439366),(1174,32040039506532928642973762),(1176,17614380569785721819540063253036343300),(1178,14497259572),(1180,1499302),(1181,57181383335972),(1182,1499314),(1184,66498890031600237200572468),(1185,140750441906359),(1186,262469585343066579777387560989),(1188,81919253839900),(1189,15504023750),(1190,10537205812),(1191,1130522268021588116),(1192,30240126828564),(1193,118208037281844),(1194,2150098845719447346883892655210500),(1195,1116974629257904180),(1196,55529364168745),(1197,7859114711802325475380),(1198,1153058410180837559),(1199,12953510066),(1200,117110606028852),(1203,12752183474),(1205,16845906103),(1207,5704417285),(1208,125358352932996),(1210,8191178622027722629265),(1211,3837386685926122905641),(1212,1013430876733325364),(1213,117109935079476),(1215,14161469606),(1216,12282380454),(1219,936845489248239751),(1220,9445746394416664862917),(1221,118209782366374),(1222,118210453323933),(1223,292763116192899092),(1224,8187715613),(1225,32989040254996),(1227,136905708282069),(1228,932341889620869256),(1229,105007051849766),(1230,136905574121688),(1231,292763116058705949),(1232,53332622712849),(1234,463926290647785513),(1235,59377990410276),(1236,3837233538248413872133),(1237,117108525670452),(1238,32989040255012),(1239,1121531562246733876),(1240,68916889244808477129547828),(1241,6778691666),(1242,127008492757182),(1244,34088551882790),(1247,1941626),(1249,1062977070777933987),(1250,1098981673708707892),(1251,3837377660034230853670),(1252,122105418783589787157012497),(1253,54431530385428),(1254,46734747541533),(1255,243207025671061508),(1256,3837377666631099293704),(1258,1153027619761176733),(1259,1026926273861558336),(1260,77380034150470326601253037),(1262,35738289086496),(1263,138000387637410),(1266,17181368415),(1267,1153027619291414685),(1268,454892702174330888),(1270,4362510356),(1271,16711852215),(1272,6778691604),(1273,1010191112170150298344103624736),(1274,127556302217379),(1275,959348643239198748),(1276,9003056068993060470869),(1277,14899699869),(1278,69218862224589580804358277),(1279,31133566502751391032377410),(1280,1026920776303419446),(1281,8187912261),(1282,6778527789),(1283,2190762707686417882119096800493612),(1287,2056300),(1288,9224480040024209342598),(1290,4058752127206357917734),(1291,7248453652),(1292,884787),(1293,486445941139210300),(1294,797226205023707188),(1296,679996),(1297,5704810556),(1299,382843355278901268),(1301,1026879545892315177),(1302,14647106643980540108804),(1304,135255903920318),(1305,14966071328),(1306,47834460635158),(1307,30240126844950),(1308,74357129116419977431015494),(1309,8560320698775009263749),(1310,1153056760980685022),(1311,117110270566547),(1313,4026966036),(1314,936843840786145422),(1316,75566940623001156706558099),(1318,4464575992130506661895),(1319,135255903944891),(1320,8523260544995784310824),(1321,105557411676212),(1322,90713736273973),(1323,468430992672366599),(1324,783720904035377204),(1325,53330676531229),(1326,69823399128548118870745222),(1328,783716505988866100),(1329,436884902009708561),(1330,9113736533434378256436),(1331,66498004403234366580424757),(1332,113260906021007),(1333,864776894657568821),(1334,9150616485489852481588),(1336,136904768675892),(1337,1941564),(1338,13540410107939457957927),(1340,15101239444),(1341,47834460495901),(1342,127006345191476),(1343,8523409190731657134287),(1344,14295523380),(1345,15101255825),(1347,1121513419298078772),(1349,981897982155816976),(1350,35737819324452),(1351,3557064733),(1352,972894630654926900),(1353,292763115588919313),(1354,1126023616330735799),(1355,140754267414711),(1356,123709756710964),(1357,589330793846625478553500041268),(1358,495452590638030889),(1359,1107994922022486151),(1360,137999716352052),(1361,468430991665971238),(1362,57181383041069),(1363,116009483796532),(1364,1153045214162231501),(1365,136904768757976),(1366,9076694401207132921908),(1367,468429892288544820),(1371,1153045214564909263),(1372,1153045214162247888),(1373,1153045214162247887),(1376,9076870067985174544455),(1377,126457663250599),(1379,8523395679932774629508),(1381,382836208453361669),(1386,1035945576267300947),(1387,56630687973398),(1388,9999917138),(1393,140754267463902),(1397,391858251249369095),(1399,15571148963),(1401,468418346275381265),(1402,16711983320),(1403,495453140528324646),(1405,86321663098964),(1409,2150098843603716459575852614696964),(1411,1117016417612955768),(1412,1013406682913538184),(1413,454893802491289620),(1414,468430992874070054),(1417,127006546469026),(1420,136354408792184),(1421,33550569483644323670048772),(1423,3910993502292410728487),(1424,436884902143926289),(1425,12953510054),(1426,819740898450972726),(1427,9445840973306166345890),(1428,1035913683047817277),(1430,1153048513099432098),(1433,56631627538470),(1434,1026920778719633462),(1435,144296838723723621971026709771024144056324),(1436,9445849982156702154872),(1437,4464575992129231691817),(1440,32038895677778925147488278),(1441,1695937),(1442,262463238002862224961412677641),(1443,884835),(1444,59380608049188),(1445,554003234286264358),(1447,2150190453584585897409895756611588),(1449,106115489988671),(1450,4058752127208773836841),(1452,6778708053),(1453,5167947836),(1454,463926292795285545),(1455,968371786755506323),(1458,1335350),(1461,3837386691973973729321),(1464,391843407506776071),(1465,140750441906352),(1466,6494033123002691993736),(1467,876604),(1468,3910998008641286946860),(1470,107),(1471,7248289845),(1472,491579),(1474,1126030763626258622),(1475,74961555258889419034435704),(1476,696387),(1477,12953551024),(1478,743151115872550920),(1479,3837386676580274069545),(1480,4026966052),(1481,1153045214162247885),(1482,33539064520742),(1483,401453),(1484,57181383336013),(1485,532539),(1486,53331683188765),(1487,468430992672219143),(1488,1013430876934635713),(1489,468430989786751023),(1490,468430992672809039),(1491,4464607518426269147177),(1492,1044962121103188144),(1493,35737349365777),(1496,495453140528414807),(1497,60480052568151),(1498,2040021),(1500,1071984270166999238),(1505,106115624304816),(1507,454899300183744553),(1511,113811265822860),(1512,238715522013962260),(1513,269902968788186869195566759980),(1514,1153049061915754605),(1515,15503991003),(1516,745532),(1517,1108013067185963174),(1518,14905446628855839596585),(1521,3910993502292410744876),(1522,6510190624),(1524,137454457381054),(1525,35738087776288),(1527,1153043562679861410),(1528,123314344760838651036319788),(1529,6107603012),(1530,12819292332),(1531,140753462083777),(1535,463926292258414633),(1538,113809185407112),(1540,77380329325404802447556806),(1543,1062976521022120100),(1544,34088820334630),(1545,75868876875959185482023074),(1546,106115355779234),(1547,1008892638194090080),(1551,12684271684),(1554,1044962122244161712),(1555,1035913684323213340),(1556,83419017873729301931794436),(1557,884827),(1559,19647332235249081842475045),(1560,5704925261),(1561,127558852591782),(1563,114360954527884),(1565,468430990793498671),(1566,792713258406576263),(1568,35737148137504),(1569,57181383442509),(1570,1099008066954502308),(1572,130307430326404),(1573,468430992874135631),(1574,14698397853),(1575,3837386691975785865248),(1576,463904850171019311),(1577,463906499438460975),(1578,1153045214564909261),(1579,1499283),(1580,215511728767022),(1581,468429893093924934),(1584,6778691644),(1585,144296839149656702550584573363150118862852),(1586,74357129116409532003090470),(1591,1639370194458026028),(1592,8052374130474456311964522525278231),(1595,140753998930110),(1598,16711983329),(1599,104465349951633),(1600,16712007896),(1603,14496702599),(1605,15503966401),(1606,9150593984538440376373),(1608,15089819494550180372486),(1609,1581232),(1610,12953567420),(1612,1639365244575252524),(1614,77379443278135985015545897),(1617,468430992404308006),(1620,10219973647878851231810),(1621,83722024154955344087973954),(1622,2040037),(1623,56631157776469),(1625,10537279621),(1627,47832447107091),(1630,56631627522084),(1631,468396903785332741),(1632,67075914219597),(1633,53332421566496),(1634,4362444832),(1635,4464575966839121977352),(1637,463901001544704022),(1643,144297005587169337887797071298041693143044),(1644,10256777048639016419346),(1645,468427692258435089),(1646,923334691171475592),(1649,2597141),(1652,15101264080),(1654,8187715629),(1655,1114133),(1660,972858890352377924),(1662,1117020816129425449),(1663,140753462108350),(1665,14315123789751604518916),(1666,292768064196575261),(1668,1108004270019068111),(1671,9002984002601856114836),(1672,436884902144081949),(1673,46732935602205),(1679,2040039),(1681,15101255878),(1682,138003609223383),(1683,30240126771220),(1686,119311306784854),(1687,4026900517),(1689,292766964349378577),(1690,140752589619407),(1693,3557179437),(1697,6509797393),(1698,15504023718),(1701,105007723020320),(1705,1040457413842886675),(1706,1126035162746331326),(1708,46733808115741),(1709,123709488251078),(1710,463922444504588329),(1711,1153045214564819101),(1712,1013406682913554568),(1713,17181712567),(1714,8187813933),(1716,468422194566078471),(1717,1022438075987951764),(1719,136903760986196),(1721,140750239948895),(1722,16712106216),(1725,1130538761300140230),(1726,9076870063036634284222),(1727,1116979029250982008),(1728,544994385696464934),(1730,6510092305),(1731,262463237744553761983627837444),(1733,4058752127206894788649),(1735,1071984270166646950),(1738,2028404386586195586886435954900998),(1740,1008926177124515936),(1741,2150158270771006118245676999958572),(1742,122105418783588137889505312),(1745,999917878962176183),(1753,67103352950438942177542276),(1754,1035927981732978822),(1757,1918587497101152796676),(1758,9224444015624163000482),(1759,119687567288493311217205314),(1760,3910998008641286930471),(1761,46733271146525),(1762,10773389486384832880644),(1764,1117018059967209554),(1766,140752589652184),(1767,9150598490336890814584),(1770,16711606450),(1771,55531041988661),(1772,9683608126280175607506750499066012999159835328535),(1773,118757189099655),(1775,9076870067983295602854),(1776,3837377660034230853640),(1778,468427692258238472),(1780,116561924366471),(1781,463904850171043881),(1782,15101075632),(1783,3837386668332997222408),(1784,1108020213407473862),(1786,2150158272886700134585218636455982),(1787,468427692124217361),(1788,123709353427077),(1789,463926292661051433),(1791,136904834859108),(1792,35738289086512),(1793,51682885427219),(1799,66527232188501),(1800,1035933475532513344),(1801,66526292647977),(1802,14497259667),(1804,436900846203306001),(1808,1121496924207546530),(1809,71334740861516989099909265),(1810,29140413947945),(1812,3173137230899041058820),(1813,9150242665829321703544),(1815,4464566955791106752548),(1817,5704687645),(1818,752158319288500311),(1819,860244157368016937),(1820,138001461469350),(1824,6715317451105015078933),(1825,8486204891529061244949),(1831,126459139006569),(1832,1035951067718557792),(1834,1035927977974374454),(1835,1026943868463816800),(1837,122059683774609),(1840,32989308690452),(1842,468410098126192657),(1843,1031444175731146949),(1846,3099179116718851145732),(1847,25389656068923176257732614),(1849,1008923424519667808),(1851,122406174444905658178486278),(1852,454896551404675113),(1853,9076870067984973611171),(1855,454892702644117512),(1857,32038895664264827327799312),(1859,56631157809239),(1862,131398552559703),(1863,118780872923779590154469442),(1866,2150175605558518093897895155974188),(1868,7084400999202511085715),(1871,9933299847),(1872,105009199374355),(1875,97926828761958442332684358),(1877,144297005566904261862805316873531551170626),(1879,1026926276277772352),(1880,14698586269),(1882,33249297426088228964261943),(1883,554003234286264407),(1884,74357719601440902302318798),(1886,609138438938087832522307698696),(1888,702640713217089569),(1893,855779597047955593),(1895,59380540940373),(1897,9076694405056833142919),(1898,486445941273698389),(1901,1035947775090065607),(1903,477416199211565085),(1905,15504023687),(1908,995401083450130587),(1910,7896071221203576725568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17042e9c60907a1 0x144c05c45c187ca 0x102c20483e50416 0x347c1e845138b82) (w 0x82c2908ba08b83 0x11ae1f2846b08e6 0xf422e0c5c110a9 0xfac4e1865d0aca)) (q (w 0x11ac20483e50336 0x11ac1f284090ba6 0x174e2e983e48acb 0x169c4c4849b0665) (w 0x174c1e885210b52 0x159438d83e50336 0xf94105846b0812 0x1f0404f85c08337))) (q (q (w 0xf9428987d10336 0x82c30889f48337 0xca43f0433387a2 0x2bec1a984091bee) (w 0x20d41b7802509ae 0xfc301819b0fb6 0x2a041f687bf0666 0x82c205817711a2)) (q (w 0xccc01f419b87ca 0x288c1a981608667 0xf8e05983e282c3 0x66e1f2819b0b6a) (w 0x1f7a1f2c6c708a5 0x15bc132440993ee 0x102e376857a84cb 0x532149c6c90525)))) (q (q (q (w 0x4543f6414d8e1e 0x9d62268274822b 0x26ba00dc0150035 0x146c05c44538a4a) (w 0x96e268825a8173 0xbda235c70f0a91 0x1b240ff42f78d8e 0x126e30f883683ff)) (q (w 0x56a1aec42106b9 0x187c5e9415b8dd2 0x40601081008a27 0x34a2a4cad912ad) (w 0x5c25e40d38bea 0xe8630083a0897b 0x140a004c1a70011 0x1471445038c02))) (q (q (w 0xc5c5b288cc8acb 0xb26164803e8af7 0xfa0dcc1b9007d 0x185401f41b7836e) (w 0x1706306803e8b53 0xfa2e9c611007d 0x86401f42d585aa 0xaf615e803e8433)) (q (w 0xfa042c085007d 0x1ec01f40838106 0x6f60de803e80f7 0xfa111c223007d) (w 0x7b401f41eb83d6 0x7be0f7803e83db 0xfa0fac1f5007d 0x6ec01f41f383e6))))) (q (q (q (q (w 0x7060e0803e8377 0xfa114c229007d 0x87401f421b8436 0x7c60f8803e843b) (w 0xfa116c22d007d 0x8cc01f422b8456 0xfe117803e8467 0x8020fec20503f9)) (q (w 0x8140e74201840a 0x72e10281ca839f 0xf92043c205010d 0x1722102c3e907ce) (w 0x1f62117c421037e 0x17b62fd85eb9296 0x17242e182730395 0x16a435b85c884e7))) (q (q (w 0x184659987d08c1b 0x68430ac3631721 0x2e2c3e74619836e 0x186610c826f0c32) (w 0x18640e886d70c21 0x18460e987bf0336 0x185c175895b0aa9 0x1aea30cc521151a)) (q (w 0x6840cd8619151a 0x95422d844f07d2 0x252c0e846198332 0xf9c30c87cf01ae) (w 0x2d4c4dc41d18332 0x1f5c54687cf0c33 0x6dc30887d903e6 0x74c0d081bb04de)))) (q (q (q (w 0x7bc0e8461d8432 0xd4c4d641d18c3a 0x186654687cf0c32 0x1f6430c81bf0c21) (w 0x8640e981a103a2 0x1c444ef81fe83a3 0x1f3c0cc85d90c82 0x8bc209862f134e)) (q (w 0x18442fd87d1092e 0x7cc0f587d90732 0xfac30e81d10fae 0x74c22a845b0342) (w 0x7460cd8199043a 0x23441e385231555 0x113c1f4819b03a2 0x74610e819908b6))) (q (q (w 0x21439984a307c1 0x35940398c628433 0x1a2c341811d0426 0x2dac5c7891503ba) (w 0x2a2c35c87d70432 0xf6c2fd84131b0a 0x116c22781a10f76 0x1f3a10ec19908aa)) (q (w 0x1bbc2a0423f847e 0x2ccc4638b4f05fe 0x1f5c31983990fa2 0x8844d2884b0bc6) (w 0x173c3dd83db0352 0xd8c11f44978b5a 0x1eb4599423f86a6 0xe662e783990fa2)))))) (q (q (q (q (q (w 0x9438882d313cd 0x15061b1836f0f9e 0x1b943a784470b2d 0x1eec1ed868f0f2a) (w 0x6b42fd85ad1886 0x111e16e89ad1442 0x17661cf81e10ba9 0xe643eb8541088e)) (q (w 0xe662d685fb092e 0xdec3eb8b5d0431 0x1f446c2821d1516 0x185c36b87cf0aaa) (w 0xfa40cd839901ae 0x17ec22a845b089e 0x18bc5a343998fb6 0x87430685cb16d6))) (q (q (w 0x35c30b87cf0aaa 0x113c1f483eb0336 0x104c35b85fb08b6 0xe643df82050fa2) (w 0xd8c5bc421d8fb6 0x3894341839f0dea 0x104c5b58ba71bd6 0x2952223c2dd0bf6)) (q (w 0x874223860d0a82 0x1f441f5819b0f76 0x8761cc87bf040a 0x7440dd8bf50655) (w 0x7461f5819b0c1a 0x18e437986e303fd 0x172c317866d0cb2 0x7441398b910342)))) (q (q (q (w 0xe6411f87bf0d6e 0x2cc2c383eb0336 0xb4c13386f88167 0x6ec31789a70f9e) (w 0x18342e181990342 0xfac0cd86b70b52 0xe640c987d88333 0x6643df83e707d6)) (q (w 0xe643ec41938b0e 0x7460cc87bf0b0e 0x64e0e885d30325 0xb543e78d330fc1) (w 0x941b782a505a6 0xccc0c987db0236 0x2b8c3ec41d18336 0x15dc38781b1129e))) (q (q (w 0x349c40285e101c6 0x135c0cd87bb05ba 0x24f20ffc36f0c02 0x4ac071830105b6) (w 0x1f440ff87d706de 0x94300836b0b76 0x64c3ed85210236 0x6643df83330336)) (q (w 0x6646f687ce8333 0xccc0c987db03a2 0x66619e87d08327 0x6842e5862f16fd) (w 0x25643df86b71722 0xfac0cd87cf06c6 0x111c3eb41d18326 0x18243ec87bb0166))))) (q (q (q (q (w 0xfac0cd86b704e6 0x24c20ffc1990326 0xc1c1808bd1034e 0x94277836f01c6) (w 0x7fc3ed811b0a42 0xf443ec83e90826 0xf6c35b82730c12 0x181c1f5819b0f76)) (q (w 0x64a0ffc1990326 0xdbc0ff87bf12b2 0x960cd811b004a 0x1efc4d280b30fad) (w 0x64c01287db03fe 0x2ce14b81fc804b 0x2c4c2f883d50696 0xfac32387110d8a))) (q (q (w 0x39ec5fb423f87ce 0x8fc38886c50c8e 0x25641a980250fb2 0x1efc0e8819909ea) (w 0x2552012c19303fe 0x2d14108419380da 0x17c40e98cb70426 0x2d743ec86c50c8e)) (q (w 0x6661f587bb07b6 0xc2a0e8c2e9104d 0x181c1f381990342 0x1f440e887d71736) (w 0x35c10587cf0dae 0x6660cd80250222 0x8743df876d0fb1 0x14840e887d70332)))) (q (q (q (w 0xfa427786d708aa 0x66c08883830416 0x5ea0ccc02501ae 0x14cc0b180a9076e) (w 0x1f3c6c28a8b0332 0x185c2aa87db08aa 0x13bc290845b089e 0xe0c06b820b07d2)) (q (w 0x58e0cd80250222 0x2a2c0bdc085024d 0x14843ed81631b0a 0x113c22d845509de) (w 0x4443e7820b07d2 0x66c012838301ae 0x58e2d4822e804b 0x1efc0ccc0250675))) (q (q (w 0x58e0cd83eb02c6 0xda40798cab0859 0x26cc51181ab01aa 0xfcc49d86d513e2) (w 0x17f42f541ff87f2 0x1efc10287d10076 0x82c1f381630332 0x58e01287c101ae)) (q (w 0xec3e883e30409 0x66601287c10c0e 0x6a4301893b0f81 0x58e012819902c6) (w 0x27c20ccc04f0ac9 0xfcc49d8a2305fa 0x1f4210ec6010417 0x58c19982051c1e))))))) (q (q (q (q (q (q (w 0x1efa11fc0250f82 0x1f4401d823f0bda 0xf9c01287c1040a 0x82a012c1630666) (w 0x1b643df83810bee 0x1f0435e8709195a 0x66c12782c1078e 0x116c22783e90fb2)) (q (w 0x944688d1f07a2 0x1f4412687c082c7 0x94468851d0a46 0x9464088d0840b) (w 0x1b04286423f840a 0x347c1e883e707d2 0x816102802511a2 0x1f42126c6bd0f5d))) (q (q (w 0x2a1c3e0820516b2 0x347c1e883e90336 0x234411f86130f7e 0x265c1e34205804a) (w 0x1f5c36185ef0f82 0x113c1f4819b1cf2 0x17cc68f83d108b6 0xd8c11f86130f7e)) (q (w 0x5dc3e78163040a 0x2f6a012c02511a2 0x179a0b1c1f30ba6 0xfac3238aef07ce) (w 0x84c5528e828337 0x174c0cd4205842e 0x2f64248419b8d8a 0x24b211fc5910906)))) (q (q (q (w 0x8fc2c642679856 0x205400d87f484e7 0xb240dd803e8037 0xcee0f88024807f) (w 0x70a1a5c2d5121d 0x44e35386930226 0x70e68f81771155 0x6a459d84d90e49)) (q (w 0xe66164823486d7 0xf1e16482bd04a9 0x18144f48193138d 0xf4633780248327) (w 0x88e041807d0446 0x8c00f80190049 0x18dc1ff85c68033 0x9c402181ca803f))) (q (q (w 0x37e2011c5cb08fa 0x1f401240438106 0xc40d941cb825e 0xd6c16f85e30602) (w 0xcaa138c75d0ee2 0x4fc12843d583e2 0x9460f9898a827f 0xcac34c86fb0db5)) (q (w 0x14342158ac3153e 0x342435e8d1f1b46 0x1a2c4cd8b8487b7 0x7746c58b6b0c82) (w 0xf9e1278c8087c7 0x60a0cbc711032d 0xffe28483eb805e 0x38c60b898f1025))))) (q (q (q (q (w 0x10b608688748857 0x113e08681bd0615 0xbc419881d31619 0x1b0c03e80830fb6) (w 0x115668f88ef0bee 0x39ca22dc24f0461 0x11f6095812f00fa 0x124612783811339)) (q (w 0x4ac097807d182d 0x12444e68813092f 0x11f623e88d5097e 0x124611a8db50461) (w 0xbbc19581eb04a9 0xe6226cc8cd075a 0xbc419d44ef849e 0x13ba286c93d1272))) (q (q (w 0x91468f820300fa 0x93c164822c8a83 0x1dfa2a0c5410aab 0x18e440985c50d52) (w 0x16044768a7b0d62 0x93c277812508aa 0x15042aa81f10fb6 0x115623e852311aa)) (q (w 0x23b22a0c1eb1c41 0x347c4778cad1666 0x1f422d455583a6 0x15541c082c5004a) (w 0x229c677818688b7 0xebc765456582ee 0x4e4127822d057a 0x159403e80850fb6)))) (q (q (q (w 0x12fc42089cd1026 0x115423e852311aa 0x224a22dc45b0aaa 0x11542aa845b120e) (w 0x32f447644559082 0xeb42aac1bb08b7 0x23bc42088930656 0x921d6c1a11a3e)) (q (w 0x60c09c813b015a 0x2a3445340ad82fe 0x6fc22d456582ee 0x235468f88ef0aca) (w 0x11540d0847d0a46 0xeb42aa85408acb 0x11540d085651126 0x235468f88ef1082))) (q (q (w 0x116a1d6c47d0a46 0x347c47781a10382 0xeb423e852311aa 0x13bc2a082308383) (w 0xeb40418841049e 0x93c24844558382 0x4c04181c108aa 0x2352009cd1f075a)) (q (w 0x224a0e0c9ef16b2 0x347c47781c116ba 0x32b447640138026 0x148c49a40138026) (w 0xeb60df83dc8383 0xf4603e808307a1 0x23b21eec4b11125 0x71415381d51c5e)))))) (q (q (q (q (q (w 0xc2c52c81a1036e 0x4c47a827d1082 0x108472b803a88ab 0xba40e8830f11aa) (w 0x1fca0e8c01311ea 0xf0c0c282a702f6 0x204c1b4830f878a 0x744449838f08aa)) (q (w 0x44449088d483a3 0xe3c187445581c6 0x14cc40986b91126 0x210422a81d106a6) (w 0x6bc2b041d184fa 0x1541e1862918a6 0x6be1c782dd0ce6 0xc3e0f985d30465))) (q (q (w 0x16a411a81bb09b1 0xc3c47787ab11da 0x9fc15587f3010a 0xaae42082a50506) (w 0x10ac0128083024d 0x24f40f882db05e2 0xaac1e1838b0656 0x181c10a42ab86c6)) (q (w 0x17140ad8e66861f 0x23ba0adc6b70b92 0x56c2d585b10baa 0x235403a87f30b12) (w 0x4c47a86070076 0x10ac0d08b908857 0xf0c1c5830f11da 0x4c47a88a706c6)))) (q (q (q (w 0x116e30189c68857 0x17cc57b860911dd 0xa3422d88ed0856 0xaac15383c3050a) (w 0xd8c0d788930d92 0x23c445d88a703a2 0x14ec0d7c01311ea 0x23d42fd8af683a3)) (q (w 0xa3414288ef0026 0x1bfa146c1af0a76 0x2bdc320871112d6 0x26e444986c9074a) (w 0x74447781d90bfa 0x6bc06b801311ea 0xb4c1eb41d1851a 0x7460e881af0e22))) (q (q (w 0x23bc06b82dd18a1 0x224c1d281d087af 0x14ec14681af07ae 0xcc4a841af835e) (w 0x1dc42ac4035806a 0x264c1ad800883a3 0xd6c730400992a2 0x2bdc3208d54851b)) (q (w 0x257c59186a703a6 0x23bc2fe86c9074a 0xf7400988f50a76 0x65c00988f501ae) (w 0x9c42458c5887af 0x23c457b8b331212 0x58c4774271835e 0x1b2435582e904e2))))) (q (q (q (q (w 0x9c41d688ec82c7 0x7c44778e731666 0x1b240b1833103e6 0x4c47a803b11aa) (w 0x58e42084d904ae 0x174c32381f31b1d 0x74c551816284e3 0x9c447784131272)) (q (w 0xeb60f98e5082c7 0x17cc1d683d10465 0x4c47a86c902c6 0x2a3422a84e482c7) (w 0x1f404181a1004a 0x4c47a8233045a 0x224c2f983d7114e 0x30ac4ff43ad82c6))) (q (q (w 0x10f421d85050f3a 0x104c0d0822b00d2 0x8a4162802487a3 0x602114c07d0106) (w 0x8a409341818632 0xf4454684550706 0x23b447785ad1886 0x224c45d85a90ba6)) (q (w 0x23541eb88a702c6 0x4c47a83ad0076 0x25c4327867a8453 0xd2430b82551892) (w 0x6fc0db80e11dd2 0x2a3426682ed12c2 0x20c0d08e73004a 0x8a4119822d00fa)))) (q (q (q (w 0x21041d6803b11aa 0xf5c453801311ea 0x1bda114c1631126 0x9416284e50706) (w 0x23d403e80830436 0x23ba10dc4550026 0x16a42e988ed1666 0x2a3422a81268633)) (q (w 0xf5c45382350342 0x204c09c849c875b 0x47c6ca82b11756 0x26e451b88050716) (w 0x943f9836305ba 0x1f404180850436 0x32dc47888bb075a 0xc641eb88a703a6))) (q (q (w 0x58c449822903a6 0x4ec1d7849c82c7 0x229c4208bab1026 0x86e15287f307ae) (w 0x6c2114c6c90475 0xec47688ef035a 0x17cc2d485d30632 0xc416e836311e2)) (q (w 0x204c52c8a8d030e 0xb543f982a51756 0x58c15e82c91082 0xf5c453801311ea) (w 0xebc76582308363 0x4ec54681a10362 0x224c5d5881314b2 0xa941eb88a70452)))))))) (q (q (q (q (q (q (q (w 0xb5415e821b0fe6 0x58c1648841078e 0x366471c829a8277 0x204c10a8eb103a6) (w 0x1b2445c80750566 0x8044c041638c0e 0x1db405480a50d56 0x22142c4818302b6)) (q (w 0x58c3f9801f0d92 0x4ec1eb88a709ea 0x7e00f801311ea 0x24242ad8a390de9) (w 0x7c30488ef0826 0x1b241eb88a706c6 0x4c47a813b0c0e 0xfdc3198d86803f))) (q (q (w 0x14f428785e305c2 0x180c0d480c1106a 0xd8c0d788f11176 0x4c47a83d7114e) (w 0x6841da801e82b7 0x224c1eb88a70c2a 0x23d409d88ed0962 0x235409d815b0026)) (q (w 0xf5c45383631442 0x180c26988ec803f 0xd8c00f803b0be6 0x23d41eb88a70276) (w 0x181c09d401f8026 0x1d0a0adc01311ea 0xaec008c0f90022 0x224c0b1ccb71192)))) (q (q (q (w 0x22ec6a280dd03a6 0x7c0ad803b0276 0x58a0d8c01311ea 0x1b24275416383ba) (w 0x6c447781631126 0xe0c071813b1176 0x23d40ad803b11aa 0x2c6a0b1c01f0026)) (q (w 0x2a745ff8cb71192 0x22ec526829503ba 0x4c47a813b035e 0x58c476801f02b6) (w 0xc9c4e8816c8363 0x1d1438e811f00a2 0x14665b80f90e7e 0x13fc1c581951581))) (q (q (w 0x131c08e86290ab6 0x74c0ed80111c06 0x3af2008c6c500a2 0x74c2df80518b56) (w 0x6ac46480330052 0xcc00882948067 0x6c447786c50c8e 0x56c01d816311da)) (q (w 0x4ec47888bb003e 0x4c47a83d7114e 0x7e1108b028023 0xc9419183cf071a) (w 0x1a343428689098e 0xf5c45388f11176 0x5b411087288067 0x32dc19283270d16))))) (q (q (q (q (w 0x17c41e781d30576 0x23c445d86a30dc6 0x1b141eb88a70276 0xf3c00f40f98c8e) (w 0xc9c48d868b05c6 0x110c1c586290646 0x13f4206855b01f2 0x23c445d803309fe)) (q (w 0xa541eb88a70276 0xfdc0398050803f 0xce32386c50442 0x6ac01981d3197d) (w 0x37c18e83208067 0x3042028c211034a 0x3e61568bdd02da 0x85402880750145))) (q (q (w 0x1c8c39488f101f2 0x14645d87210e7a 0x28e1ab83671605 0xc7c05184850785) (w 0x1ca43ea864300a2 0x47408f80330e5a 0x23c445d88ef003e 0xf5c453813b035e)) (q (w 0x4ec5ae829502b6 0xd9c37c401f852a 0x3e410881b51b8a 0x22ec38e87290eb6) (w 0x229c65b82bb11e2 0x2e342e4403387ae 0x35142d8860903a6 0x7744d4803280a3)))) (q (q (q (w 0x10ec1f6805111de 0x129c14a83830276 0x23d40ad803b11aa 0x4e00f88ed0026) (w 0x58e0e981dd0ee5 0x23b400980730066 0x4ec0ad8295003e 0xf5c453801113da)) (q (w 0x4e03d8c3c8023 0x16f200fc24f1ae9 0x23ba019c633035a 0x65a03dc8a709f6) (w 0x343c35b88ed1cf2 0x145c29c8d091b32 0x35c1a986c70992 0x204c1bf839c8277))) (q (q (w 0x38c09d88d501de 0x35c1a988411326 0x224c1d2805a81df 0x263202dc84101de) (w 0xcf446a40ef9082 0x35c07788131a26 0x3bc4a1889281df 0x6dc11a405b80b6)) (q (w 0x1760f6805d04aa 0x3274077c55b1ab9 0x7bc325413b8826 0x77450a415b8ba6) (w 0x1d41598cc6834b 0x6c65568662835f 0x19dc33e8cfd078d 0x113c1e987ce83db)))))) (q (q (q (q (q (w 0x18e416486808437 0x6fc2e342218b52 0x1a4451e42298b52 0x249c53a80d28477) (w 0x182446040d38f52 0x30941368c128563 0x100c13442bb8c8e 0x620e3c63d038e)) (q (w 0xc6618287010dd2 0x193433f847519f9 0x19040c8431d895e 0x15bc64e81a5081a) (w 0x16dc69a80188323 0xeb6290837f9552 0x169202ec05d0459 0x62116c5430ad2))) (q (q (w 0xb4c5d4846f095e 0xf463238bd70ba6 0x19f21e9c56f0835 0x641ebc4b50c76) (w 0x169a1e9c3d3083e 0x7401243dd8a42 0x3b4c6ad4017802e 0x12ec67e81c7004a)) (q (w 0x1a9c00b846b0c76 0x15bc54a825b0d4a 0xc1400c84b50d92 0x5a00ec1cd074a) (w 0x150c00c40178042 0xf7455485a3095e 0x10c0e540218a42 0x303a021c5211c2a)))) (q (q (q (w 0x920e5c1bb0c72 0x96e03e81cd8106 0x3c1ea85dd0a6d 0xf762c183b5127a) (w 0xcea07ec0fd09d5 0x3f427588e9021a 0x160c3dc40fd8d92 0xcee77688a2821b)) (q (w 0x2242201c01111c1 0x9e220dc88f0076 0x6dc53042799bae 0x1b1c69287008857) (w 0xb54042823488ab 0x22543f385a9037e 0xa646eb889488d7 0x141b1827288eb))) (q (q (w 0x6dc530881488fb 0x11ac1d887b3083a 0x36143c386c70666 0x1216042812e883b) (w 0x361420e87f10a4e 0x163411f835306d2 0xec00286d108fa 0x11ae006846a883b)) (q (w 0x31bc0d9875f0f89 0x375c0768b911446 0x136412b836316fe 0x11aa0d9c4750666) (w 0x10740c581b30d72 0x3f621080fc8367 0x395407e85f30cc9 0x6207ec1b31c9e))))) (q (q (q (q (w 0x6fc53041b399ba 0xf245d1881711ee 0x2fc43bd827d071e 0x8fc1b4800d000a) (w 0x16345cd8b7d0906 0x11f45f28cc50b22 0xcce07e80050666 0x107624f8c4d0031)) (q (w 0x3f413cc67104f1 0xfb460f40fd8076 0x16a40df835d0616 0xd740bd87f486bb) (w 0x18bc1f6822888d7 0x285c271881508eb 0x3423580e30212 0x11f600688e288d7))) (q (q (w 0x62c0c480fd08d5 0x11d427140fd8666 0x19941ae80e3142e 0x3f607e85f31c9e) (w 0xe741d7865b1709 0x8bc114815f0d46 0x79a0afc5a90b06 0x288c271835301c6)) (q (w 0x8d20f3c3ed008a 0x9412d81b907ba 0x259c1ea86a705e2 0x13641b183c50716) (w 0xb440fd42299072 0x6243f7880f0b06 0x136416482290316 0x312c3a741fb9072)))) (q (q (q (w 0x2f641c688570b1a 0xd8c4ee825917ca 0x2a3401882dd18a6 0x1072114c5fb030e) (w 0xb54042838b19ba 0x6243f7880f0afe 0x2a340c382290316 0x22cc46d81fb111e)) (q (w 0x73411a41fb91b2 0x298418d82bd00ba 0x108416285a90212 0xd3c13941cd837e) (w 0x9740b642299166 0x1e8c1bc83cb078a 0x404012422f8896 0x1fbc2ad844f1d3e))) (q (q (w 0x2f646c2858d06a6 0x16b44658c4f045e 0x8a408481cd11ae 0x22cc46d883917ca) (w 0x25240bd422f8bf6 0x8bc0c581890fde 0x23640fd86b9111e 0x86440741fb81fa)) (q (w 0x8660c581890fde 0x330c4ff8513140d 0x9645f284290a02 0x1fba12ec5fb0826) (w 0x236c12e818b090a 0x864117425d9166 0x234c12e86b9111e 0x20e436881fb0a4e))))))) (q (q (q (q (q (q (w 0x3f607e88d90bf6 0x1140f3838504f5 0xb2431c81bb0b8e 0x136444441fb8b52) (w 0x193c6be4219905a 0x27ec0c18255005e 0x1b1c4168583075e 0x7ec10c8d131012)) (q (w 0x17ec19d820b1152 0x7ee07e88a31156 0x38c02384270605 0x16a40df842106ba) (w 0x228c0fd800d1152 0x49442140fd81fa 0x13442f41fb84b6 0x7ec09380e3182e))) (q (q (w 0xaac26c8257092e 0x238442088f11176 0xd8c07685fb0076 0x14c2026ce331026) (w 0xe340b688570da6 0x2a341b18259078a 0x23b41f9844483f7 0x1344498a8d0532)) (q (w 0x34476404d914e 0x288c1f6815e8433 0x21040e6881306d2 0x2384453804d0432) (w 0x235447785fb0076 0x90c1c8404d81fa 0x2adc62a801881fb 0x15bc387851b05ee)))) (q (q (q (w 0x182a117c04d02bf 0xc143878d5f189a 0x20941c582438aee 0x179404f83631326) (w 0xa74240425d9c66 0x1342c3822f04ba 0xc1463b801884bb 0x2ac00c42738e1e)) (q (w 0x1ba4267848e8157 0x12bc326890a8533 0x1c3c6af82990032 0x11f214ec6c70ade) (w 0x974117809f0092 0x358c447425d809a 0x3a8473642ab8e1e 0x90e469814b0486))) (q (q (w 0x6144a285050e65 0x90c38c80e503f6 0xd8c54689930062 0x223445988db0da2) (w 0x29620fdc5fb11a6 0x4dc75a42438856 0xad409341378716 0xa943f780851ac2)) (q (w 0xd3c1e283c3030a 0x7ec1218719026e 0x1b4415585771226 0x104c2fd88390e1e) (w 0x97446c822f11a6 0x57c32f4185809a 0x65c0c2804d0da2 0xa3424d826a809b))))) (q (q (q (q (w 0x7ee33288f6830b 0x8be62685890031 0x228c40781890451 0x9763188b7e8453) (w 0x61c54682dd0745 0xa360db839884d7 0x15bc36381b11a45 0x221c37c41b1802e)) (q (w 0x288c1f6819e8557 0x73600b81cc833f 0x124215ac1891985 0x362032c23100ca) (w 0x1aa41f24231813e 0xbde10588a885a3 0xb46328841f05a1 0x134199c5d30cc9))) (q (q (w 0x7cc2e6898a86bb 0xe665008a228723 0xd741b182790722 0x13d402685d30c8e) (w 0x6ec31c8c4486bb 0x160c5c2869313be 0x294416e83210716 0x16c46a2815b03a6)) (q (w 0x13432386c5002e 0xe4410e88a88723 0x9c41cc421d86ba 0xcce1b1804d0666) (w 0x18c2b08d3b10ad 0xec25f8aeb0c02 0xb7454680e901e2 0x144f68279062e)))) (q (q (q (w 0x2fc2031c3630666 0xfbc08e8d3b0e5a 0x116426d8a3507ea 0x1034528847f05ba) (w 0x22a44a58d450eda 0x12fc456889f0c02 0x874031833b114a 0x12d400c4063809a)) (q (w 0x1a8c15d8651043b 0x2f5c387856f15c6 0x101c270801884f3 0x19d2199c6470e22) (w 0x1bc42c586e30ab6 0x2ea433c84a30c5e 0x1c4432385d30a76 0xd76031804d05a6))) (q (q (w 0xd741c8c71307a1 0x942031c04d00c6 0x10844fc425185d2 0xc421aec5b1037e) (w 0x56c023825505d6 0x16c414f81bf0842 0x22521ccc5d3002e 0x1b141288399001a)) (q (w 0xd72128c04d00c6 0x1b14604435d8b82 0x56c3518730873b 0xd4c11f43a38d8a) (w 0x3b04092858d0616 0x17404280831b66 0x90c12a81b7051a 0xb4452783a3078e)))))) (q (q (q (q (q (w 0x174c18b80b70b06 0x22a202ec6c50c8e 0x5c02e835d001a 0x176026825100c6) (w 0x8fe026806306b9 0x2ee40f785330a31 0x9462e986471866 0x174c15e81ef0465)) (q (w 0x18c11f821883df 0x7cc157405d80ba 0x2cd420d421985d2 0x134031835d0432) (w 0x5542c8421980ba 0xc5c05b8433085e 0xbd449083f50076 0x18c10c835d08fa))) (q (q (w 0x3aba0aac04d00ba 0x1340aa833b06ba 0x174201805d00c6 0x174c237833280bb) (w 0x55616987110c8e 0x17603180d700b9 0xaaa10cc6c50731 0x19dc317809f02de)) (q (w 0xd341a2870f096a 0xf1c2ef844908f6 0x11bc13682bb0cee 0x8644298019096a) (w 0x174c5eb870f04f2 0x18c02680170c8e 0x13402e839100ba 0x15fc1a0873e80bb)))) (q (q (q (w 0x40c031c03101ea 0x5be13581ad0207 0x33720d6c2710099 0xf1c2f48a69010a) (w 0x293c0ca841d0306 0x15fc1c5858305a2 0x52c0c38a8d002e 0x1b142e986470452)) (q (w 0x228c46a81ad111e 0x866026815500ba 0xa2c546816f030d 0x236c02685cf02df) (w 0x223c10c88d311aa 0x203a11fc05d035a 0xb4c38889e70516 0x235400b823f1146))) (q (q (w 0x6b4447821911a6 0xf1c4ec41ad80ba 0x15dc5278b2d073a 0x2f5c2e986470d8a) (w 0x1340d682198e1e 0x4fc12a41ad802e 0x66c0db815b09a2 0x424227830b0a32)) (q (w 0x14cc2c183a28337 0x42412884250336 0x5c02686c5035a 0x9e446a81550452) (w 0x17400b804d0ba6 0x149c405822882ab 0x6b41dc81550da2 0x13410c805d11aa))))) (q (q (q (q (w 0x35c4514155802e 0x17602e81ad02aa 0xe2c2068d7b0e01 0x5563638deb193a) (w 0x1424352840d07c5 0x217a0cdc6c70a16 0x36ec26e41ad8712 0x9466f88312847f)) (q (w 0x1a943748a7f0031 0x108417d8350855f 0x66e2fe819a857b 0x25ba0d8c51b0361) (w 0x29c1ac42d191ba 0x4f428342fb85ba 0xc7c638413d8afa 0xcee1cb8024863f))) (q (q (w 0x69c0788159144d 0xd36303805c868b 0x260432780610401 0x1b1c35286ad0e0e) (w 0x18401783e480c3 0xa14061871c80c3 0x68c6378be30f86 0x2e446eb8b9b16fe)) (q (w 0x3a40028a2109b6 0x2df41b18a4301e2 0x71c01240c380ba 0x3b8c304865313be) (w 0x160c03041c78886 0x134421683e880c3 0xbc05283e50d5a 0xd466c287e70306)))) (q (q (q (w 0x16b44118a0517c5 0x5c44b8351112a 0xd462c18b7d0716 0x7fc37885951129) (w 0xd4432384430dc6 0x2e6c5c48b7d0716 0x30c35c858300ba 0x106a1a8c05d0c0e)) (q (w 0xd4435c805d0c0e 0x30e06182950186 0x1a0c0d1882301f9 0x13721a8c6f51722) (w 0x208c108868905fa 0xd441b680fd169e 0xd462ed834509d2 0x22ac40b871113a9))) (q (q (w 0xd7606b888886b3 0x201a1c8c0d71151 0x1b1c44485830e0a 0x5fc09c81c6872f) (w 0x22a42c18809083a 0x160c4da41c7872e 0xa140f441c7838e 0x7a60d489c7042e)) (q (w 0x7a41cb81c706b1 0xe2c00b800506a2 0x8f43c8876b16fa 0x181c02e8e330186) (w 0x1ad452941c780ba 0x30c0e381e986ba 0xd4670980a0838f 0x30e061805d038e))))))))) (q (q (q (q (q (q (q (q (w 0x38940e3c4670935 0xb746eb8b7f1446 0xd04681439d86c6 0xf141b38d2e878b) (w 0x331c0ee82110056 0xf5664c8a2287a3 0x2f942c684cb0b21 0x1f0c1ea83bd07bb)) (q (w 0xc5c05b83410ef6 0xd065be838f071a 0x205c50e8cdd045d 0x1a45f483bd8fee) (w 0x6243718261042e 0x33146b28a630df2 0x5c1e8834106ce 0xe3c1ce8b7d0716))) (q (q (w 0xf4602e80c3071a 0xc5c05b8b7d03fd 0xe3c1ce83d107c7 0x181c02e80c3071a) (w 0xf8c1a043d180ba 0xd061c6838f073a 0x84452c81d30545 0x1fc41308811143a)) (q (w 0x331453186f90312 0xec1a0825706ce 0xe741e8838b002e 0x174061838d071e) (w 0x662151c05d0c0e 0x28dc18785db1596 0x13a42ed8e251606 0xc5c05b8acb05ba)))) (q (q (q (w 0xae4053419996fa 0x1f0c3e487270eca 0xf5451086870dce 0x285a15ccb7d0dea) (w 0x39c30743418832 0x1f243c483730682 0x6d43b187650ebe 0xc5c05b8dc10422)) (q (w 0x6d615c833916fa 0x1b9c2dc80a703a1 0x1bd451186f90d0e 0x167c50b42b996fa) (w 0xb94067832487a3 0xdcc67180f2864b 0x24b42dc8bf281e7 0x16342c8848304ce))) (q (q (w 0xf4419280f302a2 0xae419c8dc10422 0xc5c05b81b51732 0x3ce168819916fa) (w 0x10d403a818d0b21 0x1c843ac80e702a3 0x76c1ca878d0f26 0x1be41308211042e)) (q (w 0xc5c05b83031446 0x39e11b823905a2 0xe543c9875902a1 0xdc413182171222) (w 0x8dc11c80e704be 0x17427a860701e6 0xa8c1a882a30186 0x2d5447740e780ba))))) (q (q (q (q (w 0x1a0c38384430c82 0xac1e240f38dc6 0x1c7c0b1830f0422 0x666478805d11da) (w 0x6d62c180f30de9 0x1741c580e70d8e 0x82419241db8186 0x24ec26184df0742)) (q (w 0x66447880df07e6 0xe2c363858301e6 0x37e061805d01ce 0x1d3c26081350a5d) (w 0x76c1b480df0ac6 0xe3c1c68317016e 0x23c40b687b50ea6 0x160c07981991732))) (q (q (w 0xe2c07388e10d8e 0x272a06fc0c300ba 0x37c0ac83fb11ba 0xe2c02e80f30332) (w 0x30c47085830d8e 0x4402e860701ce 0x58c10840df81ce 0xf3c37988ed04c2)) (q (w 0x2384363858301e6 0x3ce1b3805d0076 0x37a02dc71100b5 0x238402d88a701e6) (w 0x30c073834d0076 0x14b410840c38716 0xd8c1ab8be3050a 0x2df402e86f506a6)))) (q (q (q (w 0x1c0437186a70d26 0xe2c387856f0d8e 0x30a427140df8186 0x2ca2073c3f31366) (w 0x221c37a40f39abe 0x9cc54b8d5f0dc6 0x1c3c04f838b0aee 0x224436483b90186)) (q (w 0x37e061809f01be 0x18d43e1878b0479 0x151209ac4610de6 0x22544448269008a) (w 0x8440d085750c76 0xd4c19c80fd050a 0x1b8c3528b7d026a 0xc1438086e90032))) (q (q (w 0x1b1c00b856f164e 0x27c050838b0e1e 0x11602e80c301be 0x1eac44b86b51155) (w 0xce407e828508b6 0x2df402e80450dea 0x191c38086e30c82 0x1c3c363856f0e06)) (q (w 0x37c04f80a10716 0x126c37840458186 0x2a7407940df88c2 0x1ba400c86f501be) (w 0x1c0432086470dc6 0x1c3c363856f0e06 0xf1206fc05d060a 0x1a2c0158b37030e)))))) (q (q (q (q (q (w 0x175454e821100a6 0x18fc66381dd193a 0x15dc67f86410c8e 0xe341c780df11ce) (w 0xc5c05b870f0716 0x146c22a402b80ba 0x27c050870f0ade 0x27c022802b00a7)) (q (w 0x2c9a015c38b0186 0x11638786c70ade 0xac12b870f048d 0x37e00b80c3069a) (w 0x68c1308a590555 0x2cb431f81dd0422 0x37c24085771226 0xac12b80450462))) (q (q (w 0x161c04f870f069a 0x17400b838b0186 0x30e03f80248057 0x60c1178cdd014a) (w 0x160c3f38a1d0202 0x1ae440388931642 0x5c1e1836306d2 0x175a06fc02b00ba)) (q (w 0x137427186890862 0x84410a8c6505fa 0x176c1a284e9169e 0x2df4363805d14a6) (w 0x18bc05f40f3913e 0xbdc37886091a8a 0x1a4c3718a5300ba 0x22ac3238443032a)))) (q (q (q (w 0x1c0205fc0df01e6 0x14d41668711077e 0x160c3638017017e 0x13c10f823e817f) (w 0x37e1688cc703ba 0x254c03f80790049 0x3ce59487f7077a 0x287407ec07f19b9)) (q (w 0x205400d87f5004a 0x18bc00c8a9b03fe 0x14443788425083e 0x110c35286e30dd2) (w 0xbcc06f80f30c8e 0x5c5908b7d05a2 0xd8c18b80b70d8e 0xac02e83c306d2))) (q (q (w 0x10346be40f3817e 0x1b1c0d28b8f0c82 0x24ec0b188ec826b 0x42418941638422) (w 0x1a9c0b181998342 0x4d447784430d26 0xd8c1a980f31026 0xac02e83c306d2)) (q (w 0x2c0a079c583017e 0x2dc4dc84e90bb6 0x22aa0b1cb7d062e 0x6840b041db81ae) (w 0x2a6c45489d71276 0x1a9c37186f10c5e 0x191c4da84430d26 0x4d4168816303b6))))) (q (q (q (q (w 0x2fc079805d062e 0x2b2c0b140bf8056 0x2fe2c180be81e7 0x15440b9846d1489) (w 0x141c12282cb02c3 0x1f9c1d78109027a 0x201c4498b210b06 0xf0c1b183690d72)) (q (w 0x222210bc05d002e 0x8de1d48231876a 0x85e05f802b042e 0x5a40b0c13d02c1) (w 0xebc04a810902e2 0x8e600b87f7102e 0x2ce6a28ee30165 0x42428381610595))) (q (q (w 0xebc1db88150fea 0x8e405981ff002e 0xc5c05b86c701be 0x2df41b181891642) (w 0x1741e483c306a6 0xb4417985830056 0xac02e80bf16fa 0x68412840df842e)) (q (w 0xc84108840d05b6 0x4240b0c1dd171e 0x2f443e84da8473 0xd5c47880b707e6) (w 0x8e447780b311da 0xd4c1b183691026 0xc5c01586c70786 0x37c02e80bf042e)))) (q (q (q (w 0x87c48040bd8b06 0x37e66381dd171e 0x1d2a10fc3a91155 0x1a3466c83210496) (w 0x275c27184db019e 0x37c10f80b301ae 0xc5c05b86c70076 0x160c02e802b05a2)) (q (w 0x3cc5be82d105e6 0x85c02e80bf0056 0xd7c41940bd817a 0xb2a05fccdd012e) (w 0x2fc2a8822f076e 0xd8c50e8109027a 0x6241a987f11022 0x23841e483c31642))) (q (q (w 0x17400b80bd0142 0xf0a05ec03b0056 0x2fe05e802b06ce 0x1740d1836d1721) (w 0x5c1d8835c81bf 0x2f412b80bf01be 0x3ce16e8e2481bf 0x85e37a82630de1)) (q (w 0x160c11cc44303b5 0xc840ee83af0142 0x3cc10b86870dc6 0x2f412b802b002e) (w 0x37c02e803b017e 0x1b1c3878318817b 0x146c55d40bf8ade 0x37e6af82990032))))))) (q (q (q (q (q (q (w 0x1c3c1e186b9164a 0xac05e8e010ade 0x85c35c8480842f 0x2f42c3802b1c02) (w 0x15bc62a82ae842f 0x15bc3878ae30a36 0x8fe0af80bc847b 0x190432381a50c7d)) (q (w 0xb6c0cc41a580ba 0x6660ee83210422 0xb4407386d51951 0x182c471847f07f2) (w 0x66431f8bd70166 0x1c3c6af87030476 0x38044738317016e 0xf0c1a9888706d2))) (q (q (w 0x8fc0d283b90076 0xac05e821700ba 0x1172073c0bd0aee 0x202205cc56f0172) (w 0x15bc38780bf1abe 0x357c00e88068333 0x1b447198199059a 0x2fc00b804500ba)) (q (w 0x15bc38787030c8e 0x1160d8835c803b 0xec07380a1003a 0x2e415740bf817a) (w 0x15bc571851b156e 0x8c405f40b98e1e 0x2fe05f83a901ce 0x2e60068d130171)))) (q (q (q (w 0x87c18b80b31152 0x2fc02e819100a6 0xec07380a10056 0x14c1d480bd0e1e) (w 0x17430380bd01ce 0x14e41781648057 0x2f650c8cc10935 0x288a05fc6370665)) (q (w 0xd8c2748b7f038e 0x160c030818281cf 0x6b43418a5680c3 0xa9c5cd87750dea) (w 0xd8c0768005055a 0xa9c2da80e682cb 0x39e02e802b055a 0x1f0c1ea83c107b9))) (q (q (w 0x2e245cd87270ef6 0xab407382950323 0x2df4015805d054e 0x5c1cb40e78b6a) (w 0x2d3c03582128333 0x3c417e838906b2 0xadc3e1834107aa 0x38cc00b87750e4e)) (q (w 0xac5cb85db000a 0xd62035c05d09d2 0x226a078c6f51696 0x1a2426e84db05fa) (w 0xa0c13f85d509ee 0x6945e188aa834b 0x9fc14180f106a6 0xa9400b819900d6))))) (q (q (q (q (w 0x1747198b7d0056 0xed4719819880d7 0xc541ae406b80d6 0x39c2da806b0d8e) (w 0x7fa073c0e7046e 0x2df45c481911bae 0x23b2078c2ad054e 0x3c444986b90f6e)) (q (w 0x39e073802b00ba 0x6962d6836b0d1d 0x6941ac41ad912e 0x1c9437782f9035a) (w 0x1ac0d48b491722 0x7a402e80171c66 0x375c35c406b81ce 0x238415382ad0322))) (q (q (w 0x2df403580a10836 0x181c015805d0076 0xe740e8406b80ba 0x2b2c27481630502) (w 0x642073cb9716fa 0xc5c05b82a703fe 0x39c0b1cb9716fa 0x2f20c8c05d0056)) (q (w 0x2f6343868d05c6 0xc840e88b791701 0x2df40ee8ba3017a 0x2ec4d941a5972e) (w 0x7740d285ad07f6 0xac073819103b6 0xec02e8317016e 0xe2c1dd81b48177)))) (q (q (q (w 0xc820c8c8a70d8e 0x2e8c0ee8191017a 0x1e8a05ec8a7055a 0x2f41fc8bff0daa) (w 0x16c0ee88a701f2 0x2ec47888ef11c2 0xc5c05b802b0076 0x1ae1a6805d00d6)) (q (w 0x1a4c374861b0031 0x64251802c8177 0xb62ad85790b16 0x2ec00c86390015) (w 0x194c22186e913be 0xcfc01680170332 0xa9403586470c12 0xed4059400b8056))) (q (q (w 0x3c40508e330016 0x1ac01d805d0056 0x2a6c05f88888017 0x16d4304800b00a6) (w 0x2840358647002e 0xec02e802b01e2 0x22a44c688148017 0x28400b8e330416)) (q (w 0xec02e802b01e2 0x17407881e90016 0x283c11c400b8056 0x2cc54d802d0c5e) (w 0x173c1528609067e 0x28418b806b0c8e 0xac00580e702c6 0xada016c03b00ba)))))) (q (q (q (q (q (w 0x1a345ca83210502 0x26cc5118df7040e 0xb41c883f31276 0x39c5be8b9702c6) (w 0x2e015805d0016 0x10ec106806d0fa5 0x3b452180e9123e 0x252c06e840d06c6)) (q (w 0x1ec47888bb0c12 0x8341d0402d8b9e 0xfcc49d86d51bea 0x14e47683f9054e) (w 0x23c445d802b005a 0x238403585cf00f6 0xb602e803b0016 0x2a341b18191185d))) (q (q (w 0x173c03d802b00b6 0x17401d88e100d6 0x16e005802d1126 0x6437485790885) (w 0xcfc0598a9b0c6e 0x16c029806d8c8e 0x23c4470807b005a 0x17401d800b1176)) (q (w 0x181c03585cf0056 0x33f45ea400b80ba 0xf4a016c5b51d9e 0x14e387864717ae) (w 0xa940b2829d102d 0x38cc02e800b0056 0x2a0c3f3405b96fa 0xacc02d81b100d7)))) (q (q (q (w 0x16e005805d0056 0x17415983cd00d5 0x181c02d800b0056 0x66c3fb405b80ba) (w 0x15bc02e8a830a36 0x2c02d802b0566 0x11e42d2405b80ba 0x107c00c84b50cfa)) (q (w 0x1a8c4ef82970be2 0x2f5c57180530e06 0xa9400b805b0c8e 0x15bc363802b0e1e) (w 0x594024405b8016 0xa94368802d11c6 0x12e4387809f11ce 0x17415986d10b5e))) (q (q (w 0x2c02d863f0056 0x1d3c03483a0805b 0x21b458483f907e6 0x18bc23d88e31856) (w 0x191c612867d0c12 0xa9c38782a5005a 0x27c45b88e7055a 0x1b4402d85af0972)) (q (w 0x2c015805d0566 0x17f4612863e805b 0x16bc25c802d0be6 0x17436882b300b6) (w 0xb6005802b054a 0x28402282370039 0x76005809f005a 0x1c3c0cd821f08a9))))) (q (q (q (q (w 0xb4050856f00ba 0x7428d800b013e 0x2c04f802d0142 0x15bc0298534803b) (w 0x191c48c8574808b 0x27c050856f0e1e 0x2222029c02d0016 0x11445480530172)) (q (w 0xa9400b82790c12 0x27c01680a10056 0x172005c01d0016 0x2c44783b500c2) (w 0xb0c07e833a803b 0x107409c81af0fde 0x5c1c589fb02fe 0x582015c05d0016))) (q (q (w 0xedc395853301f2 0x42402b82e50246 0x26e45c783270642 0x236c00b802b026a) (w 0x8a40ee86c709ea 0x160c1dc800b00ba 0x2c46c88d5003a 0x4e406180ca803b)) (q (w 0x27425b82c3014a 0x27ec0c1897502fe 0x298c3f7802b845e 0x2354114801706c6) (w 0xed41dc800b00ba 0x2c447802d8d72 0x9416180fc808b 0x8044c082f105de)))) (q (q (q (w 0x12dc04b8c370686 0x15f42c287ef0032 0x8a400b836314c6 0x17446a888f008a) (w 0x223c35c83b90016 0x18c0c340458016 0x331a029ca8d01e6 0xcec3f782b300de)) (q (w 0x9e013817f0272 0x189202bc0f90f09 0x15c39480270716 0x32dc45988db1882) (w 0x2c02e888d03ba 0x12f403f81b2804f 0x5cc03c8b7480af 0x15c19d8025075e))) (q (q (w 0x4040848507027a 0x9c0c587ef143a 0x5c114814b00a6 0x77465b83b911b6) (w 0x17446a804511b2 0x3bc005801d11a6 0x236400e88d3008a 0x39fa00ec00b00ba)) (q (w 0x1db409488d700d2 0x256400d40278a4e 0x337403f80250eda 0xd0c57d8027054a) (w 0x161411784b7012e 0x298c3f78583076a 0x8a40a586d106c6 0xee402e88d5003a)))))))) (q (q (q (q (q (w 0x6e005888f005a 0x7400d83b514f9 0x1c7a00dc00b111e 0x30bc1c584430dc6) (w 0x742c18a8d06c6 0x21e2013c05d0036 0x6a40d388d71aa6 0x234c546836301e6)) (q (w 0x7400588db004e 0x1fba013c05d0036 0x44c4ef80a919b6 0x14442068425004a) (w 0x17422181830d4a 0x254c005801711aa 0x2874063402d8d8a 0x25400c817308da))) (q (q (w 0x4f425085070596 0xedc1d78b210fde 0x8a4084802d0716 0x5c013801d11a6) (w 0xee4005805d11aa 0x7600588d30b06 0x1f943d1855f1c31 0xe3c0b68775063e)) (q (w 0x298c59084ab06ae 0xd52016cc410566 0x376c03c8533012a 0xcec01283b7075e) (w 0x4f450e810100ae 0xb2022c109002e 0x5d40b4402d8316 0x261c06385330812)))) (q (q (q (w 0x6425b8097186e 0x2874022857d0b0a 0x8a40a5802d0fde 0x236c00b8027003a) (w 0x235402e83b91166 0x1bd200dc01b0016 0x1b8c1398d5f069e 0x1c3c1dc8a97076a)) (q (w 0x15dc005801b0d92 0x76005888f0036 0x1c3c2bb84511939 0x9e02e801d0036) (w 0x3274013841311a5 0x6c387800b0aee 0x852013c01d00ba 0x1d41e181ab0146))) (q (q (w 0x155a029c2b31cca 0x11412982c307ae 0x236c00b80530fde 0x33fc1c585771166) (w 0x8f446986290e1e 0xe2c05988d7108a 0x15dc67f8a4f165a 0x2364362864717ae)) (q (w 0x5c00e8317004e 0x6c387805d0016 0x2f5c15880188037 0x6a00ec6470e1e) (w 0x43200dc05d0c0e 0x2c00d88a30e22 0x17f471a8b22804f 0x2c00d88a300ba))))) (q (q (q (q (w 0x6c451871113ca 0x2c01388d311b2 0x35c2c18154804f 0x228c02e85fd0e22) (w 0x234a022c00b0036 0x9c44780450276 0x228c38888d90bfa 0x9e005805d0036)) (q (w 0x2c00d8c8b1145 0x235a022c0270b06 0x2dcc1a98e790a56 0x35c00b8b130e22) (w 0x9c02e801b1146 0x2c447800b008a 0x5c0138b130a2a 0x2c00d88a30e22))) (q (q (w 0x61c2bf8a8c8017 0x9e19e800a8037 0x1160c483690829 0x2a340228103030d) (w 0x6540ad89de80a7 0x16e00b86470886 0x9202ec7470f3d 0x4446874061821e)) (q (w 0x1ae1c184c90a2e 0x322037c36314d5 0xb5403dccdd0156 0x12cc00c40a3810a) (w 0xb5466e807b0157 0x2e612d812680f7 0x23c04a83af0159 0x16a447e40ad802e)))) (q (q (w 0x12b405187fc8177 0x115c01240a38946 0x342421c81150d32 0x34b4085859d09da) (w 0x2f636584c909ea 0x9205fcaf511ad 0x62061ce9f1966 0x31e0a6870f1abe)) (q (w 0x133c2b3869b091d 0x348c2d0856d043a 0x388a064c51b0ae2 0x263206ec637096e) (w 0x151c00c40e7802e 0xdb43ba40e98a9e 0xed86b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66498779175495411019382836),(2,67),(4,262469584494457800642984574994),(5,1736825),(6,66527232172084),(7,137454927200439),(8,15033172055),(9,792713258406567976),(11,163),(12,14631420108),(13,3099345772447535636508),(14,127008962781390),(15,16712106024),(16,140752589668565),(17,40546241087151246336802813209815195689),(18,9798992004),(19,1761401),(21,8191210153272428175505),(22,2150192938834909580432483828441105),(23,15436669071),(25,468429893160837165),(26,37936842579973),(27,364799480384324320418199528555119802122245),(28,62871780490838325389918353),(29,66527433515093),(31,8560320669634796781608),(32,14362280022),(33,15101239336),(34,53330743664669),(35,73753035317191154599231637),(36,125908443381812),(38,126458065264680),(40,73752998423686507256946696),(41,17614339990115465285197348657011458088),(42,34088551882759),(43,8043573135993176367156),(44,232759024621528839717965176836),(45,9076838537837564756008),(46,2662677),(48,117107988775046),(49,17613974827505671848963242545522057234),(50,70126183936238790938525736),(51,14362878038),(53,118211795853364),(54,69823915659921074145361961),(55,105563585749045),(59,653661660662087081728235585540),(61,981871040161447976),(62,9195020328),(64,69823915673432424395046976),(65,9195003944),(66,9731907624),(67,648593671881523241),(69,8449622214436684669076),(70,454916894382956561),(79,123703179010133),(80,14362001472),(81,74961444303654264901345320),(83,3837170492802037260324),(85,119860794851473),(86,122056327962765),(89,1040457420823248937),(91,1491011),(92,9933307944),(93,1117020808746401832),(94,8523386672183629815928),(95,1121515068698951764),(96,454896551270432809),(97,86321596088465),(98,819740898182479925),(99,1013431976714780829),(100,123709823836317),(104,16711901399),(105,2454434036766052416081886745935916),(107,1581108),(108,8301998720050741059670),(109,4501284810151336271898),(110,8449599690390092619921),(111,1153045214564901021),(115,14429986973),(116,121510330744989),(118,1783483730649063470),(119,1004359347591372841),(121,30240126902313),(130,117108324327476),(131,65289779514858542095024273),(132,10537312308),(136,14295408692),(139,116556286443604),(140,117107988668468),(141,123709353918621),(144,9224412494277075681458),(152,66527232172061),(155,633893306028854709566088667191),(158,8080403573746013708340),(159,945858736622305427),(160,1026907036435193956),(167,56630687481875),(168,87046237991387161644204041),(169,698090929738981388),(171,117112150016204),(172,468412297619251205),(173,1108012517094187048),(175,1843415),(179,123709353992325),(182,14905446628856175190060),(183,2150187987074752519976177524711464),(187,2040001),(188,1130509070056456244),(189,9933299752),(192,2150190459931704790379820694691844),(194,30225949688228049144086548),(195,35737819324436),(199,490949539357368328),(201,17614319630947836504988222104965103620),(203,1581096),(206,980468157966578024442530897949),(207,1044961018637885500),(217,8043708254428163350664),(219,95118829191208),(220,95118829854760),(221,125905692565544),(222,90718635196456),(223,125905154768936),(224,16711852084),(225,16710942784),(226,125905692565556),(228,125905155432500),(229,1040457422299570216),(230,125904617898024),(231,1026915284114505769),(232,3910998008641085620268),(235,1153045214363582677),(239,963876435411075158),(241,7248191517),(242,262460819745340580137078677510),(243,1008922877985267797),(245,100617059360808),(246,5192910948734107343373345679163554),(247,127005338173480),(248,100616522227752),(249,127005875298344),(250,127004801294376),(252,9076838540037728886919),(253,70126183499344541804666933),(254,819750800901324841),(256,1035923583015108649),(257,1035927981531652230),(258,2150192940042986813777729930002440),(263,136903426236500),(268,127008693829672),(269,73751559392967085645004840),(272,1153047412648288296),(273,1108013613719822376),(274,7248248883),(275,495453140528382039),(277,792724804889280552),(278,1153045214363558096),(279,112162938003601),(281,1044931881714384936),(282,1044931881580167208),(286,15503990999),(288,67076719624269),(289,783715406140833832),(294,16711876660),(295,16712015912),(297,15101296785),(298,102266259734690),(300,35737685041184),(301,9799016488),(302,55530505117749),(306,123710025072726),(309,2150183032292170063380172121636892),(310,1153052362061512877),(312,15503646760),(314,1040457422635442381),(323,30239925592079),(325,3579060193707361107997),(326,1044930230432989224),(329,17181663415),(333,137455463948478),(335,127008962355252),(336,131401304367238),(346,436899197473005597),(347,32038895664264827462058000),(349,77380513765823391620268194),(350,8449410521610939695156),(351,9445602261083559796881),(352,16711950376),(353,102266460979345),(354,134151425646644),(355,74961592098329422049026168),(356,11879686184),(361,12953460776),(362,11879456808),(364,9076834030941080535188),(371,127008962691265),(372,12282388532),(373,12550823988),(374,12013690932),(378,5839167556),(381,2150192929464553828238399742648326),(386,15101190334),(388,454910295165706260),(389,103365100077108),(390,1098981675118133300),(392,1098976176620339252),(397,9002853371271070253108),(398,633900262001446505391001542697),(404,7859236316688510255249),(405,12752183462),(410,15101239453),(411,959353042226012212),(414,1761493),(415,127008962699471),(417,114358941220999),(419,118751282782261),(421,923317647600320552),(426,4401807827395076966181142820651144),(428,8486326521705490022428),(430,100059853537332),(434,292758717542432797),(442,48854727042712331440346837525450629124),(443,869298643609600157),(444,1842030526073380910),(445,117110270623796),(446,106115556941876),(447,140752589619413),(448,16712114228),(449,16443416628),(450,105565801119797),(456,125351036977204),(457,1117015317564457080),(460,9076838541687330865192),(461,17614096554156082120668584334258864148),(463,61026586763311),(465,127008492609576),(467,108313439240333),(469,1108002618603749428),(470,17181712597),(471,12819202210),(482,2150183025642303247210969714434052),(483,102266460979240),(490,1639365245648994348),(492,74960337458485693562667060),(493,9187586552977375772855),(495,262470492369517728868474404903),(496,7674575204124202172468),(498,14430126278),(499,16711876648),(501,126458736992446),(510,11953940565911115702276),(511,1035949974583173310),(513,15034138720),(517,120960977658043),(519,468427693399597064),(523,8254824493),(528,16443547700),(529,140754200207543),(532,53332153065504),(534,125906027847732),(540,135254628827351),(547,36573917217004753026195497),(548,140754267463870),(549,15053020595190753755202),(551,103363018915880),(553,136905708281908),(554,1153043564894806206),(559,17181909207),(561,97926828761958441661038596),(564,468410098126209041),(579,8560320694376492990597),(580,14497259677),(584,70126183859667699789512744),(585,8275485593014081778220100504617026),(589,4021840609816753848364),(597,53331481591825),(618,1044961022799355956),(620,100616857993256),(627,4464575975086398824489),(628,483381),(633,34088551882774),(641,66527232106504),(646,12282003496),(647,3837314625581896466439),(649,32946918338680239438708780),(650,140750441865392),(652,124807187431476),(660,74357719596932352993378470),(665,851275997957562420),(671,12953509949),(676,1116974629257887796),(681,53332622712861),(693,3099219652964123844614),(701,12282380460),(708,13893091473),(713,35737685082148),(715,468430992672677956),(724,15638241320),(729,15436906723),(736,128108608659496),(739,1062977070777794724),(744,604183958513357732669514031252),(745,15638257704),(748,3837386691972967079983),(752,454899300049502253),(753,3959857188),(764,463926291520200745),(781,1099005318041018564),(788,47832917008403),(794,1639370194458083372),(799,8486515701484524347494),(802,201218077605934),(811,137455463948463),(818,1044961013336121397),(820,9482702928556592300168),(824,12885778485),(858,12953509940),(860,1499188),(863,490925348289355796),(870,8117436684477937197204),(879,1153058410315186389),(885,1013428677710028993),(897,140753462083774),(910,1751936540138848260),(913,1787965337157812228),(916,1823994134176776196),(918,1842008532686258180),(921,31435871731116694447652880),(922,3318025),(924,3318029),(925,986405426919800972),(928,3252501),(932,604184865318429917035959107732),(935,262470492037476332793191841836),(940,3318049),(944,122059683848382),(948,3252519),(950,127008962691278),(951,1098976177224319028),(954,1783483730447679532),(956,1819512527466643500),(957,1842030525603495980),(958,17614238573116594006839822205619388460),(959,945856537599049875),(961,14499618272979467206722),(973,3252549),(977,14942340130748496445506),(978,123709823844559),(979,14610298737421724516418),(984,32945590051500394952376348),(987,55529699713065),(988,17181687991),(998,3837386691973973663785),(1000,963850593599782998),(1010,53332421566486),(1013,463918595878346759),(1021,122060555919507),(1023,17181450428),(1029,14496800820),(1037,14905446623357811671084),(1049,963850594338021462),(1050,3837377668281373466665),(1053,1153045214564909201),(1055,7896165812187706089525),(1062,262474724126444744934194225181),(1065,127558651486415),(1067,2150183025642303247206571399487492),(1080,55531041890345),(1083,2150098844208105591414070947512326),(1087,73752887734225868176916612),(1093,66527634972742),(1094,468430991934283783),(1104,1117012568181407864),(1111,2150183033198864486649485104529412),(1116,35736879603729),(1119,9003024536647970824339),(1122,1108007568621101203),(1123,2150190453584401461496005454520324),(1125,3837386693622905561120),(1128,1116972980930379896),(1134,468400752277233669),(1145,3837377677627222302761),(1149,9150598491985956544632),(1156,56631157776466),(1161,17181687983),(1163,56631157776406),(1169,122060287959250),(1170,124805576818740),(1180,1499302),(1184,66498890031600237200572468),(1189,15504023750),(1190,10537205812),(1193,118208037281844),(1196,55529364168745),(1197,7859114711802325475380),(1198,1153058410180837559),(1199,12953510066),(1200,117110606028852),(1211,3837386685926122905641),(1212,1013430876733325364),(1213,117109935079476),(1215,14161469606),(1216,12282380454),(1224,8187715613),(1225,32989040254996),(1228,932341889620869256),(1231,292763116058705949),(1232,53332622712849),(1237,117108525670452),(1238,32989040255012),(1240,68916889244808477129547828),(1241,6778691666),(1244,34088551882790),(1247,1941626),(1250,1098981673708707892),(1252,122105418783589787157012497),(1255,243207025671061508),(1256,3837377666631099293704),(1258,1153027619761176733),(1262,35738289086496),(1263,138000387637410),(1267,1153027619291414685),(1268,454892702174330888),(1270,4362510356),(1273,1010191112170150298344103624736),(1277,14899699869),(1278,69218862224589580804358277),(1279,31133566502751391032377410),(1281,8187912261),(1288,9224480040024209342598),(1293,486445941139210300),(1294,797226205023707188),(1296,679996),(1301,1026879545892315177),(1302,14647106643980540108804),(1304,135255903920318),(1305,14966071328),(1307,30240126844950),(1309,8560320698775009263749),(1311,117110270566547),(1313,4026966036),(1314,936843840786145422),(1316,75566940623001156706558099),(1319,135255903944891),(1321,105557411676212),(1324,783720904035377204),(1325,53330676531229),(1326,69823399128548118870745222),(1328,783716505988866100),(1329,436884902009708561),(1330,9113736533434378256436),(1331,66498004403234366580424757),(1334,9150616485489852481588),(1336,136904768675892),(1337,1941564),(1340,15101239444),(1341,47834460495901),(1345,15101255825),(1349,981897982155816976),(1350,35737819324452),(1351,3557064733),(1352,972894630654926900),(1353,292763115588919313),(1356,123709756710964),(1360,137999716352052),(1363,116009483796532),(1364,1153045214162231501),(1367,468429892288544820),(1371,1153045214564909263),(1372,1153045214162247888),(1379,8523395679932774629508),(1386,1035945576267300947),(1387,56630687973398),(1393,140754267463902),(1401,468418346275381265),(1402,16711983320),(1403,495453140528324646),(1409,2150098843603716459575852614696964),(1411,1117016417612955768),(1413,454893802491289620),(1417,127006546469026),(1420,136354408792184),(1423,3910993502292410728487),(1424,436884902143926289),(1425,12953510054),(1426,819740898450972726),(1433,56631627538470),(1435,144296838723723621971026709771024144056324),(1436,9445849982156702154872),(1440,32038895677778925147488278),(1441,1695937),(1452,6778708053),(1453,5167947836),(1454,463926292795285545),(1455,968371786755506323),(1461,3837386691973973729321),(1464,391843407506776071),(1467,876604),(1471,7248289845),(1475,74961555258889419034435704),(1477,12953551024),(1479,3837386676580274069545),(1480,4026966052),(1481,1153045214162247885),(1486,53331683188765),(1487,468430992672219143),(1489,468430989786751023),(1490,468430992672809039),(1496,495453140528414807),(1497,60480052568151),(1498,2040021),(1507,454899300183744553),(1511,113811265822860),(1515,15503991003),(1516,745532),(1522,6510190624),(1525,35738087776288),(1527,1153043562679861410),(1530,12819292332),(1538,113809185407112),(1543,1062976521022120100),(1545,75868876875959185482023074),(1546,106115355779234),(1551,12684271684),(1555,1035913684323213340),(1557,884827),(1560,5704925261),(1563,114360954527884),(1565,468430990793498671),(1569,57181383442509),(1570,1099008066954502308),(1574,14698397853),(1575,3837386691975785865248),(1577,463906499438460975),(1579,1499283),(1581,468429893093924934),(1584,6778691644),(1598,16711983329),(1599,104465349951633),(1600,16712007896),(1603,14496702599),(1606,9150593984538440376373),(1608,15089819494550180372486),(1609,1581232),(1610,12953567420),(1617,468430992404308006),(1622,2040037),(1623,56631157776469),(1625,10537279621),(1627,47832447107091),(1630,56631627522084),(1633,53332421566496),(1634,4362444832),(1637,463901001544704022),(1643,144297005587169337887797071298041693143044),(1645,468427692258435089),(1646,923334691171475592),(1652,15101264080),(1654,8187715629),(1660,972858890352377924),(1666,292768064196575261),(1668,1108004270019068111),(1672,436884902144081949),(1679,2040039),(1681,15101255878),(1683,30240126771220),(1686,119311306784854),(1690,140752589619407),(1693,3557179437),(1697,6509797393),(1698,15504023718),(1701,105007723020320),(1708,46733808115741),(1710,463922444504588329),(1711,1153045214564819101),(1713,17181712567),(1716,468422194566078471),(1717,1022438075987951764),(1719,136903760986196),(1721,140750239948895),(1722,16712106216),(1727,1116979029250982008),(1728,544994385696464934),(1730,6510092305),(1741,2150158270771006118245676999958572),(1742,122105418783588137889505312),(1758,9224444015624163000482),(1759,119687567288493311217205314),(1761,46733271146525),(1764,1117018059967209554),(1766,140752589652184),(1767,9150598490336890814584),(1770,16711606450),(1771,55531041988661),(1772,9683608126280175607506750499066012999159835328535),(1773,118757189099655),(1775,9076870067983295602854),(1776,3837377660034230853640),(1778,468427692258238472),(1780,116561924366471),(1781,463904850171043881),(1783,3837386668332997222408),(1787,468427692124217361),(1789,463926292661051433),(1791,136904834859108),(1793,51682885427219),(1800,1035933475532513344),(1810,29140413947945),(1813,9150242665829321703544),(1817,5704687645),(1819,860244157368016937),(1820,138001461469350),(1824,6715317451105015078933),(1825,8486204891529061244949),(1834,1035927977974374454),(1837,122059683774609),(1842,468410098126192657),(1843,1031444175731146949),(1846,3099179116718851145732),(1847,25389656068923176257732614),(1851,122406174444905658178486278),(1852,454896551404675113),(1855,454892702644117512),(1859,56631157809239),(1862,131398552559703),(1863,118780872923779590154469442),(1866,2150175605558518093897895155974188),(1868,7084400999202511085715),(1871,9933299847),(1875,97926828761958442332684358),(1877,144297005566904261862805316873531551170626),(1879,1026926276277772352),(1880,14698586269),(1882,33249297426088228964261943),(1883,554003234286264407),(1884,74357719601440902302318798),(1888,702640713217089569),(1898,486445941273698389),(1901,1035947775090065607),(1903,477416199211565085),(1905,15504023687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952078cbcf1141 0x5c4f340f9802e 0x40600b89de81fb 0xdda081c0170a65) (w 0x5c4ad410d802e 0x45600b8c148227 0x2b1a091c0171625 0x5c50e4135802e)) (q (w 0x53600b8dbc8277 0x29820aac01714b1 0x5c15f4161802e 0x59600b83ae82c7) (w 0x2fba0b9c0170755 0x5c6094191802e 0x66600b82c2832b 0x41a0cdc0170d99))) (q (q (w 0x5c0014107802e 0x69600b89408007 0x90a0d5c01707c1 0x5c4ea41ad802e) (w 0x6c600b83c6835f 0x7b20dac0170575 0x5c26c41c7802e 0x7a600b821883b7)) (q (w 0xd6209ec0170279 0x5c01541ed802e 0xae0cb88b0802f 0x207419e8e3311bd) (w 0x1444017817c83ff 0x96a017c4d10272 0x7fc097812b01f6 0x3f638880fc81f7)))) (q (q (q (w 0x4be16c84d1020d 0x81e0ff80e71161 0x82e74f8cb311a1 0x27b46c280e30ffa) (w 0x1b1c0ff8583005e 0x38c4f6402f840e 0x160c462825b0252 0xbc47a42078d8e)) (q (w 0x7d4119402f82be 0xe4a092c1251afe 0x29740b4817d013a 0x1aac0ad810d01f2) (w 0x134409f813916be 0x49c12d807d010a 0x22c416981250d96 0x7fc01785d301f6))) (q (q (w 0x9bc0f385c6813b 0x2141aa88fd04ee 0x36143fe80ad1bae 0x6c407c89ed01c6) (w 0x7fc2c189fb0746 0xbc47a809d0ba6 0x23f207dc51711be 0x81a086cdd70cca)) (q (w 0x2e1a04ec09d01f6 0x10e426480bd1a12 0x39c0ff40bd8d96 0x276438809c81cf) (w 0x22c205ec5170179 0x7fc05e88df0cca 0x5a07dc02f0c12 0x3ec47e4125876a))))) (q (q (q (q (w 0x39c05e88df013a 0x23ea04ec02f03fe 0x7fc0648d23083e 0x532017c09d005e) (w 0xe2c1ff409d8202 0x326107888e817b 0x348c55c8b931db5 0x34428e8d1f0e2a)) (q (w 0x228c6fd88a881a3 0x4bc72140e79156 0x23418487f701c6 0x347c36088d911ee) (w 0x14741f38af5067a 0x160c71b845481f7 0x3ec28e83e70e12 0x390409787e681f7))) (q (q (w 0x2254184808d01c6 0xf9c57a8d1f0d82 0xcf407d80c90a3a 0x257434b83da811b) (w 0x23b207dc51d0d82 0x4be28e8af502be 0x4bc73c815f1125 0x23419e80e706c6)) (q (w 0x1c2457a83e701f6 0xbc0bb851d1a3e 0x1c6c6af82c6805f 0x39e16980fc811b) (w 0x240c07dc5ff1945 0x240c077817e81fb 0x1ffc08a81230692 0x23ac3888c930752)))) (q (q (q (w 0x156c07e40ef805e 0x1a9c0e987010892 0x257c59186c9074a 0x23ac077889d0e22) (w 0x3be01588b1005e 0x66a07ecdeb1205 0x42c5c58b4301d2 0x18607f8060822b)) (q (w 0x3fe0858a3f0171 0x3a2091c07f1c55 0x3374078412f980a 0x42c39d8a67059e) (w 0x3c607783b9025e 0x4be2568b9d01dd 0x9ea0a6c0930695 0x57e04881b914e6))) (q (q (w 0x2284054814701f1 0x51e72d818302fe 0x51a01cc4b30071 0x2140a6815f02ca) (w 0x2240a9414d85aa 0x4e052801302fa 0x3e445080990695 0x5fc0548143028a)) (q (w 0x352c0428e5b0306 0xb540a68013004a 0x156c09787fd070a 0xd840c4814b0772) (w 0x4e077855301de 0xe3c2c88e251d29 0x24144678d0517d6 0x157c07782dd0312)))))) (q (q (q (q (q (w 0xbc475889d0aba 0x4e07785530026 0x3c16486610469 0xcbc35381db0f72) (w 0x12a044c6c9076a 0x26c46f810f0802 0x2242ad8b19195e 0x7cc04181b91206)) (q (w 0x12e49c850d03b6 0x24c25b8669001d 0x2a40c881470202 0x3e03f83b50306) (w 0x32c14986671461 0x92416780910292 0x1b2400a807f001e 0x92007c3b502fe))) (q (q (w 0x60c052800f18ae 0xed40a58a630ffa 0x3bc1b080130096 0x154a007c02f11d6) (w 0x3bc00780138ab6 0x27744e483ca801f 0x157c2ae87a306c6 0x1ee042807a802b)) (q (w 0x1ec3fe80150b1d 0x233c75880a317ca 0x23ac007881d120a 0x2ea00ac0ef005e) (w 0x237c077810d1bae 0xd8c6ce4015802a 0x157c5f287a28113 0x5404488cf0aba)))) (q (q (q (w 0xbc47580ef113a 0x3a200ac58d120a 0x27ec3fd8199179e 0x22608580ad0416) (w 0x1ff403f808f01e1 0x3c40e80ef0316 0x25c2a7816a811f 0x234404481391632)) (q (w 0x20740858e9f011e 0x540c587fd001e 0xbc0778c8d01de 0x207407f80158b0e) (w 0x25c0784089801e 0x298c3fe822f0246 0x541b183b5147e 0x3bc044800f103a))) (q (q (w 0x23ac02580148113 0x156c092404b805e 0x298c3fe858d011f 0x207407783630096) (w 0x3722025c015001e 0x260423982010c36 0x1dfc178816b0d2e 0x12fc09481230272)) (q (w 0x35fc04488df0a4e 0x25c25b8343186e 0xed4626822f00f6 0x54025818b0ffa) (w 0x3bc2c3800f103a 0x4aa007c02f11d6 0x10c47a401580c2 0x2aa40eb8dce8097))))) (q (q (q (q (w 0x226290870f19d2 0x171a048c00f11ea 0x6ec31c82031bd2 0x3e46e485a9007e) (w 0x244c0f484bf13f6 0x23d438785771abe 0x237c53d881d001e 0xfe01788eb0122)) (q (w 0x23f431785f31da9 0xa8411081c70cfe 0x5f42cc81b101f2 0x21409c87fb13f6) (w 0x207401f825b00fa 0x1c3c2bb891314f6 0x24446f81e91206 0xbc475800f11ea))) (q (q (w 0x373455b88fa807f 0x20743878577007e 0x23ac04888df14f6 0xfe017800f11ea) (w 0x23f2025c00f0095 0x8ac0d081bb197a 0x7c41958bf50592 0x29ec40e81271afe)) (q (w 0x9c4481804b11be 0x24601788eb007e 0x2fd43a48b3311f9 0x25fc111832f03a6) (w 0x38434f86970d52 0x29ec40e81391afe 0xbc403e804b11be 0x24412d82711206)))) (q (q (q (w 0xfe01788eb007e 0x12e0ae80af02f9 0x1c6c3758b070041 0x8600788f50a42) (w 0x844588361068d 0x23d4290889d103a 0x23d42908489001e 0x18246e44021801e)) (q (w 0x23ac25f86490cfe 0x2c1c55b4091805e 0x24e59c854d11f6 0x15dc1d48b430119) (w 0x8446f8a7b103a 0x3c47a802f11d6 0x25e2ff8dee811b 0x2f5c03a82b31206))) (q (q (w 0x15dc12980c70ffa 0x12e0258d7e8133 0x378447e80b301f9 0x26e1c5889d007e) (w 0x26c15280910639 0x17cc025812700d2 0x244c4fd80f904da 0x1c3c04985990aee)) (q (w 0x26447d864d060a 0x29ec40e808d1162 0x8446f889d007e 0x3c47a802f11d6) (w 0x3c47a870f1ac6 0x860ba8a44801f 0x22a201fc423041d 0x5dc451404b82ee))))))) (q (q (q (q (q (q (w 0x375c69d83d4811b 0xb743f58c910f92 0x32ba048c363097e 0x2f640d185130abe) (w 0x12fc5c88c3116fe 0xdfa049cb5906c6 0x39dc0b640998a3e 0x26e41c780f310ee)) (q (w 0x26e73781dd06c6 0x234051c6b3003d 0x23642918c808177 0x102063c24f1a3e) (w 0x39ba065c02f122e 0x32c070c11d023e 0x28e051800e8197 0xbc0208e8d0df9))) (q (q (w 0x1af400f86930e12 0x154c06540ef801e 0x32402080ef0ab6 0xd8c0638cad11ae) (w 0x3c05d80a3005e 0x22245ae804a8147 0x5dc291803f15ea 0xbc020808d0386)) (q (w 0x236051800f0e12 0x2ee19187e51b35 0x1b7c44b8bc71bfd 0x1c2468f88d9007e) (w 0x28c046800f0d7a 0x15742af89fe818f 0x26e1b1809a8197 0xb74665811d023e)))) (q (q (q (w 0x104002889511f2 0x2bd4384803f005e 0x28c04680c70a46 0x28c04687b7001e) (w 0x236c002809a807f 0x234665811f023a 0x32406382dd0146 0xbc020800f007e)) (q (w 0x3c38a8098807f 0x236017803f0806 0x23640648b5d017d 0x149401780411a3e) (w 0x100c046800f0582 0x12a01fc02f007e 0x23da046c4bf1366 0x140078d1f0122))) (q (q (w 0x27b44d9802f0082 0x12fc0078cad011a 0x24601f802f0082 0x12e0078cad0095) (w 0x3c02585b50119 0x12e01f802f0082 0x32b434c8dd51129 0x3c12780911aea)) (q (w 0xfc025836318c2 0x347c6ff81fa811b 0x10425f89b3001e 0x26601f804b005e) (w 0x26404680050125 0xbc020803f0096 0x2bd46b188948127 0x3c29280910e2a))))) (q (q (q (q (w 0x23cc01780930806 0x12c1b180990bfe 0xcb2007c03f011a 0x894180402f83d6) (w 0x12e01388e4807f 0x2242046c00b001d 0x9d400c4091804e 0x56c07480f90816)) (q (w 0x1b2c19f85b10396 0x26601388a48127 0x239a04dc02711c1 0x1afc01f40a3804e) (w 0xb7469d403f86da 0x39bc391819c817f 0x60431489dd0786 0x61c5468031166e))) (q (q (w 0x1416e888d18a6 0xd8c00785fb0076 0x3be5108ad6818f 0x17ec01d856b1721) (w 0x3c60778a43001e 0x3f62548b5b086d 0x126c7538c2b0925 0x1e7c209800f0076)) (q (w 0xdbc0a841018ef6 0x12a407e8437087a 0x143bc87590202 0x436209800f0c0e) (w 0x43e57b8d7301f5 0x47e1538c3b0785 0x1f5437a86451d6d 0x13a4080877b0882)))) (q (q (q (w 0x231a080c00f0c0e 0x17e459980c107ee 0x9c47141018202 0x4be0138810824b) (w 0x22920a1c41719d9 0xfc0c240d981b2 0x5162ae858a807f 0x3a0a3c1b515c5)) (q (w 0x9c447241498136 0x59c34a887e829b 0x214c29080191d72 0x2c5eb86c50c8e) (w 0x534448899301c6 0x23942e9800f06c6 0x54638d83ac829b 0x100c0a688a501b2))) (q (q (w 0x3c025823d001e 0x15cc0a340d98292 0x1db43878147895e 0x36606c88e50b82) (w 0x36411e804b001d 0x4206cc00f0136 0x720a4c0d903d2 0x202200ec70f028e)) (q (w 0x38e071810b1a4e 0x440a480430c7d 0x36600780d909ea 0x3ac403d8d850fcd) (w 0x3640028045100e 0x16a0a3c2710b9e 0x1db40e5849502ca 0x36202dc6c51296)))))) (q (q (q (q (q (w 0x173c338814982de 0x5360a383b909ae 0x114097809300b5 0x173c06c814d000a) (w 0x140294093801e 0x24c09285e101b2 0x135c2e7814d0146 0x14e007814705ba)) (q (w 0x24e17f856b0601 0x14c092c0270141 0x1da41ba4147801e 0xc402c414d8e82) (w 0x16616e830105fe 0x28dc14284e90729 0x5343c780e109e6 0xb7417f83010062))) (q (q (w 0x316a0a6c0d90516 0x12b42c58dbf09f2 0x28b44548eaf0fd2 0x2d04758805b00f6) (w 0xdb427a82dd000a 0x3c1458809029a 0x135c0a388ad01b2 0x10fa0a9c0530b9e)) (q (w 0x1ea0aec4ad00e2 0x5743f4407b9d62 0xd402d807b1d5e 0xa2c27a880902a6) (w 0x14c0a3800f01b2 0xb4c5c5405b8b9e 0x14c0a3814d06a6 0x16e02d85cf09ae)))) (q (q (q (w 0x14c02d82711111 0x22aa029c08d032e 0x1e8a02dc0530292 0x5b42af855d04ba) (w 0x17841b1801b00b2 0xa2c16e800504d6 0x28b42ec80ec811b 0x3f45018b410d06)) (q (w 0x3794755843700e2 0x1ec06987e9095a 0xa2c40482dd000a 0x16c20980bf011a) (w 0x157c26b800f0ce2 0xd42cb407189d2 0x9043bc874f0e52 0x1a2426281e106b6))) (q (q (w 0x328c70180590d0a 0x223405f80711212 0x14c002808d1c22 0x3c338805b0516) (w 0x30ec147405b89ae 0x7841438ba3073e 0xd467c407185ba 0x7443bc86290e52)) (q (w 0x104c03884e9000a 0x3844071888d017e 0x1c600786710a42 0x14c03880bf018d) (w 0x16c201867101b2 0xa2c073881680b7 0xd4c64a407180a6 0x3840a78e6e811b))))) (q (q (q (q (w 0x2fe00785fb111a 0x1c405f83a90119 0x16e02d828b09ae 0x16c038c0430805) (w 0x2e9403b843c80b7 0x1b943a78411094a 0x3542d68c430d1e 0x18c42b8735000e)) (q (w 0xc416e8c530ef2 0x6c1c68187151a 0x3c2fd8005008a 0x62c03d87f0800f) (w 0x114097800704b2 0x12c47384d7000a 0x1e007805300b6 0x2384290883f0255))) (q (q (w 0x19c02d88a5000e 0x1a0c6ec400780b6 0x288437a890915ae 0x1407f806f01fa) (w 0x22ac2098889115a 0x14c708807100a6 0x205a00dc007001e 0x225c06c804501fe)) (q (w 0x245a018c053000a 0x79202dc0050196 0x16c5cf809305be 0x2ecc5998c430512) (w 0xd8c26b85ad0066 0x3d2019c005008a 0x4027846300ba 0x290c0788001819e)))) (q (q (q (w 0x135c019841301de 0xce002804506c6 0xcc72a80ff184d 0x14c00280450ce2) (w 0x1c00d8031001e 0xc638783ac8037 0x6e0cb801b00e1 0x1402280ff025d)) (q (w 0x3c00d80071122 0x1c02188e0800f 0x19c00d88a50036 0x3c029804d0036) (w 0x6e1b18346800f 0x1e0078027000d 0x1a019c027001d 0x544201404d9526))) (q (q (w 0x20cc4fe87d0809f 0x1140978063019a 0x1fc447181a11d3e 0x61c5318e79135a) (w 0x14452883f06c6 0x3cc33884d70066 0x63a029c007001e 0x2ec1048b7f08ca)) (q (w 0x1642b5855f146e 0xd8c0c38593008a 0xb745b880f3000a 0x16143b04059800e) (w 0x1c040894b0166 0xa40ae820480b7 0x3b45a08a2d006a 0x39e458580a70bc6)))))))) (q (q (q (q (q (q (q (w 0xb7402d88a90352 0x111c4558eb101e6 0x19c40298059000a 0xa600784d7000e) (w 0x6842238c0f1155 0x78c17d88a90c5e 0x1640148809109a 0x1416e805316e2)) (q (w 0x3c003867109ae 0x14e2c4876c8053 0x16601980070166 0x225c209811f0201) (w 0x1c00281a300b2 0x2e441b180331122 0xd8c53187e7112a 0x143c7364059800e))) (q (q (w 0xc1c34682e107ee 0x1c0d480c1106a 0xd8c022805900b7 0x1401488911112) (w 0xa6019867109ae 0xcc20185210035 0x6c0718a788037 0x6e01980290806)) (q (w 0x1343f38c870029 0x6c4448335100e 0xcc01484030a42 0x13cc02a8092802b) (w 0xcc050401b85ba 0xada02ac3b90053 0x2401a88dd02ba 0x3b45a0811d145a)))) (q (q (q (w 0x3cc16e800506b6 0x13a40e84009800e 0x1c07980090036 0x2f9421489f28037) (w 0x1d5c10a8075031a 0x69c396871d0502 0x7540538cb71372 0xb745b880050036)) (q (w 0x29c004401b800e 0xb7400381a91cf2 0x3f427c858a8013 0x1f2451b863508ca) (w 0x3ac274872d1606 0x349c1b781e301ca 0x3cc00280090036 0x15400382dd16e2))) (q (q (w 0x23fa004c4d70772 0x188c5158bb105ce 0xcc02a80090c42 0xcc00a804f000e) (w 0x1a34712810c8013 0x242407d828909d2 0xee400dc007044e 0x225c20188911132)) (q (w 0x5444a803305ce 0x1a2c71240358012 0x13a4320810d1762 0xea4087870303b2) (w 0xb9c44b80350ab6 0x22641dc8007112a 0x100c00a87111122 0x31201ac0330012))))) (q (q (q (q (w 0xd44ac8353022a 0xeb40048015000e 0x3c00580150e22 0xd8c53180068013) (w 0x3a473380dc802b 0xed42c48eb1045e 0x204400a87f1006b 0x260200ac0090066)) (q (w 0xb6c170819303a6 0x20d406085e307ee 0x1400a88e30352 0xcc4738009000e) (w 0x284007800b06c6 0x55a00ac0330806 0x1adc04584ed0f4a 0x13e290854b0216))) (q (q (w 0x238a02ac7b7000d 0x22944088055009e 0x2400a858703be 0x56007800b0066) (w 0x13e00a80050089 0x1c3c41d8aa904c9 0x148400a804d0fe2 0xa4019804f0806)) (q (w 0xa46e188d28053 0x56019801506de 0x18dc011847114cd 0x399c5458d6b0ba2) (w 0x1adc085800701d2 0x12644a582008047 0x60c71c80af0162 0x1c01185850536)))) (q (q (q (w 0x1fd41da8eb10d92 0x298c01d87dd00b6 0x24019840306c6 0x3c00380150772) (w 0x237400089ce8047 0x3f4080803f055a 0xc5c20980ef023e 0x141b1803b0012)) (q (w 0x60078007002a 0x125424c8a450139 0x35144a584b303ee 0x22014c6470eda) (w 0x5aa01ac023006a 0x153c25b8a670042 0xed40a0822f002e 0xec085803500b6))) (q (q (w 0x541dc800906c6 0x14a00bc023001e 0x16d40008817076a 0xcc20180170046) (w 0x61dc86710012 0x3c00a803b00b5 0x440a402186c6 0x60188021002e)) (q (w 0x34d4554822d0031 0x1c440d740178e1e 0x14420981ec8043 0x12b403a83ed087a) (w 0x5400380091bee 0x8c01087e88047 0x100c35b80010012 0x6c00a40358066)))))) (q (q (q (q (q (w 0xcc01481ec8037 0x6e2da801b0012 0x2400d80211159 0x40048035011e) (w 0xf7a00dc0330806 0x39fc4f48de50552 0x12b403a83f1028a 0xc5c3f488a91bee)) (q (w 0x1c00a8a2b0012 0xa401080088053 0x266407440218002 0xa604a82cf02e2) (w 0x1a40148bf5045d 0x178c1a982050652 0x2445481a900b6 0x54515810b0076))) (q (q (w 0x8405a8007001e 0x401984030036 0x2438881628053 0xcc20180210052) (w 0x1c4428a401b8036 0x2024004802185ae 0x100c35b80230fba 0x8e000801b0066)) (q (w 0x8c40a853f00b5 0xec004801b1012 0x6e000800f002a 0x5444044023866a) (w 0x601180010036 0x1cb406083fd1ad1 0x1e6c07580e505be 0x112c3d3839b0e9e)))) (q (q (q (w 0x2f941b28429054e 0xd840c48671133e 0xec00283b9056a 0xcc2018001000e) (w 0x43200dc00f002a 0x303c45584130f9a 0x18bc27481430ce2 0x6844c8868303c6)) (q (w 0x100c4ac88a9151e 0x40a5806f0066 0x8e00d8015000e 0x1fdc08781d90219) (w 0x1adc6228711074a 0x8c00d80090fea 0xdbc4ac8b771a86 0x78c31784e90286))) (q (q (w 0xcc2018a8f0342 0x8400a8001000e 0x2c01880230012 0x1c0078607001e) (w 0xe1a003c0490003 0x42d481cd09aa 0x2494185831105d6 0x40df84210222)) (q (w 0xcda004c00101ae 0x3374055400f8002 0x3c41980158356 0x9c3f88eb10276) (w 0xf1200dc0010222 0xacc732836702b2 0x6c5908a631bee 0x2dc2da8045025e))))) (q (q (q (q (w 0x35c04c80a3062e 0x5a00dc0010c0e 0x2a6400c84af0a42 0x26c290808b0002) (w 0x5e00081110036 0x3c01280790029 0x3ac4088813b00ae 0xde407e40158002)) (q (w 0x19143e587d50f06 0x157c2ae8b8f071e 0x35742098d8115ee 0x181c18b80b703ba) (w 0xb400a87f68037 0xc5c05b88ff102e 0x6544df867a8043 0x191c2468a110dc6))) (q (q (w 0x252c77180b30d8a 0x8e304829f0eda 0x11400d80210002 0x5c27a8317016e) (w 0x3b7c3d840298c0e 0x1f2c3c180fd0de2 0x2dac61d86830c8a 0x2bdc2af855d171e)) (q (w 0x2dc0ee8d5d0826 0xce0008607062e 0x22b401980231155 0x13d406b83170052) (w 0x8e0048001002e 0x5c01180310021 0xe4c49140178012 0x10469684c900d6)))) (q (q (q (w 0xacc04b40238002 0x3a3c2c8402980ea 0x2dc75a86450f96 0x104c66185ff062e) (w 0x157c688838f0067 0x20741b481890aa6 0x241401487fd002a 0xd600080d71162)) (q (w 0xfe00081c91475 0xfc468800f02f1 0x2cc36286091422 0x240c2d8894b1dc6) (w 0x35c0888317006a 0x22400084f50806 0x5e00480170046 0xc9c19181d51035))) (q (q (w 0x1b3c0b9403584ae 0x5c00380910002 0x1263038cda807f 0x12ac0a28159115d) (w 0x12b4159818b15e6 0x1a420780c30fce 0x44426b800f024e 0x201c00088990c0e)) (q (w 0x13d40028403008a 0x16d400b800906ba 0x225a026c001007e 0x10ec001841303f2) (w 0x4a40838069074e 0x1aa434f83ed0222 0x69435682bd0002 0x152c45f840512f2))))))) (q (q (q (q (q (q (w 0x22c00c84210236 0x454c85210222 0x104c09088968007 0x1bd41f686e30876) (w 0x9426682ed1522 0x4034807900fe 0x2c9445c87e70252 0x1342908003100e)) (q (w 0x241ae81110c0e 0xe000803f002e 0xba41bd81c50af5 0x29b2001c0030002) (w 0xc00b889d0222 0x184c53840038002 0x70400140098002 0x28cc28840038002))) (q (q (w 0xbac18880470d52 0x19416a81b11d82 0xe64210807d046a 0x7342d481bf14ca) (w 0x124200bc0010006 0x5c01fc0250106 0x10841628a650732 0x42d481bf0006)) (q (w 0x2f3c0d94017800e 0x254c09e80ad0246 0x42418d81990b06 0x4001800b0842) (w 0x136001800a808f 0x72474f89530049 0x36143fe8109008e 0x10b401240478002)))) (q (q (q (w 0xf9405286ad09a2 0xe2c2c183eb0306 0x1ff4023881d14b6 0x5c026806d1b0a) (w 0x23aa00bc0010006 0xc00b80478016 0x22c2027c125002f 0x5c027805181ae)) (q (w 0x152409640178002 0x29941cc803f00fa 0x6fc2d482c50a4e 0x237c25f85870842) (w 0x13400b84f50006 0x59463f404f8002 0xbb409c82bd02aa 0x4f46ed8057004a))) (q (q (w 0x14e00081090276 0xce657855f0065 0x7f4148844d0071 0xa7c6a2876d1dc6) (w 0xcc48140398002 0x62452d838f0072 0x36143fe8053103a 0x22742c3804f0a4e)) (q (w 0x13d400188df120a 0x14200bc04d002e 0x5e0008017009a 0x32bc054855b02f9) (w 0x30c4e281390206 0xca01cc0010212 0xce0c48a5b071e 0x202a00bccad002d))))) (q (q (q (q (w 0x2c46f404d8002 0xc46a8c7d009f 0x41864051802e 0x156000831080a7) (w 0x26aa02bc0010615 0x408c40598002 0x17600082ec80b7 0xe02031c00101ed)) (q (w 0x41c140658002 0x1ae000842080cf 0xbaa036c00105d1 0x40e4406f8002) (w 0x1de000810280e3 0x1dba040c0010d71 0x44a940898002 0x23600081788117))) (q (q (w 0x44a047c0011361 0x44bd40918002 0x25600081048127 0x294a006c0010019) (w 0x40b040978002 0x276000894c8133 0x1ad2051c00112c1 0x455040a58002)) (q (w 0x2a60008aa6814f 0x114a055c001155d 0x408440ad8002 0x2c60008110815f) (w 0x6fa059c00106f9 0x406b40b58002 0x3060008518817f 0xf62061c0010379)))) (q (q (q (w 0x40db40c58002 0x336000824c818f 0x113a067c0010589 0x40d640d38002) (w 0x35e000828c81ab 0xe4206cc0010435 0x41ae40dd8002 0x2b635e80ac8003)) (q (w 0x14c1a980b5033d 0x1f411a81b100de 0x173c03580cf007e 0xfe02885a9016a) (w 0x4404d800911e9 0x139a004c0170806 0x348c2b8840d017a 0x1ff2029c51b0b9e))) (q (q (w 0x22c42ff8a8308d2 0x2fc0ee80d100a6 0x4dc2ff897680a7 0x1042ff84130e1e) (w 0x2402980030016 0x26c47a4009807e 0x23bc0088d1f007f 0x121a029c009002e)) (q (w 0x15c421c813500e2 0x1b2c19f86090a36 0x14404f80090096 0x14404f800700a6) (w 0x182400e400780a6 0x14c63e80091206 0x31f444e4007800e 0xc00388930016)))))) (q (q (q (q (q (w 0x1bc07c4003802e 0x2602e8024800f 0xa008c011007d 0x30c02a40038102) (w 0x15a00bc06700b6 0x28c012805b0186 0xfe1f980aa803b 0x7bc06b80070121)) (q (w 0x3c01240078ba6 0x2c4003808300fa 0x1cc1fb8036800f 0x1d04516873900c6) (w 0x47400287750ef2 0x12e04481ce806f 0x252028c9a10fcd 0x18401280891d32))) (q (q (w 0x7600b8067003a 0x22b2029c0bf1011 0x12c02a405b817e 0x2fc458404b8006) (w 0x1ec6c287f480ab 0xc44768045102a 0x2dc00188fd0016 0x36140bd87f080c7)) (q (w 0x3402780b1067a 0x134097400d80c6 0x13c02381310a36 0x18c006809b0086) (w 0xcf401f804e801b 0x3447580630bee 0x1634662877c801b 0x2fac4658c4f0956)))) (q (q (q (w 0xfe0c585f50b5a 0x12944ff80cb1d0d 0x310c01f873300d7 0x17d4209888b0b5a) (w 0x1be0188010807f 0xec02780b7007e 0xfe03185f5001a 0x2dc065807b00a1)) (q (w 0x16b419a80111886 0x17d4006803b009e 0x42028c03f00c6 0x201c02280438086) (w 0x13c05b803f00a2 0x3403185f50076 0xfe2af85528077 0x3e057800f0171))) (q (q (w 0x13d42c3812b0a4e 0x1fea028c0af001a 0x35401289130b36 0x274041807d0aee) (w 0x1360288011009a 0xfc2ae8c4313fd 0x1bc2fb85ad0aa6 0x3401d804d103a)) (q (w 0x13a01dc0b700c6 0x34031803b16b2 0x940468a48801b 0x1b41d9802e8077) (w 0x18401d402f8d92 0xcc201dc6c900ce 0x5c048803b03e2 0x5e01786c900da))))) (q (q (q (q (w 0x2a006c0810019 0x2c4093402f801e 0x9402e801c8077 0xec00ec08300fa) (w 0xbe00583b9005e 0x56c268813f01f1 0x15c0608025018e 0x23ac36280c501a6)) (q (w 0x45c1f98c1f015e 0x240c47588fd067a 0x45a01fc003001a 0x20741b4802318c2) (w 0xc00688fd007e 0x1c4814023805e 0x293a003c02f001a 0x7bc06b80f90026))) (q (q (w 0x191c2e986c5003a 0x20741dc800d1206 0x3722003c02f000e 0x1c08b8013897e) (w 0xc0178023001a 0x340f48902800f 0x1e017800711ea 0x1c006c065003d)) (q (w 0x1ccc621806a800f 0xd2404a401d8b5a 0x7d406180d9004a 0x35c119823501f2) (w 0x7445581ef0ba6 0x9c0508067010a 0x1fa416a8eaf1152 0x20246a18003000e)))) (q (q (q (w 0x1c05b8889001e 0x13c0038055017e 0x3c021804e801f 0x16cc0528016801f) (w 0xc027800f04e2 0x2c003802a801f 0x1e006800f09ae 0x1c1c5803502c9)) (q (w 0x3e0598114801b 0x204400a8d850fe1 0x5e0138005008a 0x1fc03c80090095) (w 0xe3406d4009800e 0x18cc09980370dce 0x1dc50d816b04fa 0x23c1f6847706a6))) (q (q (w 0x164303806709e2 0x64001800708c2 0xb6c32b80bb01d2 0x24c05380a90132) (w 0x3ac402c8005008a 0x74c02f8dde8033 0xf410980870096 0x140c4e880190342)) (q (w 0x1fe404e8069081e 0x1b143238d850fea 0x11430380670042 0x16400286d10022) (w 0x6600a8003000e 0x2c403380090075 0x206401687dd0013 0x114303801b0032))))))))) (q (q (q (q (w 0x143688011002e 0xd5c58f4017800e 0x298c59089d1042a 0x543f380750566) (w 0x5c44c8895100e 0x1b443038011008a 0x160018007000a 0x2ed43fe8d850021)) (q (w 0x243fe4017802a 0x4440e836914c6 0x1400b8007176a 0x156c29440058102) (w 0x3465b8e0303a6 0x1e9c3d18cd7145a 0x103c0a283f7081a 0x12b46fb80490a06))) (q (q (w 0x1b1432387e900ea 0x181400788ab002a 0x1c06e805b16ba 0x243f4400d8006) (w 0x340298d43017e 0x1b4401380110142 0x152000c001016e 0x60028001176a)) (q (w 0x418b80bf012d 0x2d746b74001800a 0x45c46b804f019a 0x32400180070016) (w 0x13a000c001009e 0x60008031015a 0x37dc003400589ae 0x2bc005820a8013)))) (q (q (q (w 0x243fe400d800a 0x18141f9808b001a 0x14000800b11fa 0x2072004c0070006) (w 0xfcc45880091ab2 0xc000800b11fa 0x1400588eb000a 0xbd4002800b11ea)) (q (w 0x400588fd07e6 0x37a004c003000a 0x36004870f0ade 0x207445c8a830ff9) (w 0x2400588b1001a 0x11a004c007000a 0x400580090026 0x117a004c003000a))) (q (q (w 0x2052005c0090e12 0xa43fa80390066 0x1b44020806511f2 0x400380090016) (w 0x1042018b590006 0x4004800b0da2 0x23dc56a89b2800f 0x240058d1f000e)) (q (w 0x1600180050002 0xc44a806d1ba9 0x2c368804116b2 0x1600080050012) (w 0x2c4528b591151 0x60018001000a 0x2fc00080ad0011 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h15 h28 h36 h44 h46 h58 h59 h62 h63 h64 h75 h76 h79 h80 h92 h100 h120 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3942,(R u1 Z3 1),(R u1 Z3 1)⟩,Z985,Z1756,(R u36 Z2661 36)⟩,⟨⟨Z179,Z4043,Z179,Z179⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u120 Z2911 120)⟩,⟨⟨Z491,Z4149,Z491,Z491⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3260 127)⟩,⟨(R (R u79 Z774 79) u80 80),Z1543,(R u79 Z2426 79),Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4066,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),Z2009,(R u121 Z2938 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u76 Z2262 76),Z3319⟩,⟨Z883,Z1584,(R Z2483 u80 80),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1057 21),(R u37 Z1873 37),Z2806⟩,⟨⟨Z391,Z4088,Z391,Z391⟩,(R u120 Z1217 120),(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨Z651,(R u21 Z1462 21),Z2325,Z3415⟩,⟨Z925,Z1620,Z2583,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),Z1905,(R u120 Z2890 120)⟩,⟨⟨(R Z455 u75 75),Z4124,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u57 Z1245 57),(R (R (R Z2142 u46 46) u58 58) u170 170),(R Z3104 u92 92)⟩,⟨Z706,Z1512,(R (R Z2406 u15 15) u63 63),Z3493⟩,⟨Z954,(R u37 (R u1 Z1677 1) 37),Z2628,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3946,(R u1 Z10 1),(R u1 Z10 1)⟩,Z992,(R Z1761 u100 100),(R u120 Z2674 120)⟩,⟨⟨Z247,Z4050,Z247,Z247⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨(R u76 Z497 76),Z1322,(R Z2218 u75 75),(R u127 (R u120 Z3295 120) 127)⟩,⟨Z793,(R Z1552 u126 126),Z2444,Z3601⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1031,(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z334 79),Z4071,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1188,(R u36 Z2022 36),(R u121 Z2942 121)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1378,Z2276,Z3325⟩,⟨Z898,(R u127 (R u79 Z1589 79) 127),(R Z2487 u80 80),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u37 Z1879 37),(R u120 Z2838 120)⟩,⟨⟨(R Z404 u80 80),Z4092,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u120 Z1221 120),(R u121 Z2093 121),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R Z669 u69 69),(R u85 Z1481 85),Z2366,Z3422⟩,⟨Z929,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2591,Z3817⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,(R u85 Z1104 85),(R u37 Z1915 37),(R u120 Z2894 120)⟩,⟨⟨Z469,Z4128,Z469,Z469⟩,(R u121 Z1265 121),Z2164,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z718 u80 80),(R u62 Z1516 62),(R u127 Z2411 127),Z3501⟩,⟨Z962,(R u101 (R u65 Z1703 65) 101),Z2642,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u148 148),(R u36 Z1771 36),(R u120 Z2680 120)⟩,⟨⟨Z285,Z4055,Z285,Z285⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u121 Z2930 121)⟩,⟨(R u76 Z501 76),(R Z1338 u92 92),(R Z2222 u75 75),(R u127 (R u120 Z3299 120) 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1575 u63 63),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u92 92),(R u36 Z1822 36),(R u62 Z2770 62)⟩,⟨⟨(R u79 Z346 79),Z4076,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1196,Z2046,(R u121 Z2974 121)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R (R Z1391 u75 75) u92 92),(R u101 Z2304 101),Z3351⟩,⟨Z904,(R u79 Z1596 79),(R u121 Z2516 121),Z3753⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u101 Z1891 101),(R u127 Z2849 127)⟩,⟨⟨(R u1 Z411 1),Z4098,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,(R u121 Z2106 121),Z3052⟩,⟨Z683,Z1496,(R Z2376 u126 126),Z3430⟩,⟨Z934,(R (R Z1653 u80 80) u92 92),Z2610,Z3823⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4034,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1108 85),(R u101 Z1935 101),(R u120 Z2902 120)⟩,⟨⟨Z479,Z4135,Z479,Z479⟩,(R u121 Z1277 121),Z2168,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z723 u80 80),(R u62 Z1520 62),(R u79 Z2415 79),Z3517⟩,⟨Z970,(R u36 Z1724 36),Z2646,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1016,Z1782,(R u120 Z2691 120)⟩,⟨⟨Z289,Z4059,Z289,Z289⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u121 Z2934 121)⟩,⟨Z505,Z1352,Z2255,Z3309⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1579 u15 15) u63 63),Z2472,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3996,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2792 120)⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,Z1213,(R u120 Z2057 120),(R u121 Z2981 121)⟩,⟨(R u79 Z645 79),(R u21 Z1449 21),(R u101 Z2313 101),Z3378⟩,⟨Z921,Z1606,Z2560,Z3757⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,Z2126,(R Z3100 u92 92)⟩,⟨Z702,Z1506,(R Z2381 u126 126),Z3473⟩,⟨Z943,(R (R Z1658 u80 80) u92 92),(R (R Z2619 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4039,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R u120 Z2907 120)⟩,⟨⟨(R Z483 u12 12),Z4142,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1294,Z2188,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z770 79),Z1532,(R u127 Z2420 127),Z3524⟩,⟨Z981,Z1729,Z2651,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R u1 Z5 1),(R u1 Z5 1)⟩,Z988,Z1757,Z2662⟩,⟨⟨(R u76 Z181 76),Z4044,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2201,(R u127 Z3261 127)⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R Z1548 u126 126),(R u127 (R u79 Z2427 79) 127),Z3559⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,Z1810,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4068,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1180,Z2011,(R u121 Z2939 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u76 Z2265 76),Z3321⟩,⟨Z894,(R u79 Z1585 79),(R Z2484 u80 80),Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1874 37),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨(R Z400 u80 80),Z4089,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 Z1218 120),(R u57 Z2074 57),(R u121 Z3029 121)⟩,⟨(R u79 Z656 79),(R Z1470 u157 157),Z2356,Z3417⟩,⟨Z926,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2588,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u120 Z2891 120)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u57 Z1248 57),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3105⟩,⟨Z707,(R u62 Z1513 62),(R (R Z2407 u15 15) u63 63),Z3495⟩,⟨Z956,(R u37 (R u1 Z1678 1) 37),Z2630,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3947,(R u1 Z11 1),(R u1 Z11 1)⟩,Z995,(R Z1762 u100 100),Z2675⟩,⟨⟨(R Z270 u5 5),Z4051,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨(R u76 Z498 76),(R Z1335 u92 92),(R Z2219 u75 75),(R u127 Z3296 127)⟩,⟨Z797,Z1553,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3606⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3987,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1036 u92 92),(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z335 79),Z4072,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1190,Z2026,(R u121 Z2943 121)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R (R Z1388 u75 75) u92 92),(R u37 Z2287 37),Z3326⟩,⟨Z899,(R u79 Z1591 79),Z2488,Z3668⟩⟩,⟨⟨⟨Z87,Z4005,Z87,Z87⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2839 120)⟩,⟨⟨(R Z405 u80 80),Z4093,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1222,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨Z671,(R u85 Z1482 85),Z2368,Z3424⟩,⟨Z930,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2592,Z3820⟩⟩,⟨⟨⟨Z147,Z4028,Z147,Z147⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u120 Z2895 120)⟩,⟨⟨Z476,Z4130,Z476,Z476⟩,(R u121 Z1268 121),Z2165,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z719 u80 80),Z1517,(R u79 Z2412 79),Z3503⟩,⟨Z967,(R u101 (R u65 Z1704 65) 101),Z2643,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u148 148),(R u36 Z1773 36),(R u120 Z2684 120)⟩,⟨⟨Z286,Z4056,Z286,Z286⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R u121 Z2931 121)⟩,⟨Z502,Z1339,Z2250,(R u127 Z3300 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1576 u15 15) u63 63),Z2464,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u92 92),(R u36 Z1830 36),(R u62 Z2771 62)⟩,⟨⟨(R Z349 u69 69),Z4081,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1199,(R u120 Z2047 120),(R u121 Z2975 121)⟩,⟨Z618,(R (R Z1392 u75 75) u92 92),(R u101 Z2307 101),Z3352⟩,⟨Z906,(R u127 Z1597 127),Z2537,Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4011,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u101 Z1892 101),(R u127 Z2850 127)⟩,⟨⟨(R u1 Z414 1),Z4114,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1226 120),(R u121 Z2109 121),Z3084⟩,⟨(R (R Z695 u46 46) u142 142),Z1500,(R Z2378 u126 126),Z3447⟩,⟨Z936,(R (R Z1655 u80 80) u92 92),(R (R Z2615 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4035,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u120 Z2903 120)⟩,⟨⟨(R Z480 u12 12),Z4136,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u121 Z1280 121),Z2169,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z764 79),Z1521,(R u127 Z2416 127),Z3519⟩,⟨Z971,(R u36 Z1726 36),Z2647,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,Z1785,(R Z2697 u100 100)⟩,⟨⟨Z292,Z4060,Z292,Z292⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨Z510,Z1353,(R u76 Z2256 76),(R u120 Z3310 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1580,Z2473,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3997,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1049 21),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2795 120)⟩,⟨⟨Z383,Z4085,Z383,Z383⟩,Z1214,(R Z2059 u100 100),(R u121 Z2982 121)⟩,⟨(R u79 Z647 79),(R u21 Z1452 21),(R u101 Z2317 101),Z3380⟩,⟨Z922,Z1608,(R (R Z2562 u58 58) u178 178),Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4019,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z437 65),Z4118,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R Z3101 u92 92)⟩,⟨Z703,(R u62 Z1507 62),Z2382,Z3488⟩,⟨Z944,Z1659,(R (R Z2620 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,Z1128,(R u101 Z1941 101),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z486 76),Z4143,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1296,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3247 127)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1537,(R u79 Z2421 79),Z3525⟩,⟨Z982,Z1732,(R u36 Z2655 36),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3944,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,Z1758,(R u36 Z2663 36)⟩,⟨⟨(R u76 Z184 76),Z4045,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u57 Z2924 57)⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,(R (R Z1313 u58 58) u154 154),Z2204,(R u127 Z3262 127)⟩,⟨Z791,(R Z1549 u126 126),(R u127 (R u79 Z2428 79) 127),Z3560⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z331 79),Z4069,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1182,(R u36 Z2016 36),(R u121 Z2940 121)⟩,⟨(R u76 Z606 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u76 Z2268 76),Z3322⟩,⟨Z896,(R u127 Z1586 127),(R Z2485 u80 80),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u37 Z1875 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z401 u80 80),Z4090,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1219,(R u57 Z2076 57),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u79 Z657 79),(R u85 Z1475 85),Z2359,Z3418⟩,⟨Z927,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2589,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1086 21),(R u37 Z1908 37),(R u120 Z2892 120)⟩,⟨⟨Z465,Z4126,Z465,Z465⟩,(R u57 Z1251 57),Z2144,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z716,Z1514,(R (R Z2408 u15 15) u63 63),Z3496⟩,⟨Z957,(R u101 (R u65 Z1692 65) 101),Z2639,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3948,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,Z1765,Z2677⟩,⟨⟨(R Z271 u5 5),Z4052,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R u76 Z499 76),(R Z1336 u92 92),(R Z2220 u75 75),(R u127 Z3297 127)⟩,⟨(R (R Z798 u12 12) u15 15),Z1554,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u92 92),(R u36 Z1819 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z343 79),Z4073,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1193,(R u36 Z2029 36),(R u121 Z2944 121)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R Z1389 u92 92),(R u37 Z2290 37),Z3327⟩,⟨Z901,(R u127 Z1592 127),(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R u85 Z1065 85),(R u101 Z1889 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,(R u120 Z1223 120),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨Z674,(R u85 Z1487 85),Z2370,Z3427⟩,⟨Z931,Z1636,Z2593,Z3821⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4029,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u120 Z2896 120)⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,(R u121 Z1271 121),Z2166,(R u121 Z3150 121)⟩,⟨(R Z720 u80 80),(R u62 Z1518 62),Z2413,Z3505⟩,⟨Z968,Z1712,Z2644,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u148 148),(R u36 Z1774 36),(R u120 Z2686 120)⟩,⟨⟨Z287,Z4057,Z287,Z287⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u121 Z2932 121)⟩,⟨Z503,(R Z1340 u92 92),Z2252,(R u120 Z3307 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1577 u15 15) u63 63),Z2466,Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),(R u36 Z1831 36),(R Z2776 u56 56)⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,(R Z1205 u56 56),(R u120 Z2051 120),(R u121 Z2976 121)⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1393 u75 75),(R u101 Z2310 101),Z3357⟩,⟨Z908,(R u127 (R u79 Z1598 79) 127),Z2541,Z3755⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2851⟩,⟨⟨(R u1 Z415 1),Z4115,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1227 120),Z2112,Z3090⟩,⟨(R (R Z696 u46 46) u142 142),Z1501,(R Z2379 u126 126),Z3449⟩,⟨Z941,(R Z1656 u80 80),(R (R Z2616 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4036,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R u120 Z2905 120)⟩,⟨⟨(R Z481 u12 12),Z4138,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1282,Z2170,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z765 79),Z1527,(R u79 Z2417 79),Z3521⟩,⟨Z972,(R u36 Z1727 36),Z2649,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,Z1791,Z2700⟩,⟨⟨Z293,Z4062,Z293,Z293⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨Z528,Z1355,(R u76 Z2259 76),Z3317⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1582 79),Z2475,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2798⟩,⟨⟨Z385,Z4086,Z385,Z385⟩,(R u120 Z1215 120),Z2064,(R u127 (R u121 Z3026 121) 127)⟩,⟨(R u79 Z648 79),(R u21 Z1456 21),(R u101 Z2320 101),Z3384⟩,⟨Z923,Z1609,(R (R Z2563 u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R Z3102 u92 92)⟩,⟨Z704,(R u62 Z1510 62),Z2383,Z3489⟩,⟨Z945,(R u37 (R u1 Z1666 1) 37),Z2626,Z3896⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4041,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1129,Z1957,(R u120 Z2909 120)⟩,⟨⟨(R u76 Z488 76),Z4145,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3258 127)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1538,(R u127 (R u79 Z2424 79) 127),Z3545⟩,⟨Z983,Z1737,Z2656,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3945,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R Z1760 u100 100),(R u36 Z2667 36)⟩,⟨⟨(R Z190 u100 100),Z4047,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1141 21),(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z496 76),Z4157,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2217,(R u127 Z3263 127)⟩,⟨Z792,(R Z1550 u126 126),Z2435,Z3598⟩⟩,⟨⟨⟨Z35,Z3985,Z35,Z35⟩,Z1028,(R Z1812 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z333,Z4070,Z333,Z333⟩,Z1187,Z2020,(R u121 Z2941 121)⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2270 u100 100),Z3323⟩,⟨Z897,(R u127 Z1588 127),(R Z2486 u80 80),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4003,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R u37 Z1878 37),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R Z403 u80 80),Z4091,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1220,(R u57 Z2080 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u79 Z660 79),(R u85 Z1478 85),Z2362,Z3420⟩,⟨Z928,(R (R Z1630 u64 64) u160 160),Z2590,Z3816⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4026,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u120 Z2893 120)⟩,⟨⟨Z466,Z4127,Z466,Z466⟩,Z1256,Z2154,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z717,(R u62 Z1515 62),Z2409,Z3500⟩,⟨Z959,(R u101 (R u65 Z1698 65) 101),Z2641,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3950,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1010 u28 28) u148 148),(R u36 Z1770 36),(R u120 Z2678 120)⟩,⟨⟨Z284,Z4054,Z284,Z284⟩,(R Z1154 u151 151),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z500 76),(R Z1337 u92 92),(R Z2221 u75 75),(R u127 (R u120 Z3298 120) 127)⟩,⟨Z830,Z1558,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3989,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,(R u36 Z1821 36),Z2753⟩,⟨⟨(R u79 Z344 79),Z4074,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1194,(R u120 Z2045 120),(R u121 Z2945 121)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R (R Z1390 u75 75) u92 92),(R (R Z2299 u46 46) u173 173),Z3328⟩,⟨Z903,(R u127 (R u79 Z1595 79) 127),Z2511,Z3752⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4007,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u101 Z1890 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1224 120),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨Z677,(R u85 Z1488 85),Z2373,Z3428⟩,⟨Z932,Z1647,Z2594,Z3822⟩⟩,⟨⟨⟨Z153,Z4031,Z153,Z153⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u120 Z2899 120)⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,(R u121 Z1274 121),Z2167,(R u62 Z3167 62)⟩,⟨(R Z721 u80 80),(R u62 Z1519 62),(R u127 Z2414 127),Z3506⟩,⟨Z969,(R u36 Z1723 36),Z2645,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u148 148),(R u36 Z1775 36),Z2688⟩,⟨⟨Z288,Z4058,Z288,Z288⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u121 Z2933 121)⟩,⟨Z504,Z1341,(R u76 Z2253 76),(R u120 Z3308 120)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1578 u15 15) u63 63),Z2467,Z3613⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3995,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1044 21),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2791 120)⟩,⟨⟨Z369,Z4083,Z369,Z369⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R u121 Z2980 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1447,(R u101 Z2311 101),Z3372⟩,⟨Z920,(R u127 (R u79 Z1599 79) 127),Z2547,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1895 101),(R u127 Z2852 127)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1228 120),Z2117,Z3099⟩,⟨(R (R Z697 u46 46) u142 142),(R u62 Z1504 62),(R Z2380 u126 126),Z3469⟩,⟨Z942,(R (R Z1657 u80 80) u92 92),(R (R Z2618 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4037,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨⟨(R Z482 u12 12),Z4141,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1288,Z2183,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨(R u79 Z766 79),Z1529,(R u127 (R u79 Z2418 79) 127),Z3522⟩,⟨Z980,(R u36 Z1728 36),(R u36 Z2650 36),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4065,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨Z532,Z1358,Z2261,Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),(R u127 Z1583 127),Z2482,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3999,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1053 21),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2804 u126 126)⟩,⟨⟨Z386,Z4087,Z386,Z386⟩,Z1216,(R u57 Z2067 57),(R u121 Z3027 121)⟩,⟨Z650,(R u21 Z1461 21),(R u101 Z2322 101),Z3412⟩,⟨Z924,Z1614,(R (R Z2565 u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3103 u92 92)⟩,⟨Z705,Z1511,Z2387,Z3491⟩,⟨Z946,(R u37 (R u1 Z1672 1) 37),Z2627,Z3898⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4042,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1130 21),Z1958,(R u120 Z2910 120)⟩,⟨⟨(R u76 Z489 76),Z4148,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3259 127)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1540,(R u127 Z2425 127),Z3546⟩,⟨Z984,Z1755,(R u36 Z2657 36),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
