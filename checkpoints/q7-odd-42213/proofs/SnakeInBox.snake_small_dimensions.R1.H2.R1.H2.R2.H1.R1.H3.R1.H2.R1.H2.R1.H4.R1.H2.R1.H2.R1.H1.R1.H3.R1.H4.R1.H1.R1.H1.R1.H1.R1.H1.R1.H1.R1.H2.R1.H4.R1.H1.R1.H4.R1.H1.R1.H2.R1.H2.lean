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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565330604086) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 5436448837) (lf 67076786634802)) (node (lf 112709673787525) (lf 11215908654132681342992) (lf 9002984002601856041108) (lf 17248821441)) (node (lf 117110136283269) (lf 4228341811) (lf 14967070935) (lf 3309885)) (node (lf 55528894341157) (lf 140750441922748) (lf 66527500738601) (lf 105563585773596))) (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 6375989319) (lf 9224480056518695862450)) (node (lf 927837190414786694) (lf 1466419) (lf 1108007568621101254) (lf 3211529)) (node (lf 12550643867) (lf 4362575917) (lf 140752589668568) (lf 3293515)) (node (lf 8412490009117514285188) (lf 6778691653) (lf 876643) (lf 12215148598))) (node (node (node (lf 7231862348606289805445) (lf 1925187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 6510223437) (lf 16577650871)) (node (lf 1812127763) (lf 33538661834773) (lf 8255168603) (lf 3195163)) (node (lf 103364630364300) (lf 1564735) (lf 130307497435301) (lf 3309933)) (node (lf 127005338443943) (lf 5839052807) (lf 1648378493627318318) (lf 15436374118))) (node (node (node (lf 22541129293831) (lf 15772336214) (lf 22541129293831) (lf 22541129293831)) (lf 16040468655) (lf 5839151123) (lf 1007725)) (node (lf 10182981059645083369476) (lf 34638307680279) (lf 696349) (lf 3260711)) (node (lf 1335331) (lf 1564859) (lf 128108608413863) (lf 105562780467216)) (node (lf 57727649128485) (lf 43985163288584) (lf 17248919761) (lf 126455112319016)))) (node (node (node (node (lf 548871) (lf 117659958689846) (lf 548871) (lf 548871)) (lf 1044931881915941000) (lf 893005) (lf 2007251)) (node (lf 112710479093893) (lf 12953460911) (lf 52232641470535) (lf 17248821441)) (node (lf 1252030384766599174) (lf 12685107355) (lf 14967038159) (lf 3309887)) (node (lf 88255274414894044026257412) (lf 1597507) (lf 136904835916005) (lf 117658213859356))) (node (node (node (lf 1409392645) (lf 136352327729216) (lf 1409392645) (lf 1409392645)) (lf 3288703013) (lf 4058707078566841466894) (lf 16443547861)) (node (lf 2951623176328392572936) (lf 3959873587) (lf 14564384981) (lf 3326221)) (node (lf 12550627475) (lf 4094074909) (lf 1859683) (lf 3293521)) (node (lf 25841275035655) (lf 97926681115943859833552900) (lf 1925347) (lf 1597475))) (node (node (node (lf 4764803079) (lf 16644595832) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 123709085573265) (lf 9445854497302812360920)) (node (lf 14161240211) (lf 29140413874196) (lf 16846119067) (lf 3211553)) (node (lf 14966841499) (lf 1432179870104240174) (lf 9003056068993060733092) (lf 3260783)) (node (lf 127005875364007) (lf 56630687883271) (lf 16040911023) (lf 1925283))) (node (node (node (lf 2751537157) (lf 15033262176) (lf 2751537157) (lf 2751537157)) (lf 12819226767) (lf 14295916691) (lf 8188166204)) (node (lf 99516339626131) (lf 34088551858198) (lf 53332690001999) (lf 3195179)) (node (lf 811043) (lf 1581121) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 468400752277372936) (lf 647235) (lf 1153052362330144976) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 483375) (lf 15906480325) (lf 2023635)) (node (lf 1171471) (lf 106114751766673) (lf 51682885648406) (lf 3219847)) (node (lf 14496727176) (lf 9224227824150620029082) (lf 6510338129) (lf 3227973)) (node (lf 99517145063557) (lf 811075) (lf 16712016101) (lf 10469859356))) (node (node (node (lf 2508919334607006007301) (lf 14362894422) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7315234853) (lf 16040714439) (lf 16712130791)) (node (lf 936828446616682632) (lf 12550840499) (lf 136904298930389) (lf 3277077)) (node (lf 2214830107) (lf 103916399665309) (lf 1876069) (lf 3342687)) (node (lf 56627600613383) (lf 125908377182341) (lf 7315693613) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 126458065109076) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 14027432081) (lf 1153058410315186392)) (node (lf 46732801122323) (lf 846776247694688404) (lf 6107602973) (lf 3178789)) (node (lf 122058542629006) (lf 12953575611) (lf 56631493189671) (lf 3252619)) (node (lf 8486322024707362447522) (lf 127008023044231) (lf 16040911023) (lf 100066832859176))) (node (node (node (lf 11342520455) (lf 15301697636) (lf 11342520455) (lf 11342520455)) (lf 35737416622121) (lf 8043744303020015894674) (lf 1153058959534047422)) (node (lf 12147990677) (lf 104465887019174) (lf 15101321435) (lf 3326251)) (node (lf 1859747) (lf 35738221944865) (lf 1908841) (lf 9664552976)) (node (lf 128104447402149) (lf 1925325) (lf 1153052362061512880) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 1695823) (lf 2056371)) (node (lf 13892722831) (lf 12953460905) (lf 122609976631495) (lf 3293443)) (node (lf 14496727176) (lf 4094124085) (lf 123710025179345) (lf 3162443)) (node (lf 125906229502117) (lf 1859779) (lf 1117020816129425576) (lf 11275624488))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 8781650092566125265038) (lf 2023639)) (node (lf 1204243) (lf 12550824083) (lf 1117015867454570708) (lf 3277079)) (node (lf 103914386186381) (lf 103915996946589) (lf 486445941139456068) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 15906480301) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 5839167571) (lf 1007675)) (node (lf 46732801122309) (lf 9002857884217955877012) (lf 794701) (lf 3309861)) (node (lf 53330676293649) (lf 12953575599) (lf 495453140528185382) (lf 10939924496)) (node (lf 26940786663461) (lf 4765294601) (lf 17248936173) (lf 116559507521576))) (node (node (node (lf 756683911430455428) (lf 15772467302) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941055115281) (lf 46734747664404) (lf 17249018081)) (node (lf 14295670933) (lf 135252682399910) (lf 15101321431) (lf 3260721)) (node (lf 29139809902597) (lf 35738289045536) (lf 8121032807) (lf 10940022812)) (node (lf 97318121808009) (lf 1794243) (lf 1007667) (lf 126455917625396))))) (node (node (node (node (node (lf 155653) (lf 12214362166) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 663629) (lf 2023669)) (node (lf 95118293082253) (lf 106114751783081) (lf 1098995421161226388) (lf 17249018081)) (node (lf 7822230220957683957892) (lf 4501284810151336230938) (lf 14967070935) (lf 3211583)) (node (lf 55528894275589) (lf 1153027620231151792) (lf 7047258153) (lf 10469531676))) (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 7449731143) (lf 16712114405)) (node (lf 1187857) (lf 3691421747) (lf 1108007568553951430) (lf 3293449)) (node (lf 14698127515) (lf 4362575901) (lf 140752589668560) (lf 3342667)) (node (lf 8412526040113556504708) (lf 5704818693) (lf 1007723) (lf 12885426211))) (node (node (node (lf 1105927) (lf 1597547) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 6510223377) (lf 2039929)) (node (lf 3422740499) (lf 29140480991253) (lf 14967070931) (lf 3277083)) (node (lf 103364630315148) (lf 35738356244535) (lf 9003074085041039229124) (lf 3342701)) (node (lf 100616656707719) (lf 6912794631) (lf 1648378493627121710) (lf 876579))) (node (node (node (lf 2751537159) (lf 136353804124246) (lf 2751537159) (lf 2751537159)) (lf 12819226791) (lf 102157552558725185994768402) (lf 8255283261)) (node (lf 10537312403) (lf 30239992635415) (lf 630813) (lf 3309863)) (node (lf 303139) (lf 12819292335) (lf 131407143297191) (lf 9664225296)) (node (lf 216195324652584968) (lf 57179302821896) (lf 15906513073) (lf 11275165736)))) (node (node (node (node (lf 548883) (lf 123157516910646) (lf 548883) (lf 548883)) (lf 385069) (lf 14027432133) (lf 2007219)) (node (lf 112711552966797) (lf 11879702673) (lf 52232641470487) (lf 3162371)) (node (lf 1252047976952643590) (lf 16845873339) (lf 1827031) (lf 3326271)) (node (lf 99517413531813) (lf 565315) (lf 128108608659625) (lf 123155772080156))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 14027448519) (lf 16443547829)) (node (lf 2951695242168969052172) (lf 3691405331) (lf 136904298930391) (lf 3211535)) (node (lf 14698373275) (lf 95507501207548606221221916) (lf 6913040483) (lf 3277139)) (node (lf 56628003282983) (lf 125908377247941) (lf 2056427) (lf 1335363))) (node (node (node (lf 2617434119) (lf 117661971955796) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 14027448465) (lf 1153058410315284712)) (node (lf 945853788618653843) (lf 270245118056103956) (lf 1126021967331868826) (lf 3244321)) (node (lf 12751945870) (lf 1432179870104207406) (lf 9003074083391570215076) (lf 3285391)) (node (lf 127005338427527) (lf 98531217821735768159698950) (lf 1958095) (lf 16643981347))) (node (node (node (lf 2751602697) (lf 15772418144) (lf 2751602697) (lf 2751602697)) (lf 16040583343) (lf 14698602707) (lf 1153058960071049438)) (node (lf 117108525670547) (lf 30239925518358) (lf 1576312652513886286) (lf 3244331)) (node (lf 1351843) (lf 35738356260913) (lf 9076843046387410583718) (lf 123154966773776)) (node (lf 468400752277356552) (lf 12175328519692063703106) (lf 1153052362330144944) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 876603) (lf 13758931085) (lf 2023603)) (node (lf 1215997189231337478) (lf 12953460909) (lf 47834259308566) (lf 3227907)) (node (lf 1769620) (lf 1548349) (lf 6510338081) (lf 3293509)) (node (lf 125906229469349) (lf 1614019) (lf 15638241449) (lf 15771861020))) (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 13893165199) (lf 16712130775)) (node (lf 936845489248256140) (lf 12148170899) (lf 15101272277) (lf 3293461)) (node (lf 2214830101) (lf 106115557138605) (lf 59930162520101) (lf 3162467)) (node (lf 56628540203047) (lf 954875284410613892) (lf 13429720636300764741676) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 14227955796) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 15101206673) (lf 1153058410180968664)) (node (lf 29139004465157) (lf 1098981675319574692) (lf 745501) (lf 3195173)) (node (lf 14899724430) (lf 106115691372719) (lf 495453140528414790) (lf 3187075)) (node (lf 8486285992611741450374) (lf 1035945575865442498) (lf 131407143362735) (lf 105564391079976))) (node (node (node (lf 9731907717) (lf 15772450916) (lf 9731907717) (lf 9731907717)) (lf 26941189333009) (lf 1744981) (lf 1153056760510791870)) (node (lf 14295474325) (lf 1107989974220161190) (lf 15101321435) (lf 3178801)) (node (lf 1351717) (lf 35738289143856) (lf 66527500755045) (lf 15771762704)) (node (lf 97318121824393) (lf 1695939) (lf 1153051262549885104) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 5436465223) (lf 1859795)) (node (lf 11745222791) (lf 11879653521) (lf 999917878962176198) (lf 3318163)) (node (lf 1269787) (lf 35738221977645) (lf 141302345490649) (lf 3195211)) (node (lf 125905692565637) (lf 1613893) (lf 1925227) (lf 12080021539))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 1712209) (lf 2023607)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 778331) (lf 3293463)) (node (lf 846763051944411276) (lf 864795044787683500) (lf 486445941139456036) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 5839118407) (lf 130307497500845) (lf 15301640227))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 6107603027) (lf 2056411)) (node (lf 10182836931262867980292) (lf 1098981675319459988) (lf 794653) (lf 3326245)) (node (lf 1297071879269613584) (lf 1581247) (lf 495452590436827174) (lf 92368640737296)) (node (lf 22542605918217) (lf 5436399625) (lf 16040960209) (lf 117659019165736))) (node (node (node (lf 9887797121271134814221) (lf 136354877866086) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 35737416605713) (lf 1098997070630109380) (lf 17249018049)) (node (lf 99516339626117) (lf 1107989974220161190) (lf 15101321423) (lf 3162419)) (node (lf 55528894308389) (lf 35738154827808) (lf 66527500754985) (lf 92369446043676)) (node (lf 128104984289445) (lf 1925339) (lf 811091) (lf 12080472116))))) (node (node (node (node (node (lf 548869) (lf 13087719478) (lf 548869) (lf 548869)) (lf 1044928033423917192) (lf 7315529805) (lf 2056437)) (node (lf 112710479126669) (lf 11879702697) (lf 1098997070629994644) (lf 17249018049)) (node (lf 47832446984211) (lf 12819341499) (lf 1827035) (lf 3244351)) (node (lf 88253503491431971867082756) (lf 140750441922736) (lf 8121032745) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 12885778496) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 7449862223) (lf 16712114389)) (node (lf 44532435656713) (lf 3959857203) (lf 123709622509781) (lf 3260685)) (node (lf 102814874558611) (lf 33538661785629) (lf 1153045214564909264) (lf 3178833)) (node (lf 1368103) (lf 6778560517) (lf 1941739) (lf 12886237248))) (node (node (node (lf 1543577607) (lf 1925315) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 12396644407632502292496) (lf 141303956299993)) (node (lf 10403094675) (lf 32988906012708) (lf 14967070875) (lf 3326235)) (node (lf 12819062927) (lf 35738356211759) (lf 9003074085041039229092) (lf 3211631)) (node (lf 127005875314855) (lf 56630687948871) (lf 1958119) (lf 1925155))) (node (node (node (lf 22541129293829) (lf 125359358771296) (lf 22541129293829) (lf 22541129293829)) (lf 11745419407) (lf 14430150867) (lf 1007677)) (node (lf 12147925139) (lf 34638307581975) (lf 1826911) (lf 3326247)) (node (lf 319523) (lf 1564855) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 468400752277372964) (lf 57179973926920) (lf 17248886993) (lf 15771959336)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356540198966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 368675) (lf 15906513101) (lf 2056439)) (node (lf 918828891648401540) (lf 106114751766697) (lf 52232641372183) (lf 3187075)) (node (lf 14563844233) (lf 12819325083) (lf 1827023) (lf 3350935)) (node (lf 95119098552453) (lf 581699) (lf 16712016103) (lf 125354795368476))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 14966989007) (lf 16443416757)) (node (lf 97316511015049) (lf 92484965266054652776169490) (lf 15101272279) (lf 3178773)) (node (lf 981886983818403986) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 30239321546759) (lf 117111747289221) (lf 1941613) (lf 1597603))) (node (node (node (lf 4764917767) (lf 123159530176596) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 15101206733) (lf 1153058410315284696)) (node (lf 1220629) (lf 32988905898004) (lf 794715) (lf 3293473)) (node (lf 14899429518) (lf 1432179320012849198) (lf 9003074085041038983332) (lf 3309935)) (node (lf 127005875298439) (lf 127008023109831) (lf 1958063) (lf 16644333688))) (node (node (node (lf 9740061023700435124228) (lf 136354475212896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452239) (lf 14430134419) (lf 1153058960071049406)) (node (lf 117110136283283) (lf 34088551759894) (lf 1576312102422495310) (lf 3260715)) (node (lf 1368227) (lf 35738356260897) (lf 9076870068535266164902) (lf 125353990062096)) (node (lf 97318121824421) (lf 1695949) (lf 1071986469257216176) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 15906480269) (lf 2056419)) (node (lf 9731956871) (lf 11879686289) (lf 51682885550102) (lf 3252619)) (node (lf 14496727176) (lf 35738222026805) (lf 6510223393) (lf 3342661)) (node (lf 125905424130181) (lf 1630403) (lf 136904835899561) (lf 136349911810076))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 14966972559) (lf 16712130743)) (node (lf 936845489248256136) (lf 12550856883) (lf 16711885013) (lf 3326229)) (node (lf 4093911069) (lf 106115557138589) (lf 55531981545509) (lf 3228003)) (node (lf 56628540137479) (lf 1026932878448541828) (lf 15906676941) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 15772319828) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 1008921229322190992) (lf 2056315)) (node (lf 46731190509573) (lf 1098981675319574676) (lf 794709) (lf 3227941)) (node (lf 35736342732817) (lf 12953575607) (lf 495453140528414758) (lf 3219847)) (node (lf 8486322024707295297670) (lf 963883583311200390) (lf 16040714415) (lf 11274838056))) (node (node (node (lf 11342520453) (lf 136354743648356) (lf 11342520453) (lf 11342520453)) (lf 35737416622097) (lf 5704933397) (lf 1126035162746568894)) (node (lf 12147925125) (lf 135252682399922) (lf 123710025162959) (lf 3211569)) (node (lf 29140078370853) (lf 35738289143840) (lf 7047274597) (lf 136349106503696)) (node (lf 128104984289447) (lf 1794255) (lf 1007715) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 6376005711) (lf 1859763)) (node (lf 13892706439) (lf 12953460881) (lf 1108007568621101266) (lf 3326211)) (node (lf 1270064574820999186) (lf 35738221977629) (lf 1153045214564909264) (lf 3244363)) (node (lf 125906229436549) (lf 5704884293) (lf 893035) (lf 12080930868))) (node (node (node (lf 13221666949) (lf 15436636262) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 6510223439) (lf 16577781975)) (node (lf 3422724115) (lf 1482805) (lf 745555) (lf 3326231)) (node (lf 86321998758028) (lf 864795044787617948) (lf 468429893160960036) (lf 3195245)) (node (lf 100617059377319) (lf 6912860231) (lf 1067481769849749676) (lf 15302156388))) (node (node (node (lf 891803995215036551) (lf 126458199326806) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879702695) (lf 5704933395) (lf 2056379)) (node (lf 10182981046450943836164) (lf 1499191) (lf 696397) (lf 3211559)) (node (lf 1297089471455658000) (lf 12819325111) (lf 131407277777095) (lf 98965710602256)) (node (lf 26940786663433) (lf 5436383241) (lf 16040927409) (lf 123156577386536))) (node (node (node (lf 9887797121271134789636) (lf 16643981419) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416572945) (lf 972894631594852500) (lf 2105569)) (node (lf 117108525670533) (lf 4228358203) (lf 15101321423) (lf 3227955)) (node (lf 55528088969221) (lf 106115624304816) (lf 7047274537) (lf 98966515908636)) (node (lf 128104447385737) (lf 1053962173398220994) (lf 811059) (lf 15772057652))))) (node (node (node (node (node (lf 155655) (lf 116560447045686) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 630853) (lf 2007267)) (node (lf 95118293049477) (lf 106114751783057) (lf 1761367) (lf 141303956119745)) (node (lf 47832446984199) (lf 12685107379) (lf 14967038159) (lf 3277119)) (node (lf 88255274378863047984037892) (lf 140750441906352) (lf 15638257893) (lf 116558702215196))) (node (node (node (lf 4630585349) (lf 15772155968) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 6375989263) (lf 16712114357)) (node (lf 44533509398537) (lf 3557187603) (lf 136903762043093) (lf 3293453)) (node (lf 120407060603027) (lf 4094074925) (lf 140752589619408) (lf 3211601)) (node (lf 30239724216359) (lf 55531042021381) (lf 1958123) (lf 548899))) (node (node (node (lf 2617319431) (lf 16643981379) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 15101206735) (lf 141303956283609)) (node (lf 14161191059) (lf 32988906012692) (lf 14698569883) (lf 3178785)) (node (lf 14966546575) (lf 1432179870104240182) (lf 8707908163813707907236) (lf 3244399)) (node (lf 127004935774343) (lf 56630151012359) (lf 16040911055) (lf 1335403))) (node (node (node (lf 1140924421) (lf 126458870415456) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 14698586323) (lf 892989)) (node (lf 14295408787) (lf 34088551858214) (lf 53332690034775) (lf 3162411)) (node (lf 417827) (lf 1564847) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 468396903785332744) (lf 57179973910536) (lf 17248886961) (lf 136350717116456)))) (node (node (node (node (lf 1106053) (lf 126456051843126) (lf 1106053) (lf 1106053)) (lf 483373) (lf 14027432077) (lf 2023651)) (node (lf 918828892453707908) (lf 11879686313) (lf 51682885648454) (lf 3195139)) (node (lf 1212552) (lf 16845889723) (lf 1843297) (lf 3178821)) (node (lf 125905692598437) (lf 680003) (lf 15638257833) (lf 126454307012636))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 14966972615) (lf 2040055)) (node (lf 792713258540826760) (lf 12282405043) (lf 16711885015) (lf 3227925)) (node (lf 1286173) (lf 106115557187741) (lf 15504023779) (lf 3318163)) (node (lf 56628540153895) (lf 125907840311429) (lf 7315693645) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 125358553464916) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 123709085556881) (lf 1121531563521933528)) (node (lf 29139004465171) (lf 99517816152213) (lf 745557) (lf 3326241)) (node (lf 14899724442) (lf 106115691405495) (lf 1892455) (lf 3342703)) (node (lf 6715398561535624495238) (lf 127007486173319) (lf 16040911055) (lf 98967321215016))) (node (node (node (lf 9731907719) (lf 126459138850916) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 14698569875) (lf 1153058960070918334)) (node (lf 10537312389) (lf 105015642841255) (lf 123710025195735) (lf 3309867)) (node (lf 1466531) (lf 35738356162593) (lf 9076870067985174806694) (lf 126453501706256)) (node (lf 92919941079177) (lf 1679555) (lf 1153052362329948336) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 1062963875027648652) (lf 2056403)) (node (lf 11745239183) (lf 106114751733905) (lf 122610110881991) (lf 3260675)) (node (lf 1769608) (lf 4362575931) (lf 53332622835744) (lf 3227975)) (node (lf 99517413499013) (lf 1728707) (lf 16712016041) (lf 11274616867))) (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 16040714383) (lf 2023655)) (node (lf 936845489248239752) (lf 12282388627) (lf 16711950553) (lf 3211543)) (node (lf 103914386186389) (lf 106115557073053) (lf 59930162274341) (lf 3309923)) (node (lf 88858040197222780681601030) (lf 1026937276495052932) (lf 15906676909) (lf 15033172003))) (node (node (node (lf 11208351879) (lf 136353669906516) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 1728595) (lf 1007707)) (node (lf 46732801187861) (lf 1098977826827436180) (lf 6510256157) (lf 3260709)) (node (lf 53330676293661) (lf 12953575607) (lf 468430992672604198) (lf 85771570872336)) (node (lf 1384489) (lf 1035941177349128326) (lf 16040960233) (lf 13087604776))) (node (node (node (lf 11342585993) (lf 15435915366) (lf 11342585993) (lf 11342585993)) (lf 35737416605737) (lf 5704818709) (lf 2105593)) (node (lf 14295408773) (lf 135252212596902) (lf 15101321431) (lf 3244337)) (node (lf 55528357437477) (lf 292768064666468384) (lf 57731273498665) (lf 10469269532)) (node (lf 128104447402121) (lf 1925327) (lf 1007699) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 123158187999296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 7449747535) (lf 1728691)) (node (lf 13892968591) (lf 7084346957107568115856) (lf 1108004270019068102) (lf 3350935)) (node (lf 10537361555) (lf 4362575925) (lf 123709958062288) (lf 3260747)) (node (lf 6641602578041397330052) (lf 6778626117) (lf 909419) (lf 12214255651))) (node (node (node (lf 13221798021) (lf 876611) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 53331750412305) (lf 16577781943)) (node (lf 5570207763) (lf 33538661834789) (lf 1007707) (lf 3162395)) (node (lf 103364630364308) (lf 851282596235411612) (lf 486445941139210276) (lf 3244397)) (node (lf 96218610196615) (lf 6912925767) (lf 1957999) (lf 15435874339))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 6107619411) (lf 16846119099)) (node (lf 10182981059645553156114) (lf 34638307680295) (lf 5704884253) (lf 3227943)) (node (lf 1297089473536073756) (lf 12819325111) (lf 131407277777063) (lf 100065222246416)) (node (lf 26940786647049) (lf 57179973926980) (lf 17248919785) (lf 125355600674856))) (node (node (node (lf 86321394720901) (lf 16644923512) (lf 86321394720901) (lf 86321394720901)) (lf 11215841098488869093392) (lf 1098997070630109332) (lf 2105537)) (node (lf 117110136348821) (lf 8254890043) (lf 1843423) (lf 3309875)) (node (lf 29140078338053) (lf 1153027620231151792) (lf 8121032805) (lf 100066027552796)) (node (lf 792726454291169416) (lf 1679437) (lf 679987) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe2440c3bf091d 0xb6a178c2f10c26 0xbd2168c2d10c16 0x64416842db855e) (w 0x116424842f981f6 0x8f411f813a9107 0xd441ac8224910b 0x221e209808c86a3)) (q (w 0x22262ab85fd05d5 0x1532445c3bf0929 0x2822a3c5470c0e 0x18742b3426d84da) (w 0x185c335454d8c26 0x17e4174488d8c22 0x13f427983fc911f 0x224e2ff84909123))) (q (q (w 0x11f6242860908f9 0x1272242c2a305d1 0x3a409d48958c72 0x18442504897823e) (w 0x1d2c370449b8936 0x1b8629585528943 0x123a44cc0f908fd 0x180c328489b88b2)) (q (w 0x1d5438d46538ca6 0x1f6425987dc913b 0x22863128648913f 0x892451c6810a41) (w 0x142c44a48a586ce 0x229e1b282f0912b 0xbd2454c5fb0a79 0x1272455c63b06ca)))) (q (q (q (w 0x18b444c48ad89f2 0x64c43982249133 0x892457c16b0316 0x1d5436048b1837e) (w 0x22ce35b81088d83 0x22d63be80f90f0d 0x43a45bc6b70215 0xa3411248b981e2)) (q (w 0x95c12982e69177 0x95e14c838684a7 0x193a45ec2a30591 0x1a6c35d48bf8c6a) (w 0x1aee0d282e68d37 0xfac377872f0e41 0x173411248c1842a 0x18cc32648c38b4e))) (q (q (w 0x231e31a864c918b 0x232607682b305a9 0xe12465c18b05a1 0x1a7c37848cd86b6) (w 0x182424f46f1842a 0x2346232847e919f 0xbc2469c63b05e9 0x235e1aa88d58386)) (q (w 0x14f246cc35b02a5 0x3cc3f848db8bfa 0xb5245ac8b501e2 0x1af246ec62d055e) (w 0x8d411246bd8d3e 0x1f34424801e91bf 0xd7e1af82249093 0x822470c61f0905))))) (q (q (q (q (w 0x11e2471c1930532 0x13fc0a948e588b2 0x184430f82f691cf 0x23ae31d82f691d3) (w 0x852476c5ff08f1 0x18bc32646ef8dde 0x23c627f852491df 0x49e23781270995)) (q (w 0xbda237c4ff11b1 0x5bc3d088d98c82 0xc7416348f382da 0x23de15182c691eb) (w 0xb9a47cc65f0c41 0x22743a248fb8682 0x19dc32448fd87d6 0x240618e837a91ff))) (q (q (w 0x1a4a481c1590a2d 0x3437589058ea2 0x34482871c920f 0xbc0f3490587d6) (w 0x1a3c34888b29213 0x186433a4691801a 0x243615182c49217 0xb52487c5f50a75)) (q (w 0xa8c17349118626 0x24560bd853c9227 0x32a34ec69f0d39 0x17c1f0469f8566) (w 0xd7411e8224922f 0xabc16d82d705aa 0x24660bd81e486bb 0x11e248dc2b50449)))) (q (q (q (w 0x9bc1bd491d8bf6 0x24861a78380923f 0xff2491c3a11041 0x17c42f5842b0b72) (w 0x8ec2f44925872a 0xd9433649278be2 0x17a449385bc9253 0x24b632e82249257)) (q (w 0x17c2497c31f06f5 0x140c24e49318856 0xe1419b83509267 0x160c0f34935870e) (w 0x24e6313864a926f 0x1a4e34a86930019 0x17a234ac6230a85 0xd5417a445588aa))) (q (q (w 0x24f6090814e9277 0x23e249fc3a107c5 0xe843fb48f988d6 0x250e1d0880c9283) (w 0x5b40e4891b05e9 0x251e15782d2928b 0x8524a4c1c10449 0x6644a34907920e)) (q (w 0x1bae3758214928f 0x14e24a5c5fd05cd 0x1c741f5494d8bea 0x253e19682248e3b) (w 0x254619c83310449 0x14144a9c1230995 0x8f416a49558cb6 0x256615082d892af)))))) (q (q (q (q (q (w 0x1a2e346868b0019 0x1394346c3650ce9 0x24b62d5892c92b7 0xbaa4aec5050ce9) (w 0x5ec49b495f8546 0x124c2ff82ea926f 0x258e1d8854892c3 0xbd24b2c5ff0925)) (q (w 0x20c05949678c16 0x1afe3a986be92d3 0x145a4b5c2950165 0x110c481496d8886) (w 0x11a415b86209207 0x25c608f80ca92df 0xd8433a497381d6 0x12d4312864e92eb))) (q (q (w 0x25e6257864e92ef 0xb1a4bdc4af0ca5 0x12724bec32901ae 0x9f41bd497f88ca) (w 0x260e02f810e9303 0x13b41f5889d0e59 0x2276184833a89db 0x2824bac65d12e9)) (q (w 0x242c455498584ca 0x193a4c4c365130f 0xccc4a7498b8c4e 0xfb4215892a929f) (w 0x188c25783d507ee 0xe54318864b0ca2 0x19dc2b1856100b6 0x194625a88a08ac7)))) (q (q (q (w 0x19aa450c4b70ca5 0x10442a2498d89fe 0xe6c23e498f8a92 0x264e215851e9323) (w 0x265616485fd0a75 0x10362f8840d0bd5 0x265e31284a70c9d 0x266624985fb0aa5)) (q (w 0x23124cdc5910c95 0xa241c248c58956 0x267e04b80b4933b 0x8924d0c0830285) (w 0x8dc1c049a38ba2 0x22a423c49a5870a 0x8d416848a98742 0x157c2f949a7870e))) (q (q (w 0xcdc11249a98bde 0x13fc337432f865e 0x26b61cd854a9357 0x11e24d7c293070d) (w 0x1a0c32649239246 0x26ce02d82f69363 0x155a4dac23f0285 0x163432949b78bf6)) (q (w 0x26ee29785669373 0x45a4dec26303a5 0x26cc4de49bf80a6 0x26f624f82f705ea) (w 0xcba4e0c6830ca5 0x270e1c2838706a6 0xa24112832f1241 0x1562490c9c30526))))) (q (q (q (q (w 0xccc4d749c58b7e 0x1fbc3fe8890935f 0xe1c14983509123 0x111c29249c78702) (w 0x26f647989bc9393 0x272e22384f50a49 0x15ba4e6c44d0a4d 0x157c17949cf8772)) (q (w 0xbda2afc3570cda 0x44a2b0c49f0ac2 0x11fa4e8c1170066 0x188c32749d381ee) (w 0x26e634189b893ab 0x26e24ebc0f105a1 0x9741c249b9896e 0x276e4db849293b3))) (q (q (w 0xc424eec34f0449 0xd5c17943118242 0xe6c29e49df8c76 0xcc01a82d093c3) (w 0x278e090813e8067 0x237a4f2c3bf0925 0x13843ca48df84be 0x27a604d815293cf)) (q (w 0x26724f5c0f90901 0x187416949ed86a2 0x171433549ef8c0e 0x181c30e82d693e3) (w 0x18b423289ea93e7 0xe14130866c93eb 0x105404749f786a2 0x1a7634e800c93f3)))) (q (q (q (w 0x152a4fdc6370acd 0x1ac1f3423b8476 0xd4c4ec82f293fb 0x27fe1df855893b3) (w 0x2d2500c09702a5 0xd8c1af4a03812a 0x18ac0ce82d686bf 0x99e13382f2940b)) (q (w 0xabc16d826305ed 0x28262958554940f 0xb5a505c63f05b5 0xc2c310495792ae) (w 0x283e1af82da941b 0x50a508c453016d 0x14ac2ab4a138072 0xd7250bc3bf142b))) (q (q (w 0x18ec507435d940e 0xd5c31d82da941f 0x286e1df83e29433 0x231a50ec92d0cd9) (w 0x28863138a1f8d0e 0x2672479c2dd11e5 0x984496499d86a6 0x288e30c866c84c3)) (q (w 0xbc2512c52f0ac9 0xc8c3bf4a2786aa 0x19bc2e6892c9453 0xabc4554a2b8ce6) (w 0x25d44528a2a945b 0x152a517c6370b8a 0xd843374a318c2a 0x19ca519c92d044a))))))) (q (q (q (q (q (q (w 0x682338c6710c1a 0x9b2339c039047e 0xec443426d886e 0x261602b8984910f) (w 0x742339c16b0ce5 0x5bc15d41d182da 0xf4e1ca83d28577 0xf521ebc39507ad)) (q (w 0xe5c23843d5872a 0xece1c983b288e3 0xeda1dac3930769 0x5b40e743b78726) (w 0x7560b681d4839f 0x16f20e9c16d03a5 0x5ac0d045bd8b4a 0x67e0b5819e8343))) (q (q (w 0x24e20d1c16b0345 0x18cc4cb4a358c6a 0x27d625489f4932f 0x16ca46fc16b11bd) (w 0x5940db45b38b3a 0x6ee0b281ba836f 0xab20dcc1650371 0xe3c23142ad82ce)) (q (w 0xea61c583a888c7 0x6121e5c38d0795 0x167c2e1418582c6 0x17062cf85c08b87) (w 0x61a296c5a10a59 0x58c0c4418782c6 0x28de31a82f48313 0x259a4b1c62912c5)))) (q (q (q (w 0x18b44f549678c6a 0x28e62ba8a1693d7 0x24924a2c63f1289 0x18f42b049258436) (w 0x157e31d855e8ac3 0x324dec2dd1379 0x1a3c00646998d32 0x3634b800c8d1f)) (q (w 0x85234bc6e70429 0x1bb410a46e78dd2 0x1ba637e82ac842b 0xab2376c6ff0559) (w 0x1c641f542ad8df6 0x1bf638d83ea8df7 0xfaa37fc71f07d5 0x1c8c1f547198e42))) (q (q (w 0x118e395846287d7 0x14b238dc7350a59 0x1cdc296471f8e72 0x14b6399852c8e43) (w 0xab234bc7530d2d 0x1d4c37d42ad8ea6 0x14b63a9852c8df7 0x1cf2369c7550da5)) (q (w 0x1d5434747238eaa 0x1b9e3aa86e68d1f 0x1aba37ec7550df9 0x1d4436a46af8ea2) (w 0x1b7e3a886de8dab 0x1c5a388c7510e21 0x1d4437447178ea2 0x1c6e3a8871a8dd3))))) (q (q (q (q (w 0x1d2236bc74b0dad 0x1d2c352472b8e96 0x1be63a586f88d4b 0x852006c74b0019) (w 0x1d2c37f42158e96 0x1a8e39786a28dff 0x1aca353c72f0d4d 0x1cbc36646b38e5e)) (q (w 0x1c4e39787128d9b 0x1a62394c72f0e51 0x1cbc38c46998e5e 0x1c2e386870a8e33) (w 0x1b1236dc70d0db5 0x1c3437246c58e1a 0x1ad638686b48dcb 0x1b3a354c70d0d51))) (q (q (w 0x211400f46cf8e1a 0xfce1f9801e8e1b 0x7a1cbc397003d 0x1ea400f43938726) (w 0x1cce421801e8e5f 0x7a1c4c389003d 0xe6400f4395872a 0xfbe1f7801e8733)) (q (w 0x7a1fcc3f9003d 0x20e400f47358fae 0x1ce6416801e8e6f 0x7a39ec819003d) (w 0x201400f47499062 0x1d4641e801e8e97 0x7a3a9c835003d 0x1d9400f47558fde)))) (q (q (q (w 0x7e3c2801e8ecb 0xff200ec01d07f9 0x4c1fe47858f5a 0x6600c83fc8027) (w 0x1c321fec7c90f09 0x584397470d8f92 0x1cce3e387328e5f 0xe621c4c7ab0711)) (q (w 0x5a438f439982e2 0x1c860b487208e3f 0x1c6a296c1690a59 0x1e6439a471b82d2) (w 0x1cde3de87368e6b 0x1cf239cc7b10e71 0x1ed43a4473d8f4a 0x1d2e3d0874a8e93))) (q (q (w 0x1d4a3a8c7c10ea1 0x1e743aa47538f72 0x1d663ac87648eab 0xbc200fc779003d) (w 0x19044de4765928a 0x1e960bd89948f0b 0x1ea60bd88db0589 0x1eb615382a5120d)) (q (w 0x1f5e16682c702f2 0xb5c4ab80350341 0x6400e88488fdf 0x15aa402c87f0026) (w 0x20b60e288198c7e 0x151415885b70679 0x18ac4f982d105ae 0x17a2418c5930326)))))) (q (q (q (q (q (w 0xb5241ac5b5089a 0x186432e8957067a 0x64c15982d69073 0x210e1af88d2907b) (w 0x1a4a422c3bf0ff1 0x124424a84610782 0x20e63028838928b 0x265618f83230ef9)) (q (w 0xe4a4dec4fb1391 0x272623e889908d2 0x28ee2e281c50acd 0x28f631d85930a5e) (w 0x2772130c23704c1 0xe1c1c082870522 0x28fe1cd848293bb 0x19ce16886730285))) (q (q (w 0x116e22e845b1209 0x1932476c8ed058d 0x24163198625094e 0x29060d581b1120d) (w 0x892521c1a503c9 0xdf2148c291050e 0x6bc2aa4a458682 0x29260748738948f)) (q (w 0x2822060c0c10239 0xac41884a4b835e 0x5940b181e4949b 0x294623680ca949f) (w 0x3a408f8a538566 0x295e15582e894ab 0xd2a52cc0cd08f1 0xba21a3c3470422)))) (q (q (q (w 0x2540a9434b8bfe 0x29760d7855694b7 0x4c00c801d0e79 0x29860d682ea94bf) (w 0x2ba531c35b0705 0x3342414a658106 0x16742d1866894cf 0xd2410a870694d3)) (q (w 0xec1da4a6b85fa 0x3fc0a184830826 0xaa43004a6d8c5a 0x29c631c867494df) (w 0x79a539c67f14c5 0x1a5c3794a7582e6 0xb429f46f38502 0x1c9637d872494ef))) (q (q (w 0x14ea4acc17312b1 0x1ba43754a798b42 0xccc51546e98602 0xdfe33f835706fe) (w 0xbb253dc5fd0aad 0xb9a53ec24d0496 0x58c0f34a7f849a 0x14cc3004a8182ca)) (q (w 0x2a0e02685568a67 0x2a16127824b1411 0x154a543c52b0a75 0x2a0a544c421084a) (w 0x17142f84a838096 0x2a3629585389517 0x14fa53bc17d14ed 0x19c2547c4070812))))) (q (q (q (q (w 0x14ac5414a918b8a 0x29e62ce8a789527 0x2a562d8822b0cd1 0x19a2299c6610a65) (w 0x10f41f2494d929a 0x2a6601f8392952f 0xf9a54dc6670a7d 0x243c54a4a9d8886)) (q (w 0x11d43004a958b62 0x2a8601581e6953f 0x4c00e80190e6d 0x2a962e286749547) (w 0x2a9e23280ff0905 0x297a54cc16b1531 0x168429c4a5f904e 0x112c0594aa98b3a))) (q (q (w 0x4741814aab8132 0x28ac1498382823b 0x16ca556c67f06b6 0x17ca557c7190e82) (w 0x17142b34ab18b5a 0x9c413b86ee9567 0x17240e48566956b 0xdfc1498a2a956f)) (q (w 0xdfe33f863b06ae 0x7400980190e91 0xd341ba4ab990c2 0x2af6383834c9577) (w 0xdd255fc34506f1 0x19d2560c3170686 0xd6c3384ac38c2a 0xa241a88a1c958b)))) (q (q (q (w 0xf8a50ec67f0526 0x14ac29e4ac7874a 0x292c21185569593 0x2b2e0d7852b0aee) (w 0x7a2566c39b07c5 0x18542b24acf8352 0xd9c5154ad18cd6 0x2b5621e851695a7)) (q (w 0x11fa56bc2a905cd 0x19d256cc465094e 0xa241124adb8862 0x16ac33542938526) (w 0x5bc0b582d295bb 0x2b762d38adc95bf 0x7a570c61905ad 0xb42571c0ff0202))) (q (q (w 0xcd456f4ae5866a 0xa2c05947798ef2 0x2b8e0768ae295bf 0x2b9e0b981af03c9) (w 0x24aa574c46d072d 0x2140a1492b8b96 0x2bb62e6866c95d7 0x2ca276c4cd09d9)) (q (w 0xb52577c28b012e 0x23fa578c0ff12a2 0xc841bd48ff8c5e 0x2a16542837895e7) (w 0x16be1cf85af0a71 0xed257ac50b0ce9 0x14ac5444af78822 0x2bee1de83de95f3)))))))) (q (q (q (q (q (q (q (w 0xb9a57eca890a2d 0x2c061a28aff8366 0x154a581c1b505d5 0x2bf4582c41f0836) (w 0x2c1e3a285c295fb 0xf7a584c0ff05a1 0xdea585c38d0716 0x6d42ab4b0d84f6)) (q (w 0x8c40c243c7878e 0x28ee2c78a3a830b 0x18bc2b285630acd 0x2c3e18f86688ac7) (w 0x15762ae843107ad 0x2c4631984af0c99 0xb52589c73b0b65 0x19e44774b1581e2))) (q (q (w 0xd4419989a6962f 0x11c431049a78d02 0x2c6e272848e9633 0x18d44d8c4b71361) (w 0x18dc2e28a1c963b 0x2c8602a83d6963f 0x151a456c4ad1159 0x188c58b4b238b6a)) (q (w 0x19ec4774b25896e 0x2c9e039811891df 0x127a594c6770ca5 0x27dc1974b2b91d2) (w 0x10bc1eb49f7866e 0x18cc236849f093a 0x2cbe0378116965b 0x2cc64d783510701)))) (q (q (q (w 0x25da599c5790fc1 0x19fc4664b358b22 0x2ce633f8380966f 0x19d259dc67f0ce1) (w 0x255c0d04b3d84da 0x2d0604180b6967f 0xb5259ec6191679 0x26dc4404b438c5a)) (q (w 0x16dc0cc8544968b 0x2d262978544968f 0x43a4cdc6771335 0x2d360778b4b80e6) (w 0x1a562c4852f0d29 0x127a133c26b04cd 0x69451c426b88ca 0x174451189de969f))) (q (q (w 0x6941784a238392 0x18bc311899a96a3 0x19bc133892c9337 0x14f2133c35f0ce2) (w 0x14ac2ba8b538742 0x2d5e33d866e96ab 0xb9a5acc339128d 0x274a5adc16502ce)) (q (w 0x6bc17549d38c4a 0x2d7e091878296bb 0x14725b0c43b07c1 0x3141c4451d8d06) (w 0x20ec52e87d496c7 0xe342b8858d0b2e 0x200c3258b658722 0x2da626a882a96cf))))) (q (q (q (q (w 0x2d8a5b3cb670c4a 0x12d4312847f13a6 0x148441949d3898e 0x20ca5b3c4c516ce) (w 0x2d9c3418b6b89aa 0x2daa5b3c9d31056 0x274c4158b6d896e 0x19c24e9c62f16ce)) (q (w 0x3dc5b14b678b9a 0x20ec2b9855296c7 0xe3433585bf0b8a 0x20da5b7c8370722) (w 0x15fc02f87d511c6 0xf7c1f085710b0a 0x2262471c38b071a 0x2d8c23f48998966))) (q (q (w 0x114c29144c7898e 0x20ac4be8b5e96e3 0x13142648b6f0c52 0x19f440182a30c06) (w 0x2d7a264c9d3108e 0x1fb4316882b09c2 0x12cc26344c98992 0x274e270882a898f)) (q (w 0x13240918783098e 0x48c26d8782898f 0x2a92263c4c71066 0x156c41d84c98c6e) (w 0xe441f4838d0b86 0x1d8a552c6f10e9e 0x89c13d8225012e 0xdec55288410f56)))) (q (q (q (w 0x4840a985130cca 0x180432a84db0f06 0x123c17082e509ca 0x1e9c1c7838d0926) (w 0xd141a08391107e 0x27c0a9483f8686 0x8940098367154b 0xe240a180870112)) (q (w 0xdd4090811f0626 0x135c28984e50f06 0x20ac47280cd1136 0xe2c42087ab071a) (w 0x160429e4089907e 0x2dbe0c982d096bf 0xdd24f8c63713e1 0x2dd618f8b738a26))) (q (q (w 0x1d8c08f8b4b0711 0x2d8c0ab81590f06 0x26422880129697 0x1cc03f80af016e) (w 0x9bc420827d0ec6 0x2ddc17c87d496ef 0xc8c3c1811f0712 0x2d2c1bc83750626)) (q (w 0x2242478b750fda 0x131c1c7838d107e 0x29ba044c8171006 0x12a444a42f985fe) (w 0x135441582ff88ca 0x2da25a5c82f107f 0x2d2c4194b778952 0xe3c15186009697)))))) (q (q (q (q (q (w 0x2245a54b798722 0x180c45640899066 0x12b42328b6308fe 0x264e27a89929697) (w 0x44428f805f16c1 0x12b41c5838d09f2 0x20ac1c5838f14b2 0x245c0884b4b9696)) (q (w 0xe2c1c688e5019a 0x11f401b8110922f 0x10ec48b882b16c6 0x16143ea451f8a3e) (w 0x1d45b0c3e3122f 0x2dee1c5838d00be 0x20ac47280cd021e 0x123c272851f0966))) (q (q (w 0x20bc1c5838f071a 0x44a28fc0891696 0x1e0c4e98b4b8966 0x147c1c480c5023e) (w 0x13ec33840898112 0x4c1c440c58b96 0x274e223851f803a 0x20f25bec67d11e1)) (q (w 0x1dc5b04b7f8c56 0x110c3b1810f00be 0x238e1c5838d11c6 0xe2c1c6858507c5) (w 0x2e0631e849e96c3 0xe441c5817b16bd 0x17142a9883a96bf 0xd6c33f86710b7e)))) (q (q (q (w 0x20bc2c2848f09ca 0xe441c7838d0952 0x2e16066810e9707 0xe3c1c5882b08f2) (w 0xe342c283e300be 0x23325c1cb830716 0x2e2633f8b878532 0x44a5c1cb830faa)) (q (w 0x17c08c4b8b96c6 0x2e2a5c7c3e3171b 0xe3452e4b8b9706 0x13dc4514b918722) (w 0x2245c181129147 0xe3c5c5882b14b2 0x274a044c0890716 0x2da441949d3889a))) (q (q (w 0x2e4e50a883a9717 0x19c25cac4ff0ce1 0x18025cbc5cb0a1a 0xe2c48a4b998caa) (w 0x10bc24f4b9b8722 0x12dc0894b9d893a 0x2e86253849c973f 0x1d8a5d1c077021d)) (q (w 0x46402f8073153a 0x12d41c589770ae2 0x11fc30880c9072e 0x20cc3d58b63096a) (w 0x32604488470c4a 0x2e2a54ec57d1721 0x9f41bc40c98192 0x2e2e2df855296c7))))) (q (q (q (q (w 0x23c44e9c84113a5 0x20ba33cc679096e 0x139427c88f1891e 0x194a5d2c38f071a) (w 0x19e25d3c4b70d0e 0x3240448847098e 0x2e6c2cb87d48113 0x164432440c9906e)) (q (w 0x19e65b28802898f 0x2d9631984651741 0x1522324c6830c91 0x12dc4194b9b8766) (w 0x181c2e285629743 0x19dc318858d0c96 0x10b422680189753 0x21042908527098a))) (q (q (w 0x2245d088330d06 0x1d8c14d8a02898b 0x280e038843b0886 0x15d43258623106d) (w 0x18bc50183df0ae2 0x2a743ea838b071a 0x2ea441d88030112 0x2292262c677098a)) (q (w 0x54c05a8239061a 0x17c3b180950162 0x2c2c1f1843b0886 0xe2c42087ab071a) (w 0x17140e389ba914b 0x1f5441d88370c6e 0x15c42c285790afe 0xe3424784e5114a)))) (q (q (q (w 0x296408848a5871e 0x44a501c38b071e 0xca41634ba181f2 0x20fc452882e9757) (w 0x20fe26288470112 0x23da452c50b105d 0x3e407987ed132a 0x44450180cd1056)) (q (w 0x280e5b087d4932b 0x26545b0c05f00e2 0xe2c5c288e4932b 0x12b441784b31056) (w 0x2242628847132a 0x2d8441f88331006 0x20fe26288470112 0xb1c07983290f05))) (q (q (w 0x2e0c08b4bad8546 0xa8c5d54b6196c2 0x20fc5b08816975f 0x22604484c5108e) (w 0x260a262c4ff0a45 0x20fe23c83e3019a 0xe2c1c78b61871a 0x12cc5d9c82b1763)) (q (w 0x2ede0c982d6976b 0x3d401d813d1061 0x15242a284110766 0x28ba418c62b0326) (w 0x1e0c09f813d0486 0x21043d58ba512fa 0x19f42bc883b0112 0xa8c259882b176a))))))) (q (q (q (q (q (q (w 0x3344724ba59006 0x12cc415838b174a 0x1fb25d2c4ad105e 0x12cc0448ba51062) (w 0x16143ea85711706 0x20dc2bc883b0a5e 0x274a418cbb50afe 0x111c27989d38032)) (q (w 0x21042938521089a 0xecc07689c89707 0x150c4ca819d1532 0x2df422685e10a8a) (w 0x2e0c34488170f56 0x178641888030c56 0x2e0e5be843b1615 0x14bc41d88310af2))) (q (q (w 0x2a743ea45e18bc2 0x2e962c385931076 0x294a2f0c8030bc2 0x11a423f4a5381ca) (w 0x20dc2bf8b82976b 0x147a2f0c8310bc2 0x5541bd451f8032 0x111c42089d29707)) (q (w 0x229624788a493a7 0x17ba28fc8410a3d 0x14bc2a44bb984be 0xe2c1c683e29777) (w 0xe2c1c78a58977b 0x11345be4a599056 0x2345bd8118977f 0x2df409f824308a6)))) (q (q (q (w 0x35c3c1813d177e 0x2241c5838f08f2 0x178452c882b0fda 0x13bc47847839062) (w 0x2de432a84cb09ca 0x119c044838f071a 0x1fb45df8b7d13a6 0x1e0c40188310bc2)) (q (w 0x13c432d84ca8bc3 0x147e279851e8f07 0x194a418c2a312f9 0x1a0c29348f18b2e) (w 0x127252cc5e1108e 0x15c43244b7b88d6 0x2efe07383888c93 0x178442386491615))) (q (q (w 0x20ea324ca590876 0x211c4018631153a 0x18242654a9d8bc2 0x274c54e86490c0a) (w 0x147a324ca590112 0x147e52c8649085a 0x211c28f88f10fa9 0x178442386830bc2)) (q (w 0x211c25b8a59089a 0xc7c162451f8bc2 0x192607881128bc3 0x2b624e9c0f7177d) (w 0x2ca252cc62501e6 0x12d45b446798cf2 0x19e633c851f1066 0x114454ec085016d))))) (q (q (q (q (w 0x2dae28f8b6a977f 0x16625e0c0cd11ed 0x2dd440b4bc383ae 0x147c419834106b6) (w 0x2dd4172855a978b 0x16fc2e288171076 0xe3433786750cfe 0x200c28f88330722)) (q (w 0x2f140a74b7589ca 0x265440b4bc589ca 0x200c1d8838911c6 0x19e4423851f1066) (w 0x22452984a901f2 0x14408748e393ea 0x1c403a8388932b 0x18ac104883d178f))) (q (q (w 0x15fc4234bc98326 0x22c41c44bcb8cf2 0x2f1c4b182b1040a 0x20f44f982d7046e) (w 0x20dc0c98b6f1792 0x20ac07c862d1796 0x20cc42087ab09aa 0x211c48b85710a3e)) (q (w 0x73c2b348b18cf2 0x18dc2e28097132a 0x20bc24784e5029a 0x2e4441d88e30a5e) (w 0x3e4044838f0faa 0xf7c2218763174a 0x20cc1c6838b1006 0xa6c5e448e38a3e)))) (q (q (q (w 0xf7c221876311c6 0xe2c1c680f9174a 0x1d8e28f88331006 0x5cc29982a105ad) (w 0xe2c1c7853d0a72 0x20dc31680f90722 0x22c45b5882b0ec6 0x20ac0668bac8ec7)) (q (w 0x200c3b187ed09aa 0x2ef2458c51f1066 0x123a458c8b1171a 0x22c4254882f178a) (w 0x20ac044838f071a 0x20cc3b187ed09aa 0x229433a40898a3e 0x244c175834116ea))) (q (q (w 0x18dc2e28567034a 0x20ec41b86550a5e 0xe342bc857f16f2 0x1d8c3f682a3071e) (w 0x15c433c88471006 0x12a446840898112 0x11ac499451f81f2 0xbc415a88de8cf3)) (q (w 0x714102820705ee 0x15e42c2883b0faa 0xbda3b1c0891082 0x7145e38803856e) (w 0x15e42c2883b0faa 0x2f1c50148a58112 0x33423c882b01ce 0x17c1c5838f0226)))))) (q (q (q (q (q (w 0x18fc41d48b1822e 0x211c31a89d491a3 0x45a458c0891162 0x15c446fcbbd00be) (w 0xd041b948b19162 0x245e0ac837a91c7 0x21043d5835f0ec9 0x16dc2a347658112)) (q (w 0xd7c2db85429267 0x171433586710c0a 0x18fc42087ab0cfa 0x123c272852f0112) (w 0x20bc2c3838f071a 0x26564588833095a 0x25d42db81c90449 0x18a42e285430ace))) (q (q (w 0x18fc42087ab0972 0x161c321852f0112 0x121c4ca850f1162 0x2ddc4584a0389ca) (w 0x20bc501848e96d7 0x26541c7838d16d6 0x1d941208548932b 0x211c31185890d2a)) (q (w 0x1d8a2c4c52f132a 0x1a8c3714695914a 0x77405381b700da 0x22416e8009000a) (w 0x1d8e2bc8bb0800b 0x154c3b2c2550b85 0x42435c872b0aae 0xe3c1f4838d0926)))) (q (q (q (w 0xb741c8800b0012 0x12a441785790112 0x1a32004c7631056 0x17642a1400b8c76) (w 0x182c30e866f0cea 0x18ec1b288ab0c32 0xe3c1c6848f09ca 0x2445843e98112)) (q (w 0xfa22c4c5891076 0x211c257882f0b22 0x2e4a1f4c8b10b12 0x26222c4c1a5038a) (w 0x22431f84e50b8a 0xe34395c83b091e 0x6944534763871e 0x2241c68a15114b))) (q (q (w 0x19323b1c7630ae6 0x155a458c625096a 0x2241c8838d114a 0x25dc5b449898aea) (w 0x18d44c4883b0b1a 0x20dc0448763108e 0x12a4089498987d2 0x45a4cac989105e)) (q (w 0x127c4ca89d300aa 0x22432084a908ca 0x26265b48989105e 0x2244c48b1d1065) (w 0x3262b880c8932b 0x265431387ed07d2 0x262441984b71382 0xfa42bf8836932b))))) (q (q (q (q (w 0x280e46f8995108e 0x12cc415857f16c1 0x2624419838b071e 0xfa441b8995108e) (w 0x71417b43e99406 0x3e431682d69313 0xdc01e8114932b 0x14c02a8b2a806f)) (q (w 0x3244bb4a038c82 0x2245af88470c6a 0x165c4bb40c98a62 0x238c1784b1d8c6a) (w 0x2c2c0d28255000a 0x20ec5de85530aae 0xe441c685710b1e 0xe342c440058112))) (q (q (w 0x9bc1b945898112 0x162417882010682 0xe441c5853d02e6 0x211c002857f0112) (w 0x22406487d5163a 0x3263b1882e800b 0xd7458e8641108e 0x26544ab803f0342)) (q (w 0x1fb415780f90c5a 0x21043d58817000a 0x1629883e90112 0x44c04488d713a5) (w 0x211c3b1882f0952 0x25fa1c5c089163a 0x1a1445845898c82 0x160446f47638c6a)))) (q (q (q (w 0x1f540448763108e 0x32246bc0050716 0x211c46b80c98952 0x1604480050ec6) (w 0x44c07c8b5f0fd9 0x326064838b0faa 0xc8c3f688b511b9 0xc4c2398089063e)) (q (w 0x1d8c06488468717 0x224002838b102e 0x32631a8b34800b 0x20ec1c5c00911bd) (w 0x32442385710b0e 0x205e00288370112 0x12a441780090e55 0x324423838f071a))) (q (q (w 0x237c0448005106e 0x22406488470d2a 0x2640b8005106e 0x18fc41d85790715) (w 0x20dc06488470012 0x1a52002c089000a 0x2242b8857911a2 0xedc2c889d48013)) (q (w 0x18d400283e9006e 0x144158b6d0112 0x240028bb2806f 0xb5a002c037108e) (w 0xb5a004c2af0c56 0xde315819301ca 0x6ea064c4f70cd5 0x8fc0cf438b8dbe))))))))) (q (q (q (q (q (q (q (q (w 0x156e0d2855a87d3 0x1b8a34ac5790aa5 0x1512394c4450e52 0x64c004472b8b6e) (w 0x16fc48588ea902f 0x20de2ab8553034a 0x24aa41dc31f06e9 0x234633e83ed088e)) (q (w 0x1ce246bc89305d5 0x215400c8013003a 0x237e1b08a4c91bb 0xa2c112892d12a2) (w 0x3d439c490b852a 0xf44574492b81ca 0x25fe31e849b093a 0x274e07180ef0e71))) (q (q (w 0xbac1a180bb120d 0xb4a4eac2e71602 0x22ea526c1930562 0x18fc17948bb8506) (w 0x2c2e31b856495d3 0x159c2b4863d07a9 0x102425d83ea963b 0x15b631b856c9657)) (q (w 0x9540db4b358b8a 0x1a725afc5530aae 0x1a7a5b0c0d101b2 0x4b2076c46901da) (w 0xc141124b69861a 0xac34e8b2a96d7 0x2db616282c70cd2 0x5323d6c7ad058d)))) (q (q (q (w 0x12e40894b6996d2 0xa9c017869096eb 0x11dc16382cd0546 0x2dde256849a8d23) (w 0x1b540838a61030d 0x2de637786eb0d32 0xcbc4fb861913b1 0x18ec1ab86810702)) (q (w 0xbac027849293b3 0x59c2f049f7820e 0x78c3cb4b8d82c6 0x2e465c6879a83c7) (w 0x1cba5c9c4590c01 0x20f60388075107a 0x28125d2c3b90929 0xefc2ab4a0581ea))) (q (q (w 0x2c5a5d6c16902ca 0x189c4d84b17896e 0x12d44f549b18c6a 0x15862b0878493d7) (w 0x19b23c2c3a10f5d 0x13dc5bb4bb18cfe 0x5a40b18b5296ef 0x39407a872e9767)) (q (w 0x26ee0e489ba977b 0x1efa5e2c4530169 0x280c08b4bc7975a 0x2f2630f82d69407) (w 0x45c0388bbd0225 0x2f362bd8bac9797 0x19c25e7c6271621 0x192a5e8c5bf09ca))))) (q (q (q (q (w 0x10441d94bd38cee 0x2f5e30b84a297ab 0x19dc5e74bd98cea 0x5a40b38b9297b7) (w 0x1ecc2c68bc69727 0x2f4a5e3c57117b6 0x2f1c3138bd38c5e 0x2f6e26a87ae978f)) (q (w 0x47c34f4bdd81f2 0x1cbc3bb87af08d2 0x1d403884db09aa 0x2e6433a4bdf821e) (w 0x5a40b384e50916 0x2e662d986688917 0x123c29e87410bee 0xf6c1ee84cd0e32))) (q (q (w 0x122c28b843d0882 0x1efc1b7836b0b8a 0x16145e68a81149e 0x58c5ee8bdf0f2e) (w 0x1f0c3d3820d02d2 0x2d6c1a0816705d6 0x1e7c5e387cb02ca 0x2f343df420d945a)) (q (w 0x2f1c3e5820d0c6e 0x8345ef8796841b 0x13843bb420d97ba 0x3e407887af07b7) (w 0x1d4038872e87bb 0x18dc337448b821e 0x19545e6867d0f7e 0x13fc5ad83411726)))) (q (q (q (w 0x28b43cf8bc70f96 0xf6a3d3c20d0f6e 0x1e9c3cb848b023e 0x2d6c1a084ff029e) (w 0x8343db8a2d0f3e 0x12cc5e543db87ba 0x8343db83db0f5e 0x19f454887be87b7)) (q (w 0x2d6c1a08bcd09fe 0x2f1c3e583db0f2e 0x8343db8a2d0f3e 0x83427b87b2841b) (w 0x2f1c2bc87ca87b7 0x142c5ec448b8f7e 0xd042df83b90c72 0x122c5ad85550aae))) (q (q (w 0x1e7c0b481650f7e 0x122e10687b3145a 0x1ecc3db82ff17b5 0x27444bf47a7841a) (w 0x1ecc256848b02c2 0x8363d383db041a 0xf6e1ee89831501 0xf765e387cb0b0a)) (q (w 0x20f2245c62d0a3d 0x2934112451f977a 0x15140e085b7129e 0x18ac29781930402) (w 0x16143dd87970532 0x1f140b085710afe 0x8343d18bc70f96 0x1ede33f83848f4f)))))) (q (q (q (q (q (w 0x1e7c14c8b5b0682 0x1f0e10687a3145a 0x1f0c3cb87a707b5 0x15a42158b1c87b7) (w 0x18ac1968a4c8ad3 0x18ac038851e8f4f 0x1e9c45d85930412 0x1e8c3e281610326)) (q (w 0xf743cb420d841a 0x27b44a7420d841a 0x1e121eecb31135e 0x58c29e839b13ea) (w 0x8343dd857302d2 0x2f1c3e583db0f7e 0x1e1647e85c28a3f 0x155c28f83bf0f65))) (q (q (w 0x1efc10687bb0ae6 0x5945e387cb07b6 0xca43bb416982d2 0x59c06680f30596) (w 0x8360b4879b02c6 0xb2e2b3843107a9 0x1cba1edc071021d 0x43c17b8075056e)) (q (w 0x10c631f81c507b6 0x78a28fc5791759 0xd041be826f0532 0x594087805f16b6) (w 0x79a0f1c7a302c6 0x10c402f87970b0a 0x1efc0b18165021e 0x1d8c3e541658a3e)))) (q (q (q (w 0xc4c0f1879f02ca 0x8345c682c50f46 0x5a43cd87af02c6 0x5a45c8416582ce) (w 0x1d40c6820883c7 0x2e4c33282c4841b 0x5a43cd816302ce 0xad4179416582ca)) (q (w 0x147e1aa8b388863 0xa641be472f8626 0x1e9e06689908ec7 0x22523dfc63f1375) (w 0x160c5d947c3895e 0x25ea3ddc5910f76 0x1a140b287b30b2e 0x1eca41ec1e30f46))) (q (q (w 0x1e8c342816512f6 0x20f43cb87bb03c6 0x1eec48287ae8f77 0x1ecc0f187a30d0a) (w 0xfc1d9416582ca 0xdac1c187a2807f 0x1ebe1a0831304de 0x1e8a292c4530a49)) (q (w 0x24823d9c1e304ae 0x78c3d187c502c2 0x1ebc2c28a4e82c3 0x1e5c0b0879f16b6) (w 0xc4c19487770f66 0x1f2c0b18167058a 0x5860b4879b02ca 0xf9a0b1c313070d))))) (q (q (q (q (w 0x19fc3d1416580be 0x1c820b0c16103c6 0xe4438d41678722 0x78e1c8871e82d3) (w 0x2b621c8c3910a59 0x3e4495452d8c4a 0x1c7e33e89bc8e37 0x2852390c62d154d)) (q (w 0x15cc50447778ae6 0x1e6e2b98a928f2f 0x2d623cfc6371475 0x18bc5ab47a38c56) (w 0x9ae320826a8f5f 0x2a1a3d9c59d1655 0x5459647bb8ae6 0x1f2e1fb88d08f8b))) (q (q (w 0x2bc241ec0f91391 0x19fc1ee48958c5a 0x234631f8a2287bb 0x2a5247ec5771495) (w 0x1904251492b8452 0x99e31d826692f7 0x234201bc2b3006d 0x5ec45e48d186c6)) (q (w 0x24562958914935f 0x241a4ddc5851665 0x93417e80bb1506 0xbac0f282c9058a) (w 0x5840d782a31226 0x79411582c485fb 0x8ae0d782a305fa 0xa8c11580230591)))) (q (q (q (w 0x15dc0f382dd0112 0x167c0bd852b035e 0x60c164422b91fa 0x241e33e8b7085fb) (w 0x15524e4c1af1471 0x93c126894b9296 0x1fbc038839693db 0x1fbe0b5861f006a)) (q (w 0x14ac504c3bf0aa5 0xf7c22b8a3e942b 0x21cc5514a23891e 0x13dc25685249477) (w 0x292e02381b6947f 0x293637e872d09d5 0x293e31c846b0945 0x2a0608282ab05d5))) (q (q (w 0x58434586ad01b5 0x226c20e83e4950f 0x8a40c44a938776 0x9e613c8444952b) (w 0x44a551c6d10311 0x2cfc4ca4aa781ca 0x46256cc0f90c5a 0x28e43c74af18966)) (q (w 0x3e403a810e9657 0x2cc61c98482965b 0x2cc2599c29903fd 0x5bc30f8b3187b6) (w 0x18b401b819305ae 0x2cc259fcb2d01f2 0xb5c0b7861f0566 0x2cc659680f90c5a))))))) (q (q (q (q (q (q (w 0x120c23487ef021d 0x3e431683f1076a 0x2d5e07c810e8fdf 0x1fbc45d83510f6d) (w 0xcb459f8b3102d6 0x19d2196cb2d0666 0x19fc12b43338ba2 0x169c4d14257865a)) (q (w 0x1d62196c6370ade 0x1dcc00c8013003a 0x4140838a868fdf 0x18e427b84a29177) (w 0x2cb622685229347 0x4fc134824316d5 0x5360a7814d027a 0xba4173804b0215))) (q (q (w 0x2cc62bf83de8487 0x2cfe303861b0905 0x29023ebc1610fad 0x5843454a4182c2) (w 0x360b0800c8d17 0x116a347c1610d1d 0x58434e445b82c2 0x1a4e0b086928d3b)) (q (w 0x1bba34cc1610d31 0x58437846ef82c2 0x1bae0b086ea8de3 0x1b9a34bc1610d2d) (w 0x58410a46e782c2 0x25160b08944842b 0x1ba2460c1611181 0x58455a46e982c2)))) (q (q (q (w 0x1bce0b086f2956b 0x2752535c16114d5 0x58434849d582c2 0x1eb60b087ac8d23) (w 0x2d825acc16116d9 0x5845bc4b5b82c2 0x2d8621e88c082c3 0x2dae25a84a910c5)) (q (w 0x2db603881c3040d 0x21225b8c4af1095 0x6e25bcc0e301de 0x1bba5c6c6990dc6) (w 0x1b8c0db4b918d32 0x2e4e05d8a830d32 0x1d1a1e1c3c30aad 0x2dac5b847478d26))) (q (q (w 0x153417b4b718c86 0x2ece03b81fe975b 0x8d612082350bd9 0x2ef60c386990db1) (w 0x6de37586df036d 0x7400980190ea5 0x1a741f54bc790d6 0xdec1a18ab49797)) (q (w 0xeec1ef4bcd86ea 0x190424e4bdb887a 0x81c01a820097bb 0x2f86256852697bf) (w 0x2f8e12382450285 0x2ef24a4c16d1291 0x2ef616282c70056 0x2af2459c68f1165))))) (q (q (q (q (w 0x6041624abd842a 0x71c1e8856a97cb 0x2ec5434be78c7a 0x13a4273871c97d3) (w 0x246e0de891a97d7 0x2fb631a82f105ea 0x246e178891b1085 0x26225f7c35f0ce9)) (q (w 0x40424149898c7e 0x6944e74bf18c5a 0x2fd60e2856e97e7 0x15125fbc2990fc9) (w 0x16941f88543007e 0x6942b7403f8b52 0x2fee2c28bf697f3 0x159a5fec05507a9))) (q (q (w 0x5ec0f54bff8b0e 0x159c02d85649803 0x11e2601c5a90b4e 0x13843c94c058742) (w 0x30264e48812980f 0x3e40788c0710a9 0x302e0d782e6980f 0x7a2606cc070225)) (q (w 0xa8c6054c0f835e 0x169c14e84549817 0x11562d283f707e2 0x21aa5fbc57b17ed) (w 0x18242514c11895a 0x1154258803e9827 0x1a1431185910ca6 0x11560b989ac807f)))) (q (q (q (w 0x6bc4d6c2f11025 0x9bc03581e9034a 0xa743f787e506b6 0x2fdc1f883fb07ee) (w 0x204a01fc03f10fe 0xfc4394bf785e6 0x30562d38b94807f 0x5ec3fe8c0705ad)) (q (w 0x6bc13781e502e6 0x180c309863b1026 0xd6c3f285770cda 0x19fc01f85ab0b4e) (w 0x305e0d78918807f 0xfa578c0f715e1 0x18dc336403f8532 0x306e0bd87fc9833))) (q (q (w 0x161c51d806b1801 0xfec1fb83f10ae2 0x21cc30185449803 0x6940b9817b0ace) (w 0x2fec03581e903d6 0xa743f785a504de 0x158c43f82990fca 0xfec2d4803f10f2)) (q (w 0x2fee2d383f107ee 0x180260ec4610c01 0x30043f74c1f82d2 0xfdc1f8826f053a) (w 0x300601f887907f6 0x1f92610c0ef021d 0x12425fdcbfb1802 0xa645fd4c01820a)))))) (q (q (q (q (q (w 0x308e03581e897f7 0xfc43c835b1415 0x1c32612cbfb0ffa 0x54a613c0e501ea) (w 0x3940964c2980b2 0x284056810f01e2 0x88c10f814f02a6 0x2b61ad83fb07ee)) (q (w 0x125c4e88aa70729 0xfdc1ea87c9015a 0x4b60738112815b 0x2b60568bfb0ff9) (w 0xd6c44d84e51851 0x2b41e888610772 0x1ff2614c03f10f2 0x2b402a8bfb16ae))) (q (q (w 0x43a056cc2910aa 0x15940fa81cf00a6 0x16a410f85a70ade 0x3094056803f10f2) (w 0x18dc5fd87fd01f2 0x21525abc03f10f2 0x3c43c98b5709c2 0x14c0878bfb0ffa)) (q (w 0x15bc2b281f5039e 0x87c2d38c250c6e 0x2b401f88790b52 0x2b60738114807f) (w 0x4562d485a70ac5 0x1164310862d10a9 0x158e2d485ab08ae 0x1694229867d0bd1)))) (q (q (q (w 0xfc14f8b578b4e 0xf525fdc21f0436 0x1a32612c3f7090e 0x169c2d583d5092e) (w 0x16ac4ad449787ee 0x125c0e7468d8b4e 0x16a42d385671806 0x2c2a24bc637043e)) (q (w 0x30924adc5a90b4e 0x38c1ca4c259806 0xdea614c11101de 0x1e4c0ab8c2b8646) (w 0x16140f4805f1852 0x18dc2b38c03034a 0x2fec435895b092e 0x1f242d3811510fe))) (q (q (w 0x1f94413826f0b52 0x9bc6154115807e 0x149224bc03f104e 0x125c0ab886b09f2) (w 0x86c08a85e7053e 0x125e01f8827043e 0xe5423682b70ac1 0x125c3c98c2900e6)) (q (w 0x87c10d829f0f92 0x15861e88115007e 0x12a44adc4d510a9 0x15862b084ad10d6) (w 0x1ff4157899512b5 0x9bc0f2817302f6 0x2ddc4354bfb90e6 0x15842b781a517f6))))) (q (q (q (q (w 0x161c31f85a90b4e 0x15863f281150ae2 0x215456cc2af15b1 0xf8c0bd83a10ffa) (w 0x2fee43987e503d6 0xa9c614c8b30925 0x1ff418f82c50bfe 0x30ae16e884115b2)) (q (w 0x100c25d841d1795 0x123c24983df0176 0x166c22c83a108f2 0x306c6154c2d9082) (w 0x1a4616885515b2 0xf54007804317f6 0x209c13783f70772 0x218443987e5007e))) (q (q (w 0x2a1c05e853295b3 0xb4418984e1129a 0x21541d08479019a 0x1ff41578563132a) (w 0x5cc012817b00c6 0x15bc0d281e503d2 0x18fc2b0886115b2 0x9bc42085a90b4e)) (q (w 0x161c43985710fca 0x137c38e4561822a 0x166c3498a8709a2 0x6941964ad99082) (w 0x1f2410d8a8117f7 0x1ea260dc5a90446 0x306c56c8c2b863e 0x116461684790776)))) (q (q (q (w 0x2b6603480630742 0x125e24b84d71821 0x12b4608c4d510d5 0x125c3c980f10222) (w 0x7940bd87fd092f 0x218431e856f034a 0x16a42d3805f15b2 0x204c413857104de)) (q (w 0x4542c388730ac2 0x7a256cc7e5007e 0x88c3e48ad917f6 0x1f942b8826f0b52) (w 0x125a56cc21b022a 0x1a4616886100be 0x1f941d083e300c6 0x161c4398ad90772))) (q (q (w 0x30ac3fe81150ae2 0x21cc41385710742 0x1f9401f81150b0e 0xa8c0bd85e0892f) (w 0x16ac4718c1895b3 0x209c2f3826f0b4e 0x4fa5fdc03f022a 0x30643358c1b8292)) (q (w 0x3fc2d385ab0c6e 0x2fec18983230f26 0x125c42a8ad90ffa 0x161c43985611026) (w 0x209c3f281150bce 0x125e2c78115807e 0x15860ac829b0ee5 0x87c43988af0a89)))))))) (q (q (q (q (q (q (q (w 0x22be2d485a50446 0xb445fdc0f10f25 0x3a43864c2f8ffa 0xc8c168879301f6) (w 0x19d41a083730626 0x9bc2d385ab0c6e 0x7b40e3803f104e 0x16a42d389fb022a)) (q (w 0x30c618f8372838f 0x30ce01f882704de 0x16ac1a086370ce9 0x30cc3fe4c358b4e) (w 0x4542c78c35038e 0x30ce474849c838f 0x169c02d849713f5 0x142c0e34c378b52))) (q (q (w 0x71e1fb8c3707aa 0x16a42d3863f17e9 0x169c24b856c97eb 0x125c0fa8b0a892f) (w 0x71c08a85a90b4e 0x71e2b0886a822b 0xc4c58a83230f25 0x15b601f8827092f)) (q (w 0x2c5608a89e510f1 0x3e40b989e10905 0x2c5422c8855132a 0x15cc309852b0c22) (w 0x180c31c8861115e 0x28e24f0c11510f2 0x18e443089e105ca 0x180c457863b1026)))) (q (q (q (w 0xdca4f0c11510f2 0x184c13789e1092e 0x125e01f88270c06 0xf14260851309d5) (w 0x118424984910c02 0x210417581b50d26 0x1b9c39686eb0a56 0xb944ea44c18b36)) (q (w 0x6040c184c1020e 0xdec16282c70686 0x9bc420859b06e6 0x45443c82a31602) (w 0xc7c260c03f104e 0x17824f0c03f104e 0x2784439854502e6 0x204c24b87fd0546))) (q (q (w 0x180c31c863b10c2 0xfc41385a90b4a 0xa841518bf6892f 0x221a4f0c173058a) (w 0x3343c981430536 0x215419d88ed09c2 0x15142a386290736 0x86c1b9834113c2)) (q (w 0x9bc2d485a50446 0xc7c15e803f104e 0x278601f8827092e 0x2c5601f831f104d) (w 0x2bd25fbc3451181 0x2bd61a085a70b56 0x169c2d584f70ce9 0x2c5457a8372986f))))) (q (q (q (q (w 0xfc413849704de 0xd0433e866c9873 0x9bc61885a70b56 0xde261dc03f104e) (w 0x209c13785618ac2 0x30ee61d886b007e 0xd0458a84c11359 0x21cc61c88611876)) (q (w 0x2e8a260c49713c2 0x5643c9877301e2 0x209c137837b02ae 0x19d427f886b007e) (w 0x1ff424b85a70b56 0x209c13788e30982 0x18ac45748e3807e 0x123417648af90e6))) (q (q (w 0x133c27549ad8eee 0xb8c24983c509aa 0x199408a88790c02 0x26b40d986e70e5a) (w 0x45443c852b0b36 0xfc41383170642 0x1cb608a88791102 0xd0433a84ff1821)) (q (w 0x204c2d385ab0e5a 0x18b42b1885505ee 0xbda2b1c7fd0c16 0x145c435472d855e) (w 0xdb433a84e509fe 0xdb62d385ab0682 0x15b408782cf0409 0x218445788e30ac6)))) (q (q (q (w 0xb3e24b84c10ffa 0xb3c01980710e19 0xc4c2b1856d0566 0x22bc24b886111c6) (w 0x1e4a019c4c10ffa 0xa6c3b981551172 0x209c1378af506f2 0x130424b87fd007e)) (q (w 0x1dc3b942cf8066 0xb44078879302aa 0x2bd41b983790626 0x1ff401982cf03f2) (w 0x209c13784970982 0x18e40644033807e 0x30c2064c5a70b56 0x24e433687fd0682))) (q (q (w 0x18bc13785a70b56 0x19dc0fcc03f104e 0xcf2019c03310fe 0xb3e16982d701e2) (w 0x290224bc577182d 0x1512260c2a5054e 0x5e416245638c52 0x238e1d089148adb)) (q (w 0x21ca4d6c68f116d 0x151443089e19472 0x16a42d286030c72 0x1a3c1df88b695eb) (w 0xb9c2fe82ab0aae 0x21e4420834105da 0x2d1245bc813022a 0x142c4304b15877e)))))) (q (q (q (q (q (w 0x22dc33a84e5162a 0x5cc031806915ea 0x204c0d781e503d2 0x9bc2d385ab114e) (w 0x45443c87e50af6 0x41c4ed4af58066 0x19444ad49db8792 0x2bd443f86770c5e)) (q (w 0xcc14f8b5710d6 0xce01f821f0436 0x303c0318069116d 0x9bc1b28813035e) (w 0x2c5245bc11510f2 0x21844098af5835e 0x19c431c863b09ca 0x2d162d385ab0cda))) (q (q (w 0x15c408a8879116e 0x55c5fd48b78066 0xc7c4ca87fc96af 0x226c172885506e6) (w 0x204c1df8b15092a 0x18e431d84e510c2 0x16ac33686710c26 0x45443c826f0b4e)) (q (w 0x15825fdc03f104e 0x209c1378bfb0682 0x1f940fd8571007e 0x2e8a2b0c033116e) (w 0x179c2b048b781c6 0x179c01945618066 0x305e2c9803297f7 0xc4c18f8323185d)))) (q (q (q (w 0xfc413826f06e6 0x169c1a08b94985f 0x6bc53d82e69873 0x45443c881314f7) (w 0x17fc2474c3b9872 0x45c037870c987b 0x18a4259896f13a2 0x16ac247845910aa)) (q (w 0x18ec33584e50b52 0xefc2d385ab1876 0x45443c80c910c2 0x86c60b87e5053e) (w 0xcc2b8803f043e 0x25be2b0886b17f6 0x305e32181150b31 0xc8c3fe8b090f25))) (q (q (w 0x9bc1b98313063e 0x2c2601f88271872 0x12c1f180671859 0xefc51c83a113ca) (w 0x215422c829b0ee6 0x15c460b81fb1612 0x2fec06488610066 0x45443c856110d6)) (q (w 0x2632019c96f10e6 0x2fec019887f0c5e 0x169c2d5856110d6 0x180c30982d28067) (w 0x15863208c3283f7 0x25be24f8b210221 0x3224c6c0d11165 0x7cc0e940c98cfa))))) (q (q (q (q (w 0x16c1354b0980a6 0x127a135c1d303a2 0x142c4bd4b2180b6 0x87c59081d507ae) (w 0x18e408a803307ee 0x204a590c4a908ca 0x16ac346867511f6 0x139401981a50b4e)) (q (w 0x7d40f6854497f7 0x2fec31d81d1182f 0x155c43985fd0c52 0x169410f8b151472) (w 0x15e401981a50b52 0x2fee08a8879077e 0xcc2d485a5182d 0x2c845fd8860982f))) (q (q (w 0x7d40f685469643 0x12b41df886097f7 0x19f461c8c2e9867 0x9bc2bd81e502e6) (w 0x45443c8033034a 0x46428d8674985f 0xdcc06683411872 0x16ac22c831f08f2)) (q (w 0xfc413826f0b4e 0x215408a821f1612 0xe6c60b86031642 0xcc61787e517f6) (w 0xd0461b41198b4a 0x46418f886106e6 0x22bc60b87fd0c06 0x9bc61787e503ea)))) (q (q (q (w 0x21cc019803f104e 0xefc5bb88608233 0x69408c87770772 0x21ac08a88790066) (w 0x464590895a8233 0xfc48f88268233 0xfc4138b570626 0x464450887e8a37)) (q (w 0x21fc341803303ea 0x19dc49c48a18232 0x21ac28d81fb115f 0xcc0fa81ed1142) (w 0x22ba0fdc11910fe 0x7b40fd82d70c26 0x21fc01981f50c4e 0x12bc58c41fb8232))) (q (q (w 0x26fc3238645096a 0xb740ea80150576 0xfec111821f0b56 0x46443f81150b52) (w 0x71a15dc1fb0066 0x21fc01f8827096e 0x45458481170232 0x45a0e3c033043e)) (q (w 0x87c08a8b09095e 0x146e08c887f0066 0x9bc4b3834106ed 0x7d445f831f038e) (w 0x21fc15d88130066 0x209c0fd87fd0232 0x305c4f041c7807e 0x146c43081c70c8e))))))) (q (q (q (q (q (q (w 0x21fc0d2811510f2 0x21aa0e3c0330232 0x194c25b84b512b6 0x7d408c887f038e) (w 0x238c43941c78066 0x45443c85710b22 0x71c3f2811910fe 0x46433b887e83eb)) (q (w 0x17a42298c1083f7 0x16942d381f503f6 0x71c01f821b053e 0x2f3c238403f843e) (w 0x16a42d582af0c42 0x1ff431381d10c6a 0x5408c887f007e 0xcc10f81c703a6))) (q (q (w 0x7d623983fb022a 0x11c40fa85e712f1 0x1ff431382af0c42 0xfec2d58473007e) (w 0x18d40e980150b52 0xcc10f81c703a2 0xfe08c887f022a 0x7ec08c81f910fd)) (q (w 0x7e6253826a83eb 0x21cc0fc8a3910c1 0xfc42a81f50b22 0x87c0e381a510f2) (w 0x46443f81150066 0x16942d385ea8067 0xb1201fc6770066 0x24543f2411582f6)))) (q (q (q (w 0xfc2b885970742 0x17ec504411990f2 0x165c3f241c79102 0x17fc44041f5807e) (w 0x19b41b28c0883f3 0x7d42d385ab0c5e 0x21e4430859110e6 0x1ff20fac03f0b1a)) (q (w 0x21542c68bcf0232 0x164443981f5120a 0xe9429e403f807e 0x3cc089411982fa) (w 0xfe33b803e83eb 0xe120fdc05907ad 0x61429c426b86aa 0xa9416241858a7a))) (q (q (w 0xaee3cd8698853f 0x155a1bbc6970e75 0x1a6455a43fb9482 0x5dc13b81ea8a37) (w 0x179e39284448a73 0x17ae23482b712e5 0x19160be83a70a79 0xf260d883c90eed)) (q (w 0x1bc2323c68f0de9 0x6b4349465384aa 0xc6433447258dd6 0x71417848a18cb2) (w 0x169c2d58928915f 0xe7c1ef49058c76 0x1a3631d868c923f 0x1b72494cbf510f1))))) (q (q (q (q (w 0x21ca49cc1b90dce 0x70c3bb8c27102e 0x259e01f887f034a 0x7a408380250d25) (w 0x50a4b9ca8103ca 0x30cc494408d811a 0x114c4d449298772 0x74c13e87730cfa)) (q (w 0x87c02f805303d2 0x1f940d280330b4a 0x26244b3887892f3 0xbdc08789791252) (w 0x24a6603863b055e 0x21e44b3c3bf14f5 0x30e427f866b0c6e 0x19f440985a70b56))) (q (q (w 0x19f42f749798fca 0x21cc1d083e70876 0x1c403a870d006e 0xcc2d285a700be) (w 0x24a46038979021e 0x1c3641384b310aa 0x79c1f1845510e5 0x21e40d783bf1472)) (q (w 0xfdc2d38bfd0ade 0x17c24385a90b4a 0x21ac3868c0c88ab 0x24a628c85ee8e1b) (w 0x1c344bcc6811199 0x2b72386c86b0066 0x16942d3867d1252 0x19aa494c63b0066)))) (q (q (q (w 0x13fc2d385ab0cfa 0xec0a149a990d6 0x30b4439854b0766 0x180c31b88791866) (w 0x33406c81731352 0xa8c47b89f7058a 0x13843c989291026 0x86c413833b063e)) (q (w 0x16a42d283f10446 0x215422c870d0ffa 0x30521f8c86b0966 0x21ac1f8868106b6) (w 0x13fc33e852087e3 0x21821f8c86b07e2 0x21ac1f880c98192 0xfc2c2887e87e3))) (q (q (w 0xfc2bc887e8e1b 0x3094585492987e2 0x24a443c85a90c6e 0x3241f885710b4e) (w 0x3c45ba40c990d6 0x21ae13e890087e3 0x21e40b081af1501 0x1bac08289449203)) (q (w 0x1ac1f2492982c2 0x224c1e088b2928b 0xb141d282a7187a 0xb74420817b0f52) (w 0x15b445948938d1a 0x2c540d885ff08c2 0xb7442088811116 0x300c1ea456d8d1a)))))) (q (q (q (q (q (w 0x21e42c389a98aca 0xc7c44988730ada 0x28b43fe85a90fca 0x121c1fb85a70c76) (w 0x229458a456d904e 0x16a42b6879f10f2 0x1d4610456d8d1a 0x241433f856c8d1b)) (q (w 0xb6457388788adb 0x204c30186130c6e 0x2e9419648938ada 0x1f2410d81a505ca) (w 0x1512482c5a90446 0x1bbc0bb88730b0e 0x41c0b980250d32 0x2a0446b81e503d2))) (q (q (w 0x16a42d2859b120a 0x204c1a283431082 0x2bd443c49058ada 0x2154316890513c3) (w 0x15b4409836f09aa 0x10f438c436f8192 0x2f3428b84d9099a 0x204c420859b06de)) (q (w 0x3221b7c0c90ada 0x136438c49058a26 0x139c4828bcd15cf 0x21042cd836f09d2) (w 0xdbe064856d1026 0x1642f2c5e50169 0xcb42b3845507aa 0x88c3e485a70436)))) (q (q (q (w 0x121c01985a907ee 0x16631b856d1026 0x14c60180570bc9 0x18dc02cc059039e) (w 0x1f942b68033043e 0x215431689e10437 0xdcc13e877309aa 0x15b440980c906de)) (q (w 0x2dcc06442238fca 0x15bc15486ba865b 0xeec43c88c10c6e 0x133451183b9077e) (w 0x17bc316843b09b2 0xcb426a822310aa 0xdbc1b9827704e2 0x16a42d2859b0b4e))) (q (q (w 0x15b440980331082 0x1ff406487e5180e 0xcb62668b608447 0xdac449836d09b2) (w 0x204c420859b068a 0xc4c0648c070ada 0x256a1b6c321062e 0x2b721b7c0c90c5a)) (q (w 0xdbc10d8c191836 0x278460385a70b56 0x5641b887731126 0x324603856d1026) (w 0x1f9419187930626 0x21e42fd8afc88ab 0x17bc20d821b091e 0x133446087730c5a))))) (q (q (q (q (w 0x9f413888550876 0xde426a851709b2 0x16942cd85a708aa 0xc5c06480331082) (w 0x86e3f2836d0642 0x15b4019821f00b1 0x25640f240598fca 0x16443c81af05ce)) (q (w 0x1dcc449866b06de 0x169c2d5815906e2 0x324603856d1026 0x13943f2836d0626) (w 0x136446040598436 0x1641bc8271043f 0xdb410d84e909ce 0x166c11183170642))) (q (q (w 0x1f9406487fd1082 0x5645d1877280b3 0x25b4064421b8192 0x9ec1a188c08447) (w 0x166c1bd8375049a 0xdb62b688131082 0x1bc41b7c275157d 0xfac1b683170642)) (q (w 0x88c27484e709b2 0x301c10d8ba30ee6 0x21042cd882700b2 0x1ff42b688130192) (w 0xce0198b3680b3 0xd14494405980b2 0x5e40bd81750686 0x21042cd82c506e6)))) (q (q (q (w 0x1642b688130546 0x88e08386928437 0x1baa1b6ca8111ae 0xdb448983718686) (w 0x5e40ba827103b2 0x21042cd82c50436 0x1642b688130546 0x1643f28827063e)) (q (w 0x30645a288788437 0x169c2d5835b0cfe 0x30d4480436d8fca 0x21042cd8343068a) (w 0xdcc0ec891288ab 0x5ec0ba84550b57 0xc7c15182c502f2 0xdb4413821b09ca))) (q (q (w 0x1642b688130fca 0x163c31b89a88437 0xdb62d483f70b4e 0x1bd4114815904fd) (w 0xb94347837306ea 0x2c540da888b020a 0xac1b688791602 0x121c42082c7058a)) (w 0x1642b688130546 0xc7c064821b03ae 0x45580b2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1031424932129833108),(5,137454927200439),(6,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,1925313),(27,125906229469331),(31,2040043),(44,129199596298292),(68,1491011),(70,61662153550823260205219972),(86,118761551192200),(96,1270064574820999191),(98,140752589545662),(100,1925216),(118,117110136324243),(138,454896551270432809),(140,468429893160738821),(142,5719941592802475300182913255178258),(147,1126021967331434643),(150,14497259667),(166,8634076114684325609620),(176,1182075622925584638699248678375628351238979588),(177,140750441807933),(178,75323526479940),(179,222108194734179),(180,218259904036963),(194,722988418740655753939327975428),(195,10773348923201055662084),(196,10773348927599370608644),(207,810742502202318980),(208,1026915284316102788),(209,1026919682631049348),(219,262460819745340580137078677510),(220,10847144907794660253702),(221,10847144912193109417990),(227,495453140528382039),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981531652230),(241,224307217989731),(250,14497259677),(252,56631157776435),(253,126457663250575),(262,1044931882184417413),(266,1806001728584532012),(269,129203891404887),(271,262472608100391523362531557420),(273,119989097627488584571437060),(277,463926290647785513),(282,1071984268623061157),(285,73752924623199418436657316),(289,10256777048639016419346),(297,30239925592079),(299,117110941851817),(304,1130534910794539170),(307,77379886531462497788330146),(309,140750441865392),(310,131401304367238),(316,831924723608170158329017245737),(328,8633945523490613641361),(329,1053948428160475298),(335,32989308690468),(342,14351828127814722674706),(349,1002768005627685544232784904196),(357,609136625549358436973200851078),(359,73751559383985732564910244),(360,103366241058964),(365,135252682399925),(376,12752183462),(380,441397847553171511),(382,454892702778163205),(383,1761493),(392,9224227824150620029085),(406,262472607768341122836504887340),(407,8633945525139679756445),(409,9224480049371601682607),(419,174826644299830),(421,45633893752854),(424,1053948428495978658),(430,74357940971350594772287636),(431,1053947328447479970),(438,129208120164521),(439,292764215503224849),(440,119687567144360528807575596),(443,1643872141999194156),(447,999905232430735522),(452,80273342496835),(453,14647174191377277050886),(456,213861857525859),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(468,11953940565911115702276),(473,116561924366468),(474,125358017388676),(475,125358554259588),(481,468430992672342023),(483,3837386691974577709063),(484,4464575992130506661895),(485,12027736550504854511622),(489,126458200178887),(490,117661570228358),(491,126457663250566),(493,11342610567),(494,128655813943458),(500,810740302977540228),(501,15053020595190753755202),(503,923326993851793540),(504,9150593984538441326749),(505,932334193106534532),(508,986377388634980484),(509,144297005627753958997277645950011090026500),(510,119860593524899),(518,1153052362061488304),(536,1107989974488637606),(554,1058403093345656897),(557,262468981064678267941168398340),(561,14757800630218742456338),(567,15101075598),(568,981902380739747986),(574,118761551593620),(578,34088551882774),(581,14430150837),(587,3800484172986658979881),(589,122060287959238),(592,3285287),(608,2150190453584401461496005454520324),(610,17181712592),(611,9445854497302812336344),(612,137454457438398),(630,32040113316027221618032706),(653,2150098845719447346883892655210500),(654,1121520017173315792),(655,12953551031),(658,1153045214564909201),(662,136903627808916),(665,490947890223923237),(668,3837377666631099293704),(675,1062977070777794724),(678,1071984270166614182),(685,752161617823416390),(686,131407277514886),(687,77380476876838841680847026),(688,999917878961954982),(689,8707908163813708046500),(692,71939646596776409890603142),(694,129204898037847),(708,999917878962200759),(725,19647332235249081842475045),(727,57181383442509),(729,1639370194458083372),(734,130307430383788),(736,201218077802542),(737,201218077605934),(752,35737685082148),(755,262472305868950137102397882384),(757,117110270566547),(802,3837377684775725506565),(803,1373634171439726596),(804,14496997533),(808,1153058410315186389),(809,15089936610131060293671),(824,140753462083774),(825,8412562073858579079316),(828,135254628827351),(837,1751936540138848260),(838,11342684293),(839,1769950938648330244),(840,25692219614763606192873478),(841,1787965337157812228),(842,544996034964373574),(843,1751958533056086060),(844,1823994134176776196),(845,3318039),(846,1842008532686258180),(847,945855437886095507),(849,3318025),(850,3285261),(851,3318029),(852,3350797),(855,3252501),(857,3318037),(858,3350805),(862,3350807),(863,3186971),(864,3219739),(866,3350811),(870,3318049),(871,3350817),(873,3219749),(874,3252517),(875,3285285),(877,3350821),(879,3252519),(880,495453140528439366),(882,3350823),(883,1769972931565568044),(884,262462330902642123870004674578),(885,1783483730447679532),(886,14905230450026009223186),(887,1819512527466643500),(888,1842030525603495980),(889,32038895664264827462058000),(892,3285297),(893,14352044320389790793794),(894,14499618272979467206722),(895,14794766178158820032578),(901,3350847),(902,15771443241),(904,3252549),(905,3318085),(907,3252551),(908,14942340130748496445506),(909,99515802632276),(910,14610298737421724516418),(911,15101264079),(912,968391031027835037),(913,3219821),(914,17613609726801645310645872814238875652),(916,10884011393588319059984),(917,9003056068993060544676),(918,135252212621478),(919,12953509949),(921,80273342496875),(922,756685010740740136),(923,1026900988382969956),(924,954843394345042004),(926,864771401797632064),(931,1652857348336697348),(932,963850593599782998),(933,819735405523927094),(936,1035908187637710950),(937,1008886589873487968),(938,810728206269186100),(940,657604719426961424),(945,106115624304809),(946,201218077605927),(955,544992186539229222),(956,1098984424098521116),(961,123709756686490),(962,33551602609416438540681262),(971,544996034964398118),(973,544992186538844167),(975,127008761110697),(977,1031424932129906845),(978,3984965149811403989012),(979,118761550553109),(980,3837377668281373466665),(982,2150098844208105591415719610859524),(983,1126036810940031166),(985,1837528577726857282),(987,12953567408),(989,544994935452770340),(991,8781695141208258961583),(993,16711868626),(994,1121522765549723795),(997,127558651486415),(1003,2150098844208105591415721020260358),(1015,981897982155816976),(1025,135252212498579),(1026,1117012568181407864),(1035,1031424932129874068),(1036,8560329705973257527462),(1046,8560329705973257527465),(1048,46732935602205),(1050,9445804950009323200717),(1051,609133601721982671092521386054),(1052,1130509071734243476),(1053,35738289086496),(1054,7969952806079831261316),(1055,468421095994212420),(1057,1053942930065424546),(1058,1035926876180766772),(1060,1116972980930379896),(1077,2398315442904628437009),(1088,56631157776466),(1089,51682885672982),(1090,779213455781740692),(1091,108313439240333),(1092,3837386676579804168214),(1093,56631157776406),(1094,140753462083795),(1095,67624126308374),(1096,1013432525396541492),(1098,70730019575680607756501149),(1099,846776246285262988),(1100,123709354033333),(1101,51682885673030),(1102,864795044384964763),(1103,977373484559269928),(1104,7248240693),(1105,123709555400897),(1106,1499175),(1107,1499302),(1108,468429892288282644),(1109,1499314),(1110,135255031472338),(1111,127006345191593),(1112,140754200477909),(1113,2435213424755130548228),(1114,81919253839900),(1115,92919269843089),(1116,12147990664),(1117,215421516141055859897210675204),(1118,30240126828564),(1119,1121530463204868279),(1120,262470492037476332793191841836),(1121,131404123177122),(1122,1153058410180911319),(1123,1153058410180837559),(1124,1098995419684708499),(1125,846776247359185044),(1126,17181450416),(1127,1108020213004820678),(1128,1153048511153365167),(1129,12752183474),(1130,104465886945415),(1131,423386197419933718),(1132,118209782366374),(1133,468429891147554852),(1134,981901280825409620),(1135,1126003273486475421),(1136,1098995420221563028),(1137,3837386693624247787561),(1138,47834460618772),(1139,15101051022),(1140,14161469606),(1141,12282380454),(1142,382843355748802580),(1143,136905573990593),(1144,140754200232105),(1145,14429905059),(1146,292763116192899092),(1147,32989040254996),(1148,74357940935341591244529842),(1149,105007051849766),(1150,495452590638030889),(1151,136905574121688),(1153,53332622712849),(1155,15101313169),(1156,3837233538248413872133),(1157,8633891475346276196497),(1158,32989040255012),(1159,554002134774620196),(1160,1098977826827305021),(1161,34088551882790),(1162,3837386693623106936873),(1163,436884902009765905),(1164,3837377660034230853670),(1165,8633932011042128601250),(1166,54431530385428),(1167,468429891953074246),(1168,9445786914167249453213),(1169,8412580035474758303764),(1170,77380034150470326601253037),(1171,1153052362061512877),(1173,57181383041069),(1174,138000387637410),(1175,35737685065760),(1176,9445804950007846592688),(1177,1044961020786090148),(1178,9445786914166779691165),(1179,454892702174330888),(1180,262474118076930293647676858374),(1181,135252883726514),(1182,122058542899357),(1183,468429892288561160),(1184,1026919676791791668),(1185,1026920776303419446),(1186,468418346409598993),(1187,9003042535651304448173),(1188,8634116660276118233255),(1189,4058752127206357917734),(1190,486445941139210300),(1191,8633945525140149616802),(1192,8633927506343123763357),(1193,1126021967331868829),(1194,14698561693),(1195,1098977826827509908),(1197,15772319841),(1198,1126035162746544318),(1199,30240126844950),(1200,391851654179504150),(1201,8560320698775009263749),(1202,47833453846550),(1203,3837386685926122905641),(1204,7674638263315883761806),(1205,936843839980814476),(1207,74357424381469331744735380),(1208,945853788819980435),(1209,8052374130474456311964522525278231),(1210,135255903944891),(1211,136905708339413),(1212,15101075632),(1213,999917328870719671),(1214,46732801359901),(1215,8523395679932774629508),(1216,292766963879641105),(1217,1212425),(1218,113260906021007),(1219,1108016365116571831),(1220,127005875388585),(1221,1121531562716496053),(1222,210469755947025351500909035524),(1223,9003056068993060806820),(1224,118761551200325),(1225,1013428677844263111),(1226,117110136520868),(1227,136904768676053),(1228,4058752127208035762198),(1229,2040037),(1230,140750441865391),(1231,936845491261546632),(1232,846771848238760081),(1233,123709488251078),(1234,140750441922733),(1235,70730462351588719609528468),(1237,1153058960070942910),(1238,3173137230899041058820),(1239,454893802491289620),(1240,136904298651829),(1241,1107994922022486151),(1242,846771848775704724),(1243,468430991665971238),(1244,16711999713),(1245,126455112474729),(1246,140752589619407),(1247,14496882823),(1248,136904768757976),(1249,77379886400858108460286109),(1250,1076417492458979366),(1251,1153050160420847778),(1252,463926292795285545),(1253,1153045214162247887),(1254,140752589619405),(1255,9076870067985174544455),(1256,1769605),(1257,954849442665644116),(1258,144296838723723621971026709771024144056324),(1259,103366241058973),(1260,8634089642527382847645),(1261,3837386685925653004295),(1262,77379886400860857709117585),(1263,106115154460838),(1265,103366643654804),(1266,56630687973398),(1267,136349911810133),(1268,122058542801031),(1269,1121513419298078901),(1270,3837386668333064380454),(1271,124807187701924),(1272,140754267463902),(1273,124806717800596),(1274,118211795779765),(1275,391858251249369095),(1276,1067447680156934276),(1277,1071984270166999206),(1278,468418346275381265),(1279,495453140528324646),(1280,122058542801041),(1281,118761685704839),(1282,125906229543045),(1283,135252212621487),(1284,495453140528414807),(1285,127006345191605),(1286,74357940935336641697374386),(1287,1053942930266751138),(1288,1013406682913538184),(1289,846767450192248965),(1290,495453140528439383),(1291,468430992874070054),(1292,12953510069),(1293,468430991934390280),(1294,9076870069632227483810),(1295,9187577550725990326455),(1296,9187491977383724376245),(1297,604179119931864725016485167174),(1298,9076870068535266418886),(1299,12953510054),(1300,819740898450972726),(1301,9445840973306166345890),(1302,1499317),(1303,9445786935060587708578),(1304,9261364533069014925476),(1305,77380329307384902554321058),(1306,1153058409375260853),(1307,136901949841586),(1308,56631627538470),(1309,1026940575633997924),(1310,127008962437289),(1311,140752589611153),(1312,2150190453584585897409895756611588),(1313,752158315597078564),(1314,106115489988671),(1315,4058752127208773836841),(1316,64079746868077093224218708),(1317,10846928735012546469897),(1318,32040076422541273222185026),(1319,122060489285830),(1320,968371786755506323),(1321,118209647952019),(1322,118209647976595),(1323,34088551628819),(1324,136903627808925),(1325,122058542555271),(1326,3837386691973973729321),(1327,981897982156210240),(1328,247725470047715335),(1329,140750441906352),(1330,6494033123002691993736),(1331,1098995421161226261),(1332,876604),(1333,3910998008641286946860),(1334,8412674679793524318365),(1335,549493036112371767),(1336,1126030763626258622),(1337,12953551024),(1338,743151115872550920),(1339,3984965149810598518789),(1340,58830852235300),(1341,3837386676580274069545),(1342,30239858483222),(1343,247725470584791078),(1344,47832447107091),(1345,468430992672219143),(1346,31435871794158843363450912),(1347,19949194611137382822494212),(1348,468430992672809039),(1349,1153049063459520688),(1350,486445941273698372),(1351,57181383270436),(1352,140752992321726),(1353,468422195707240456),(1354,10773348927599706152964),(1355,468427692862652424),(1356,108312969494662),(1357,468429891147636772),(1358,7674768869354344947848),(1359,549493036313624597),(1360,3837107435808439205893),(1361,14315123789751604518916),(1362,122059683774639),(1363,14496997523),(1364,58830852235332),(1365,113811265822860),(1366,1108007567077376162),(1367,269902968788186869195566759980),(1368,1153049061915754605),(1369,1108013067185963174),(1370,14905446628855839596585),(1371,9076843046387410460847),(1372,981902380337037398),(1373,96112001006340468734541856),(1374,3910993502292410744876),(1376,35738087776288),(1377,1108016365452378302),(1378,140753462083777),(1379,468429891281420293),(1380,468430992873914404),(1381,463926292258414633),(1382,108308875231240),(1383,3837138965954975301639),(1384,77380329325404802447556806),(1385,9445840973305159712930),(1386,53332622827552),(1387,34088820334630),(1388,454899300183744553),(1389,9224480044422792798398),(1391,936844939492442252),(1392,1130537659036631188),(1393,959366236432547868),(1394,869294244891959444),(1395,14942340134597592465474),(1396,1040435979809603750),(1397,923341288241266833),(1398,1153058960070656175),(1399,114360954527884),(1400,123709353427077),(1401,35737349496864),(1402,3837386689776091324457),(1403,130307430326404),(1404,468430992874135631),(1405,468430991464718404),(1406,3837386691975785865248),(1407,463904850171019311),(1408,463906499438460975),(1409,463901001544548359),(1410,468430992672694351),(1411,215511728767022),(1413,1071984270166999238),(1414,292766964148076561),(1415,67077457584181),(1416,140754200461527),(1417,1747456585514975276),(1418,468430992404308006),(1419,16712106209),(1421,122601385640006),(1422,71939646596776409689276550),(1423,1053969319351165090),(1425,1044961021390258340),(1426,16711983329),(1427,118757189099653),(1428,16712007896),(1429,8486204890979439525916),(1430,140752589668557),(1431,14496702599),(1432,544991085618315332),(1433,869287647956467848),(1434,127558852591782),(1435,1581232),(1436,12953567420),(1437,130856783454398),(1438,74357129116450766441275526),(1439,124808865546388),(1440,7674638263315883761800),(1441,959370086871089300),(1443,9003056068993060610221),(1444,9003074085041173471396),(1445,15101239444),(1446,10537279621),(1447,91816133959767),(1448,12752183335),(1449,468429893161099300),(1450,56631627522084),(1452,20272877106370138091793196425368715270),(1453,15089819494550180372486),(1454,463901001544704022),(1455,727940178971584252433408524294),(1457,292768063391268881),(1458,136904097587413),(1459,140752388079791),(1460,8191336258459638317198),(1461,119311306784854),(1462,1044935730676441223),(1463,1031427680908943508),(1464,136903760986196),(1466,1117015867253227668),(1467,15101255878),(1468,1116979029250982008),(1469,1108007568822436055),(1470,15101264080),(1471,1031423831812767891),(1472,1040450275608510662),(1473,292766964349378577),(1474,1114133),(1475,17181450409),(1476,1581225),(1477,1076417492459208774),(1478,252559716987521837668862312452),(1479,972858890352377924),(1480,262463237744553761983627837444),(1481,141574580437395697157872690368336248348676),(1482,140753462108350),(1483,17181565118),(1484,13429779179795774930988),(1485,604184865318429938479590047876),(1486,1108004270019068111),(1487,16711950484),(1488,14497259701),(1489,11342610577),(1491,136904768757953),(1492,2040039),(1493,29140413816852),(1494,9076870068535266042022),(1495,30240126771220),(1496,1126035162746331326),(1497,792726454291169425),(1498,1098997070629601427),(1499,9003042531802678108308),(1500,9445804952206936891567),(1501,9003056070092773687460),(1502,2028404386586195586886435954900998),(1503,923334691171475592),(1504,81917643251765),(1505,1117020816129425449),(1506,1013406682913554568),(1507,1008926177124515936),(1508,1098994319703179412),(1509,262470492037476332790507159556),(1510,122105418783588137889505312),(1512,140750239948895),(1513,16712106216),(1514,130306356584580),(1515,1130538761300140230),(1516,9076870063036634284222),(1517,468427693399597124),(1518,999917878962176183),(1519,1044931881915957381),(1520,140752589611216),(1521,130303739011220),(1522,454896551270432813),(1523,8560329705974398263431),(1524,19949194611138482535448580),(1525,119687567288493311217205314),(1526,75264266203021708254060706),(1527,619044377362300580600430821538),(1528,959382182505652357),(1529,9076870067985173766183),(1531,17614096554156082120668585983862038572),(1532,9076870067985174806567),(1535,9076870067985376362662),(1536,423386199232012307),(1538,55531042127892),(1541,463904850171043881),(1543,3837386668332997222408),(1545,1108020213407473862),(1548,1153058959534121150),(1550,549493036447842323),(1551,14647264289761727758386),(1553,468400752277372945),(1556,215426352397799705313294729220),(1557,3837377668281709010985),(1560,35738289086512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce22a8033104d 0x87a22ac1b513b5 0x87e06488410b36 0x87c114851306f5) (w 0x87e0648343068a 0x41c082864704fd 0xba4125822902b2 0x87c1b983751226)) (q (w 0x210416382c50056 0x1642b688130546 0x139c274821b03ae 0xc7c06488270066) (w 0x155202cc059104e 0x2cea10dc25104b2 0xcc272805906b6 0x6c41e140338b4e))) (q (q (w 0x32417f895a80b3 0xb12019c03310c2 0xa8c1b9891303b2 0x90c00686b8843f) (w 0x15b602f8acc8787 0x25c2064c4d50191 0x1796236859b856e 0x2d8a323c61f0945)) (q (w 0xc7c16346bb82b2 0x36434946f58546 0x1c3638680328ee7 0x21e4386836d0fc9) (w 0xfc43f80330af2 0x2a640f780ac86db 0x21cc31485430a8a 0x2f9c2548b1d0afe)))) (q (q (q (w 0x21e438687e506da 0x15c406488550af2 0x16a401f887f0066 0xce2d383f70b4a) (w 0x220c247804d17d1 0x7aa01fc00508b2 0x7aa056c02302fa 0x41c34e40c9805e)) (q (w 0xfde27f890686db 0xd942d2c67d0ce1 0xfaa2d3c5c509fe 0x16c433445a9899e) (w 0x7ac12581ba8e1b 0x108437d479383ce 0x1f9602781e68f93 0xdfe3e3837f1021))) (q (q (w 0x2e621a4c7030691 0x230439d87fd8cb2 0x19a2409c4cf0df6 0x82c0dd48278cb2) (w 0x1e4c54a818903d2 0x215606083029083 0x21023fec3170ff9 0x1a3c34c86dd0db2)) (q (w 0x79c54a81e890c3 0x21e6587882490e7 0x1bb243fc59d0b46 0xcdc51546ed8d32) (w 0x154c3c94893955a 0x230437384250dba 0x24060f381eb0496 0x241618d81810599))))) (q (q (q (q (w 0x202a386c3210e19 0xce43394929945a 0x256e15486ee92b3 0x19ce07883350ce5) (w 0x21024b6c4591809 0x1bec38e86d10dbe 0x180417188729353 0x1b44372884093b7)) (q (w 0x26a21c8c39103c6 0x30c1c88601097e 0x12fc4ed484190c2 0x1a641f581e30db2) (w 0xefc42081050d3a 0x1422c83bb07b2 0x220c1d1804d080e 0x204a25fc459091e))) (q (q (w 0x204e26788c1062e 0x1b9a420c317104d 0x1b74391c7230ffa 0x9dc40983c50f26) (w 0xbc0f581e70496 0x2f2a3fec407004e 0x11e24d4c3a30776 0x12fe4b68459097e)) (q (w 0x19a44edc0f11221 0x18ac2ce84e10f22 0x11642d086010542 0x12fc3fd88710b46) (w 0x6ac46044bf92da 0xe2c375496d878a 0x32601380c88717 0x1e324f0c1cd0ad5)))) (q (q (q (w 0x137c5e546738ce6 0x2a82268c0d509a2 0x35445944df8046 0x8c01581ea952b) (w 0x2ab621d83e69543 0x69455fc2af11d5 0xeec2f383e6959b 0x13742678acd1022)) (q (w 0xac55081e704fa 0x11dc002803f0046 0x1454a8459091e 0x1164247804d0176) (w 0x16843004a959106 0xc6c1664acd8b46 0x3644c64add82ea 0x14459498d800a))) (q (q (w 0xb41d088609613 0x2c661aa838090c3 0x1bac4b686df0f25 0x14bc585496d83ce) (w 0x28258ec5870b8a 0x111c229844d0032 0x2c86019852302a6 0x26a259dc63b1275)) (q (w 0x11e42038005099e 0x220c22c848f009a 0xefc38c8166968b 0x101c33286010776) (w 0x1422c84cf16af 0xa9c16482c702f6 0x11642478479168a 0xa8449d887e968b)))))) (q (q (q (q (q (w 0x2d144088acd0c76 0x1c725a2c459097e 0x20925b0c4dd099e 0x21a4408879113b2) (w 0xa7a5b1c0330f8e 0xf64430429f8632 0x2a414043d9877e 0x1344c68b4490c3)) (q (w 0x26364418459091e 0x1e4c13e84030e51 0x8c0158aa107ce 0x2a543fd84d1007e) (w 0x141dd83bf07b2 0x134605d8b0887b3 0x220c22c848f009a 0x2d1405d83d88e53))) (q (q (w 0x220c22c848f009a 0x77c43043d9931a 0xfac37281ba931b 0x133c0ddc3bb077e) (w 0x2d8c0f3824b09ba 0x354011802b1542 0x1345a280050e52 0xf644418459091e)) (q (w 0x3640bc88bc87b3 0xa8c5668b608dcb 0x1b9434983bb08b2 0x1ca60028105020e) (w 0xb84171825b0dd5 0x138401f4a958552 0x11642478729097e 0x1bc201fc3d91106)))) (q (q (q (w 0x1804393865904f2 0x133c0b483eb0dfa 0xeec1f3840316c2 0x69c0168aa1000a) (w 0x79c1718acd035e 0x12fc01f802b0046 0xf64441848f0e52 0x1b1442a427988b2)) (q (w 0x133c2d486671182 0x2a3c2fa822d0776 0x2b3413c864514ee 0x79c0d382e505c6) (w 0x8c0158aa101aa 0x123c39484bf007e 0x1422c83d91106 0x15c0e9403f89aa))) (q (q (w 0x9e602283e481ab 0xf661ce83c11351 0x12fe0a984370ce9 0x79a2d4c0490fc9) (w 0x16a4249804b008a 0xfa601c83e88b53 0x1b160b7816d05e5 0xb32394c05f03d1)) (q (w 0x1a72192c175064a 0xb241d387b3054e 0x1e960bd84790f4a 0xa9c3d9c4211851) (w 0x11e416487a5074e 0xe9e0bd800508b2 0x30623d2c1050925 0x1a2c58947e58b8a))))) (q (q (q (q (w 0xa9c166817915ba 0x2ad45674855858e 0x2a3e38c88c100c6 0x7a439d82710d2d) (w 0x124c022804b0b66 0x19a442a8a8f0842 0xb1c53485f9054a 0x30a242ac31f15ba)) (q (w 0x11641538b631352 0x76c1f24a8f800a 0x96a567c1e30ab2 0xd1c1f281df03b6) (w 0x1094567870b0de2 0x1804526841d084e 0x5d418c866516ae 0x2a3c56682c9058e))) (q (q (w 0x137442a84d509c2 0x116400284790976 0x7a413984448e17 0x18c39381a907ca) (w 0x2a3e37e88c10782 0x2c4e20e82790925 0x29a45478b458842 0x5d400282a5057e)) (q (w 0x2c4c54742bf8b52 0x2b34163831916ae 0x1c2c2d48175057e 0x11e425d84dd09aa) (w 0x240215fc459000a 0xc9c1258b6312da 0x79c0f585fd054a 0x5e401382c9059a)))) (q (q (q (w 0x137442a82bf0002 0x1423c84bb09aa 0x2d8215fc45909c2 0x11642d486930f66) (w 0x1c2e00280d101b2 0xafc16182c114d2 0x14bc2e28bfe8583 0xd5c33747b38c6e)) (q (w 0x11dc15f48558c76 0x4242494901807e 0x341f586b90842 0x364002845916b6) (w 0x18c1f1496d81a2 0x57455d4a8f8782 0x1bbc10a86cd0e0e 0x16cc0b4873e9577))) (q (q (w 0x19a239fc60102d3 0x4720b4c60102d2 0x2a3c4b64347868e 0x2b3448084bb09ba) (w 0x116401f82bf0582 0x16a438583a6857f 0x116415f817b14f2 0x1a7456742bf807e)) (q (w 0x2934082841d084a 0x19945ab86010926 0x12ec16384d509ba 0x2b343728479117a) (w 0xb0622c82a313ee 0xf7a1d3c1af0ab1 0x2d84385c421083a 0x3443498acd08ee))))))) (q (q (q (q (q (q (w 0x116415189f70582 0xafc01f86e5000a 0x246412689128583 0xc9c34c86ef034e) (w 0x22f416280d10632 0x2b344fb82c102f6 0x116415f82a30dca 0x12843c942bf800a)) (q (w 0x21cc02584928583 0x1b641e084a180c6 0x24060008b450e32 0x1bb400481730b51) (w 0x84c5668871017a 0x150a05ec0cd000a 0x41452b42138b0e 0x1fdc3d987f88ddb))) (q (q (w 0xcc4d3838092db 0x124c0248872934f 0x1b4c3478107035a 0x17f447d867094af) (w 0x6bc1d385570b7e 0x2a040d287b2951f 0x84e2978212959f 0x8921a8c03306a1)) (q (w 0xcc1ae42258066 0x24d6019893486bb 0x253a4a8c03312a1 0xcc197494f8066) (w 0x270e01989c2865f 0x28ba4e3c033138d 0xcc1af4a2f8066 0x28ce0198a3286bf)))) (q (q (q (w 0x210a507c033141d 0xcc00948438066 0x277601989dc8027 0x62148c0330521) (w 0xcc00e40198066 0x28760198a1c803b 0xa4a44ac0331129 0xcc1ee42938066)) (q (w 0x2c4e0198b1e87bb 0x99a490c0331241 0xcc4ec42678066 0x242e019890a93b3) (w 0x2fb20a6c0330299 0xcc5f74b1f8066 0x25260198948968b 0xf7a019c0331235))) (q (q (w 0x8c40c4491b8806 0x1fec05e881096c7 0x1ef43d987c0817b 0x10842504b7382da) (w 0x1ab435886fb0dae 0x1c00080db017a 0x108452640bd800a 0xf0424944a18926)) (q (w 0x260c54946d7820e 0x2e663d988669307 0x2446150862b1221 0xf7a5d2c4dd1499) (w 0x2f3e210841d08ee 0x2002537c65914dd 0x186417a4be7945a 0x1a0431d835710aa))))) (q (q (q (q (w 0x2fb6078898290ab 0xafc3f584e10f02 0x137425d8825149a 0x2fbe01f800509aa) (w 0xf72494c9290fe9 0x75c339862b0ef2 0x1d52339c4e117de 0x48c08f8bf58026)) (q (w 0x11bc0a7844f012a 0x2a4c1ad806b0eba 0x13940028a4d0832 0xafc3fd87f5007e) (w 0x1fd43be86810a46 0x12ec27084dd0ce6 0xfc27282bf09aa 0x2fa4250444f97de))) (q (q (w 0x135400282bf08b2 0x19ce26e803f0976 0x1ade08487230d6d 0x9dc40984210926) (w 0x19cc0018aa104e2 0x116425d84dd017a 0x113c00282bf007e 0x244453440bd89c2)) (q (w 0x2f43fd8acd10e2 0x2f606682bf08b2 0xafc22c88bb0941 0x138405e84d5000a) (w 0x19ce26e803f0976 0xc5c3328c1f0dd5 0x5743668ab48e47 0x1c8c0b483750cb2)))) (q (q (q (w 0x124c488c2e305ca 0x9f40d788130842 0x2a8426f827104ee 0x116427084dd0ce6) (w 0x13542278005007e 0x241c04640bd817a 0x1e440cc819d165a 0x138418982d90cfa)) (q (w 0x21a453482a10c56 0x2f43fd8acd10e2 0xfc27282bf08b2 0xde2046c4d5019a) (w 0x1ac12880bd82ba 0x1b6c367818903ca 0xe4439181e304e2 0xe4633286010642))) (q (q (w 0xf9403581dd0179 0x8543668707069a 0xe442ac81ab0dde 0x109424988b30186) (w 0x24045268421083a 0x2f61908317000a 0x856138827d1575 0x1b341c8c06b02b9)) (q (w 0x7940f481890db2 0x19cc128838a8ce7 0x196410a837306f6 0x5741bd416982d2) (w 0x1b3c1f2806b03ba 0x17d433485b30e86 0x5a60b485530ab2 0x1c24366894502b9)))))) (q (q (q (q (q (w 0x9dc1b9837b069a 0x30c0b4820f0416 0x107421284931166 0x144808a4d0842) (w 0xfc25d82bf017a 0x116426e84e109aa 0x9dc35b40bd889e 0x1ff40f5849304e2)) (q (w 0x2404001802f004e 0x23425d84dd08f2 0x1401f82bf089e 0x276a05ec0bd08b2) (w 0x29a43c882a10c56 0x2f43fd8acd10e2 0x2f627082bf08b2 0xc84061c3450ddd))) (q (q (w 0x57455a8bcd06f2 0x1b240b3806b14de 0x138452b86991526 0x10941d382bf1202) (w 0x29342108493020a 0x1426e84d50976 0x2f422c844f007e 0x9dc13e891082cf)) (q (w 0x9c0f581e704e2 0x124c1d38167005e 0x11e45268421084a 0x137427084d50976) (w 0x23422780bd08b2 0x54a046c005007e 0x894399809b06ce 0x47c16c8199033a)))) (q (q (q (w 0xc4c078813f0242 0x29a43c882a10c56 0x1f1c3fd8acd10e2 0xafc22c84e1011a) (w 0x2c2a046c03f09ca 0x277c3a5409b8b8a 0x7a40228492817b 0x12ec0028a4c82cf)) (q (w 0x57c108886082d3 0x1be436582ad00fa 0x1ac435785330d4a 0x36c2d481e90d5a) (w 0x2ec268804b008a 0x108420e84270926 0xd1a0b4c5b102d2 0x1b7c36086e70e0a))) (q (q (w 0x14ac12587930dba 0x2b432284df0bfa 0xc00080230056 0x253433085b102d2) (w 0x137401f84bb08b2 0xafc04684d509c2 0x2ec250416988ee 0x12ec0028459042b)) (q (w 0xab626a84dd007e 0x2634025804503d1 0xcac0af84930422 0x108420e842700fa) (w 0x1a9437c87010d96 0x1ac435986af0df6 0xab406d8a870d5a 0x199c53b853f02ee))))) (q (q (q (q (w 0x12ec002845902d2 0x135427084dd007e 0x5a623b82bf011a 0xac322852b0f25) (w 0xab606d80010046 0x23422c81691809 0xb440b98a7882d3 0x2092195c0f1066a)) (q (w 0xafc0b487fb06fe 0x59a0b4c03f09ca 0x1a5c55a84210352 0x2a1c35686b30df6) (w 0x2320b3c00501b6 0x12ec10a41a98742 0x1abc36f82ac842b 0x8c16086b8855b))) (q (q (w 0x142d48a870212 0x57437483748213 0x7a44a6827d0a66 0x12c0228211062e) (w 0xac0bb8a8702ce 0x109424986e10212 0xab43658b610842 0x11640d48479042a)) (q (w 0x23426e8005057e 0xfc0b484bb09aa 0x275c3c8410989c2 0x29a40b984e10626) (w 0xafc08487fb14f2 0x4142504109811a 0x42426e800508b2 0x5a601f84bb09aa)))) (q (q (q (w 0xfa108c5f90cd1 0x85626e8005149a 0x1b34054c15f0151 0xa020afc6ef0de6) (w 0x1afc37c86c70152 0x57c18180c10d86 0x1074213849305ca 0x137c0d382150842)) (q (w 0x2a1c0118029015a 0x19842d886670bfa 0xafc29f853d0b52 0xfc25d84d5000a) (w 0x11640d4847902d2 0x1ab2014c08d0212 0x22ec06d84930f92 0x6a423c80290056))) (q (q (w 0xfc22c84bb02d2 0x42426e8005057e 0x13843c8402989c2 0xa43fd88250656) (w 0x1b9a014c08d057e 0x57436486c1023a 0x108424982e506ea 0x137c138827d042a)) (q (w 0x16a42fe8a87015a 0xa400282bf0a7a 0x138401f84bb09aa 0x11640d4847902d2) (w 0x2342d886610212 0xaa40b340a98cce 0x16c4054802b0a66 0x12ec01484dd057e)))))))) (q (q (q (q (q (q (q (w 0x11e40b484e1007e 0x23408484590352 0xc5c19081668153 0x11e4054894d14ee) (w 0x12ec27081690352 0x137415f803f08b2 0x2aa2014c029011a 0xa604680290742)) (q (w 0x1d4201fc165021d 0x236009801d0032 0x27da054c94f0701 0xa6449a40ad8546) (w 0x1ee4084c67f0183 0x29cc2e6832e823b 0xd6c33f82990ce2 0x7400c8bf482bf))) (q (q (w 0x164c0c7872a82cb 0x164c0c7893282cf 0x5c0b680bc82d3 0x2f600d816f0022) (w 0x19ba019c3650065 0xd940d4c8ab0c32 0x1d410442158c76 0x2cf40a942818766)) (q (w 0xf6c1b288ab1746 0x7439a42ad8c76 0xd9c5b342bf8026 0xcae1b382248583) (w 0xd1e04e8b6902a5 0x186415888c30ce9 0xe2e5418b5e86ff 0xb12213c07f0081)))) (q (q (q (w 0x17c549444f8bf2 0x14fe2c58bba8943 0xb145de822906e5 0x99e33e82668aa7) (w 0x199e37087650eed 0x19ce0b7816b05ad 0xcce31b83670665 0x2e92352c10713c9)) (q (w 0x135404486b78976 0x8242f185468d73 0x64c33e85930a46 0xe6c03883a10f1a) (w 0x39407a88e5003e 0x1dec3c58983019a 0x1ae4272802917da 0x14fa2f1c4e109aa))) (q (q (w 0x219a29fc62b0326 0xbcc0d281c50ab2 0x29341b28421084a 0x12ec26e88330c76) (w 0xa43ee85e3055e 0x1e8c4ac46b989aa 0x1dec07882670d7f 0x99e15780290f32)) (q (w 0xd8c1af89511195 0xb6e078863b05b6 0xabc16d816d11d5 0xd8e0e188ea85b7) (w 0x2afc0d281c51655 0x7a360c8170f1a 0x1b0407280f506c6 0x1394270826705b6))))) (q (q (q (q (w 0x99e35c85e3055e 0x2932060c6810181 0x1fb425d810f0942 0x2552250c4d509ba) (w 0xb0451980190c22 0x106433e8169165a 0x1d541cd8941149a 0x33407180ef08f2)) (q (w 0x12ec27284590942 0x1e7401487cf0fda 0x1fd4270877d09ba 0x7fa133c26709aa) (w 0x18744a0818f0476 0xbc417b835f0c16 0x1d541cd81c300e2 0x33407180ef08f2))) (q (q (w 0x1d4a11dc63b0f3a 0x1f72250c0e301de 0x13843c58029023a 0x20cc35b411d89aa) (w 0xa3c11245e389aa 0x1a4438546b7850a 0x135418f8833015a 0x1ae622c84210926)) (q (w 0xab41b288d50941 0x207c2f186b91016 0x13843ee878b023a 0x99c272802909aa) (w 0x1cc45ad8478823b 0x12ec52684eb080e 0x18ec36280c089d7 0x1b440c345e386ae)))) (q (q (q (w 0x1dfc06088008d73 0x1f4a060c7a10fa2 0x1b063cc877b13b2 0x235407180ef0e79) (w 0xab62f18365055a 0x1b0415688550f01 0x47401484e50182 0x11e413c8690855b)) (q (w 0x108420e8493179e 0x143c25d8459149a 0xc7c26e811d000a 0x13aa13cc2ad04ce) (w 0x1c2c1f383df0092 0x9e62708278855b 0x22f434583270d71 0x11dc1d083a30d22))) (q (q (w 0x224526841d055a 0x41426e84bb05ba 0xa452684210926 0x1164056850f0976) (w 0x9e416e808909ba 0x2a2056c11d04ce 0x1a0427f835b0582 0x4761f8878a8153)) (q (w 0x1e82133c11f0299 0x9e60b7816d11d6 0x190c24384730239 0x2cd40f985f0823b) (w 0x10ec087858f0b8a 0xee41df83e7101e 0xefc3c741f38cfa 0xab615782db1312)))))) (q (q (q (q (q (w 0x1afc50741f383e6 0x8c0f987d10ef6 0x14066847717d2 0xa413c84e1009a) (w 0x283c07886be83e7 0xb6e13c87d10ef6 0x18dc2e8858b0ac9 0x2dbc40789f312a2)) (q (w 0x250c3bf83bf0326 0xb6c13c83b9055a 0xabc1b142ad8052 0x39407a877f003e) (w 0x11e416d82ad01e2 0x1384014845903e6 0xf9c21d84c483e7 0x11dc087805f0cfa))) (q (q (w 0xb6e4d48478855b 0x1340028459055a 0x7cc08284cf09ba 0xb6e06682da855b) (w 0x1340028459055a 0x7cc08284cf09ba 0x220c22c848f023a 0xadc3aa411d89c2)) (q (w 0x43c42280751312 0x11643f4823b07b6 0x47c3aa41f38f9e 0x43c0a6807500e2) (w 0x1422c82db0f3a 0x1df40f9810509fe 0x133c08e87cf0fea 0x123c02684e109ba)))) (q (q (q (w 0x47601484591106 0x7ce282850d178d 0x47626a80ad0239 0x13843c584a116e9) (w 0x121c239835711aa 0xa43ee881f0c86 0x180429a8b568477 0x11e42478665099e)) (q (w 0x334156c8bd058e 0x8ec40582a316ea 0x190c22c848708e6 0xa9c1ec423b9066) (w 0x133c22c82c708f2 0x1a4c1dd8b6085b7 0xc7c16d80bb01b2 0x123c026883305b7))) (q (q (w 0x2b411d888308b2 0x2f9211dc4d5023a 0x1a4c5b043638636 0x141dd83c107b3) (w 0x3440568459091e 0x5a21f8c11d01b2 0x116423c89230736 0x131606086c10bc6)) (q (w 0x1a041ab828d0709 0x13ac262878089d7 0x30436082790066 0xfc411d84e10052) (w 0xcc15182ac8067 0x1408e80ad08b2 0x1416d403387e2 0x6415f40c1809a))))) (q (q (q (q (w 0x220c060848e8477 0x2b422c811d0066 0x2b61a782248067 0x1bb4060c2510371) (w 0xa341a8411d9502 0x2b2156c381070e 0x6c13340ad86a6 0xb6e1af82f0857f)) (q (w 0x148a1a7c2310589 0x24f411243f1888e 0x155443b44c586be 0x16842cf81a5038a) (w 0xe8429f887089d7 0x16842cf8a0910ee 0xe6c01480330fc6 0x21c40668bb68a6b))) (q (q (w 0x21c229fcaa908f2 0x14d4554853f0c56 0x16842d186010542 0x1fec22c80290fc6) (w 0xa8447545358066 0x1804151881109d6 0x14d42d084590b46 0xa601980290fc6)) (q (w 0x159a019c2cb0ad5 0x98c0a942cb8b92 0x89449688de89d7 0x14fe27e88048a6b) (w 0x21222b5c5051009 0xf6e1ed810f00ea 0x27022e4c5930411 0x22022f1c4b70b2e)))) (q (q (q (w 0x13843c545f189ca 0x3c44a882d08ccb 0x151401e8bd48d23 0x184c16b803d8a92) (w 0xd6c3d746bf8c1e 0x1b0e09188048d83 0x28ca2eac5d50ce9 0x14342b546c595a6)) (q (w 0x8944a482ca8ad7 0x1f3413383da8d93 0xf6e1e08bca84cf 0x23b2365c35f163d) (w 0x135443646cd805e 0x19dc33e80290dd3 0x1c064d983948df3 0x752382c34317ed))) (q (q (w 0x694175470784ba 0x137426788c08e47 0xbac1288a6a8e57 0xdde1bb85b28e63) (w 0x24f23b2c4ff0429 0x334133479386c2 0x5a443a83a108f2 0x1164239868d0766)) (q (w 0x99e014886d165a 0x8923d0c4471009 0x13fc160879304ce 0x1be401487cd10da) (w 0x135401484e10f2a 0x14823e4c5e304cf 0x48c09e47fd89fe 0x205e1b28a369027))))))) (q (q (q (q (q (q (w 0x219c1d083bf107d 0x99c5d484d508b2 0x188c317864a907f 0x20fc26a88650b2a) (w 0x99e3e486f904ce 0x2faa2cac4d5103d 0x5b410046f98dbe 0x6d45c847c982d6)) (q (w 0x215630e856e907f 0x2e42361c6c3029d 0x30a430c343068a 0x110c1f240c38686) (w 0x43c13787289107 0x10bc21585229167 0x22ee22189fc8a47 0x230e2c6859110dd))) (q (q (w 0xe0a2eec5dd1439 0xc943eb42918522 0x232e2be88e28faf 0x1b2246fc5790051) (w 0x15e441146c98c6e 0x23962c2802891c7 0x2eb2480c28b133d 0x35c16649078c7e)) (q (w 0x248e1af8b509223 0x17f415382a507f5 0xcae1b0832a87f7 0x2d221b0cab70449) (w 0x91c09d49338b0e 0x250621f8516927b 0x28da4a1c5050475 0x25261af8225056a)))) (q (q (q (w 0x105a2e8c5d10f7d 0x5d41624959810a 0x262603181e89307 0x274a4c6c06f1091) (w 0x1404527499f81e6 0x162625485889353 0x24524e0c2af1409 0x19f451f45778aee)) (q (w 0x274e31f8ab6922b 0x303a22dc38f08b5 0x18ec5a249d78af6 0x14d64a8853493b7) (w 0x7924efc67306b9 0x1a044d349f78b02 0xdfe309837e934f 0x1afa00ac015068d))) (q (q (w 0x6cc4f643478c06 0x224e1ad88928d7f 0x6ea08ec0070239 0x15d450a41bb8782) (w 0xdfe0b7837e93db 0xafa00ac3f50029 0x19fc44942bf81c6 0x6ee1c681ba9127)) (q (w 0x1592502c1a51629 0x186417d4a1d8856 0x13cc29f460d8c1a 0xd7c50084c48a7f) (w 0x28061958670898b 0x1752519c123029d 0x1eca2eac50d06ce 0x255c5074a3784c6))))) (q (q (q (q (w 0x1f7a51fc7cd055e 0xeca527c5850afe 0x187417a4a578816 0x24943644a778c1e) (w 0x4ac26546c98d6e 0x21be2bc886e8997 0x1fe2543c57910cd 0x15e44074a938af2)) (q (w 0x2aee2bf8864956f 0x27ea437c57f10dd 0x27ee0b681710b8a 0x1eb24b8c46912e1) (w 0x241648282cd0306 0x2d255fc09902a5 0x10b604c8153085a 0x20b212fc25f0449))) (q (q (w 0x236a416c399072a 0xbf60c182fd074a 0xb1a46dc40b0769 0x13c24a4acd854a) (w 0x7aa027c10705d6 0x741c94ad384fa 0xec41d583fd0032 0x2cf61cd8b3e9657)) (q (w 0xf9c1f2839f07b5 0xe341c7848e87b7 0xe3e38783a8871b 0xa8c0bd817502c1) (w 0x12420b0c2dd0112 0x1ab406e4b4588be 0xb125a4c0050d16 0x30025a8cb490056)))) (q (q (q (w 0x11842484b5788c2 0x1d4a5afcb4909a2 0x2c25b3c0e701ee 0x41c5304b69812a) (w 0x1ea43d382cc94c3 0x28742f647a782f6 0x2e960698698943b 0x2d725d6c2a30229)) (q (w 0x10bc1ea4bb78546 0x5c0b681710ade 0x2f2e2fd848e9777 0x2bd248fc441123d) (w 0x160c0f54af58afa 0x110c4a24bcf82f6 0x2f5612586f2928b 0x4625f2c4f113e1))) (q (q (w 0x117c44041198b06 0x2fb61ad8b9697d3 0x15ba5f7cbd11331 0x72e2e981cb079e) (w 0xe5a1e7c4b5118d 0xa8408a45d387fa 0x16a434c4bf5902e 0xa94153802d156a)) (q (w 0x4543d482cd0bfe 0x2fde2c0817b14f2 0x2b4a5fdc5bf13d9 0xa2c1124ad380d6) (w 0x6bc5408b488517 0x23dc26f82a314c2 0x2d5c5a44bfd835e 0x2ba60e68ae897ff)))))) (q (q (q (q (q (w 0xd72600c0f90905 0x4cc166435d81f2 0x1bc0874c03826a 0x301e1a086ec980b) (w 0xdb61c68b5706d9 0x79a1c6c4610925 0x4cc47b4c0980d2 0x34c17e4133826a)) (q (w 0x4d65a888f681a7 0x5ac0b68bb30eb1 0xbf600d8011002e 0x21da111c1050445) (w 0x2c1a5a8c59f13da 0x28e45d9c6fd04aa 0xea25a8cb5113da 0x30361f283df004e))) (q (q (w 0x2faa608c3430dcd 0x1e92388cc0d0e22 0x11545a487a588c2 0x1e943474c15877e) (w 0xf94013806d0d42 0x141df845507be 0x1e9630a856e8d43 0x4d2457c365115d)) (q (w 0x29c1bd41358546 0x305e2bf8820814f 0x2552584c4611611 0xd2c4f2495588ce) (w 0x1a641118b028697 0x306e1a180c30dd6 0x26664cc82e50ab1 0x15942b3805b07a9)))) (q (q (q (w 0xc60be8030983f 0xf8a610c0bb1691 0xc541624c25939e 0x2e3436e81830dce) (w 0xba408383630372 0xc5615189130dda 0x274c2b289250449 0x306430a865b0cba)) (q (w 0xd5c33f85c51626 0x1fec245885293a7 0x168c2ce8b0f09aa 0x1f8a5c6c82510be) (w 0x214a51eca3d0b0a 0x2aa41cd83a10e42 0x1c843d188708e43 0x2c3c19187fb0f22))) (q (q (w 0x19f43388a6906be 0x168c3e3859d0b8a 0x21a2390c4f710ee 0x1c864128721171a) (w 0x217a3d1c85f1432 0x5ec53c47218e42 0x274c2c38a1990e2 0x21dc32087c70e42)) (q (w 0x22fa390c81110be 0x22fe32084af119e 0x21dc4388a3d0f45 0x1c843cf87e2919f) (w 0x14bc51e88cf0ff6 0x21dc5d4887d10e2 0x163c4e9479f9022 0x204442f86410f8e))))) (q (q (q (q (w 0x1c843f1887910ee 0x21f22d1c5a30b3a 0x1e7c43b8ba90afe 0x168c3d187fa8e43) (w 0x15822d1c8110e42 0x167c2adc3b90ab6 0x12b45bb84f70b42 0x167c2ad849a8ac3)) (q (w 0x214a2adc50b0b42 0x21a42ad84a909aa 0x217c40885a30ac2 0x15860ac89808ab7) (w 0x15ec2aa45a38626 0x2892390c5a10b3e 0x167c34a45c78b8e 0x69c39246958b42))) (q (q (w 0x2d842698b488e4b 0x134e00286930e3a 0x1076582841d1795 0x1e7e24f850907ad) (w 0x2823d1c5971651 0x53c0a5843500a2 0x159402d81ce90f3 0xe8c23c48cf8ace)) (q (w 0xe842ba8a8c9303 0x21ae0aa886a944b 0x216a51ec8f30f69 0x29e63ed88630b02) (w 0x2c2a554c44d17c1 0x2bca2e7c5cf079a 0x16c3d94af384ee 0xc9c4c1405b963a)))) (q (q (q (w 0x2d7e5ff8b5e9307 0xcf2094c1290679 0x13341f54b8d8612 0x29f653e83789797) (w 0x157a40bc2af102d 0x8dc112892d060e 0xd5c46883850702 0x157e15a8292860f)) (q (w 0x2fd2468c4e50429 0x205e40b87f1063e 0x213a5fac67711a1 0x205e40b8bff9336) (w 0x26741aa89a51291 0x1ec440b881b0d0a 0xa3c106873886ab 0x235417a8b1f056e))) (q (q (w 0x8362cb86350f62 0x1adc5b68bdf0e71 0x1ec415b82b505de 0x82411f80b685df) (w 0x10ec221876700ee 0x1adc5fa85168d6f 0x1ade1aa87d90b2e 0x5643c388b70ecd)) (q (w 0x1ec4365481782ae 0x1e1c34687388d97 0x1ada346c157102e 0x70c365868d051e) (w 0x165c10682ef05ee 0x1a361aa87d90c6a 0xbbc346893b1035 0xd543ec8597041a))))))))) (q (q (q (q (q (q (q (q (w 0x26fc0e9420d8c6a 0x182c17a82f704c6 0x12dc34185e3118e 0x83442642ef8c6a) (w 0x2302106cba905de 0x165c3e443558b5e 0x1ade14c87c88d1b 0x5bc10c8627059d)) (q (w 0x1cda110c22102d6 0x1e8c4cd8735022a 0xc7c00b80110036 0x8843a587550546) (w 0x44257873d11e6 0x2202167c01b002e 0x1ea439a46cb9512 0x1ec42ba83a104ce))) (q (q (w 0x5c3aa831f1162 0x19dc317801b0022 0x1f2618f890c84cf 0xb3c3da82670e79) (w 0x6c00880170442 0x18c42c680328443 0x5c40b682210f82 0x88600b87cd059e)) (q (w 0x104400889770765 0x5ac2c885490a8a 0x1ef431781710c46 0x8863e6822104cf) (w 0xca167c9fb0f81 0xce0b8816d002e 0x1e7445a862d05b1 0x5bc189831f0646)))) (q (q (q (w 0x6c008873902d6 0x12ec2474411802e 0x101c48d458d88be 0x2ad42c78798880f) (w 0x18c63e387ab0e32 0x1e7445a862d1445 0x2fdc0ab85130a2a 0x17bc33e87350f72)) (q (w 0x209c2d68b730b1e 0xdcc1ba826f0c62 0x101c01484110e72 0x15bc1dc858d0f56) (w 0x5b40b887c10c6e 0x4400d80170ae2 0x18c6475874a8a2b 0x440b7801b0686))) (q (q (w 0x54a40bc16d002e 0x10ac21985150682 0x5b431b856f085e 0xb3c20c87c102e2) (w 0x5c008801b0e7a 0xf5431b856e859f 0x5c40b687b5059e 0x1ce2167c0170f82)) (q (w 0x5c00d801105fe 0x223228ac2cf09aa 0x14543dc88ad0cfa 0xb3c3e0863d0a16) (w 0x2652167c7c10b8a 0x1e7228ac16b02de 0x5ac2b148b7932a 0x80c3cc456382e2))))) (q (q (q (q (w 0x10ec1f2805f03ba 0x5b40b5826f0bda 0x2a24172888a91ab 0x1d3c38185c3069a) (w 0xdcc40b86f10dce 0x1f1c2d685b111aa 0x14ac0148411077e 0x27b451c82550b7e)) (q (w 0x88c1c547038af2 0x230438e86e302ee 0x279424784250e32 0x14ec1d285f70cae) (w 0x1c0c5468669104e 0x27b451c85af04aa 0xefc3e387ab0a56 0xe2e2bc80290822))) (q (q (w 0x2c145048bb30aad 0xf7c2fa8657080e 0x15242d6839b0cd2 0xe2c3de86290ac6) (w 0x1f1c3d5817102d6 0xa42088739077e 0x4400d80170af2 0x95421287848717)) (q (w 0x101c5048557091e 0x19a42fa85f70cae 0x15e41df87c70f56 0x1cd40d786308e07) (w 0xe2c0b6816f0b26 0x88439e82cf0f7a 0x18c600d80170022 0x1ac2c685110bcd)))) (q (q (q (w 0x164c2fd8735091e 0x101420e86310aae 0x152c1cd83df07c6 0x1ef431487030b5a) (w 0x1f1c3d5817102d6 0xa439c8411077e 0x884167838b0af2 0x5c008801b0e7a)) (q (w 0x10742c68b50880b 0x16bc1df854f0f56 0x1bba2f3c5790a56 0x14dc0c08699104e) (w 0x9c60a890d019e 0x14543aa890507be 0xefc2f383e5008e 0xa420887c70e72))) (q (q (w 0x27b451c82550f56 0x1cf41678579080a 0x88400b80110036 0x124c230868e8a6f) (w 0x14dc5258b930dba 0x11c28a8755120a 0x179c1f283df004e 0x28e42cc825503ae)) (q (w 0x1014298852b13da 0xa439c84110716 0x1f1c3d583bf0af2 0x5c008801b0e7a) (w 0x884167854f0c86 0x19043cf85888717 0x1bfa202c4a908ca 0x2fc231800d078e)))))) (q (q (q (q (q (w 0x1f1c3d58533097a 0x2c1457d43c78a56 0x60c1e38a8c88c7 0x243447b80cd1322) (w 0x14ac25484110b5e 0x10143a582a30ae6 0x442a787490e72 0x4439e801b002e)) (q (w 0xf1e16780170036 0x104447b80cd08fd 0x4439c84a908ca 0x10143a580170036) (w 0x5c00d80110e72 0x153c1e387bd0c52 0x1cf43a48739059e 0x22dc00b80110036))) (q (q (w 0x6c0b5816f0e72 0x1e721e3c0170022 0x138400f44118ce6 0x443ce83c701e2) (w 0x1ee225ec01b002e 0x180c30484d5115a 0x6c3a484bd0822 0xe2c1e380170022)) (q (w 0x141c1fe44118442 0xc7c39e44bd8a02 0x14de00d80170022 0xe9c1f2841f0b85) (w 0x1bc402f804d0e9e 0xd0c0ba810f13aa 0x302c58082eb121a 0x1eac47b80cd01b2)))) (q (q (q (w 0x6bc2bd82a30f8e 0x1cf416787350a6e 0x4451e874b078e 0xf0a20fc01b002e) (w 0xf0e15180d101b2 0x1eac17381b50dea 0x1d2c15183c7059e 0xe2c2088a3d0682)) (q (w 0x4400d873d0442 0x1bd43a54537802e 0x162600d80170022 0x61c0da879b05d5) (w 0x1eac37586d50d26 0x6d41e145998f8e 0x16641a185e79226 0x107c0eb87ab0452))) (q (q (w 0x34406c831f121a 0xb3c1518b010b12 0x28f43a583c70e7a 0x44110838b0822) (w 0x80a318c01b002e 0x2842c9829b00ee 0xd8c28581530f7a 0x18c41b983430b32)) (q (w 0x34406c831f121a 0x75c29b8b010b12 0x5b40b583ed083e 0x1cf43a482cf043a) (w 0x28f43a582a3078e 0x5c00882210716 0x2f6220fc4110036 0x10de31c8433086e))))) (q (q (q (q (w 0x5c1fe83d71351 0x10de21b815287fb 0xff61a084bd07fa 0xf1c3d585e711ed) (w 0x28f43a5841f07fa 0x153c1c587490822 0x4400d8221059e 0x3443b94221802e)) (q (w 0x104418f8220859f 0x5c008801b0e7a 0xfe221803e8443 0xf5a1c5c29d0f6d) (w 0x13e40a9849b0866 0x2821e3c017095a 0x5c0a5814f0a12 0x13543dc40a1843a))) (q (q (w 0x153c1a083c7043b 0x4400b801b0e92 0xff63b18220878f 0x872208c57907c9) (w 0x52424d83d71326 0x5c2a7813707fa 0x4400d84730206 0x40c1ad80a08207)) (q (w 0x6c00b82210e92 0x2cca050c2bd0022 0x5b40b580a1021a 0xbe434b40a18442) (w 0xe840c3845b0da2 0xfc11783a3073a 0x10442a888f70592 0x21243dc85790886)))) (q (q (q (w 0x43c25784ad00be 0x1f1c3ac80a10226 0x1e640d981b50546 0x6c00b80110e92) (w 0x28c14b82fc807f 0x1e640da83c3007e 0x1eac1e38c0b1226 0xa64346403f8442)) (q (w 0x7c0668baa8143 0x4400d81f50226 0x1ce415184a9002e 0x4400d8749007e) (w 0x2eac00f403f802e 0x17c22184108147 0x6c5d1810f0eb2 0x28a081c0170022))) (q (q (w 0x4400d80cd133e 0x2d2c3dc40a3802e 0x4400d801f09b6 0xa8c23980a3002e) (w 0x17c1cd8a1a826f 0x526259811108fa 0x29aa081c3bf0205 0x2ff41df83a704b2)) (q (w 0x40c39a8c0b1306 0x4dc09781490f72 0x4400d85790146 0xa8c1b487c7002e) (w 0x28a081c4730442 0x12d408984730546 0x882051c1030f9a 0xfa081c5970d6e))))))) (q (q (q (q (q (q (w 0x26041ec41378146 0x1f1c3d58b9f019a 0x2edc08284590d4a 0x4409b87b10e6a) (w 0x87401f801b002e 0x1f3408181370f62 0xfc09b87b111be 0x40e34288f0807f)) (q (w 0x4de0b6816b1665 0x1d2a0a4c42b07ad 0x4400d803f144e 0xfe110816d002e) (w 0x228a0dac4f70a41 0x8741108297895a 0x5ac3ce89950f62 0x1ec446f874902de))) (q (q (w 0x5ac01f879d132a 0x5c00d801102de 0x1ec42708778843b 0x189c0b5816f132a) (w 0xfc3ce821d0f9a 0x13543d8403f8442 0x2b2c133421d932a 0x99e11080bd007e)) (q (w 0x88413380a10f31 0x1d641a0838a8143 0x4dc39a806b1816 0x284424841100be) (w 0x10f400b80110036 0x88405e803f077a 0xfc10e879c807f 0x6d201fc16f02d6)))) (q (q (q (w 0x28c3aa4137895a 0x1ed446f8739132a 0x5bc05e8681026e 0x88401f87b902d6) (w 0x6c00880a11092 0x1a045f0403f802e 0x5c40b5898e8143 0x104c20580b68147)) (q (w 0x3c457240bd8766 0xf520b7c16b0442 0x142c25141718a46 0xe141308380836b) (w 0x20c09d421d8ce2 0x99e066847c84c3 0x136426684e91181 0x136c57184828593))) (q (q (w 0x8f44da42f98c5a 0x231a17ecbe30a96 0x12d423d438b896e 0x12cc23e439d8c4a) (w 0xf1e3168c008747 0x2c2a00ac4fd0029 0x185432d865d0d92 0x19f44f885c50b1e)) (q (w 0xf662fb849287af 0x1d221fec0c306f1 0x2d0a208c0e501ea 0x1bc3a4441f81f2) (w 0x1d43a4445b80e6 0x86c54244bd80e2 0xd0c164421b8a56 0xdd428b824d0593))))) (q (q (q (q (w 0x1be45ab44fd86f6 0xf342e34523823a 0xa1e143832e8a6f 0x17ba2a8c27b0185) (w 0x8b41bd45898816 0x1d1c2e142338466 0x171e1288abc8b33 0x50a2f3c11f0279)) (q (w 0xba2318c13d113a 0x10041d446738e62 0x1a3634485268803 0x2dea352c3231705) (w 0x111c28e44ef89de 0x1b26257898a8a3b 0x109a37cc5031655 0x3cc1d144278762))) (q (q (w 0x1bfe25a81128747 0x11f2381c67d1515 0x113444847318756 0x12dc3a3c5210a4e) (w 0x1dce2df8b948ec7 0x1faa3b1c6830ec5 0x1de625a862511de 0x1e6e042845115dd)) (q (w 0x275a3cfc40b02c9 0xd6c1c047ab80d6 0x18bc1ac8aec8f6f 0x1eda1acc6050cf6) (w 0x1e741ac832f0cf6 0x177449a43598ffe 0x1ffc33d862f0f3a 0x1ffc317867b0c96)))) (q (q (q (w 0x142c449435986b2 0xd64270877c8c97 0x1ffc1b487790fe2 0x188c34284c686b3) (w 0x1de62288164898f 0x24d44e38289065d 0x270c14389dc8f8f 0x1fe43d5875c850f)) (q (w 0x1e741378b13053a 0xae4065435986b2 0x14de31e85368573 0x1eae59585b50425) (w 0x12cc3f980290fe1 0x17fc3914817895a 0x2c7402d83d48e47 0x224e33f89f09123))) (q (q (w 0xc0a44eca831605 0x2640b248ad8552 0x14de2c38536916f 0xf2a463c06f16d1) (w 0x23561ef83e70092 0x273246fc3d11701 0x10cc0a948f18d12 0x241604a80b291e7)) (q (w 0x2a42325c6390c95 0x104c1d9491b8cfe 0x106c20e403b8076 0xc1411b825e8767) (w 0x10762a78b5084bf 0x24ee1ea842f15b5 0x2061d68081082d 0x282c157830505a9)))))) (q (q (q (q (q (w 0x282a063c62b018e 0x18fc0638621061e 0x31e31582af0a5e 0xc3e40d83230f0d) (w 0x14bc0e48b470449 0x1cb4063801b0c56 0x91416c40c78c7e 0x1cb631581990a8a)) (q (w 0xb6411284711419 0xf5401e85b707ea 0x18ac007819d0a8a 0x1efc0b681cd072a) (w 0x14bc31f85670aca 0x1cb21eac0c7055e 0xabc2978199007a 0x26cc40c43f58c56))) (q (q (w 0xabc297863f039a 0x28d4472884888e3 0x1cd41c985430bb2 0x11c441687390e92) (w 0xf54063862b0a5e 0x153c2988b731382 0x11c63158b4687ab 0x1cb62a489630725)) (q (w 0x15940e68395033a 0x31c315852f0ace 0x171431f83d50066 0x1cb454c89f48067) (w 0x18ac2978033018e 0xf540b687b287ab 0x18fc1e889e087ab 0x18fc2e285648e5b)))) (q (q (q (w 0x23e41b047bf8a5e 0x6742a483af0026 0xabc31f83f5072a 0x1cb41ea80c70c56) (w 0xcc3df83cd0a5e 0x5ac0518b9a818f 0x1cb41ea80c70022 0x161c315852f0066)) (q (w 0x2b44a789468067 0xd5c1be40a38c56 0x31e5958542815b 0x212c3f9897d0f11) (w 0xdf640b87fe86c3 0x1fc43ff80290fe5 0x31e31480c687ab 0xd721fac27d0d49))) (q (q (w 0x11c4b0435d8c5a 0x17fc36b40478092 0x15fc2bc8b728e5b 0x136419685168f7f) (w 0xba406082ea865b 0x17d45c586748183 0x8b433448178caa 0x2fb240cc32106e6)) (q (w 0x18941e7482d8cfe 0x7ce27f81f2879f 0x2322364c6330d91 0xd4c05148c98c5a) (w 0xd4e3b1837c8147 0x274a1bec57f127d 0x143421b48e58c76 0x109e07e8426886f))))) (q (q (q (q (w 0xe9a47cc62b147d 0xd1453e493f8af6 0x25865ce896e928f 0x50a1e1c0050785) (w 0xfa61f48631047a 0x6400983951639 0x974467496f803a 0x2f924bbc5ed0ace)) (q (w 0x10c24bec67d0cb6 0x8841af443186be 0x9742b3498186b6 0x262e31b8615125a) (w 0x11344b7857f1475 0x17144be8927088e 0x86610c867d0ae2 0x63c2f9844d0501))) (q (q (w 0x21bc14785b702d2 0x19f42b882191376 0x293c51b892c82d3 0x17141eb89f10ce2) (w 0x23210cc67d0f7e 0x1efc50042818af2 0x11cc0b484ff0cfa 0x15e43c743d78052)) (q (w 0x5a43df832a8be7 0x1e0a4b7c02908e6 0xa042e682250256 0x184410c83d70b96) (w 0x11cc0b4896f1456 0x19f401487bf09fe 0x4ac33e8b2c8257 0xcc3e7412b89fe)))) (q (q (q (w 0x219a0b4c5850fa2 0x14ea10cc8650aee 0x4ac40e42818452 0x7921ebc8291036) (w 0x26e417745cb94fe 0x1e0e0758bb485df 0x6740c98a5712ed 0x84c499852f0c7a)) (q (w 0x1c92109c62b0b0e 0xaa42fc82df1032 0x114c56f48198556 0x13d627a851c92df) (w 0x147612882590ab1 0x10061f2840107c5 0x14824bbc5051465 0x290c179498f89e6))) (q (q (w 0x15ec0d7888885e7 0x264e5808c1a9113 0x267632d85050cdd 0x2a2a023c045008d) (w 0x119c44c49a58cfe 0x10a61dd84289353 0xabc07a80e50e01 0x172613785c88e03)) (q (w 0x2f224d9c60515c1 0x1ec01849b58c12 0x91c20a85bc8063 0x10561ad891a80f7) (w 0x22d22dec6530e9d 0x1e12329ca2309b6 0x95432983b30882 0x2c542fd845f1412)))))))) (q (q (q (q (q (q (q (w 0x1fc43f687fb1102 0x136437e4441877e 0x1fb43fd86538e8a 0x3523a2c4e709d2) (w 0x24b4306815302ce 0x2faa06ac3650016 0x1fa4111816789b2 0xf941ef802701aa)) (q (w 0xefc3f687fb0f3a 0x14443fb84e50ff2 0x92412a85570a52 0x16fc3a286670b86) (w 0x9e3fc84e9077e 0x2a4c3fb899b0ffd 0x1d1a06ac54f0aea 0xbfc3f845578cfa))) (q (q (w 0x27b43fc474589aa 0xf9a3a3c5bf0b8a 0x2a5a201c39f0806 0x2fe40f347858776) (w 0x160c08c817d0a52 0x25964b282e89373 0xa2a4ddc3ad08f9 0x1814335428b852a)) (q (w 0x270e304849c937f 0x1d8c4e3c4d50fe9 0x188c2c888fe93a7 0x18bc33b88b091ff) (w 0x274e4e987f093bb 0x274a4f0c6770c99 0x274e31789e10c4a 0x12d44f0c4d50fe1)))) (q (q (q (w 0x1d8e3b187f513a6 0x24ca4e9c4e915a9 0x20c4b549338c52 0x28060348ac692d7) (w 0x185c22b8b1b0ce9 0x1fd41a98556941b 0x1a41dc89b886a7 0x187447549b99402)) (q (w 0x102500c63f0ade 0x1fc21680b70f3e 0x17ac4aa875500e6 0x22bc1f4877d116a) (w 0x18c2020c77d116a 0x22d403f8041052a 0x1063be85eb0eaa 0x1d741f4c27d1845))) (q (q (w 0xda40d281cd0082 0x123a020c8af0f9e 0x139402184951612 0x280433a893b0772) (w 0x26e426d80410c1a 0x1fcc014863f05ba 0x16041ea85c506a6 0x1d8c3ff88af0f9e)) (q (w 0x1fac3ce83068083 0x1043f5867f11ca 0x8d42a240418f3a 0x24ec215892d0b6e) (w 0x161c58e88910392 0x14bc31f87b300b6 0x5a41ea86290f3a 0x1d8c45782dd0ffe))))) (q (q (q (q (w 0x1062e280410fee 0x142c31f85c5130d 0x22aa020c3650082 0x14820b4c97b0c3e) (w 0x736285867d095a 0x1d8c23983d5138e 0x3be0778b26846b 0x1d8c3ff8a930469)) (q (w 0x2d3c3fb42358082 0x1fe4305862911d6 0x14441ef43078082 0xc1c24184410736) (w 0x136c45a8a93108a 0xbfc3f980410ff2 0x1d8c3ff82350fe2 0xd4e1d983ea860f))) (q (q (w 0x155a183c3070fe9 0x93c2ac43d58966 0xf7e28e83790496 0xc1a216c63b106d) (w 0xc1e11a87f107aa 0x23ac00581a51389 0x15e41df888109ca 0x187c30b80410ff2)) (q (w 0xc1c23287f308ae 0x1d8c3ff82350fe2 0x8d61a286968083 0x24fa183c9e10fe9) (w 0x19c43fc88450b7e 0x1394416835b1122 0x1d8c3ff80410fd2 0x2112220c67f0fe6)))) (q (q (q (w 0x224224ac3b9163a 0x29743fc8557905a 0x110424a848f0bf6 0x1fcc02087cf0fd2) (w 0x120a220c7f705fe 0x19a445a85ad0b12 0x11cc531831309b6 0x181430b86550cfe)) (q (w 0xd6c4ce8c1902ca 0xd6433f8307105a 0x1043e787e90fea 0x1d1c4e487f90c6e) (w 0xc1c17f87f30882 0xd6602087cf0fd2 0x1e1420184cd0e39 0x2d5c349810f00be))) (q (q (w 0x17c2014441835a 0x1626111810f17d6 0x1c341dc838d0e49 0x132430a86550ade) (w 0x162417483410686 0x69440c844109ca 0xd521c6c6371372 0xd142fc85fd0e1a)) (q (w 0x162417682eb0686 0x2f2a1aac4e909ce 0x43c02f87850806 0xe341aa88d706da) (w 0x1fe431b89b9116a 0x1fec4e4874709b6 0xbfc3f984730fda 0x1fd41ac87eb060e)))))) (q (q (q (q (q (w 0xd5602087e90f9e 0xd6621984eb119d 0x161c2978b1d0a1a 0x25b42e288910c6e) (w 0x123c2fd8a5d0ff2 0x125402087e90f9e 0x1eca1b6c7f30fee 0x161c2978b1d06b2)) (q (w 0x24fa1acc8910c6e 0x1d8c3ff87f9004e 0xd62013c0410fd2 0x1043e780270b8a) (w 0x9e27287f3092a 0x2224249872312d9 0x18a424a836d004e 0xbfc3f983550fee))) (q (q (w 0x1fa43fa87ff060e 0x161402087630f9e 0x9e3b187ff0f9e 0x9a183c44b0ef1) (w 0xc1c54e43559712 0x5643ae829b00ee 0x255421e81650a2e 0x106401387f50fe2)) (q (w 0x1fac26d877d09aa 0x5963fa84e906aa 0x1a7423089e50a45 0x26641a543558446) (w 0x1043f483bf01aa 0x1fdc38680c281ab 0x30402d82ed0bf2 0x170c06a87f90372)))) (q (q (q (w 0x9c0eb87fb128e 0x1fa43a686e302ca 0xe9459840d58082 0x303402d8a928373) (w 0x35424681b90fee 0x1c641aa80210eaa 0x1bec387871d07d6 0x13343fd87ed09b2)) (q (w 0x9c0eb851102ca 0x1fa43b187ff09aa 0xea206ac7f50082 0x11c1f083e50afe) (w 0x1fac06a80010782 0x139428882bf02be 0x9c02087e90f3a 0x1c3c26d877d09aa))) (q (q (w 0x1fec3f684d90df6 0x1d8c3ff87f5099a 0x21445b404182ca 0xa6c03b80b7016a) (w 0x10ec221875d01ab 0x10428b80270fea 0x1df426a87f112aa 0x352020c7f509b6)) (q (w 0x5643ae8955060e 0x1df402081090fd6 0x1e7426a84db0fe2 0x1fca013c0270fea) (w 0x9e3fa80270e8a 0x9a020c24713f1 0x4dc3f940d587aa 0x1ffc06a87f10256))))) (q (q (q (q (w 0x9e013867d0ec6 0xab206ac43303f5 0x95c42541098f6a 0x42419a878909c2) (w 0x95c26a884a8213 0x426084868910b2 0x9a09bc1a70b95 0x13ec1f8415f87ba)) (q (w 0x14bc2c388ce82cb 0xbd20dcc6370b8a 0x9a0fdc3850abe 0x13ec55c4247929e) (w 0x161c238425789e2 0x1cb453042ad8a5e 0x182430889de860f 0xd660798b4a8697))) (q (q (w 0xdc21b6cbc10225 0x1acc06e86ed068a 0xac0c386d90daa 0x13e0278b5e86e3) (w 0x54c091850d1475 0xcaa1c6c0850296 0x38c15c43c18f7a 0x28ec11287370986)) (q (w 0x26404b8095028e 0x1fc04280830f7a 0xf541e0838c87ab 0x197c093438d8106) (w 0x25451d82250e6e 0x20c3de8099012e 0x54c1c6807f010a 0x49e04183c1071a)))) (q (q (q (w 0xe3631487ab14bd 0x26521e0c839004d 0x58c5d643d5855e 0x1b020b1c49704de) (w 0x13cc4a943dd8a16 0xfc60158b5e87c3 0x20fa220c7a50ce9 0xa8c24282eb04a2)) (q (w 0x53c21a814a892b 0x125e1538c1c886b 0x130e3c4812b0f0d 0x13ae55c812b11b9) (w 0x13c642e812b10a1 0x13ce34484b31399 0xb321aec35d004d 0xcbc4f145238462))) (q (q (w 0x1e1a2afc2890526 0x172e26a858989b6 0x24f231fc0291099 0x1a5e4428545048a) (w 0x2c3a360c3af0025 0xc8437846d98bf2 0x1b6636c82c68dc7 0x1c8e2588625143d)) (q (w 0x2442396c3a11855 0x50a3a2c17b0652 0xc7c3d3474792a2 0x1d5614f851a8e9b) (w 0x1d763c380fb1491 0x444077806f072d 0x1d8e2738b4481df 0x189423284a708f5))))))) (q (q (q (q (w 0x129e4dd801288f7 0xc5208ec11d01b9 0xac34c43158496 0xb1c1b180c3020e) (w 0x244c1758a81058a 0x1de615182dd0112 0xf0a3becba710b1 0xa8c17482e70096)) (q (w 0x1e7625b85208787 0x87a326c6270c99 0x1a143e3479f863e 0x87c53088608f4b) (w 0x1ef615182dd0112 0x11fa3e7c90f161d 0xd9c0a847e98c36 0x25441304151812e))) (q (q (w 0x3a408f81510a6a 0x4ec041853484c3 0x4c2e947eb82a2 0x207419187888ba7) (w 0x2c411c808e8fdb 0x642e94239816a 0xe3e37d838e8ba7 0xd3e193834f0cd1)) (q (w 0x1bee4a68477058d 0x1e7211ac3430469 0x1f841df889b09ca 0x132a3cec6831752) (w 0x9a265c46b0a06 0x18141ee4335866a 0x140e26a87dc87bb 0x1f6c45887d90f3a)))) (q (q (q (w 0x2c423f8c62f0d0a 0xf7634287f107ba 0x263c47889bd0475 0x231427c89c28fe3) (w 0x2e8401347f38c66 0x1fde58988cc8feb 0xb1217cc2f9004d 0x1e643e343f187e2)) (q (w 0x1fe633f84db0ef6 0x2cea3fdc50d1285 0x143425f47ff8c32 0x20662868abe897f) (w 0x20de30286170901 0x20e623987f9113d 0x149c223898f0475 0x20e43f8483f939a))) (q (q (w 0x1fc63fc87dd0d02 0x272c2268b7b0475 0x13dc31c84ad0142 0x1fc43ec812b0fb6) (w 0x1f7434083dd0fce 0x1540a440a18ff2 0x3540418969015e 0xc7c2278b0e8107)) (q (w 0xf7607f80268293 0x1fc62e68bb90cd9 0x1f623e1c6090f85 0x142c36247f989aa) (w 0xd8b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1031424932129833108),(5,137454927200439),(6,1805979735667294212),(9,119860593524869),(10,123708950937735),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,1474612),(20,66527433515093),(24,364799480384324320418199528555119802122245),(25,127008962437301),(27,125906229469331),(29,14228693133),(30,73753035317191154599231637),(31,1335399),(32,130302598029444),(35,47832446869511),(39,232759024621528839717965176836),(44,468430992672366599),(45,15504023687),(61,15906668685),(64,8707822583874506072197),(65,8486398587000874836113),(68,1491011),(70,1035947774888738918),(77,127558852821190),(80,12953387048),(81,8449478085502700003490),(83,2988665306904222900233),(84,123708011618466),(86,106115490046128),(94,7822306793146197016708),(96,88859811125191751070040070),(97,14905446628856175190060),(98,140752589545662),(99,71335183677961896652873934),(100,468412297619251205),(105,468429890140741637),(106,15436669071),(118,117110136324243),(119,65289779514858542095024273),(129,136903694753961),(132,963876435277455446),(138,454896551270432809),(140,55531914207237),(142,48854727042712331440346837525450629124),(147,1026907036435193956),(148,7084400999202511085715),(149,123703179010133),(150,14497259667),(153,30240126803997),(154,25389656068923176257732614),(155,3837170492802037260324),(164,59377990410276),(166,999888188255453332),(168,122057535996049),(175,12953337908),(176,17614035657403322253988199937570127876),(177,77378373362475009715904553),(178,17181712591),(179,14610298741271156154434),(180,122060220711095),(183,12148039837),(184,1153045214027899014),(194,722988418740655753939327975428),(195,10773348923201055662084),(196,10773348927599370608644),(207,810742502202318980),(208,1026915284316102788),(209,1026919682631049348),(212,1153056759436787895),(218,135254360342726),(219,262460819745340580137078677510),(220,1040457420219203752),(221,262470492369517728868474404903),(227,495453140528382039),(229,9076838540037728886919),(230,1843415),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981531652230),(241,224307217989731),(249,14966947936),(250,14497259677),(252,56631157776435),(253,9445840957363247833250),(262,136903426236500),(264,7248248883),(265,589330793846625478553500041397),(266,17181687991),(268,69521647351997886754103337),(269,3837386693622905561120),(270,9445863491304504672418),(271,2398355985748178935849),(272,1573027),(273,14647106643980540108804),(274,102266259734690),(277,463926290647785513),(281,59927746158624),(282,14352044306644888641580),(284,62871669594184056575164548),(285,981897982156013608),(289,10256777048639016419346),(291,869298643609600052),(297,30239925592079),(299,1013432526067826774),(303,105016045478050),(304,8191169609330574123153),(307,118761551593493),(309,140750441865392),(310,131401304367238),(316,1335350),(320,3984965149814423953453),(323,9445602261083559796881),(325,102266460979345),(328,77378373754336014845100177),(329,106115355779234),(331,15101255873),(335,3959857188),(342,127008962420909),(348,945858736420978835),(349,1002768005627685544232784904196),(351,14899454099),(352,17181687983),(356,17614238573116593564068423191220305964),(357,9076843046387410395302),(359,14647097636781151133702),(360,103366241058964),(365,100616858026146),(375,16711950519),(376,12752183462),(377,609123930057148819025361707044),(380,7859258839083149697076),(382,73752924623199418168090772),(383,1761493),(387,47832447131655),(391,954868684588482621),(392,9224227824150620029085),(394,1182078347511094949242299233910569138758418471),(402,238715522013962260),(405,12819202210),(406,262472608247911428357827690528),(407,869298643609600157),(409,137454457438383),(410,106115556941876),(419,9113736533434378395812),(420,1765446242529656878),(421,116010759135380),(423,67073766473773),(424,106115691282594),(425,8275485593014081778220100504617026),(426,556767917372121757327912916880681334784004),(428,15101239453),(430,1108002618603749428),(431,105015642783906),(432,7896161325635206823986),(433,454899300049502253),(438,118751282782261),(439,292764215503224849),(440,144296340689202849048251310675125600485397),(443,32947139744644019507281964),(446,544991085953859592),(447,999903583029059756),(452,80273342496835),(453,1153058410180911287),(454,69823915673432424395046976),(455,2150183033198864486649485104529412),(456,10625756954563132489737),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(462,136903493566660),(465,123709353918621),(467,4058752127206894788649),(468,11953940565911115702276),(473,468430991934496847),(474,125358017388676),(475,125358554259588),(480,1130509070056456244),(481,3173222820734921252885),(483,117112082825397),(484,4464575992130506661895),(485,12027736550504854511622),(487,140754200207543),(489,126458200178887),(490,117110270763172),(491,9150598488138068787264),(492,67625804152854),(493,144297005587169337887797071298041693143044),(494,117108525670452),(495,3837386676580475330592),(496,1126023616599310493),(500,468410098126209041),(501,15053020595190753755202),(503,923326993851793540),(504,1906761929699748735933201804075014),(505,932334193106534532),(506,35736879603729),(507,1843345),(508,986377388634980484),(509,17614380569785721819540063253036343300),(510,122105418783585388640698400),(512,97926828761958441661038596),(513,57181383270408),(514,1035946126090887302),(515,6979952710),(518,1153052362061488304),(520,963869836059918422),(522,15503966401),(526,31133566502751391032377410),(527,117110606307506),(531,69218862224589580804358277),(532,4058707082415199346702),(534,67102393575575842152267846),(536,9076640358012275703970),(538,13893091482),(539,14430101694),(544,74357719596932352993378470),(551,67623992074276),(554,468430991934283783),(557,963850594338021462),(561,468430992672677956),(567,15101075598),(568,1044961022799421613),(573,136903627808964),(574,118761551593620),(578,34088551882774),(581,14430150837),(586,17614360195764928077464281604348329988),(587,549493036447866899),(589,122060287959238),(592,1008892638194090080),(595,8043753310768690528389),(606,963863238788849750),(607,137455463948478),(608,2150190453584401461496005454520324),(609,8301998720048258031644),(610,8191178622027722629265),(611,1121531562515169473),(612,137454457438398),(613,137453652074683),(616,243207025671061508),(617,32039412254148289580023812),(623,468396903785209861),(629,68010121097625910757654649),(630,32040113316027221618032706),(631,1108009218089877719),(632,8486515701484524347494),(633,123709353992385),(634,1121520016770654415),(638,17614238553307437315318011542511124512),(641,123156577296424),(650,14295670947),(653,2150098845719447346883892655210500),(654,468430990793498671),(655,12953551031),(657,490925348289355796),(658,1153045214564909201),(662,136903627808916),(665,490947890223923237),(666,815247201609728157),(667,127008962699471),(668,3837377666631099293704),(671,1117016417612955768),(675,1062977070777794724),(678,1071984270166614182),(680,122105418783589787157012497),(681,16616688747296235092697038377055305734),(683,127008962691265),(685,7181353014),(686,131407277514886),(687,869292045734486164),(688,436884902009708561),(689,1062977070777933987),(692,71939646596776409890603142),(693,136354408792184),(694,108311090102342),(699,463926291520200745),(708,116558702321748),(710,6107619398),(714,123158187909184),(716,33550569483644323670048772),(717,945856537599049875),(721,851233660249382929),(722,130856985018558),(723,15503990967),(724,3837314625581896466439),(725,19647332235249081842475045),(727,57181383442509),(729,1639370194458083372),(734,13540410107939457957927),(736,201218077802542),(737,201218077605934),(739,3910993502292410728487),(740,1031417234407358513),(741,14228357217),(743,1044962122311327951),(744,1044962122512392367),(745,981900731069595794),(746,137455463948463),(750,1108013614391238818),(752,35737685082148),(753,16711950505),(754,968374535735902355),(755,86321596096652),(757,117110270566547),(760,122602459422802),(761,1035913684323213340),(774,138001461469350),(792,7084360466805931802764),(799,8265096174670315257943),(802,3837377684775725506565),(803,1108007568553853107),(804,14496997533),(805,118210453323933),(806,1153058410315055285),(808,1153058410315186389),(809,13540387584995666542658),(818,123155772080213),(819,110621177075235400071102534),(824,140753462083774),(825,32038895677778925147488278),(828,135254628827351),(837,1751936540138848260),(838,123709555343553),(839,1769950938648330244),(840,815247201072857245),(841,1787965337157812228),(842,66527634972742),(843,604184865318429917035959107732),(844,1823994134176776196),(845,3318039),(846,1842008532686258180),(847,945855437886095507),(848,31435871731116694447652880),(849,3318025),(850,35737349365777),(851,3318029),(852,3350797),(855,3252501),(857,3318037),(858,3350805),(859,127556302217379),(860,14315123785353289572356),(861,436884902143926289),(862,3350807),(863,468430989786751023),(864,1031444175261311109),(865,74961592098329422049026168),(866,1153056758966878370),(868,136904768676021),(869,3837386691975114801231),(870,3136216737647807332357),(871,3350817),(873,3219749),(874,3252517),(875,47834259185671),(876,486424497910882324),(877,3350821),(879,3252519),(880,495453140528439366),(881,15089914069593136513070),(882,382836208453361669),(883,1769972931565568044),(884,136354475212885),(885,1783483730447679532),(886,47832917008403),(887,1819512527466643500),(888,1842030525603495980),(889,32038895664264827462058000),(890,35737819324436),(892,8449613206687674122437),(893,32644834507272614939369522),(894,14499618272979467206722),(895,16711852180),(896,9076694401208408096917),(897,1044962122244161712),(898,2150158270771006118245676999958572),(899,1035927981732978822),(901,57180980633668),(902,67076987822125),(904,144297005566904261862805316873531551170626),(905,3318085),(907,3252551),(908,14942340130748496445506),(909,99515802632276),(910,14610298737421724516418),(911,15101264079),(912,544994385696464934),(913,1121520016569147575),(914,2150098843603716459575852614696964),(916,617050326775963686),(917,32039670517597262464794668),(918,3837377677627557847081),(919,12953509949),(920,1031443076219510932),(921,80273342496875),(922,756685010740740136),(923,1026900988382969956),(924,954843394345042004),(926,864771401797632064),(927,302090316577803481804960055340),(930,454910295165706269),(931,6678505070088999305356),(932,963850593599782998),(933,819735405523927094),(934,65289853040595266649366569),(936,1035908187637710950),(937,1008886589873487968),(938,17613609744132201508398340241426006020),(940,657604719426961424),(942,7822234720708013490204),(945,53332421566486),(946,17181712567),(953,140752589406319),(955,544992186539229222),(956,262473816915472123455556984870),(958,9187523501481603629142),(961,1098997070629675155),(962,468427693399597064),(969,14899699869),(971,544996034964398118),(973,112711687184529),(974,9187491950988330967080),(975,292768064330965033),(976,9150598490336890814584),(977,16711876777),(978,136902150996125),(979,65289853040595266313822249),(980,3837377668281373466665),(981,73752998423698609201070285),(982,2150098844208105591415719610859524),(983,1126036810940031166),(985,15504023718),(987,17181450428),(989,544994935452770340),(990,17614035674735994035076545214391926788),(991,10939736169),(993,16712114391),(994,1121522765549723795),(995,140750441693341),(996,35737819324452),(997,127558651486415),(999,3984965149812209393700),(1003,2150098844208105591414070947512326),(1010,140754267463870),(1012,1099003118145413268),(1013,549702203634681753770912809105),(1014,963875883843239997),(1015,981897982155816976),(1016,9445859000901902663855),(1017,1153058408905769175),(1018,14497259572),(1019,140752992084130),(1020,116559507628072),(1021,122609238081576),(1022,17181712600),(1023,16845906103),(1025,135252212498579),(1026,1117012568181407864),(1033,120407060545676),(1035,74357129116419977431015494),(1036,13893091473),(1043,7248248891),(1046,1695937),(1048,46732935602205),(1050,9445804950009323200717),(1051,1130522268021588116),(1053,35738289086496),(1054,7969952806079831261316),(1055,1153045214161862696),(1056,7248289851),(1057,100617260728482),(1060,1116972980930379896),(1066,9076870067983295602854),(1077,292763115588919313),(1079,126459139006569),(1081,722988418703555085364703068164),(1084,855779597047955593),(1087,12885778485),(1088,56631157776466),(1089,468427692258238472),(1091,108313439240333),(1093,56631157776406),(1094,140753462083795),(1095,67624126308374),(1096,127008962691278),(1097,137454457438401),(1098,7859128224801036189853),(1099,846776246285262988),(1100,123709354033333),(1102,3837386691972967055367),(1104,7248240693),(1105,123709555400897),(1106,1499175),(1107,1499302),(1108,468429892288282644),(1109,1499314),(1110,4501284810151336271898),(1113,797218504884690982),(1114,81919253839900),(1116,12147990664),(1117,468427692124217361),(1118,30240126828564),(1119,1121523864994103479),(1120,262470492037476332793191841836),(1121,136904834859108),(1123,114358941220999),(1124,117110606307475),(1125,463926292661051433),(1126,17181450416),(1128,17181368415),(1129,12752183474),(1130,98531291680774055686422596),(1132,118209782366374),(1133,125358352932996),(1135,1040450275608510599),(1136,1098995420221563028),(1137,1035933475532513344),(1139,15101051022),(1140,14161469606),(1141,12282380454),(1142,382843355748802580),(1143,136905573990593),(1144,123709555318977),(1145,122059683848382),(1146,292763116192899092),(1147,32989040254996),(1148,9150616485492067303544),(1149,105007051849766),(1150,495452590638030889),(1151,16711983320),(1152,114360954527880),(1153,53332622712849),(1154,936845489248239751),(1155,1071984270166646950),(1156,3837233538248413872133),(1157,815248850206040209),(1158,32989040255012),(1161,34088551882790),(1162,15101255825),(1163,436884902009765905),(1164,3837377660034230853670),(1165,127008492757182),(1166,54431530385428),(1167,468429893093924934),(1168,1153027619761176733),(1169,100616857993255),(1170,77380034150470326601253037),(1171,1153052362061512877),(1172,123151745204276),(1173,57181383041069),(1174,138000387637410),(1175,35737685065760),(1176,9445804950007846592688),(1177,1062976521022120100),(1178,1153027619291414685),(1179,454892702174330888),(1180,262474118076930293647676858374),(1181,9224480040024209342598),(1183,4464607518426269147177),(1184,436900846203306001),(1186,468427692258435089),(1188,1121496924207546530),(1189,4058752127206357917734),(1190,486445941139210300),(1192,851279847053607069),(1194,14698586269),(1195,1098977826827509908),(1196,8707800064226497896593),(1197,14905446623357811671084),(1198,1126035162746544318),(1199,30240126844950),(1200,9076834030941080535188),(1201,8560320698775009263749),(1202,391851654649405462),(1203,3837386685926122905641),(1204,7674638263315883761806),(1205,936843840786145422),(1207,1013406133157740684),(1208,959364587702091923),(1209,8052374130474456311964522525278231),(1210,135255903944891),(1211,14698397853),(1212,15101075632),(1214,15503991003),(1215,8523395679932774629508),(1216,12819292332),(1217,29140413947945),(1218,113260906021007),(1220,468400752277372935),(1221,75868876875959185482023074),(1222,9150242665829321703544),(1223,140752589643992),(1224,118761551200325),(1225,144296839149656702550584573363150118862852),(1226,117110136520868),(1227,136904768676053),(1228,33249297426088228964261943),(1229,2040037),(1230,140753998930110),(1231,86321663098964),(1232,846771848238760081),(1233,123709488251078),(1234,1044962121103188144),(1235,8301904131263621775508),(1236,123709756711093),(1237,1153058960070942910),(1238,3173137230899041058820),(1239,454893802491289620),(1240,136904298651829),(1241,138000857333908),(1242,116010624778388),(1243,468430991665971238),(1246,140752589619407),(1247,1153056760980685022),(1248,125906363785349),(1252,463926292795285545),(1253,1153045214162247887),(1254,140752589619405),(1255,9076870067985174544455),(1256,1769605),(1257,53332153065504),(1258,144296838723723621971026709771024144056324),(1259,4464575966839121977352),(1260,1013416031312691357),(1261,9224444015624163000482),(1262,2040021),(1263,1108019661034135700),(1266,56630687973398),(1267,136349911810133),(1268,122058542801031),(1269,1121513419298078901),(1270,60480052568151),(1271,124807187701924),(1272,140754267463902),(1273,124806717800596),(1274,118211795779765),(1275,4464566955791106752548),(1277,15571148963),(1278,468418346275381265),(1279,495453140528324646),(1281,118761685704839),(1282,752158319288500311),(1283,135252212621487),(1284,495453140528414807),(1285,127006345191605),(1286,9076870056987641700422),(1287,100617462055074),(1288,1013406682913538184),(1289,846767450192248965),(1290,495453140528439383),(1291,468430992874070054),(1292,1026879545892315177),(1294,609138439122582330599483760816),(1296,9187491977383724376245),(1298,59380540940373),(1299,12953510054),(1300,819740898450972726),(1301,9445840973306166345890),(1302,1499317),(1303,1153048513099432098),(1304,9261364533069014925476),(1305,122060489080989),(1308,56631627538470),(1312,2150190453584585897409895756611588),(1314,106115489988671),(1315,4058752127208773836841),(1318,32040076422541273222185026),(1319,125355600846953),(1320,968371786755506323),(1321,118209647952019),(1322,118209647976595),(1323,116562259910788),(1324,136903627808925),(1325,122058542555271),(1326,3837386691973973729321),(1328,391843407506776071),(1329,140750441906352),(1330,6494033123002691993736),(1331,1098995421161226261),(1332,876604),(1333,3910998008641286946860),(1334,8412674679793524318365),(1335,53881573171255),(1336,1126030763626258622),(1337,12953551024),(1338,743151115872550920),(1339,15235268791),(1340,9150611998933997396054),(1341,3837386676580274069545),(1344,47832447107091),(1345,468430992672219143),(1347,1035951067718557792),(1348,468430992672809039),(1351,77379443278135985015545897),(1354,8032106581893267862889342724923406),(1356,108312969494662),(1357,468429891147636772),(1359,549493036313624597),(1360,468400752277233669),(1361,14315123789751604518916),(1362,122059683774639),(1363,14496997523),(1364,140752589611213),(1365,113811265822860),(1366,114905944981512),(1367,269902968788186869195566759980),(1368,1153049061915754605),(1369,1108013067185963174),(1370,14905446628855839596585),(1371,1035927977974374454),(1373,1026943868463816800),(1374,3910993502292410744876),(1376,35738087776288),(1377,1108016365452378302),(1378,140753462083777),(1380,468430992873914404),(1381,463926292258414633),(1382,32989308690452),(1383,1040457413842886675),(1384,77380329325404802447556806),(1385,468410098126192657),(1387,34088820334630),(1388,454899300183744553),(1390,292763115857453076),(1393,959366236432547868),(1395,14942340134597592465474),(1396,1040435979809603719),(1397,923341288241266833),(1399,114360954527884),(1400,123709353427077),(1401,35737148137504),(1402,463922444504588329),(1403,130307430326404),(1404,468430992874135631),(1406,3837386691975785865248),(1407,463904850171019311),(1408,463906499438460975),(1410,468430992672694351),(1411,215511728767022),(1413,1071984270166999238),(1414,292766964148076561),(1415,67077457584181),(1416,140754200461527),(1417,127006546469026),(1418,468430992404308006),(1419,16712106209),(1420,140750441906359),(1422,15504023750),(1424,9445746397715870761134),(1425,1044961021390258340),(1426,16711983329),(1428,16712007896),(1429,1031444175731146949),(1430,140752589668557),(1431,14496702599),(1432,544991085618315332),(1434,127558852591782),(1435,1581232),(1436,12953567420),(1437,12953510066),(1438,124808865153093),(1439,124808865546388),(1440,7674638263315883761800),(1444,3099179116718851145732),(1445,15101239444),(1446,10537279621),(1449,468429893161099300),(1450,56631627522084),(1451,51682885427219),(1452,20272877106370138091793196425368715270),(1453,15089819494550180372486),(1454,463901001544704022),(1456,1783483732259881026),(1457,10773389486384832880644),(1458,136904097587413),(1459,1008923424519667808),(1461,119311306784854),(1463,1031427680908943508),(1464,136903760986196),(1465,10939580516),(1466,1117015867253227668),(1467,15101255878),(1468,1116979029250982008),(1470,15101264080),(1471,1031423831812767891),(1473,292766964349378577),(1474,1114133),(1475,17181450409),(1476,1581225),(1478,864795043847962779),(1479,972858890352377924),(1480,262463237744553761983627837444),(1482,140753462108350),(1483,17181565118),(1484,1031447471111061600),(1486,1108004270019068111),(1490,122406174444905658178486278),(1491,136904768757953),(1492,2040039),(1494,454896551404675113),(1495,30240126771220),(1496,1126035162746331326),(1501,9076870067984973611171),(1502,2028404386586195586886435954900998),(1503,923334691171475592),(1505,1117020816129425449),(1506,1013406682913554568),(1507,1008926177124515936),(1509,15053020599039044452418),(1510,122105418783588137889505312),(1511,454892702644117512),(1512,140750239948895),(1513,16712106216),(1514,32038895664264827327799312),(1515,1130538761300140230),(1516,9076870063036634284222),(1517,468427693399597124),(1518,999917878962176183),(1521,130303739011220),(1523,105565263495222),(1524,56631157809239),(1525,119687567288493311217205314),(1527,633882727927933085959997407254),(1528,959382182505652357),(1529,9076870067985173766183),(1533,131398552559703),(1535,136903425556564),(1537,29139474325533),(1538,9933299847),(1539,105009199374355),(1540,468396903785332741),(1541,463904850171043881),(1542,97926828761958442332684358),(1543,3837386668332997222408),(1544,118780872779649556926545964),(1545,1108020213407473862),(1547,1026926276277772352),(1551,74357719601440902302318798),(1552,3099179117818564100100),(1554,609138438938087832522307698696),(1560,35738289086512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a41cc677079d 0x136c3bd40f181e2 0x211626a87d901e6 0x21865cb899d0475) (w 0x2302159c2b3004d 0x1bfc3ec48859082 0x1d1a37fc84509aa 0x25439a40ff81fe)) (q (w 0x8dc12289690102 0x47c090832f0676 0x2143cc813d0286 0x50412f814a8103) (w 0x254059828b0242 0x20407e80eb0e6a 0x206042879915de 0x1eaa075c6051461))) (q (q (w 0x8a422742378c52 0xc6c119837b161e 0x8ce19c80268453 0x9a0cbc197004d) (w 0xb4c013418b8316 0x97e16b8026848b 0x9a169c2d5004d 0xb6401340f981f2)) (q (w 0xb46168802685ab 0x9a16bc897004d 0x3a401340fb81f6 0x396072802681d3) (w 0x9a07ac0f5004d 0x189c01341018202 0xc6e316802685b3 0x9a19cc62b004d)))) (q (q (q (w 0xabc01341918322 0xcee15e833e855f 0x9a158c2b1004d 0x64c01343318662) (w 0x6660cc80268327 0x67a0cec19d004d 0xaf40d1419f857a 0xcfe4ef80268347)) (q (w 0x9a227c951004d 0x28b401346279442 0x18b64fa80268c57 0x9a3a3c957004d) (w 0x281c01347ab941e 0x22264f78026908b 0x9a44bc9f3004d 0x20f4013489b94aa))) (q (q (w 0x227e5bf8026907b 0x9a457ca6d004d 0x2b8c0134895912a 0x22de5b780269163) (w 0x9a44cc899004d 0x1c6c01348c594a6 0x233e4ca80268e37 0x9a34fc69f004d)) (q (w 0x2401340ed81da 0x122e24580268013 0x9a01bc037004d 0x2a9c01348d79216) (w 0x23965f8802691bb 0x9a485c9c1004d 0x2f9c013490f934e 0xdfe1bf80269223))))) (q (q (q (q (w 0x9a29ac535004d 0xd1c01346918d22 0x23e647c8026868f 0x9a20fc41f004d) (w 0x282c01340a98152 0x145628a8026927b 0x9a4a1c9b1004d 0x1b2401348b99172)) (q (w 0x18c615e86308d93 0x9a1e3c3c7004d 0x5bc013494793d6 0x2326464802682df) (w 0x9a019c033004d 0x11c401340a38146 0xd8615e836088e3 0x9a4a7c9a9004d))) (q (q (w 0x26cc01342138426 0x254e4da802692a3 0x9a380c701004d 0x104401343d587aa) (w 0x42608480268823 0x9a1a5c34b004d 0xab4013475d8eba 0x19363268026855b)) (q (w 0x9a130c261004d 0x192401347eb8fd6 0x9e07f80268c93 0x2142040c2bd0101) (w 0x19e207fc8571752 0x6e442e42bd895a 0xd8434487c68373 0x20243da81090546)))) (q (q (q (w 0x1f1e3da80a88213 0xe0a487c0f1121d 0x6bc42e835b1626 0x4243ed88090f6a) (w 0x243a4abc3130d02 0x138426189571226 0x212c40487b50626 0x255e3da815e921f)) (q (w 0x1c940f1847514dd 0x260c5d681ad0d3a 0x302c47b80d901a2 0x243c4ab82a31226) (w 0x212c404882f10be 0x2172487c1090fb6 0x25b63da81af1626 0xa84149865d0621))) (q (q (w 0xcd41c1896d05d6 0x20243da84e10986 0x1a0408487db1096 0x2a7a188c90f0682) (w 0x6bc32c8b5b03c6 0x2eb41758725035a 0x23dc06c80d11306 0x20bc42f83110546)) (q (w 0x4243ed884b1012 0x78c189838083c7 0x78e48783410d02 0xa42188c8b30709) (w 0xb043c9826d065e 0x10c27f846f0ce2 0x2c82148c6810f6a 0x29ac27f8a330492)))))) (q (q (q (q (q (w 0x217c1b480d111ee 0xb841b087db1306 0x243c1a0895703c6 0x212c40481090d02) (w 0x11bc37289ac88df 0xb844ab83610522 0x1f6c487834103c6 0x212c41788090212)) (q (w 0x36436682cc8213 0x7a45f983e481b3 0x13844ec84c283c7 0x4263da884b0212) (w 0x42425982570a41 0x216408484f30d12 0x24843a287888523 0x188c42d85970fb6))) (q (q (w 0x1a1c1c58627041a 0x218c25b877d0e46 0xa4642c87b50522 0xb8632e82b10c41) (w 0xd8622789a10a69 0xcc6158833105a9 0x113a1c5c3170dc5 0x1a620a8c7eb02a2)) (q (w 0x2972237c7251312 0x15ec1df82e70bfa 0x8b414044f3835e 0x196c280866a8503) (w 0xd2c5ee46218c72 0x180c309825e8c4f 0x1b3626187948cbb 0x16ca371c3a11535)))) (q (q (q (w 0x1b9658785b38812 0x2022391c9571039 0x216c3ed8ad905de 0x2c5a177c8630bc6) (w 0xbbe43182ef05b2 0x1f1c2f181630fb5 0x1a1c42d8ba910ba 0xbbc40e82911012)) (q (w 0x218c59288630a1e 0x218c5b887a282c7 0x1a1e11a86b885df 0x58c42c84d505dd) (w 0x1ae626a8b7085df 0x21741e788cb1095 0x19dc17787db1752 0x2eb4404474590c6))) (q (q (w 0xc7c3ed885b0e8a 0x1ae432742ef85de 0x58c42c862f0b22 0xbbe43182ef0c46) (w 0x218c4258b710fe9 0x193633b864c8c9f 0x58c35cc4d510b1 0x97a177c2ef0c9e)) (q (w 0x2dc4477464f82e6 0xbbc40e884b0c4a 0x58c42c84d710c6 0x20743da87a482c7) (w 0x58c3c4886305de 0x15ec0dc8a7882c7 0x244a0dcc7db0c86 0x1e22177c25504b2))))) (q (q (q (q (w 0x1d1606680f3175e 0x23dc0d780cd0621 0x2c4c18981b910ba 0x19fc1c283810512) (w 0x1f6c1ad82dd0f6a 0x1ed40af8b8902c6 0xc4615989708373 0x2b4a3bec0f90e92)) (q (w 0x1d2460287690b0a 0xb444648173033a 0x1e8e0b1872301f2 0x1d242348b8d0d3d) (w 0x15843b48c050efa 0x6743fa84b310b2 0x1c8c1b480f9047a 0x21623bec7a30626))) (q (q (w 0x9f408984b3122e 0x1e963a48c050ed2 0xacc3d283b111c9 0xc4c3be895304be) (w 0x1c8c07c83390f46 0xdc25e810e8e47 0x1c8e07c87230fb6 0x1d246028ad30ed1)) (q (w 0xb4c0b9819d0566 0x1614189833905a2 0x3c43f6477d82c6 0x12e23bec3690efa) (w 0x164c01e47a3978a 0x1f6c0c988b71112 0x1c8c19c83130efa 0x216404a88e68efb)))) (q (q (q (w 0x5540ab83410ed2 0x1e242e4837b06e6 0x64c3be80f10822 0x12f40878037097a) (w 0xacc3274037806e 0x43c02f845b03ce 0x2cbc03787a2897b 0x6bc25e8411012a)) (q (w 0x2064448858510ba 0x9bc13e83410ed2 0xce4321837b06ea 0x1f6c3be81630e46) (w 0x146405a45c9806e 0x744131825d02a6 0x74604a83d300ba 0x10404781990a95))) (q (q (w 0x2bc05a80bd081e 0xd04473408f8672 0x14bc047826f06e6 0x55c42c801503a2) (w 0x1bc60280f10f12 0x1c8c0078095165e 0x217200ac0370efa 0x12f40d281af0f66)) (q (w 0xdc3ed83390b0a 0x54208408f82c6 0x562e482dd011e 0x54c028826d0b49) (w 0x1e241a084ff1172 0x15840aa837310b2 0x172400a876904fa 0x5601b87db0efa))))))) (q (q (q (q (q (q (w 0x1e240d287291171 0xdec1a0815505e2 0x25ba028c27d06e6 0x4e40d282f104d2) (w 0x12f422d869f089e 0x43c5ba834b05a6 0xabc19c87b501e2 0x21742bd80510ed2)) (q (w 0x1f6c00a88090066 0x190c391877d006e 0x248c25e408f82c6 0x1ed403784110e8e) (w 0x1443b482af0672 0x2024019885d0af6 0x1df401b87db002a 0x112411c40af82c6))) (q (q (w 0x29dc2a540bd87da 0xdcc0f2834102e6 0x2c4137803b0082 0x1740d28453016a) (w 0x21742bd80bd07a6 0x135c42c403b82c6 0x43c20880950076 0x212c4858339015e)) (q (w 0x21742bd80510ed2 0x1f6c00a88090066 0x58c391877d006e 0x207200ac08f0f12) (w 0x234a01bc0150372 0x20743da82af0146 0xdc4044015802a 0x5ec2d94015802a)))) (q (q (q (w 0xde107829f1142 0x202401dc63b03f5 0x19fc3da835b0372 0x1dfa028c81d0083) (w 0x119c2e9405d8652 0x17644ae408f88d2 0x183c56140a3933a 0x2c61af866c815f)) (q (w 0x6a205ec31f0db1 0x4e631d83650cfa 0x182c47041a989fe 0x19f459688608373) (w 0x7461b2863b09fe 0x19d43f085bf1429 0x14cc14f41fb8992 0x9d41a684890602))) (q (q (w 0x2ac1ba85171662 0x20643ad81590886 0x1c24354823b00fa 0x2f6c38c83eb075a) (w 0xc7c3ea87e30736 0x1dec4aa80a10fa6 0x1cd42418021099a 0x1c3433484d900ae)) (q (w 0x181430b86550c1a 0xb740a9809103f6 0x1e6431d835d063e 0x1f7c07985eb0fa6) (w 0x136c1b2877b149e 0xbfc0e887dd0fb6 0x234a03ec7e70142 0x24607983ad0372))))) (q (q (q (q (w 0x2ba40d28a390fc1 0x2ae31d836505f6 0x2ac15083f1058d 0x1fec04887350086) (w 0xd7403e831f09ca 0x1f4c31d83650f32 0x1dec2f584730fbe 0x2840e887dd09b6)) (q (w 0x24633e883e80fb 0x242055c67d0189 0x65c16a40918966 0x66416a40c58466) (w 0xc6c3a38842832f 0x1f44157879901f2 0x74605087d28373 0x7420fdc79906c1))) (q (q (w 0x8e604887dd1206 0xd9c40c879b0475 0x8e43ad895503f6 0x1f7426d877b01f2) (w 0x115c36b42398122 0x841d68355078e 0x27a439a425d87fe 0x2fac1f582bf04ba)) (q (w 0x13943ea87e307fe 0x2aaa12ec4e709d2 0x2c32134c8d700fe 0x2a9411d426d8716) (w 0x13944aa836704ba 0xde413a838a84bb 0x1c641f580c306ea 0x89c3ad815909b2)))) (q (q (q (w 0x139c12e853503f6 0x136c3bd823909d2 0x1f8c07c81b903a2 0x2443ee87d50f32) (w 0x1c6411187628373 0x30c015843f0dd6 0x1f2447b84fd0686 0xdd4497824d09b2)) (q (w 0x2aba0e8c31f02b2 0x13344e9807d0a62 0x7443e88abd104e 0x8a44978375049a) (w 0x1f543f1815909b2 0xc7c04887dd0c86 0x1f60dc80a10fa6 0x25a2040c4510101))) (q (q (w 0x20643c9832b0516 0x8ec3fd80990896 0x1e6403e875b0102 0x136c3bd89550372) (w 0x1f6a03ec0910fba 0x1c2a03ec07d05fe 0x1bfc3ee40818736 0x1f603e87e70122)) (q (w 0x1c7c11d40918ff2 0x2aa431c84ad057a 0x24604887dd0cfa 0x1f64095879d0fcd) (w 0x12ac27740a180fa 0x4ac28141b98c66 0x1f43ec80910fb6 0x1f7405087da80fb)))))) (q (q (q (q (q (w 0x24403e87e70dfe 0x244c025848480fb 0x246078833e8097 0x23b2036c90300d9) (w 0x11d429940a1863e 0x28605082c303a3 0xdf20fdc3b916ed 0x36a11cc3e70836)) (q (w 0x1abc38b83cb000e 0x29405340db96c2 0x36c00083ca814b 0x235422280a506fa) (w 0x2d8437e87170e4e 0x22344d140a5899e 0x2ea404640a78b8a 0x11bc377408d900a))) (q (q (w 0x304206dc2dd0112 0x30424286dd068a 0x30615180070176 0xb9411dc46113c9) (w 0x97616e80891326 0x9fe37b815504fd 0xdcc37682231692 0xefc12e896506ea)) (q (w 0xb740448b0108aa 0xd141a180da857b 0xbee04a871a81b7 0x1ea2180c6390d89) (w 0x11dc566434b8dc6 0x47c528434d862e 0xb8424c897486ab 0x201a170c3310f12)))) (q (q (q (w 0x135407f43ad89aa 0x201c09588088797 0x1b0459143d39016 0x26140a543f18026) (w 0x82403e414b886a 0x1046008815e8413 0xd6c48d803f0ea1 0x12b446e84f702be)) (q (w 0x1f444f88648837 0x57a21ac5850afe 0x104208841b0f72 0x106e2bc8a7a8823) (w 0x10fe303861d05a5 0x1f2222c01702bd 0x64c03e42998532 0x104622284108327))) (q (q (w 0x172a222c6130c8d 0x5bc0af44498916 0xfc3e0416f8892 0x10440b780408893) (w 0x104626a873882df 0x39607282b304bd 0x240446b8b410a69 0xb440b5815e88af)) (q (w 0x91c14488cc88cf 0xa2623387cd048f 0x11be01487bf02bd 0x91a144c16f0512) (w 0x119c1448ba90892 0x11d628a87b08513 0xa2423a824708cd 0x83442b42478cfe))))) (q (q (q (q (w 0x5be237816e8513 0x279a038c07100f9 0x5be12380f102de 0x2a60b784750151) (w 0x22d405484db1099 0x2a60b7824701f2 0x2a45d4844902bd 0x57e5c3807c8153)) (q (w 0x2e9a0b7c59700f9 0x18bc5d484490bba 0x91c26a8866848f 0x1124270878f126a) (w 0x1eba123cba90cf6 0xd6c2f8867b043a 0x91c22c8ba90892 0x91e2f1807c843b))) (q (q (w 0x6e44e58aa90119 0x2a45d488cb10ce 0x12bc081807d0d0a 0x236321821d02c6) (w 0x131c04687f310c9 0x58c25786850c66 0x23626a8643043a 0x40e2578ba90f89)) (q (w 0x2c4210ec9c900f9 0x190c0b184678f86 0x2e2410e446f8d0a 0x834403864301fe) (w 0x2345ff808d08de 0x202c5d68864811b 0x189425a88ee843b 0x81403e408d811a)))) (q (q (q (w 0xefc58e8866840b 0x5ec432846f8772 0x19fc547886688eb 0x36c1a0881f1236) (w 0x10040ed81df1226 0x1394082868b0e1e 0x5ec23a848f0926 0x21a416e808902f2)) (q (w 0xa8c4c18a610b0a 0x2d7426f82228913 0x126616e8089035e 0x17144488b131261) (w 0x12f62c3867f163a 0x219c3dc8b1314e5 0x207c18986eb0932 0x22f409b890d053e))) (q (q (w 0x260c2c288690bc2 0x12f440f44998546 0x76c0ef891301b6 0x1c3c52e840110ce) (w 0x17ec230868b08ea 0x5e40bd848910ca 0xa453089830932 0x21a416e8089090e)) (q (w 0x11d62c282a30f72 0x141c2e786151125 0x126628584148913 0x131e33f87b90fed) (w 0x1f3a18ac3151225 0xac61044d782f6 0x13f6242804b09df 0x1da43ba812b0ecd)))))))) (q (q (q (q (q (q (q (w 0x47c074813e8a07 0x141e259898e81d3 0x24ca28cc39516ed 0x159c2938a570bb6) (w 0x112425686890c7a 0x5b454c83990442 0x161c22445278726 0x149e1c985270b2f)) (q (w 0xe4c11084a51145 0x1122252c527076e 0x12cc34645279752 0xe4c20582210b4b) (w 0x149e29387cc8817 0x158c2ed85690891 0xed41c9816d0732 0xe4c1da85970816))) (q (q (w 0xe4c11085a50816 0x1ce4095852682db 0xe4c252874902da 0x8842c786b682db) (w 0x2bac3ac440b8892 0x267c18983b51176 0x1ea4194801f08e6 0x1f42c0816d0ea6)) (q (w 0x14541cd87370816 0x8841db808d1092 0x102c03e416d8726 0xede01f8b72876b) (w 0x5b61c9816d0a62 0x1d720dac6390369 0x13dc12b43939162 0x102e32f84ca84af)))) (q (q (q (w 0x129a0b2c67d02c9 0xfb411b40fd81fa 0x2c631d80b0846f 0x28a1bbc59d06ed) (w 0x167455740a38cb6 0x98600d826087db 0x2832252c5730ccd 0x4413444a78c22)) (q (w 0x8e62bf823884d3 0x100a0b0c17902c1 0x8b455744038afe 0x132e00289ac845b) (w 0x9e616e82791085 0x1f2146c28d00f9 0x63403e428f851e 0x62e0c5807c831b))) (q (q (w 0x1f2141c28300f9 0x162c03e45158b26 0x158e2c7807c8a4f 0x1f214dc29b00f9) (w 0xa1403e41ed83da 0x1de03b807c850b 0x1f203ac07500f9 0x7dc03e41918322)) (q (w 0x6f60de807c83ef 0x1f20dfc1bf00f9 0x71403e41c18382 0x63e0c7807c838b) (w 0x1f20cac19500f9 0x7bc03e41fd83fa 0x7c60f8807c83df 0x1f20e1c1c300f9))))) (q (q (q (q (w 0x7fc03e42018402 0x81e103807c83ff 0x73a03ec20300f9 0x75c0e941cf83ae) (w 0x6860eb81a083a7 0x1e20cfc1d7033d 0xe540da407983ae 0x64c2a441d7872e)) (q (w 0x9040cf42038672 0x1522120c5490a86 0x22e22b4c5150c52 0x2d4a2c5c1ef0346) (w 0x1ce429581730af2 0x164e51c87488b1f 0x1cdc2c78849117e 0x7c40d2816b072a))) (q (q (w 0x50a2c7c1c50ea2 0x8f411f858f01e6 0x1d4a2c5c74b0b16 0x136c066847d0966) (w 0x162c18f801f059a 0xb740c5817302da 0x11f62a7821703aa 0x8f423e8a730e79)) (q (w 0x18b42c9447d83da 0x1cdc0b6847d0346 0x1f241e3447d834a 0x5ac1cb817302da) (w 0x2a458e81a28b17 0x5ac1ca858b0e7a 0x162e52289128347 0x7143a587c90e7a)))) (q (q (q (w 0x8f40c5847d0ea2 0x7b40d28173031e 0x24320d1c1a3047b 0x1f2439e858b0626) (w 0x162c0c9847c8b17 0x6940b981a30ea2 0x24b405841a383da 0x5ac2ac85bf0cfe)) (q (w 0xefc2d681490e7a 0x15e43a480c70406 0x6f43a8840508fa 0x8f40d1874b038a) (w 0xfcc1fc81730732 0x5b40b581f1034a 0x31c1ce8848818f 0x31e0b5839702da))) (q (q (w 0x1dc350843b08ad 0x7b628f873c8347 0x29041628663092d 0x10143a48a390982) (w 0x1eec14f874b0b62 0xe240bd81190456 0x7c6295854f0e66 0x7b6189831f03d9)) (q (w 0x10143a488a51471 0x136c27742038a9e 0x24d211ec90d11ee 0x1cf400f867f0532) (w 0x118a202c31f0652 0x195c25488c11322 0x27943008a6f0e92 0x14ac2d787330712)))))) (q (q (q (q (q (w 0x136c5a4447d8af2 0x11f228fc0bf092f 0x147c0668181047a 0x227447b890d0306) (w 0x11cc2bc852b0546 0xbbc0d985548307 0x80c3a584050306 0x14ac3a9857903e2)) (q (w 0x1d4c1cb816d05f2 0x2d6418f8a6a8307 0x17d454082ef09d2 0x24fc57a8c0b1306) (w 0x11541df8a5d035e 0xbc20f8c2a30af2 0x15a4063818f1302 0xb32063c39902da))) (q (q (w 0x1954058420394ce 0x177c2eb85b70cd2 0x80c0b9854b0b5a 0x1cdc31480c70482) (w 0xe640b6818303da 0xfe01f83970a1e 0xe1c1c283050675 0x120a063c3a30d12)) (q (w 0x1d4c26d801f01e6 0x52439e8299018e 0x5cc0c785ad072e 0x14542b4854302d6) (w 0x31e1cc816d0c52 0xe640c1809b0ea1 0x143c0638737072a 0x143c0c187508137)))) (q (q (q (w 0x26a0b5c0c70e6e 0x1d6204dc16b0ac6 0xa6414d873d1706 0xe8c00f832904de) (w 0x5b41da809b0ea6 0x20dc4f8875082d7 0x33427f867d057a 0xa8c5d7877906c6)) (q (w 0x15fc239816d0e66 0xa8445541838652 0xca408980cd058e 0x14643a481830e96) (w 0xe8c00f857f01a6 0x5b404d87530966 0x31e0638737076a 0x5ac06389790e79))) (q (q (w 0x26e1da809b0ea6 0x1d4a063c2ff0e91 0x12cc01685a9092e 0x1ea416685ff054e) (w 0x11cc0bd81150f4e 0x16b453380bc81a7 0x18a410181730a96 0xc7c1cb80d30e6e)) (q (w 0xe640b6873d0442 0x5ae063809b0b0a 0xe2401f81f10e95 0x9042c387510e66) (w 0x26c1cc816d0c52 0x5e41fd4183818e 0x33416682c7064a 0x12cc00f84810652))))) (q (q (q (q (w 0xefc0c187530746 0x161c2248751072e 0x1ccc1c486290482 0x26c2c2839902da) (w 0x16143d34183818e 0x12cc0c187370136 0x5b41d1801f0652 0x8ac01f874a803f)) (q (w 0x7c3a981830e6e 0x98c0e7401f8136 0x15bc1c180ad007f 0x171433f86371626) (w 0x2b12056c3950732 0x19fc31b85c51776 0xc4c00f8751015a 0x31c243858501a6))) (q (q (w 0x26c0c1873702d6 0x26e031851a803f 0x43a056c2af083d 0xe5c1e340c780ee) (w 0x5b400f80a90442 0x1d4c5bb84ea803f 0xe5400f873909aa 0x34e1f983f907de)) (q (w 0x1d4a0b5c0a90442 0xedc0eb418389aa 0x1ce42c280290e92 0xe841a541d7803e) (w 0x5ac0bd85810e72 0x34a00fc01f03ae 0x104200fc01f076a 0x5b41238753073a)))) (q (q (q (w 0x21245d48449072e 0x10443a940d3803e 0x7c42484b7096a 0x7c594884882d7) (w 0x18cc24f41d782d6 0x2ea42248395072e 0x164c0b5801f1092 0x6bc0eb85910e6e)) (q (w 0x21245d4875101a6 0x18bc326416b803e 0x1d2c4a1818283db 0x5b44a3873902d6) (w 0x21245d48449072e 0xe7439c416b803e 0x11241cb816d0e5a 0x164439b85711752))) (q (q (w 0x1cf4069816b03ae 0x7e00f8849011a 0x34e0e285631565 0x17144fd83950ac9) (w 0x24ac5ea416b8732 0x5aa0b6c1eb03ce 0x18a42a5416b8ac6 0x5ae31b816a8307)) (q (w 0x3120ebc31b05a9 0x31630c860501f6 0x7ae5d4808d1045 0x892101c28f0411) (w 0x2462110c28f050a 0x26e2c189370136 0x7dc115c803003d 0x7a0fbc07500e2))))))) (q (q (q (q (q (q (w 0x4e00e80190026 0x151a00cc4ab09e9 0x67a00ec5b50756 0x152c20b823f0072) (w 0x2024445880e8073 0x8f603a8af0833f 0x90608b8071003d 0xa7c163802b030d)) (q (w 0x1b4c3738319054a 0x280c071801e830f 0xbc2071c11313a2 0x16043a643258386) (w 0xae609282b88653 0x29c2030c06102b9 0x29742df85fd11f6 0x57a19dc1af074e))) (q (q (w 0x3540a9415f8cfe 0x23d43c5434b8936 0xb421c1c0cd0942 0x285a07ac0f50322) (w 0x1d4c15b82f7034a 0x15d431a807100ea 0x8121c3cba910ce 0x1c45b3438982de)) (q (w 0x12821cac113022e 0xe5e089811700e2 0xe5442684e10f16 0x8243838204872b) (w 0xbc40de82248733 0xe76421835f056a 0x1c41d3c16f0405 0x75610b8ba903aa)))) (q (q (q (w 0xeae0b7828f0401 0x186c2cd41d583aa 0x188c2db878b0a8a 0x4341c3886509c2) (w 0x70c3a9816f074e 0x12d442681d50756 0x6f44a441d5872a 0x266c51c8864837b)) (q (w 0xe1e0d28ba910ce 0x39400f80710711 0x1bd21c4c38705b2 0xeae046881f170a) (w 0x804142832b10f1 0x1dc3a9811f02de 0x13843c583ab00e2 0xe5425a884d0f72))) (q (q (w 0xe261c4838703aa 0xe1c1c482db1015 0x21920eac7b903aa 0xe1e0c782db96aa) (w 0x1ee440582f106be 0xe260b98ba910ce 0xeae04687c9103d 0x219c1d5819305b5)) (q (w 0xe5425a884d1752 0x6f21d5c1d502e6 0xeac4058389070e 0x219c3dc81d502e6) (w 0xe5425a884d1752 0x5cc0ca82da83ab 0x12d44268ba910ce 0x8120cac1d5072a))))) (q (q (q (q (w 0x1ee40b783a7037a 0x6f60ca81d500ea 0x6540de816f0731 0x2ea40ea800f00ea) (w 0x20e4465884c801f 0x219c00789c91016 0x2443c541959752 0x18bc41c884d09c2)) (q (w 0x202a048c19505b2 0x2ea443380911392 0x266c432400f801e 0x12d43fa400f801e) (w 0x260c980088123 0x65603880750455 0x2f1a0dec4751015 0x21c045801f013a))) (q (q (w 0x4fc0918121044a 0x3a63dc80e90286 0x9c40d389f710c9 0x14d40b9818b0332) (w 0x21b412487b905a2 0x2aec01441d5801e 0x2b4169884d0672 0x2b6007886d055e)) (q (w 0x55413880c70ed5 0xc8c115c37506e6 0x202c1a281d50f16 0x199442640ad815a) (w 0x8aa0eac0f901e2 0x1e2c315880b068a 0x7540568313089e 0x154a056c2490f72)))) (q (q (q (w 0xdcc3768b01062a 0xd14151821f0096 0x7142b18206843f 0x8240c7839c8457) (w 0x219c3cb88650a2a 0x9d43b580770456 0x1ee4137824f0496 0x7c03a810e8457)) (q (w 0x70c15082b70706 0xdcc1a082f11156 0x7a2115c31f0456 0x28c595424b8b0a) (w 0x28e31485490a8a 0x14a4297855510cd 0x1ac3b588190146 0x21b42c28029109a))) (q (q (w 0x1b3c030424f801e 0x1b9439d87430d16 0x300c2fc82a70046 0x93c0b982c5059a) (w 0x92c497883310ca 0x207c18f83730682 0x2462030c00f10da 0x161c433424f8b02)) (q (w 0x2194030857113fe 0xdcc1288259049e 0x202c31d822b04e2 0x207c056831f043e) (w 0x3c43688691066 0x2b626380618416 0x3c436857913fd 0x131c12c825110ce)))))) (q (q (q (q (q (w 0x1ffc336420b80c2 0xd5c4ff85bf0cfe 0x15ec489880b0c76 0x21b405688670356) (w 0x82c03080a9001e 0x19fc14c8384815b 0x2bfa056c0ad00c2 0x87e43380a90546)) (q (w 0x87c40583570159 0x184263820b00c2 0xbc01688bc80c3 0x2b63738348805f) (w 0x22f447b831902c1 0x87e18c8acc8417 0x6944ff85bf1761 0xd5c59d8a270c32))) (q (q (w 0x131c433857b0c76 0x2a40de800f10da 0x6f60af800f10da 0x22040c38425160d) (w 0x18443489ff1472 0x61c0698866830f 0x34e31d861d055e 0x28e40c3800910c9)) (q (w 0x7140e1886716ce 0x213431d80d305ee 0x89c007886d0052 0x241a004c7b9073a) (w 0x34e2b185c5038a 0x229c0d289b70011 0x260698867077e 0x81a0c3c1c5150d)))) (q (q (q (w 0x242b88187032a 0x26007886d0c76 0x7c3e481d50869 0x804038807502e6) (w 0x207c007886d040e 0x244058571037a 0xecc2c6841c830f 0x5cc0ff805f07ca)) (q (w 0x39400f4195877e 0x7f6038807503fa 0x43a127c2df04b9 0x1f240ea831b03fa) (w 0x219c29585af032a 0x20cc28a856310ca 0x6f440f80091016 0x21b40c38029109a))) (q (q (w 0x17342f64195801e 0xf1c1128af711b6 0x64c0c580cb0612 0x1f2423482b31192) (w 0x1d40b98b67003e 0x654103820100e2 0x1ee40c38029109a 0x6f440f800f10da)) (q (w 0x18fa0c3c0091016 0x7c07284350636 0x21b4038807503de 0x219a0cac1d5001e) (w 0x14542b188651472 0x1f240ea810e83df 0x6f440f820902e6 0x1e2c08f814a83ab))))) (q (q (q (q (w 0x41c5de827b0d4a 0x244c4af87790682 0x7c3b5831f0546 0x1c403a8077032a) (w 0x2a04434883303aa 0x7bc0de881f034a 0x244058187034a 0x484195814a8013)) (q (w 0x207c3dc86a50f16 0x52e137876b037a 0xaf20c3c63b0861 0xa443288670302) (w 0x15c428a856303de 0xac151831f10d2 0x1e2c29a87c90dea 0xa6c3b5826f0d4a))) (q (q (w 0x24142828f0f72 0x6f440f800f10da 0xcac43c8204832b 0x4843e48173032a) (w 0x202c352878b0a6a 0x9bc0de881f030e 0xa6c142814b0ed6 0x2414787b90442)) (q (w 0x2f1c30684be8013 0x1e2c0f48955034a 0x18ec1fa806b04fa 0x74c47541218b0a) (w 0x224404b80950c3a 0x7cc40c81530146 0x4843b5801d0c76 0x240de881f090e)))) (q (q (q (w 0x7600e800f10da 0x10240c180811499 0x10b458785290b5a 0x220427284bb102e) (w 0x742c38867077e 0x6f440f88691066 0x21b400485850c76 0x16c45c8401d801e)) (q (w 0x16a414f82a7074a 0x5ec08a87a909ae 0x18443488330b02 0x21b40de881f063e) (w 0xd7c1794081801e 0x10241bb822704ee 0x18ec2f0829f0542 0x5cc1b2801c8147))) (q (q (w 0x1843dc80a3003b 0x202c2c281bd103e 0x21b4004886508ea 0x740a440a3801e) (w 0x219423a880b0146 0x6f440f80090102 0x76426800f10da 0x161458283c51819)) (q (w 0x24cc38c871310ce 0x21942d684090e82 0x45458786e502e6 0x17ec22f85e11306) (w 0x213400e85ff0bee 0xc7c00488691066 0x3c43681bd103e 0x5d4161873e803b))))))))) (q (q (q (q (q (q (q (q (w 0x89c49689da8103 0xa7c40583770392 0x1ee433080810f92 0x2af41b9408190ce) (w 0x21040ba81e102c2 0x123c27280810292 0x1ecc58e83b909ba 0x15ec43288670b8a)) (q (w 0xa422c80d10b02 0x184434831f003a 0x21b40de881f0012 0x1614004401d801e) (w 0x1ac2040c00f10da 0xc1c006c0e1001a 0x202c051ca8109be 0x20cc3d98033034a))) (q (q (w 0x7404080290012 0x28a090c00f10da 0x18ec19f40a3835e 0x48443380a31016) (w 0xc6c06680091066 0x21b40408029109a 0x1662051c01d001e 0x23f45658a8109be)) (q (w 0x20cc1e48929035e 0x3c436800900c2 0x28c432801d0102 0xbb429c80c28243) (w 0x1acc3458107008e 0x11e54080e10d5a 0x124c1a080af139d 0x118408286ed09ca)))) (q (q (q (w 0x6940d6800d16ae 0x3092006c637008e 0x69429e80478a52 0x5f426f802d0046) (w 0x384006892881c3 0x48443386370b8a 0x20401480a310ca 0x244348833003a)) (q (w 0x3c43681bd103e 0x7608c8724801b 0xbac174870d0686 0x17fc2fb85fb08c2) (w 0x6f440f88691066 0x30c08c86988147 0x2a0417582ed0bfa 0x15bc38681a5060e))) (q (q (w 0x21a441986150caa 0x18dc0de881f0012 0x1c3400e41218b8a 0xbb444785fd0552) (w 0x13241a086ed05d2 0x12441dc84e50242 0x21a441980a30926 0x24a40de881f0012)) (q (w 0xe940348046803b 0x11e2e286370232 0x5f402381a51811 0x36c54a82e6808f) (w 0x2b5a051c1e502ee 0x46613b8ab50186 0x7a4051806b0125 0x1a4c34c88690232))))) (q (q (q (q (w 0x24e419868f0d56 0x28e18b83210e49 0x57432c81310605 0xdd41b9827d156a) (w 0x24c17282e30146 0x1a643a786c70b82 0x41c023869d0d16 0x20cc433801d020a)) (q (w 0x207c004806110d2 0x27244948081037a 0x123a00ec9290012 0x1c741d483bb0e16) (w 0x17dc32b815d09c6 0x2d8c190866906f6 0x21cc0f2806b0312 0x1c5436386d10232))) (q (q (w 0x1a7434586990d26 0xa418388691066 0x207c007886d1502 0x29d42a44047837a) (w 0x1ecc2978587034a 0x6bc48480468127 0xf8c1cd809310ce 0x11bc494831b0012)) (q (w 0x21b40408029109a 0x3e00e8865001e 0x4860d281af1731 0x21940078069008e) (w 0x240408929003a 0x5ec2048376801f 0xb3456e80bd043e 0x24006800f063e)))) (q (q (q (w 0x260de881f00c2 0x14ea006c16f17a5 0x219a007c5b10302 0x57a00ec81f0932) (w 0x11fc3148865175a 0x2a418984650952 0x1e2c19b8300808f 0x334023884d01ae)) (q (w 0x2a418987b911ee 0x202c1ab803a808f 0x192a01dc7b9008e 0xbfc42640478f72) (w 0x2a4023878b1062 0x11c58c880a808f 0x62c104403b8076 0x11e0df8053044a))) (q (q (w 0x2a3c029c4e515e9 0x7041654061877e 0x6bc4a540818ac6 0x1ac13e89d681af) (w 0x52e38086268263 0x12920aec603137d 0x5863bb86e10b7a 0x262a0bbc5871069)) (q (w 0x60e2e28703124e 0x16ec0cd83af01d5 0x141c4de801281d7 0x6262598187939a) (w 0x4a023c0470401 0xa644d2840d088e 0x6562e2897d0ac6 0x17ba053c4f7014d)))))) (q (q (q (q (q (w 0x4c0cdc44d0b72 0x7a053c0a7079a 0x4600d8011002e 0x90200bc4b30a41) (w 0x6e259812d047a 0x4b60c785b71265 0x1c40d6c075003d 0xc942ae8444837b)) (q (w 0x142c1b288ab0016 0x6fe28582148017 0x1a420eac00910b1 0x1dc08b41e18316) (w 0x7ce5df801283df 0x7f621b89770025 0x6f40c6800b0411 0xc9430c82b7003e))) (q (q (w 0xc7c1ba834111a6 0x5a2005c7b1073a 0x1d9c3c3850b0106 0xa3c005815902ae) (w 0x2302005c7b1073a 0xd0c343832d15f2 0x20ec11484d9099a 0x1f2401582a31602)) (q (w 0x7f2041c5790dea 0xa6c03b8341177e 0x55c3b3878709fa 0x1f2437a808302b2) (w 0x20ac429800b100e 0x6b4104400b90a2 0x1a441988285008e 0xce4072851501e2)))) (q (q (q (w 0xa0406140478326 0x1c641c5837b06ea 0x86c57e84cd07d6 0x172c023884f0a56) (w 0x20ac42987b109b2 0x22d406340838af2 0x20c0ac81570ece 0x2144005862b100e)) (q (w 0x68c3c3400b89aa 0x5a60ac81570ece 0x133420e83ed1109 0x8a426c89d307be) (w 0x1d9a0c6c579077e 0x214c0c6815903de 0x5a4041418d9056 0x212c0c6862b100e))) (q (q (w 0x1ec4321800b0972 0x2e26a88510af2 0x2e00584d51035 0x20e0de810d0bc9) (w 0x33425080430f59 0x89c1cb8083021e 0x21a4419822b073a 0x15e401488590f72)) (q (w 0x13843c5831f01b2 0x1a1c15d84948087 0x8a41ba83430186 0x1f2041c7c9063e) (w 0x89c110822504ca 0x1a1c3c98153037a 0xf0c28582bf0682 0x1ee443485310a2a))))) (q (q (q (q (w 0x5cc270878b10b2 0x289203ec6f50f92 0x1f443283a10142 0x364021880b0f92) (w 0x15e4014881f063e 0x1384348878a8087 0x1ee43d588450316 0x11c332407d8c72)) (q (w 0xaa412140a18f72 0x9240c286f10006 0x1a4436d86bd0186 0x16c40b983eb0e32) (w 0x28945a9878b08c6 0xe8426e84cf0a56 0x202c050886509c2 0x21a4419804300fa))) (q (q (w 0xa442c881f0f72 0x2c42688670af2 0x13aa005c1cd0007 0x2ac33e8b2d12ee) (w 0xf0c1a0804389fe 0x130c095831f11ee 0x6a41e9407d89c2 0xc287800b00fa)) (q (w 0x2ac4ce801280fb 0x26400940a18cfa 0x196c23583e08133 0x4340b28012821b) (w 0x13dc33e810d965a 0x1fc40128aac82d3 0x1a4432e8951030a 0x2d840b980f10daa)))) (q (q (q (w 0x2b2423185ad0986 0xe842958a2509c2 0x1ed433e801510b6 0x4ac2bc882f10be) (w 0xc03e800b09e2 0x19f43b2880680fb 0x10c6038b48830b 0x20a021c84b025e)) (q (w 0x10c36680cf0266 0xc7c3e488f70056 0x115441588530c86 0x14d2021c5791096) (w 0x1dcc4cc408383c2 0xbec08740cf8682 0x9bc3b38077178a 0xc3c1ba837302aa))) (q (q (w 0x10c04186cd019e 0x190c0c284ff0582 0xefc2bc87b10cfa 0x1f4428800b1096) (w 0x7341eb400b8006 0x57c00580030c86 0x87c1bb80bc8007 0x25dc40c80128017)) (q (w 0x13c28982288087 0x1f2401582a306e2 0x62c101407d8dea 0x18e40a58b768107) (w 0x1b3205ec01109ee 0x11a099c64309c2 0x186c0da40478022 0x202a0a5c5cf079a))))))) (q (q (q (q (q (q (w 0xfc41f7415589aa 0x25dc0fe850b057e 0x5cc3c589130682 0x13840aa87c909aa) (w 0x14dc02d85630022 0xc3d981c5034a 0x7142a688d882ab 0x6361d6880a830b)) (q (w 0xe842bf81d11299 0x1f2437a84d510ca 0x6320d1c31f0546 0x17140aa81a3030a) (w 0x5562ca80030ac6 0x5540c2c4d503a9 0x173c226801282ab 0x13dc4f886150306))) (q (q (w 0x66a0c6c97d0cfa 0x19ac0588257051e 0x18dc0e285670c2a 0x2c633e85630b8a) (w 0x19f402d81711639 0x15fc0e886fa82e3 0x1f2437a817110b6 0x440c6812b063e)) (q (w 0x4ac05888090546 0xc2b18155031a 0x5540c683d70022 0xc00886430ac6) (w 0x188424480128163 0x131a0aac5c50cfe 0x5c6058800309aa 0x2c40b886810329)))) (q (q (q (w 0xac412f40b18006 0xce4040803d044a 0x4429782ad0326 0x18dc56841718ac6) (w 0x20430a8332832b 0x1384170419b8c6e 0xce401e8081044a 0x14bc58e82ad0326)) (q (w 0x2c42e28563090e 0xf600880030c6e 0x2c2c0e0844f087d 0x68e2b185c5166a) (w 0x158c14281c1040d 0x5ac09288c4835b 0x6b434882250322 0xf441be805f0106))) (q (q (w 0x1e2c07881a30772 0xf4432856309c2 0x135400880030162 0x10340aa403d830a) (w 0xa6433f85c50ac6 0x55631b8170824b 0xc3418281410265 0x17a411087e500f6)) (q (w 0x4c226840d0306 0x19f40c681550f96 0x442e2856312fa 0xf601e80b10006) (w 0x37427e82350d59 0x30606080b18056 0xa0a0c07d0302 0x1dc5df415581a6))))) (q (q (q (q (w 0x54c1108567130a 0x52c4ba80af03fa 0x4427e83410a16 0x172c09786f50f92) (w 0x201c31b85630b8a 0xf440d884d02aa 0x1bd2092c003024a 0x50626d87c90282)) (q (w 0x213442980030a9e 0x55440381251096 0x24d42c44125807a 0x49440d82990cfe) (w 0x49601e884d0022 0x28bc0ca82211249 0x171431b84ff12ea 0x52e33e897d0ac6))) (q (q (w 0x4960088003024a 0x20423682b90449 0xb4421f816b0316 0x66a07ac0f101ea) (w 0xf4407a844f0a16 0x18dc09280f10346 0x21342e580110006 0x440018563031a)) (q (w 0x19242e540f5807a 0x49407a86430972 0xc0a5803d109a 0x2f5c337403d8022) (w 0x302c54783410772 0xee419d40f58c72 0x18e424e849b0c2e 0x55616787ac824b)))) (q (q (q (w 0x3ee07d8a1305a9 0x65a0b5cc1305a9 0x4920b8c3390466 0x12b405e41258af6) (w 0x14140918150817b 0x62e17289728303 0xf20c6ca5b003d 0x15c0e941958b0a)) (q (w 0x187c33a88eb0b9a 0x6d202bc6390c2e 0x7a02bc05701aa 0x161c2e8892d01d6) (w 0x15a06ac4c900b6 0x69448c40578a16 0x132406a860d10ca 0x53c0fe811f00ae))) (q (q (w 0x1e2c1a0801102a6 0x202c285803d09c2 0x75401e858509aa 0x135449440d589aa) (w 0x248206ac0d501d7 0x65e411878f0cfe 0x20820cdc0a91001 0x8d455141a38152)) (q (w 0xaac05d82ea836b 0x16fc52388668383 0x19542fa86750992 0x19a426e8376838b) (w 0x79401281b483a3 0x219437281210496 0x21a411a873b007a 0xe841c8823883c3)))))) (q (q (q (q (q (w 0x2241bd872b09c2 0x1b1c1a2834305ba 0x7140f08869046a 0xd0426a86390a16) (w 0x7020f7c0d5007a 0x117423c823903b6 0x21a406d83a10dc6 0x18e428581c503c2)) (q (w 0x35401e84d50682 0xb74044872b03de 0x216443483450686 0x247206dc0d509aa) (w 0x36c06486451542 0xd0401e81c503c2 0x35442c850b0c72 0x2401e858509aa))) (q (q (w 0x4840f240db89aa 0x1c3433488650462 0x216431c850b038a 0x76e190803d0052) (w 0x36a0f0c67f0075 0x21640f0881f03b6 0x35426a81950052 0x2cb400940d58682)) (q (w 0x18e4337865b01b7 0x2ae055867d09ee 0x2820edc0d50682 0x19f41a084ff165a) (w 0x2024050c63b01aa 0x76e06a812b03b6 0x944ea86f50369 0x23f40f280490bfa)))) (q (q (q (w 0x275c0d78a8f0aaa 0x2e542df85c509e2 0xd04055885f09fe 0xf416e80890cfa) (w 0x4ac0558050804b 0x35409581db004a 0x13dc51540258682 0x4ca024c67d0c72)) (q (w 0x6bc0f281750a6a 0x13fc1608a2f09e2 0x89c02480a107a6 0x143c33e8195004a) (w 0xf4008834101aa 0x126039801e804b 0x54c0218bbf012a 0x142c3af88d704c2))) (q (q (w 0x18ac3bf880b0d76 0x441b9831f0646 0x2862ca8025007a 0x28433f84d50075) (w 0x2860398bbe8077 0x29ec2df83b917b1 0x2192055c63901ae 0x3560f286e30242)) (q (w 0x4860b980f105a9 0x1324302861901aa 0x13543c580ab10ce 0xdcc191831f0626) (w 0x142c01d8025007a 0x2ac26a801c81ab 0x9401d80d5007a 0x3560f0881e8077))))) (q (q (q (q (w 0xd8201dc50b0075 0x1d7c19580f1042e 0x18ac3bf880b0d76 0x441b9831f0646) (w 0xd944004133807a 0xec012813306b6 0x1ecc02d803e8267 0xa840b9816a807f)) (q (w 0x29ec17381e50772 0x76e078816b835e 0x4c21d83d10871 0x21c09189fd003e) (w 0x4fc074876b0116 0xe8444d83610286 0x44195836701e2 0x219c01f88650b8a))) (q (q (w 0xc7c191878b03b6 0x9431c83730626 0xf401d813305ba 0x35201dc50b09aa) (w 0xee01d808789aa 0x2efc04282d708b5 0x3a61b3836081ab 0x235c07880d50086)) (q (w 0xc4c3b48789063e 0xde41b986bb02ae 0x4401d805110b2 0xee0148025007a) (w 0x28a206ac2a31305 0x19f41b9862b021a 0x9401d8c3109ee 0x43431583d2821b)))) (q (q (q (w 0xec28780251862 0x4ce0e6803a821b 0x16fc2e280d709e1 0xa84090413f807a) (w 0x4860d782e703ca 0x13c44be816509d5 0x19f4596815d0242 0xdcc18987ed1862)) (q (w 0x4cc09f83690052 0x9401d810d007a 0x142012c03b09fe 0xa4012810d839a) (w 0x9601e85850076 0xee285805702a5 0xfb40ef83bd07c5 0x21041a6829f0812))) (q (q (w 0x15e267800504ee 0x7440aa85f500b1 0x9dc13880570dd6 0x15e18f80d9000a) (w 0x219a02cc4dd0015 0x156c29884d500ae 0x3ac01e80250052 0x11dc16640eb810e)) (q (w 0x219418f821902f6 0xf426a880b0c56 0xa435c808701d6 0x712043c03d0b0a) (w 0xd0c1b581d10a16 0x207c13b86390682 0x108c154872a81d7 0x3ac06b8a7b05ce)))))))) (q (q (q (q (q (q (w 0x6bc43482dd0112 0x35e40f82770d7e 0x137456584cf0e31 0x6bc40f811901ae) (w 0x21a4433885903c2 0x224012802909aa 0x65401e808705ba 0x26bc1b583c2810f)) (q (w 0x18c3aa40d7975a 0x34423b83e303be 0xee418f80d900b2 0x20cc2988b1d0066) (w 0x7413b827110d2 0x113c4d040338a9e 0x1e2c42287ab01e2 0x1dac31b801109c2))) (q (q (w 0xcc432872d04fa 0x153c00e803d004a 0xa426a8859010e 0x35c07585aa8067) (w 0x9c40f087c9063e 0x21c2a7801d004a 0x202c01e802910b2 0x132202cc4d50066)) (q (w 0x16d4009865b0a02 0x171429b803f0426 0x46411c871881a3 0x35e1d081d903be) (w 0x18c0e084cb05d5 0x384052823903ba 0x1b8c29e88a90bfa 0xa42a783a101ae)))) (q (q (q (w 0x133c26e88691066 0x942e2863709c2 0x2194405854f003a 0x2164019805901a2) (w 0x135401e80870052 0x2ac200ec03d0b0a 0xce2988a251786 0x19f42e2897d014d)) (q (w 0x15c0b4878e80b3 0x138401e801d004a 0x18e00e812b0ab6 0x2f4043c9150ebd) (w 0x9413e8063014b 0x292031c01d007a 0x9401e827d0e5a 0x21a031c063003a))) (q (q (w 0x9401e827d0b4e 0xf42c28063003a 0x12b4092876e80c7 0x9f427b803d122a) (w 0xf400e8063004a 0x15bc1e680da80c7 0x19c430a892d04c6 0x17144be89f100b2)) (q (w 0x19f4137801100c6 0x7427b8639004a 0x216c02b801480b3 0x217c13786430066) (w 0x140c229867d0256 0x9401e827d0c86 0xce00e805909e2 0xe84460805f0471))))) (q (q (q (q (w 0x133c4208a1109ba 0x161c2d6807b10b6 0xcc2e287030bde 0x9dc138867d04de) (w 0x114c095882f10be 0x9f432180590a06 0xce00e8025007a 0x15c42bd870309e1)) (q (w 0x16428184530066 0x9bc01e864304fa 0x4ac086801d004a 0xec01e401d803a) (w 0x9600e880706ca 0x1d9c14580a10319 0x53c0fe811f0262 0x7400883410f26))) (q (q (w 0x4640b54033807a 0x42c1b3869b089e 0xb9c078804d0556 0x2ac4898a7b05da) (w 0x121c42980110066 0xf42e581af0c72 0x2134012850b003a 0x2da012c01d10a2)) (q (w 0xa2c04a811f0092 0x13140a7808b08a2 0xce021879302a6 0x4418f85610ece) (w 0x7401e884d0b96 0x201c01dc62b06ca 0xa2c0504049803a 0x23ac15b82b5003e)))) (q (q (q (w 0x21457788c703a6 0x14343b3801308a2 0x4418f85610a0a 0x213440380490b96) (w 0x201c315801d007a 0x2c437a4049803a 0x275a026c7c901aa 0x6343b3827d00ca)) (q (w 0x86010814f023e 0x13ca02bc11907f9 0x15c34c80210682 0x2a04415885315e6) (w 0x7401e8455035e 0x9a403981f28043 0x5140378a6480af 0x15c0c6801f0656))) (q (q (w 0x98407881510302 0x840ac876711ae 0x442e5812f009a 0x21440d78a8110a6) (w 0x212c01e884d0092 0x124029801d004a 0xf442880251096 0x17c5e74021803a)) (q (w 0x12e44488111109e 0x2cc0a3813c804b 0x231c4cf802504de 0x14340218451010a) (w 0x15843b3850b06ca 0x842e58643063e 0x201c01d803d109a 0xd9449e4025803a)))))) (q (q (q (q (w 0x744038021004a 0x1cec32a86e4804b 0x16ac1a082350992 0x1f2418f80d502f6) (w 0x8400e88530a16 0x1ef201dc03d004a 0x5ec0bc884f159e 0x212c3e4831f01aa)) (q (w 0x8400e88530076 0x1d9a01dc03d004a 0x3144968097128a 0x128c1dc83d1003e) (w 0xf426481530c2e 0x226c00e8011109a 0xd843b340498c6e 0x1241a083670d76))) (q (q (w 0x8442585cb01e2 0xf442680110076 0x74425850b003a 0x1c6427489408043) (w 0x30c375818b0ec6 0x1aec26c8317068a 0x126579827d0ac2 0x98402b80e90319)) (q (w 0x3c4008818111ae 0x1260ac8048809b 0x113c1c981470275 0x21457789050166) (w 0x1414286801308a2 0x1243b388d7009a 0xec01085cb025e 0xf441588530022)))) (q (q (w 0x86012801d109a 0x82012c3f70ecd 0x201c01084ff0272 0x7ec547403b803a) (w 0xec010867d09fe 0xefc425404d807a 0x7427f8a8f009a 0xec01e80210cfa)) (q (w 0x5f405181e8809b 0x9f4569806b06e6 0xd044158853004a 0x212c376867d172a) (w 0xd0401f884f039a 0x13442885c5172a 0xf400e803b05ba 0x10c0210cfa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126458065264680),(2,67),(4,15033172055),(5,30225949688228049144086548),(6,16712106024),(7,468429893160837165),(8,163),(9,14631420108),(10,125908443381812),(11,140752589668565),(12,136904298913999),(13,15101239336),(14,14228070485),(15,9798992004),(16,116556353568833),(19,7859096690806410543156),(20,66527433515093),(23,37936842579973),(24,364799480384324320418199528555119802122245),(25,8191210153272428175505),(27,200115076112425),(28,4949492320208892321053154258362409),(30,14228070440),(31,1040457420823248937),(32,14362878038),(33,112162938003601),(35,125904617898024),(36,2150192938834909580432483828441105),(37,34088551882759),(39,232759024621528839717965176836),(40,14362001472),(41,1004359347591372841),(43,8043573135993176367156),(45,15504023687),(46,819740898182479925),(48,9445201396731224711209),(54,653661660662087081728235585540),(56,9195020328),(58,9195003944),(59,9731907624),(60,648593671881523241),(62,17614299425297165340303998387933741084),(64,1108012517094187048),(65,1044930230432989224),(68,1491011),(70,2040001),(71,117112150016204),(72,16711852084),(73,73752998423686507256946696),(76,119860458823823),(77,17614319630947836504988222104965103620),(84,1581108),(86,3910998008641085620268),(87,130857119236286),(88,17613974827505671848963242545522057234),(96,144296672935307521722383344891734975021077),(97,14905446628856175190060),(99,9933299752),(100,468412297619251205),(103,633893306028854709566088667191),(105,15503646760),(106,30240126902313),(109,1153045214564925646),(113,118761685704861),(114,134151425646644),(118,117108324327476),(119,65289779514858542095024273),(120,10537312308),(122,633892403429671695352441774121),(124,14295408692),(125,9002857882567278895156),(126,8043753310768690602117),(127,116556286443604),(128,117107988668468),(129,16711868563),(132,8301998720050741059670),(138,454896551270432809),(142,48854727042712331440346837525450629124),(147,1026907036435193956),(148,7084400999202511085715),(149,123703179010133),(150,1040457422299570216),(154,25389656068923176257732614),(155,3837170492802037260324),(160,2150187987074752519976177524711464),(164,59377990410276),(165,127008693829672),(166,999888188255453332),(175,1581096),(176,2454434036766052416081886745935916),(177,14362280022),(178,1843407),(179,14610298741271156154434),(182,2150192940042986813777729930002440),(183,16712015912),(184,8449410521610939695156),(187,9445804949459567386829),(193,77380513765823391620268194),(194,15034138709),(195,140752589619413),(196,17181712597),(199,125905692565544),(200,90718635196456),(201,125905154768936),(203,8486326521705490022428),(204,125905692565556),(205,100059853537332),(206,125905155432500),(207,8486466144288517832726),(208,1026915284114505769),(209,125351036977204),(212,1843383),(214,127005338173480),(218,2150183025642303247210969714434052),(219,262460819745340580137078677510),(220,136904298946775),(221,262470492369517728868474404903),(222,9799016488),(223,17181630647),(225,100616522227752),(227,495453140528382039),(229,9076838540037728886919),(230,1843415),(231,819750800901324841),(233,1035923583015108649),(234,15034138720),(235,7859159749997756579892),(241,4990062091780815244786372289306632),(245,16710942784),(246,16711876660),(248,2454434036463599537192352078012457),(250,14497259677),(251,1108013613719822376),(252,56631157776435),(255,792724804889280552),(260,1044931881580167208),(261,262469584494457800642984574994),(262,136903426236500),(264,7248248883),(269,3837386693622905561120),(270,68917036679086797603905577),(271,3959857172),(272,102266460979240),(273,14647106643980540108804),(274,102266259734690),(276,35737685041184),(278,269902968788186869195566759985),(283,1040457422635442381),(285,56630687481875),(290,1098981675118133300),(291,16711950376),(295,2150190459931704790379820694691844),(297,30239925592079),(299,123710025072726),(303,1098976176620339252),(307,118761551593493),(309,140750441865392),(310,123616576058098727105331217),(316,12282380460),(319,980468157966578024442530897949),(321,106114751782952),(323,9445602261083559796881),(324,116560514449492),(326,106114751766568),(327,11879686184),(328,963876435411075158),(329,106115355779234),(331,15101255873),(332,12953460776),(333,11879456808),(335,3959857188),(342,127008962355252),(343,12282388532),(344,12550823988),(345,12013690932),(351,14899454099),(356,17614238573116593564068423191220305964),(360,103365100077108),(364,16712114228),(375,61026586763311),(376,12752183462),(380,7859258839083149697076),(382,73752924623199418168090772),(383,1761493),(392,959353042226012212),(397,16443416628),(404,65289853117156460314665001),(405,12819202210),(407,869298643609600157),(410,106115556941876),(412,16443547700),(419,9113736533434378256436),(421,1035949974583173310),(423,67073766473773),(424,106115691282594),(425,8275485593014081778220100504617026),(426,968371786956832915),(428,15101239453),(430,1108002618603749428),(433,454899300049502253),(438,118751282782261),(439,292764215503224849),(447,999903582894784564),(453,1842030526073380910),(454,69823915673432424395046976),(455,2150183033198864486649485104529412),(459,1008925074323669032),(460,70126183859667699789512744),(465,123709353918621),(470,116560447152182),(473,468430991934496847),(480,1130509070056456244),(485,116556286443617),(487,140754200207543),(490,117110270623796),(492,67625804152854),(493,144297005587169337887797071298041693143044),(494,117108525670452),(500,468410098126209041),(502,32946918338680239438708780),(504,8560320694376492990597),(506,35736879603729),(507,1843345),(512,97926828761958441661038596),(513,66527232106504),(515,6979952710),(517,14698602683),(522,15503966401),(525,4464575975086398824489),(526,31133566502751391032377410),(531,69218862224589580804358277),(532,4058707082415199346702),(544,74357719596932352993378470),(551,851275997957562420),(554,468430991934283783),(555,7674575204124202172468),(557,963850594338021462),(561,468430992672677956),(563,17181909207),(568,1044961022799355956),(573,136903627808964),(578,34088551882774),(581,14430150708),(595,1071972722542305350),(606,1040457422366843042),(607,137455463948478),(608,2150190453584401461496005454520324),(612,137454457438398),(616,243207025671061508),(617,32039412254148289580023812),(630,32040113316027221618032706),(631,3099219652964123844614),(632,8486515701484524347494),(638,25389729855899471700000789),(650,15638241320),(654,468430990793498671),(655,3579046698299494023172),(657,490925348289355796),(658,1153045214564909201),(659,128108608659496),(662,136903627808916),(665,490947890223923237),(667,127008962699471),(668,3837377666631099293704),(671,1117016417612955768),(680,122105418783589787157012497),(683,127008962691265),(687,869292045734486164),(688,436884902009708561),(689,15638257704),(693,136354408792184),(694,108311090102342),(699,463926291520200745),(710,6107619398),(714,123158187909184),(721,851233660249382929),(724,3837314625581896466439),(727,57181383442509),(737,201218077605934),(739,3910993502292410728487),(746,137455463948463),(755,86321596096652),(757,117110270566547),(761,1035913684323213340),(774,138001461469350),(789,1499188),(792,7084324429761971585077),(804,14496800820),(808,1153058410315186389),(809,13540387584995666542658),(818,123155772080213),(824,140753462083774),(825,32038895677778925147488278),(828,135254628827351),(835,2150183025642303247206571399487492),(837,1751936540138848260),(840,783716505988866100),(841,1787965337157812228),(842,66527634972742),(843,604184865318429917035959107732),(844,1823994134176776196),(846,1842008532686258180),(848,31435871731116694447652880),(849,3318025),(851,3318029),(855,3252501),(858,3350805),(861,436884902143926289),(863,468430989786751023),(865,74961592098329422049026168),(868,136904768675892),(869,3837386691975114801231),(879,3252519),(884,136354475212885),(885,1783483730447679532),(886,47832917008403),(887,1819512527466643500),(888,1842030525603495980),(889,32038895664264827462058000),(890,35737819324436),(892,8449613206687674122437),(898,2150158270771006118245676999958572),(904,144297005566904261862805316873531551170626),(905,3318085),(908,14942340130748496445506),(910,14610298737421724516418),(911,15101264079),(912,544994385696464934),(919,12953509949),(920,1031443076219510932),(930,7896165812187706089525),(931,1098976177224319028),(932,963850593599782998),(934,65289853040595266649366569),(945,53332421566486),(946,17181712567),(961,1098997070629675155),(962,468427693399597064),(975,292768064330965033),(976,9150598490336890814584),(980,3837377668281373466665),(985,15504023718),(987,17181450428),(996,35737819324452),(997,127558651486415),(1003,2150098844208105591414070947512326),(1010,140754267463870),(1012,1099003118145413268),(1015,981897982155816976),(1022,17181712600),(1026,1117012568181407864),(1033,120407060545676),(1036,13893091473),(1043,7248248891),(1046,1695937),(1053,35738289086496),(1054,7969952795632591732788),(1060,1116972980930379896),(1066,9076870067983295602854),(1077,292763115588919313),(1079,126459139006569),(1087,12885778485),(1088,56631157776466),(1089,468427692258238472),(1091,108313439240333),(1093,56631157776406),(1096,127008962691278),(1098,7859114711802325475380),(1099,124805576818740),(1100,123709354033204),(1104,7248240693),(1110,4501284810151336271898),(1111,8412674679793524121652),(1116,10537205812),(1117,468427692124217361),(1118,30240126828564),(1120,262470492037476332793191841836),(1121,136904834859108),(1124,117110606028852),(1127,117109935079476),(1128,17181368415),(1131,797226205023707188),(1134,14496718900),(1135,1040450275608510599),(1137,1035933475532513344),(1140,14161469606),(1141,12282380454),(1144,123709555318977),(1145,122059683848382),(1147,32989040254996),(1148,9150616485489852481588),(1151,16711983320),(1153,53332622712849),(1158,32989040255012),(1160,105557411676212),(1161,34088551882790),(1162,15101255825),(1167,468429893093924934),(1168,1153027619761176733),(1174,138000387637410),(1175,35737685065760),(1178,1153027619291414685),(1179,454892702174330888),(1180,262474118076930293647676858374),(1181,9224480040024209342598),(1186,468427692258435089),(1190,486445941139210300),(1191,123709756710964),(1192,137999716352052),(1193,116009483796532),(1194,14698586269),(1196,8707800064226497896593),(1197,14905446623357811671084),(1200,9076834030941080535188),(1201,8560320698775009263749),(1203,3837386685926122905641),(1205,936843840786145422),(1214,15503991003),(1215,8523395679932774629508),(1216,12819292332),(1217,29140413947945),(1221,75868876875959185482023074),(1222,9150242665829321703544),(1223,140752589643992),(1227,136904768676053),(1229,2040037),(1232,846771848238760081),(1237,1153058960070942910),(1239,454893802491289620),(1252,463926292795285545),(1254,140752589619405),(1257,53332153065504),(1258,144296838723723621971026709771024144056324),(1261,9224444015624163000482),(1262,2040021),(1270,60480052568151),(1272,140754267463902),(1278,468418346275381265),(1279,495453140528324646),(1282,752158319288500311),(1284,495453140528414807),(1292,1026879545892315177),(1294,609138439122582330599483760816),(1299,12953510054),(1308,56631627538470),(1324,136903627808925),(1328,391843407506776071),(1329,140750441906352),(1332,876604),(1333,3910998008641286946860),(1337,12953551024),(1341,3837386676580274069545),(1344,47832447107091),(1345,468430992672219143),(1348,468430992672809039),(1360,468400752277233669),(1365,113811265822860),(1371,1035927977974374454),(1376,35738087776288),(1385,468410098126192657),(1388,454899300183744553),(1395,14942340134597592465474),(1397,923341288241266833),(1402,463922444504588329),(1406,3837386691975785865248),(1408,463906499438460975),(1417,127006546469026),(1418,468430992404308006),(1422,15504023750),(1426,16711983329),(1428,16712007896),(1429,1031444175731146949),(1430,140752589668557),(1431,14496702599),(1435,1581232),(1436,12953567420),(1437,12953510066),(1438,124808865153093),(1439,124808865546388),(1444,3099179116718851145732),(1445,15101239444),(1446,10537279621),(1450,56631627522084),(1451,51682885427219),(1454,463901001544704022),(1458,136904097587413),(1461,119311306784854),(1464,136903760986196),(1467,15101255878),(1468,1116979029250982008),(1470,15101264080),(1479,972858890352377924),(1486,1108004270019068111),(1490,122406174444905658178486278),(1492,2040039),(1494,454896551404675113),(1495,30240126771220),(1503,923334691171475592),(1509,15053020599039044452418),(1510,122105418783588137889505312),(1511,454892702644117512),(1512,140750239948895),(1517,468427693399597124),(1521,130303739011220),(1524,56631157809239),(1525,119687567288493311217205314),(1527,633882727927933085959997407254),(1533,131398552559703),(1538,9933299847),(1542,97926828761958442332684358),(1543,3837386668332997222408),(1547,1026926276277772352),(1551,74357719601440902302318798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x19f44be81770025 0x161401040258b8a 0x19fc0df4021807a 0xee00e80211036) (w 0xf42bd8a05144d 0x234400e80211036 0x2144010881b0cfe 0xee00e803b1096)) (q (w 0x19fc054850b01e9 0x8440d803d0af6 0x184425404d803a 0x15ec01d8807009a) (w 0x8440d867f10a2 0x206a01dc01d007a 0x142c00e8021082a 0x12f4427404d8076))) (q (q (w 0x19fc5318313175a 0x206c05480111626 0x13401d803d0042 0x9ac00e8807003a) (w 0x19fc008803b1626 0x7600e80211036 0x8637a84fd0f91 0x7201dc7131819)) (q (w 0x30437a403d85fe 0x24b2026c7c909b6 0x171426480af0102 0xfb445040598022) (w 0x1ad438a4061841e 0x19607b801e80c7 0x1ee5df80990169 0x4a043c0770536)))) (q (q (q (w 0x2efc03d808b8896 0x6f4087407b8536 0x25e0de8116812b 0x21c3ba40998206) (w 0x2582043c43b0886 0x2dac079847f0c06 0x7a050c465090e 0x19e407e860b06aa)) (q (w 0x3cc46f847f173a 0x18f4232848716d6 0x136c050c7950142 0x262051c4d510ae) (w 0x5bc4cb4099895e 0x26604c80a2814b 0x213a050c0a110ad 0x3cc3c740a391fe))) (q (q (w 0x2ae079878c814f 0x2ac059c5090df1 0x14b41cd80a70aee 0x29e5d48b6508f6) (w 0xa241d68bad0145 0xc7c0508b71014e 0x26424384d509b6 0x30145a6801e8133)) (q (w 0x29e25780e28143 0x4a055c0b310c9 0x6434181b9139a 0x23fc10e40198956) (w 0x29e257831f014e 0x26405384af072d 0x15dc05540a78032 0x2941cd8ba910ce))))) (q (q (q (q (w 0x644268b6508f6 0x29400c8664814b 0x36a052c099014e 0x21b2053c1650cfa) (w 0x26604c80a5039a 0x2562052c5951035 0x7d2055c5b508a2 0x136c42b879516d6)) (q (w 0x121c43680b389aa 0x2d604c8829052e 0x2d404684db103d 0x296405240b78132) (w 0x23404c80b70f02 0x26605a8019016a 0x29618c83270dd5 0x89205acaab1009))) (q (q (w 0x441a840b78022 0x3060088934817b 0x113a062c0111259 0x4419740d18022) (w 0x366008889481af 0x2c4a06dc0110525 0x444bf40e18022 0x3a600888d681c7)) (q (w 0x276a075c0110299 0x4434840f58022 0x3f6008828681ef 0xd72081c0110655) (w 0x444c5410b8022 0x45e008855e821b 0x9a077c01101dd 0x4441e40278022)))) (q (q (q (w 0x48600884568233 0x882092c0111241 0x440c1412f8022 0x4ce008814a8263) (w 0xca09cc011032d 0x57c41440118022 0x4ee27088568067 0x30205ec0bd0701)) (q (w 0x2d34424413f8cfe 0xd940084145980a 0x30414680bc8297 0x31606280f4817b) (w 0x201a07ac3410695 0x2cb4361414d841a 0xa0c06b41518d12 0x4fa05ec0c1017a))) (q (q (w 0x15f458a40c18532 0x53a09fc87b01af 0x384184887b00a6 0x2cdc1ad87b701b6) (w 0x14e04c88630cfe 0x19bc3f284e5027d 0x18ec1ab8619034a 0x205433f8b3b144e)) (q (w 0x20a404c886300a6 0x45c53940538066 0x39c03240db81e6 0x3cc2f5809480cb) (w 0x39e039898c81c3 0x18c414a8bbf0169 0x14c1b480f31026 0x20ec2a8837a816b)))))) (q (q (q (q (q (w 0x13a42738719063e 0x1de03b807a822f 0x1dc3ba81170a2d 0x211c4aa808709b2) (w 0x218c26d879510fa 0x215a03dc0530132 0x1ee03d808789aa 0x2b9a08bc31f1799)) (q (w 0x45c42384e709d2 0x218c029881500f6 0x51209fc87d0132 0x106440280850bce) (w 0x13343ba8ae701e6 0x255408b813f1206 0x1e5403d887d108e 0x21c029881509b6))) (q (q (w 0x3cc15f814480f7 0x1cc03f80b4822f 0x1e5402981590eea 0x21409e407f89b6) (w 0x212408b811f0ad6 0x1e540798c0500fe 0x1ec0ac877509b6 0x38403dc08700a6)) (q (w 0x2d203fc4db0f2a 0x1dd402180e7010a 0xc7c1b285eb0ac2 0x1fc26d879500f6) (w 0x13940a5405380a6 0x14e029808680f7 0x21b203fc0650225 0x1e5409d80858036)))) (q (q (q (w 0x20a434480bd00a6 0x1e8205ac05310da 0x19f45be89cd131e 0x14c43680bd8966) (w 0x29c09180ea81cf 0x21b437a80cd09fe 0x2d4270879500a6 0x2d60738857102a)) (q (w 0x21d2042c0530109 0x7fc0b9818f16aa 0x70c1788981051e 0x13843ca810f16f2) (w 0x34c43d808510ae 0x28e443a40e7816a 0xbd40d289810d2e 0x182430d88e903ee))) (q (q (w 0x47c5bc80cb0c22 0x21442b84e10f2a 0x34c43d82b700e2 0x218c05a80e7037a) (w 0x14fc00b40858132 0x21b4259868911e2 0xc741b6401780a6 0x20543ca80171052)) (q (w 0x7d4029886d0966 0x5e029886d0966 0x13fc1ad882d02a1 0x5c42b84e10f2a) (w 0x303a00bc05310da 0x9f443d80b58afa 0x29c3ba897d00d6 0x29e41484ff07ee))))) (q (q (q (q (w 0x21b440a8085002e 0x21b433e876500a6 0x51c4b5401780a6 0x2161e7820c80a7) (w 0x206a065c08d1041 0x12c40c340e7811a 0x1f5c5d280c281d7 0xc7c489834501aa)) (q (w 0x144438840c3835e 0x30e0618134822f 0x39c08fc6250019 0x214425a8b288247) (w 0x58a09dc16f1752 0x4d209fc0991116 0x4fc0a2c105020e 0x47e08f8016827f))) (q (q (w 0x2640b18bfb0cd5 0x18bc00686050cee 0x136c09f4147802e 0x5340b1814709ca) (w 0xc7c09d899b109e 0x5c091811f0132 0x20044e480ca823f 0x23425a808511fe)) (q (w 0x2640b180e703d6 0x23608f80170cee 0x32e17487630e09 0x19444078ad91185) (w 0x19dc5d48851010a 0x47c04680170c5e 0x139c274841c81cf 0x30e18f80c28247)))) (q (q (q (w 0xa8c5ae8105020e 0x58c002880d10e2 0x23fc33b80850132 0x47c04680e7096a) (w 0x15f43a64085802e 0x2340428017096a 0x30a042c0e7023e 0x41c0828853000a)) (q (w 0xa8c08f808d16ba 0x5c042814d01ce 0x3aa042c09902c6 0x2140ea80170d06) (w 0x2724051408d8132 0x58c5d48851029a 0x5c12384b70132 0x26404281d5011a))) (q (q (w 0x1a0c3fe408589aa 0x75400b808d896e 0x87a00bc099010a 0x2fbc445408584ce) (w 0x8441634099877e 0x30e01e885c8147 0x2022073c01d002d 0x8dc00940eb807a)) (q (w 0x4b404080b70816 0x20631e85370a5e 0x47e535893905cd 0x216209dc03d1039) (w 0xf442f413f807a 0xc9c29180a2828f 0x23dc11788bc8147 0x17dc36584d28297))))))) (q (q (q (q (q (q (w 0xd3c0bf84070bea 0x11540a5890d020a 0x5c2bc83bf0546 0x1a4c13f414b864e) (w 0x1bb441d8373026a 0x1f2401589d5049e 0xa8c22a8b010dea 0x5c2bc8029000a)) (q (w 0x101c08b414f863e 0xa41df888b02a3 0x7e20aac0170af2 0xefc1638157822e) (w 0x57600b85790052 0xa8c0a583d9069d 0x16341a9414b877e 0xefc00b8029181a))) (q (q (w 0x13640b2c6f10e2a 0x5a600b8585000a 0x45c27781b11629 0x87c14f84d909b6) (w 0x5c2c28029000a 0x2f4406b416b877e 0xecc01d416f93fe 0x163401b83ed0e82)) (q (w 0x161401488a1080e 0xdca01bc3bf002e 0x59201dc2710a3a 0x5c2c28037080e) (w 0xe942604037877e 0xdc2bb8a39022a 0x59601e885a806f 0x2f2a0bbc03d0f11)))) (q (q (q (w 0x42440e417d89b2 0x2e051800a8213 0x5a051c13113e1 0x34c42e4131827e) (w 0x307c30387e882ff 0x18dc2e287cb0966 0x202447b80cd003a 0x158c00b831f02fe)) (q (w 0x1a240c4417f90ba 0x5fc40e81090303 0x4c40e6801703aa 0x111c27d80a28213) (w 0x149c448867d0147 0x4fc0e6810910ba 0x4cc0044109802e 0x28c01241318212))) (q (q (w 0x2ebc3c040258cfa 0x13c2051c0cd01e6 0x121c00481310036 0x2022066c0170212) (w 0x237c03f410981a6 0x42608484a908ca 0x16460f8be31439 0x13941378341015e)) (q (w 0x564481892f06ea 0x17142b180770ebe 0x3cc18f863712aa 0x42424384db0efe) (w 0x2be069854f019a 0x4b4217810300b1 0x16631b8b1d1122 0x21fc084c1410199))))) (q (q (q (q (w 0x2bc1b484730a9e 0x2060408058825b 0x5941b1804d0199 0x153c09681470102) (w 0x5c05782a308e6 0xb1427782c6809b 0x13401e80508103 0x1b7c08e40af802e)) (q (w 0xac027411d8d5e 0x13e15182c7058a 0x29a4015811d02ce 0xa8c00282c5058e) (w 0x247a08ec0cd09b6 0x5f2096cbeb091a 0x94c177812d0852 0x1d8434e811f0886))) (q (q (w 0x41c1118821182e 0x255402c8077020a 0x121c15180050ce6 0x1e0408e8319064e) (w 0x2094066801709b6 0x1342a78473015e 0x110c03383e6820f 0x1de4aa807680cf)) (q (w 0x1dc60b80670ec1 0x1e04083802f00b2 0x5c06684db090e 0x1662a7804d015e) (w 0x474189829914e5 0x1642a78473015e 0x164069880080b3 0x136073815f009a)))) (q (q (q (w 0x16602681091045 0x84057c2c9009d 0x2c0403e8363063e 0x1f626d82a3000a) (w 0x1d8422184d90e21 0x1e04002807702c2 0xefc0a5807d09b6 0x11cc00b887f00b2)) (q (w 0x14cc08b40d389d2 0x87c26c802b0a3e 0x34c18c8827053e 0xefc22a82a3000a) (w 0x34e239887f00b2 0x230434c802f08c5 0x6cc18c84d90dde 0x2d5c02785fb08be))) (q (q (w 0x52c0698881162a 0x1403e88e308aa 0x21fc02c84db009a 0x96a02cc473002e) (w 0x94c35f82ef0a3a 0x2e3a03ec2a30366 0x1bbc3768699005e 0x212069c005015a)) (q (w 0x1f406981110ada 0x28c22a814b077e 0x5c43f84b311c6 0x1f40a5814e80fb) (w 0x75443f80cd009a 0x3043c7405980b2 0x2ce203ec04d09b6 0x8ec09a40858626)))))) (q (q (q (q (q (w 0x5c2bc8455028a 0x3041ad80848183 0x16426d847300fa 0x1f600d81d480b3) (w 0x1b41f2405980b2 0x23041de843d1512 0x14ac2d786010cae 0x1a1c3518007017e)) (q (w 0xa8c58086ef0162 0xd0c37a87c90056 0x15e400284db0042 0x1dc3b44007802e) (w 0x5dc003822902b2 0x30c42f847309b6 0x1e00b804d00b2 0x216425987450225))) (q (q (w 0x10402c881d000e 0x136c3c0400780b2 0x1f440080e10043 0x3843c7402b800e) (w 0x13440780cd09b6 0x14091888a8083 0x20415281b680b3 0x16bc12a80591506)) (q (w 0x14ac00789ed1472 0x3e26d831f08e6 0x114200806301b9 0x202000c0bb0002) (w 0x13640ae800102ae 0x3c00283bf02aa 0x3e26d831f08e6 0x3c55b80e10be5)))) (q (q (q (w 0x5c02684db10fe 0x3e003802b0082 0x1f2015c67d0311 0x5da007c15f001e) (w 0x1c40484db01c2 0x2162003c017001e 0xc00780070036 0xdb2001c017009a)) (q (w 0xf40014007863e 0xf400b4003802e 0x1064358002801f 0x1d22022c18103a9) (w 0x2c405c845b084e 0x5cc60284db02ee 0x2eb4486876910b6 0x1d1418f86f50ac2))) (q (q (w 0x21fc239800f103a 0x136001801701aa 0xc7c26d8345015d 0xc06a80050f3e) (w 0xfc28688f280b3 0x18e001838d163a 0xbc011806702d9 0xa7c05286730446)) (q (w 0x5ec5d689af026e 0x35415180631042 0x140f8882312aa 0xc43f804d00b2) (w 0x164010801708e6 0x8e43f8473009a 0xfc026c8191121 0xda02cc00f0006))))) (q (q (q (q (w 0x16440783bf0076 0x2024001800502ea 0x8b202cc31f001e 0x2d240168aa117b6) (w 0xa9c26c84cd0b52 0x52416282cd0bfe 0x1d7c239880d00b2 0x1418f84db0ac2)) (q (w 0xb6001800f1012 0xa9c1d285a91691 0x4543d482cd0bfe 0xb402cc00302f6) (w 0x2024400831f09b6 0x3c43f84730046 0x75425980068047 0x28c5a54007801e))) (q (q (w 0x3c01181d5000e 0x1d7c597807e800f 0x20041ac877f0082 0x8c0ea84b3000e) (w 0x12c0404007801e 0x142011c2a3090a 0x12e1b4802d801e 0xbc55080670de5)) (q (w 0x19cc08282230416 0xa8c0028319014a 0x182017c00301aa 0x1d8c05684e909b2) (w 0xbc0a28023009e 0x8e00180d5000a 0x1ac0ad89d302f9 0x1a2c12686c703d2)))) (q (q (q (w 0x2a0448981790d3a 0x1401181a7026e 0x8e00182a314c2 0x5ec5d68137005d) (w 0x8a017c2a30006 0xda4025802f09b6 0x155c43b402388e6 0x167c2d08a191412)) (q (w 0xc007804b0046 0x8e0078007008a 0x5ac2ff898302d1 0x2204017c0d704aa) (w 0x204400181c7033e 0x155c40781d51012 0x8c003880d001e 0x28242fe8982808b))) (q (q (w 0x6ac0b585bf02d2 0xd6c0b780990ce2 0x155c407804509ca 0x20244088003101a) (w 0x8c0ea80070cfe 0x36c02e4045801e 0x136c02c404b8626 0x11cc0ea80450096)) (q (w 0x8c0078809000e 0x74003867f0312 0x15840014007802e 0x2cac0554023863e) (w 0xd9440c89550086 0x1e240118769008b 0x23aa011c007001e 0xa84153809b034a)))))))) (q (q (q (q (q (q (q (w 0x1ea408a829f074a 0x14011885b02f6 0x3c42f80070006 0x14400b801d063e) (w 0x23a011c00f03aa 0x18a4398847f0e3e 0x13e25980f30097 0x17600b83290005)) (q (w 0x12cc02e804f10b5 0x143c148881d0f12 0x7400780070046 0x13e26d8023802e) (w 0x19f429289cd04ad 0x12cc01180410ed2 0xb4007804f03aa 0xb4270884a805b))) (q (q (w 0x18c2011c00f0046 0xbf42da8039081e 0xc59587ef167e 0x74a016c62901e6) (w 0x27404f8433163a 0x143425f81530c1a 0x255431d8003005a 0x1d5c02c876d06ca)) (q (w 0x75418f85610052 0x8c1b48007001e 0x1342016c0170006 0x2c13b8aa10002) (w 0x55401d84d9006e 0xa400382dd077e 0xc0118005063e 0x25ac0624001802e)))) (q (q (q (w 0x112c0e4842f0866 0x171444887b3163a 0xb402280068017 0x18c4029813c806f) (w 0x49c021801108a2 0x3cc01b805906ca 0xda4003831f0052 0x4601680170046)) (q (w 0x43c783650099 0x754008802d0a62 0xda443f8007001e 0x8c01480588003) (w 0x1e32016c31f002e 0xac01680110002 0x4633f81248003 0xf9404983bf0271))) (q (q (w 0x22ec221806b0736 0xb60118003000e 0x1c01680110ec1 0x3c0ea86290002) (w 0x220401781c6806f 0xbe01180031116 0x1c007800b0271 0x2092005c531005e)) (q (w 0x1ec003800b0022 0x7540008007006e 0x9cc0dd400b801e 0x13345e789371106) (w 0x208445d806b073e 0x286400382dd0ec2 0x1a017c0030046 0x46000802f0022))))) (q (q (q (q (w 0x2bac4d089810085 0x1c41080590626 0x5c01180f30052 0x3c0ea800b0022) (w 0x19fc07e402f8002 0x754008802f000e 0x9aa005c00b001e 0x1e04003829d0cfe)) (q (w 0x754314802d0eae 0x46000800b001e 0x443c6872f00b1 0xa4003800b0f02) (w 0x1e00080170046 0x6043c0400b86b2 0x60058001000e 0x400784db03a9))) (q (q (w 0x161400b801d0056 0x54000c003002e 0x11c238833c8007 0x97c15880010a2a) (w 0xce407c889705a2 0x405480010326 0x2e0008310800f 0x3e0908bbf0115)) (q (w 0x2554074800b08b6 0x407c803d0ed2 0xc8406481b48023 0x158445d827d15a6) (w 0x136c0bb80110d76 0x2a409d81470a62 0x12a008c0010b0a 0x3e4008813f0966)))) (q (q (q (w 0x1bc00740118002 0x3a402b800b003e 0x3e000895501f2 0xd1400ac6530b85) (w 0x27fc27484e714f6 0x6bc57a83bf0e42 0x5e2c282dd0112 0x1e3c024800f0edd)) (q (w 0x8e16e808910ee 0x1ac45d839b0125 0xb600085850672 0x16b4334838b02f9) (w 0x195408682490bda 0x1064215893b039e 0x16c01f86370b8a 0x2244488b1d0f66))) (q (q (w 0xbe0008587055a 0xbc3c8800f0ee1 0x136c00b8023005a 0x1614008848705ba) (w 0x29ec28e8014805b 0xefc4ff84e909ce 0xb7404481af15ea 0x15040eb40158b0a)) (q (w 0x16b4334831305f2 0xdfc32a810d0bda 0x10bc215893b094e 0xfc31b85c50772) (w 0x161c4488b1d00b6 0x209400a8823055a 0x2a407c82dd005a 0x1c0008011090e)))))) (q (q (q (q (q (w 0x540158008802b 0x58a008c0070022 0x2d200ac0010916 0x1e52016c06b04fa) (w 0x1dd4007802f89b6 0x40548829005a 0x40ce8962805b 0x212400583c0806f)) (q (w 0x18dc2c3893b006e 0x14bc58e805b007e 0x3e416e802d10f6 0x424381d50152) (w 0x1c0088015017a 0x560a889028023 0xbb417481a712b5 0x1904085402d844e))) (q (q (w 0x4400180eb0002 0xe62c28944806f 0x136426680c9071d 0x1d7c221827d13fa) (w 0x43c02f87850142 0x161407c84730016 0x136c3bf80011022 0x66c243800503aa)) (q (w 0xdc2988011000e 0x72c407403b8002 0x221c1f18027077e 0x3e408880ef00be) (w 0x430d86110736 0x226408c861f02e2 0xce41d187830762 0x12cc07c87310026)))) (q (q (q (w 0x462013c001129e 0x444000806f00e6 0x9c3bf83f50ebe 0x3e42c2803b0966) (w 0xdc00880070336 0x66413c40078002 0x1c00082af07aa 0x205407c88f8800f)) (q (w 0x1e00080070022 0x4600085910d91 0x1e0008091000d 0x9e00f80750731) (w 0x1c04380070039 0xee00e8862806f 0x192201bc99b006d 0x7442b403f8002))) (q (q (w 0x1c4268b250083 0x41224043806e 0x12e000825e808b 0xf72026c00105a1) (w 0x4080404f8002 0x15e00082b280a7 0xb6202cc00101bd 0x418d405b8002)) (q (w 0x186000833880bb 0x672031c0010561 0x406840678002 0x1ee000862a80db) (w 0x22ba03ec0010e8d 0x406c407f8002 0x21600088ce8103 0x2372043c00101d9))))) (q (q (q (q (w 0x4488408b8002 0x24600080f6811f 0x22e2049c001068d 0x446440998002) (w 0x27600089508137 0x3c204fc00112a5 0x407c40a18002 0x29600083348147)) (q (w 0x2a2055c0010325 0x40c840a98002 0x2be00081ec815b 0x11a058c00101c9) (w 0x404140478002 0x2d600081d68107 0x66a05cc0010345 0x407d40bb8002))) (q (q (w 0x19f404989aa8003 0x114182830b0cca 0x1c4104812f00c6 0x18402380b1004e) (w 0x2ac2a78037000e 0x21b2013c0430a2a 0x754004813f0022 0x3d420d4011806e)) (q (w 0x153c5bb84f90772 0xfa43ba4045895a 0x114414857d122a 0x6605481af0032) (w 0x19f4067857d12cd 0x740b1857d077e 0x9c0088019000e 0x6609f886c8023)))) (q (q (q (w 0xdc43380091752 0x19c1f840278022 0x12b427c867901c6 0x30c31e85370b0e) (w 0x9c021812b0022 0x9c021812b0006 0x21ec2c380248007 0xc0138b250022)) (q (w 0x7459288148007 0xdc00380031016 0x1e03180b68007 0x62008c057003d) (w 0x1ec00140098012 0x14c056804a8007 0x2b4026402580ba 0x9e04d801f00a6))) (q (q (w 0x6b404180070101 0x2c00f40078ac6 0x28c003807500e2 0x1a41d28030800f) (w 0x1abc11186a700b2 0x41400286eb0dde 0xde03e81a08063 0x25a021c9030ebd)) (q (w 0x21a022c4ad0116 0x19400f807d0252 0x96012805d004e 0x2092013c0a90f01) (w 0x8fc0d040478152 0x1740a18001016a 0x1fc30f8003009e 0xc01b804a8003))))))) (q (q (q (q (q (w 0x12e0548828806f 0x1e3403b80150ed9 0x21bc43283bf09b6 0x11cc438854f0056) (w 0xc43a8165003a 0x2bf427640158112 0x1da2026c1591206 0x28c17f804d018e)) (q (w 0x22426a85af0082 0x542b981470a56 0x12b401f8176809b 0x6c020803b09c2) (w 0x2cc01dc04d027e 0xfc0228018807f 0x230200cc03b10c6 0xee266817d04da))) (q (q (w 0x2b0410d8afd09b2 0xfe0ac85730a56 0x10f420e812317d1 0x14ac2d7803f0d42) (w 0xfe2b983bf0d2a 0xfc022c02b0011 0x6401480410112 0x10a01fc0150ae6)) (q (w 0x16bc044812300ee 0x10429583590012 0x542b980190052 0x6c0044043807e) (w 0x10c3bf84db0037 0x15cc0148041007e 0x25200ac019002a 0x12e4005c0a10016)))) (q (q (q (w 0x64243850f0226 0xafc00f40198142 0x26403a807109fe 0x11200cc0190012) (w 0x5400c879509b6 0xa427080408053 0x1ec00a80190f2a 0x66005801c802b)) (q (w 0x92014c0a3021d 0x1d4038801f00ae 0x741b480190052 0x2b041b7803a8033) (w 0x54003887a803f 0xf2c00c802f0032 0x21ea003c019002a 0x1c43680150266))) (q (q (w 0x16c00640078032 0x82003c007001b 0x10405480070016 0x2c00d80408017) (w 0x7400380328017 0x1e006800b08e6 0x1c1a0802d0205 0x3605280da8017)) (q (w 0x56426c8421003d 0x3c3b480391206 0x3ac42f84db0f12 0x56003803d000a) (w 0x1cc0378011006d 0x2cf40f14011800e 0x1ac221827d1176 0xd0c4564019800e))))) (q (q (q (q (w 0x16c408d80310cb2 0x1b44a6813d0492 0x1fc1cd84130626 0x13c2c2805d0906) (w 0x4c001800707fe 0x24415085d50196 0x136c042809d013e 0x4e4aa804f000a)) (q (w 0xdc0d2805510a9 0x5cc01a81e700f2 0x1e1420185390026 0x1db43b8809900be) (w 0x8c31b85c50032 0x2426d858500ba 0xc003804f0c86 0x440144013801e))) (q (q (w 0x1d5c008c0a300ba 0x5c00987910092 0x2400a84db0b0a 0x1600380050c86) (w 0x14e40f483170b8d 0x1ac13e85610d76 0x20343bf800f0ebe 0x2426d80051022)) (q (w 0xc00386430b0a 0x1c0018000800b 0x27743ba80090b46 0x1dd2000c007001e) (w 0x1e5419185610022 0x400389dd0012 0x1102000c07b000a 0x2a045ab81a509ca)))) (q (q (q (w 0x1c641ed82230016 0x13341d283b90e3a 0x22ec01c84030f0a 0x17143b0806b0886) (w 0x34411800f0c6e 0x2e402389c90b06 0x9a002c003000e 0x24028800509b6)) (q (w 0x2ec0448643007a 0x144ee804a800b 0x2a404740058002 0x6000800505ba) (w 0x10405789c916e1 0x1c00e80ff109e 0x4020814d0006 0xac04680408003))) (q (q (w 0xe23980018002 0xc000801d0dd1 0x740538814800b 0x6a40018007000a) (w 0x19dc2334003800a 0x600081850006 0x2a4000808d0005 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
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
  have u136 := (R Z3394 u210 210)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4050,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z286,(R Z1206 u56 56),Z2167,(R u127 Z3300 127)⟩,⟨Z505,(R u21 Z1458 21),(R u127 Z2420 127),Z3603⟩,⟨Z901,(R (R Z1655 u80 80) u92 92),Z2662,Z3946⟩⟩,⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u85 Z1069 85),(R u37 Z1969 37),(R u121 Z2945 121)⟩,⟨(R Z349 u69 69),Z1235,(R Z2221 u75 75),Z3352⟩,⟨(R u79 Z647 79),(R u62 Z1515 62),(R (R Z2484 u80 80) u110 110),Z3668⟩,⟨Z932,(R u36 Z1726 36),(R u37 (R u21 Z2719 21) 37),Z3986⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,(R u85 Z1109 85),(R u36 Z2022 36),(R u121 Z3041 121)⟩,⟨(R u1 Z417 1),Z1294,(R u37 Z2290 37),Z3443⟩,⟨(R (R Z721 u80 80) u110 110),Z1553,Z2586,Z3816⟩,⟨Z969,(R u36 Z1774 36),(R (R Z2828 u56 56) u63 63),Z4004⟩⟩,⟨⟨⟨Z147,Z4128,Z147,Z147⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u62 (R u46 Z3166 46) 62)⟩,⟨(R Z483 u12 12),Z1353,(R u62 (R u46 Z2348 46) 62),Z3503⟩,⟨Z830,(R u127 (R u79 Z1595 79) 127),Z2630,Z3903⟩,⟨Z1002,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2899 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4055,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1041 u92 92),(R u46 (R u37 Z1913 37) 46),(R u121 Z2933 121)⟩,⟨Z291,(R u120 Z1217 120),Z2181,(R u120 Z3310 120)⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1481 85),(R u79 Z2426 79),Z3611⟩,⟨Z908,Z1659,Z2675,Z3951⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1077 21),(R Z1983 u167 167),(R u121 Z2980 121)⟩,⟨(R Z375 u136 136),(R u57 Z1248 57),(R u76 Z2253 76),Z3380⟩,⟨(R u79 Z656 79),(R u62 Z1519 62),Z2488,Z3694⟩,⟨Z942,Z1737,(R u101 (R u85 Z2745 85) 101),Z3990⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4098,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,Z2046,Z3099⟩,⟨(R u65 Z450 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3470⟩,⟨(R u79 Z766 79),(R (R Z1577 u15 15) u63 63),Z2591,Z3822⟩,⟨Z980,Z1785,(R u120 Z2839 120),Z4008⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4135,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z491,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3519⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,Z2643,Z3908⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1878 37),(R u120 Z2906 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨Z300,Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3320⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1496,(R u46 Z2437 46),Z3635⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),(R u120 Z2684 120),Z3955⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4084,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u121 Z3027 121)⟩,⟨(R Z401 u80 80),(R u121 Z1268 121),Z2261,Z3417⟩,⟨(R u46 Z675 46),Z1532,Z2541,Z3757⟩,⟨Z946,Z1758,(R u62 Z2771 62),Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4117,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u120 Z2053 120),(R Z3103 u92 92)⟩,⟨Z469,(R Z1335 u92 92),(R u46 Z2336 46),Z3488⟩,⟨(R (R u79 Z774 79) u80 80),(R u127 Z1583 127),Z2610,Z3854⟩,⟨Z984,Z1811,(R u127 Z2850 127),Z4018⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4142,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1187,Z2112,(R u127 Z3261 127)⟩,⟨(R u76 Z497 76),(R (R Z1388 u75 75) u92 92),(R u127 Z2411 127),Z3525⟩,⟨(R u85 (R u65 Z875 65) 85),Z1620,Z2647,Z3912⟩,⟨Z1019,(R u101 Z1892 101),(R u120 Z2910 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),Z1958,(R u121 Z2941 121)⟩,⟨(R u79 Z335 79),(R u120 Z1226 120),Z2207,Z3325⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u62 Z1507 62),Z2466,Z3661⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),(R Z2697 u100 100),Z3982⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),Z2009,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z406,(R u121 Z1280 121),(R Z2270 u100 100),Z3427⟩,⟨Z705,Z1543,(R (R Z2562 u58 58) u178 178),Z3774⟩,⟨Z959,Z1765,(R u120 Z2795 120),Z4000⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z479,Z1339,(R u62 (R u46 Z2343 46) 62),Z3495⟩,⟨Z797,(R u127 Z1588 127),(R (R Z2619 u59 59) u179 179),Z3899⟩,⟨Z990,(R u36 Z1822 36),(R u120 Z2887 120),Z4023⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4149,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1194,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3296 127)⟩,⟨(R u76 Z501 76),(R (R Z1392 u75 75) u92 92),(R u79 Z2415 79),Z3548⟩,⟨Z897,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u36 Z2655 36),Z3942⟩,⟨Z1027,(R u101 Z1898 101),(R u57 Z2925 57),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4051,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u46 (R u37 Z1907 37) 46),(R u121 Z2930 121)⟩,⟨Z287,Z1213,(R Z2168 u110 110),(R u120 Z3307 120)⟩,⟨Z510,(R Z1470 u157 157),(R u79 Z2421 79),Z3608⟩,⟨Z903,(R Z1656 u80 80),(R u36 Z2663 36),Z3947⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R u121 Z2974 121)⟩,⟨Z353,(R u57 Z1239 57),(R Z2222 u75 75),Z3357⟩,⟨(R u79 Z648 79),(R u62 Z1516 62),(R (R Z2485 u80 80) u110 110),Z3670⟩,⟨Z934,(R u36 Z1727 36),(R u37 (R u21 Z2720 21) 37),Z3987⟩⟩,⟨⟨⟨Z88,Z4093,Z88,Z88⟩,(R u85 Z1110 85),(R u36 Z2029 36),Z3052⟩,⟨(R u1 Z420 1),Z1296,(R u101 Z2313 101),Z3446⟩,⟨(R (R Z723 u80 80) u110 110),Z1554,Z2588,Z3817⟩,⟨Z970,(R u36 Z1775 36),(R (R Z2830 u56 56) u63 63),Z4005⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4130,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1166 85),Z2086,(R u62 Z3167 62)⟩,⟨(R u76 Z486 76),Z1355,(R u62 (R u46 Z2349 46) 62),Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 Z1597 127),Z2639,Z3904⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2901 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4056,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u121 Z2934 121)⟩,⟨Z293,(R u120 Z1218 120),Z2183,Z3317⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1482 85),(R u127 (R u79 Z2427 79) 127),Z3612⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),Z2677,Z3952⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4081,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R u121 Z2981 121)⟩,⟨(R Z377 u136 136),(R u57 Z1251 57),Z2255,Z3384⟩,⟨(R u79 Z660 79),Z1521,(R u57 Z2490 57),Z3703⟩,⟨Z943,Z1755,(R u101 (R u85 Z2746 85) 101),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u120 Z2047 120),(R Z3100 u92 92)⟩,⟨(R Z455 u75 75),(R (R Z1313 u58 58) u154 154),(R Z2325 u110 110),Z3471⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R Z1578 u15 15) u63 63),Z2592,Z3823⟩,⟨Z981,Z1791,(R u127 (R u120 Z2840 120) 127),Z4011⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4136,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u127 Z3258 127)⟩,⟨Z492,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2406 u15 15) u63 63),Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),Z1608,Z2644,Z3909⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R u120 Z2907 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨(R (R Z321 u5 5) u15 15),(R u120 Z1223 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z1500,(R u46 Z2439 46),Z3639⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3956⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4085,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R u121 Z3028 121)⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),(R u76 Z2262 76),Z3418⟩,⟨(R u46 Z684 46),Z1537,Z2548,Z3765⟩,⟨Z954,(R Z1760 u100 100),(R Z2776 u56 56),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4118,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u120 Z2057 120),(R Z3104 u92 92)⟩,⟨Z476,(R Z1336 u92 92),(R u62 (R u46 Z2339 46) 62),Z3489⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1584,(R (R Z2615 u59 59) u179 179),Z3866⟩,⟨Z985,(R Z1812 u100 100),Z2851,Z4019⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4143,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1188,Z2117,(R u127 Z3262 127)⟩,⟨(R u76 Z498 76),(R Z1389 u92 92),(R u79 Z2412 79),Z3545⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2649,Z3913⟩,⟨Z1021,(R u101 Z1894 101),(R u120 Z2911 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨(R u79 Z343 79),(R u120 Z1227 120),(R Z2218 u75 75),Z3326⟩,⟨Z618,Z1511,Z2467,Z3663⟩,⟨Z928,Z1712,Z2700,Z3983⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),Z2011,(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u1 Z408 1),Z1282,(R u46 (R u37 Z2278 37) 46),Z3428⟩,⟨(R Z718 u80 80),(R Z1548 u126 126),(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨Z962,(R u36 Z1770 36),Z2798,Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),(R u57 Z2070 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z480 u12 12),(R Z1340 u92 92),(R u62 (R u46 Z2345 46) 62),Z3496⟩,⟨(R (R Z798 u12 12) u15 15),(R u127 (R u79 Z1589 79) 127),(R (R Z2620 u59 59) u179 179),Z3900⟩,⟨Z992,(R u36 Z1825 36),(R u120 Z2888 120),Z4024⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4151,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1196,(R Z2164 u110 110),(R u127 Z3297 127)⟩,⟨Z502,(R Z1393 u75 75),(R u127 Z2416 127),Z3553⟩,⟨Z898,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2656,Z3943⟩,⟨Z1028,(R u101 Z1901 101),(R u57 Z2926 57),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4052,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1039 u92 92),(R u37 Z1908 37),(R u121 Z2931 121)⟩,⟨Z288,(R u120 Z1215 120),(R Z2169 u110 110),(R u120 Z3308 120)⟩,⟨Z528,(R u85 Z1475 85),(R u127 (R u79 Z2424 79) 127),Z3609⟩,⟨Z904,(R (R Z1657 u80 80) u92 92),(R u36 Z2667 36),Z3948⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u121 Z2975 121)⟩,⟨Z371,(R u57 Z1242 57),Z2250,Z3376⟩,⟨Z650,Z1517,(R Z2486 u80 80),Z3689⟩,⟨Z936,(R u36 Z1728 36),(R u101 (R u85 Z2736 85) 101),Z3988⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R Z2035 u56 56),Z3084⟩,⟨(R u65 Z437 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3449⟩,⟨(R u79 Z764 79),Z1558,Z2589,Z3820⟩,⟨Z971,Z1782,(R u127 (R u120 Z2837 120) 127),Z4006⟩⟩,⟨⟨⟨Z153,Z4133,Z153,Z153⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u62 (R u46 Z3168 46) 62)⟩,⟨(R u76 Z488 76),Z1358,Z2382,Z3506⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 (R u79 Z1598 79) 127),Z2641,Z3905⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2902 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1045 21),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨(R Z296 u69 69),Z1219,Z2188,Z3318⟩,⟨(R u76 Z606 76),(R u85 Z1487 85),(R u127 (R u79 Z2428 79) 127),Z3613⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),(R u120 Z2678 120),Z3953⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u121 Z2982 121)⟩,⟨Z385,Z1256,(R u76 Z2256 76),Z3412⟩,⟨(R Z669 u69 69),Z1527,Z2511,Z3752⟩,⟨Z944,Z1756,Z2753,Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R Z3101 u92 92)⟩,⟨Z459,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 (R u46 Z2332 46) 62),Z3473⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R (R Z1579 u15 15) u63 63),Z2593,Z3824⟩,⟨Z982,Z1808,(R u127 (R u120 Z2841 120) 127),Z4012⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4138,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u127 Z3259 127)⟩,⟨Z495,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2408 u15 15) u63 63),Z3522⟩,⟨(R u85 (R u65 Z868 65) 85),Z1609,Z2645,Z3910⟩,⟨Z1016,(R u101 Z1889 101),(R u120 Z2908 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨(R u79 Z331 79),(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3322⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1501,(R u46 Z2450 46),Z3641⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),Z2688,Z3958⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R u121 Z3029 121)⟩,⟨(R Z404 u80 80),(R u121 Z1274 121),(R u76 Z2265 76),Z3420⟩,⟨(R u46 Z687 46),Z1538,Z2551,Z3769⟩,⟨Z956,(R Z1761 u100 100),(R u120 Z2791 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4119,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R Z2059 u100 100),Z3105⟩,⟨Z477,(R Z1337 u92 92),(R u62 (R u46 Z2341 46) 62),Z3491⟩,⟨Z791,(R u79 Z1585 79),(R (R Z2616 u59 59) u179 179),Z3868⟩,⟨Z988,(R Z1813 u100 100),(R u127 Z2852 127),Z4020⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4145,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1190,(R u46 Z2124 46),(R u127 Z3263 127)⟩,⟨(R u76 Z499 76),(R (R Z1390 u75 75) u92 92),Z2413,Z3546⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2650 36),Z3915⟩,⟨Z1022,(R u101 Z1895 101),(R u57 Z2923 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨(R u79 Z344 79),(R u120 Z1228 120),(R Z2219 u75 75),Z3327⟩,⟨(R (R Z640 u5 5) u15 15),Z1512,(R Z2482 u110 110),Z3665⟩,⟨Z929,(R u36 Z1723 36),(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u36 Z2016 36),(R u121 Z3039 121)⟩,⟨(R u1 Z414 1),Z1288,(R u46 (R u37 Z2281 37) 46),Z3430⟩,⟨(R (R Z719 u80 80) u110 110),(R Z1550 u126 126),(R (R Z2565 u58 58) u178 178),Z3811⟩,⟨Z967,(R u36 Z1771 36),(R Z2804 u126 126),Z4002⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4126,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z481 u12 12),Z1341,(R u62 (R u46 Z2346 46) 62),Z3500⟩,⟨(R (R Z799 u12 12) u15 15),(R u79 Z1591 79),Z2626,Z3901⟩,⟨Z995,(R u36 Z1831 36),(R u120 Z2892 120),Z4025⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4156,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1199,(R Z2165 u110 110),(R u127 (R u120 Z3298 120) 127)⟩,⟨Z503,(R u21 Z1449 21),(R u79 Z2417 79),Z3557⟩,⟨Z899,(R (R Z1653 u80 80) u92 92),(R u36 Z2657 36),Z3944⟩,⟨Z1031,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1040 u92 92),(R u46 (R u37 Z1910 37) 46),(R u121 Z2932 121)⟩,⟨Z290,Z1216,Z2170,Z3309⟩,⟨Z532,(R u85 Z1478 85),(R u127 Z2425 127),Z3610⟩,⟨Z906,(R (R Z1658 u80 80) u92 92),(R u120 Z2674 120),Z3950⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u37 Z1973 37),(R u121 Z2976 121)⟩,⟨Z372,(R u57 Z1245 57),Z2252,Z3378⟩,⟨Z651,(R u62 Z1518 62),(R (R Z2487 u80 80) u110 110),Z3690⟩,⟨Z941,Z1732,(R u101 (R u85 Z2742 85) 101),Z3989⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4097,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u120 Z2045 120),Z3090⟩,⟨(R u65 Z441 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3469⟩,⟨(R u79 Z765 79),(R (R Z1576 u15 15) u63 63),Z2590,Z3821⟩,⟨Z972,Z1784,(R u120 Z2838 120),Z4007⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4134,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u62 (R u46 Z3178 46) 62)⟩,⟨(R u76 Z489 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 (R u79 Z1599 79) 127),Z2642,Z3907⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2903 120),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u101 Z1935 101),(R u121 Z2936 121)⟩,⟨(R Z298 u69 69),(R u120 Z1221 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R u85 Z1488 85),Z2435,Z3632⟩,⟨Z922,(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120),Z3954⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u127 (R u121 Z3026 121) 127)⟩,⟨(R Z400 u80 80),(R u121 Z1265 121),(R u76 Z2259 76),Z3415⟩,⟨Z671,Z1529,(R u121 Z2516 121),Z3756⟩,⟨Z945,Z1757,(R u62 Z2770 62),Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4116,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),Z2052,(R Z3102 u92 92)⟩,⟨Z465,Z1322,(R u62 (R u46 Z2335 46) 62),Z3475⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1580,Z2594,Z3825⟩,⟨Z983,Z1810,(R u127 Z2849 127),Z4017⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4141,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1182,(R u121 Z2109 121),(R u127 Z3260 127)⟩,⟨(R u76 Z496 76),Z1378,Z2409,Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),Z1614,Z2646,Z3911⟩,⟨Z1018,(R u101 Z1890 101),(R u120 Z2909 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R Z1957 u110 110),(R u121 Z2940 121)⟩,⟨(R u79 Z334 79),Z1225,Z2201,Z3323⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R u62 Z1504 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),(R u120 Z2691 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R Z405 u80 80),(R u121 Z1277 121),(R u76 Z2268 76),Z3424⟩,⟨Z703,Z1540,Z2560,Z3773⟩,⟨Z957,(R Z1762 u100 100),(R u120 Z2792 120),Z3999⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),Z2064,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z478,(R Z1338 u92 92),(R u46 Z2342 46),Z3493⟩,⟨Z793,(R u127 Z1586 127),(R (R Z2618 u59 59) u179 179),Z3896⟩,⟨Z989,(R Z1814 u100 100),(R u120 Z2886 120),Z4021⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4148,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1193,(R u46 Z2135 46),(R u127 (R u120 Z3295 120) 127)⟩,⟨(R u76 Z500 76),(R (R Z1391 u75 75) u92 92),(R u127 Z2414 127),Z3547⟩,⟨Z896,(R (R Z1630 u64 64) u160 160),Z2651,Z3941⟩,⟨Z1025,(R u101 Z1896 101),(R u57 Z2924 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4070,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨(R u79 Z346 79),Z1229,(R Z2220 u75 75),Z3328⟩,⟨(R u79 Z645 79),(R u62 Z1513 62),(R (R Z2483 u80 80) u110 110),Z3666⟩,⟨Z930,(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3985⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),Z2020,(R u121 Z3040 121)⟩,⟨(R u1 Z415 1),Z1293,(R u46 (R u37 Z2284 37) 46),Z3441⟩,⟨(R (R Z720 u80 80) u110 110),(R Z1551 u126 126),(R (R Z2567 u58 58) u178 178),Z3813⟩,⟨Z968,(R u36 Z1773 36),Z2806,Z4003⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨(R Z482 u12 12),Z1352,(R u46 Z2347 46),Z3501⟩,⟨(R (R Z800 u12 12) u15 15),(R u127 Z1592 127),Z2627,Z3902⟩,⟨Z1001,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2896 120),Z4026⟩⟩,⟨⟨⟨Z284,Z4157,Z284,Z284⟩,(R Z1205 u56 56),(R Z2166 u110 110),(R u127 (R u120 Z3299 120) 127)⟩,⟨Z504,(R u21 Z1456 21),(R u127 (R u79 Z2418 79) 127),Z3560⟩,⟨Z900,(R Z1654 u92 92),(R u36 Z2661 36),Z3945⟩,⟨(R Z1036 u92 92),Z1905,(R u57 Z2928 57),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
