import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2715289 : Store4 := (node (node (node (node (node (lf 57349) (lf 139100906021045) (lf 15638241481) (lf 57349)) (node (lf 29139004465157) (lf 43985364615176) (lf 137454121795762) (lf 29139004465157)) (node (lf 1324114368627269638) (lf 1728595) (lf 3277079) (lf 1324114368627269638)) (node (lf 3557187603) (lf 15101321431) (lf 85772107743256) (lf 3557187603))) (node (node (lf 2617319431) (lf 4161241136) (lf 132507057823917) (lf 2617319431)) (node (lf 118209782161559) (lf 7315497029) (lf 68727732019293) (lf 118209782161559)) (node (lf 1044936279761125512) (lf 52232641470535) (lf 3211569) (lf 1044936279761125512)) (node (lf 846777897163571364) (lf 1153045214430625952) (lf 125354795368476) (lf 846777897163571364))) (node (node (lf 40133315338245) (lf 125907571875973) (lf 16175194319) (lf 40133315338245)) (node (lf 101165808427144) (lf 14966989007) (lf 140754267521246) (lf 101165808427144)) (node (lf 12685025453) (lf 14967087323) (lf 3293515) (lf 12685025453)) (node (lf 855785096552530070) (lf 1062975421309026468) (lf 117659958689846) (lf 855785096552530070))) (node (node (lf 13490135177) (lf 113812943986823) (lf 9445818464107209818288) (lf 13490135177)) (node (lf 29140078338053) (lf 62128917192777) (lf 3227907) (lf 29140078338053)) (node (lf 11745419407) (lf 15101305037) (lf 3244399) (lf 11745419407)) (node (lf 12550824091) (lf 1071984270166769830) (lf 136353804124246) (lf 12550824091)))) (node (node (node (lf 1204357) (lf 139100905971869) (lf 1941613) (lf 1204357)) (node (lf 30238247673875) (lf 1044949476249747592) (lf 17181909176) (lf 30238247673875)) (node (lf 12282290311) (lf 1761491) (lf 3309861) (lf 12282290311)) (node (lf 12550840499) (lf 1008928926708973774) (lf 109961363914776) (lf 12550840499))) (node (node (lf 4765048839) (lf 507952) (lf 139104127590573) (lf 4765048839)) (node (lf 963870385950048390) (lf 15906513101) (lf 68727664771132) (lf 963870385950048390)) (node (lf 163831125229612) (lf 51682885648406) (lf 3350935) (lf 163831125229612)) (node (lf 103366442524836) (lf 15436906723) (lf 1474612) (lf 103366442524836))) (node (node (lf 9740205138888510980100) (lf 1026932878649892996) (lf 1080995317645164718) (lf 9740205138888510980100)) (node (lf 51131384569877) (lf 13893165199) (lf 137454927200446) (lf 51131384569877)) (node (lf 15906349229) (lf 68725987057755) (lf 3195229) (lf 15906349229)) (node (lf 12416639157) (lf 61029808136231) (lf 131953610063926) (lf 12416639157))) (node (node (lf 7674638256168252850312) (lf 127008023109831) (lf 1007699) (lf 7674638256168252850312)) (node (lf 1315106069726666756) (lf 123709085573321) (lf 3318163) (lf 1315106069726666756)) (node (lf 7583703087) (lf 16980353229) (lf 3187075) (lf 7583703087)) (node (lf 8389107771) (lf 128108608659657) (lf 131956428636256) (lf 8389107771)))) (node (node (node (lf 2483101701) (lf 1564735) (lf 68727060930605) (lf 2483101701)) (node (lf 47832447000599) (lf 1695949) (lf 8389615675) (lf 47832447000599)) (node (lf 127005875298439) (lf 14430134419) (lf 3309863) (lf 127005875298439)) (node (lf 12550824083) (lf 6510329948) (lf 126454038577176) (lf 12550824083))) (node (node (lf 13355835527) (lf 42336097181701) (lf 1957999) (lf 13355835527)) (node (lf 13745371906056) (lf 15906480269) (lf 1153060609606910140) (lf 13745371906056)) (node (lf 1417261) (lf 122060220809366) (lf 3342661) (lf 1417261)) (node (lf 34088551858214) (lf 59380406698052) (lf 1835104) (lf 34088551858214))) (node (node (lf 13490004103) (lf 56630687899719) (lf 62129856716849) (lf 13490004103)) (node (lf 88521223381137) (lf 53331750412361) (lf 17249018097) (lf 88521223381137)) (node (lf 4228259887) (lf 53332555702301) (lf 3244383) (lf 4228259887)) (node (lf 16711622837) (lf 60480052314150) (lf 125357748158536) (lf 16711622837))) (node (node (lf 12013756563) (lf 1035941177416278150) (lf 679987) (lf 12013756563)) (node (lf 15369412773) (lf 132505178595473) (lf 3211529) (lf 15369412773)) (node (lf 11216124826914795126800) (lf 1826911) (lf 85771570872336) (lf 11216124826914795126800)) (node (lf 8389107765) (lf 16175145191) (lf 138553766936676) (lf 8389107765)))) (node (node (node (lf 4630814725) (lf 12819325111) (lf 13429788193594314162220) (lf 4630814725)) (node (lf 100615582834835) (lf 5436448837) (lf 16980598971) (lf 100615582834835)) (node (lf 15637717129) (lf 1720516) (lf 3244331) (lf 15637717129)) (node (lf 32988906012708) (lf 1153045214564942032) (lf 100066027552796) (lf 32988906012708))) (node (node (lf 1122313) (lf 13758963909) (lf 1648378493358686254) (lf 1122313)) (node (lf 828750302635278472) (lf 7449747535) (lf 17249034479) (lf 828750302635278472)) (node (lf 4094009381) (lf 1794139) (lf 3162443) (lf 4094009381)) (node (lf 101717107957927) (lf 130307766132933) (lf 2031736) (lf 101717107957927))) (node (node (lf 13490004101) (lf 56630687883271) (lf 62129655382064) (lf 13490004101)) (node (lf 88521156264080) (lf 53331750395977) (lf 1157563659344281824) (lf 88521156264080)) (node (lf 7449600047) (lf 15101305051) (lf 3260781) (lf 7449600047)) (node (lf 4094124083) (lf 131407143297191) (lf 123159664394326) (lf 4094124083))) (node (node (lf 29139004465171) (lf 44535120453641) (lf 2056371) (lf 29139004465171)) (node (lf 1368103) (lf 132506252353741) (lf 3178773) (lf 1368103)) (node (lf 16174686353) (lf 1576312102422495310) (lf 125353990062096) (lf 16174686353)) (node (lf 68723570810925) (lf 132506789388489) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 155655) (lf 139100906021021) (lf 16712081641) (lf 155655)) (node (lf 10182728842672787832836) (lf 1044949476249747652) (lf 2039929) (lf 10182728842672787832836)) (node (lf 12282355879) (lf 6107619411) (lf 3178789) (lf 12282355879)) (node (lf 3959873587) (lf 15101321423) (lf 1245208) (lf 3959873587))) (node (node (lf 4764803079) (lf 4161241136) (lf 139104396091597) (lf 4764803079)) (node (lf 118209782145171) (lf 7315628109) (lf 68726792364093) (lf 118209782145171)) (node (lf 1044936280432230536) (lf 47834326425623) (lf 3244337) (lf 1044936280432230536)) (node (lf 103366442524850) (lf 1859683) (lf 126454307012636) (lf 103366442524850))) (node (node (lf 40133852209157) (lf 15369609413) (lf 16175194287) (lf 40133852209157)) (node (lf 102814874558611) (lf 16040730831) (lf 140754267521214) (lf 102814874558611)) (node (lf 15906250925) (lf 16846135515) (lf 3342667) (lf 15906250925)) (node (lf 828762948696850582) (lf 1062977070777794724) (lf 123157516910646) (lf 828762948696850582))) (node (node (lf 95117487743109) (lf 127008023060679) (lf 9445818464106941382832) (lf 95117487743109)) (node (lf 55528894341157) (lf 53331750363153) (lf 3252619) (lf 55528894341157)) (node (lf 16040452263) (lf 16980386013) (lf 3285391) (lf 16040452263)) (node (lf 1548349) (lf 1071983720075411622) (lf 138552827412566) (lf 1548349)))) (node (node (node (lf 1204359) (lf 139100905906333) (lf 68727060930661) (lf 1204359)) (node (lf 47830433718291) (lf 1044949476249731208) (lf 16712007864) (lf 47830433718291)) (node (lf 15503646887) (lf 1794259) (lf 3326245) (lf 15503646887)) (node (lf 12148170899) (lf 1843297) (lf 117657945423896) (lf 12148170899))) (node (node (lf 10134560903) (lf 491568) (lf 1080994217999302828) (lf 10134560903)) (node (lf 1253401) (lf 14832738501) (lf 68726725247036) (lf 1253401)) (node (lf 1433773) (lf 47834259308566) (lf 3178821) (lf 1433773)) (node (lf 1499191) (lf 1876069) (lf 1490998) (lf 1499191))) (node (node (lf 9731907719) (lf 1630279) (lf 1974385) (lf 9731907719)) (node (lf 103914654638221) (lf 16040845519) (lf 17249050873) (lf 103914654638221)) (node (lf 15906218125) (lf 53332555816989) (lf 3244381) (lf 15906218125)) (node (lf 12416639129) (lf 60480052543558) (lf 138550679928886) (lf 12416639129))) (node (node (lf 1204243) (lf 118211393151111) (lf 1007667) (lf 1204243)) (node (lf 12148121765) (lf 132505178595529) (lf 3326211) (lf 12148121765)) (node (lf 3288702993) (lf 14832738461) (lf 3219847) (lf 3288702993)) (node (lf 68723570860085) (lf 15638257893) (lf 138553498501216) (lf 68723570860085)))) (node (node (node (lf 4630585349) (lf 4228341815) (lf 68726792429645) (lf 4630585349)) (node (lf 47832446984211) (lf 1794253) (lf 1702428837122097210) (lf 47832446984211)) (node (lf 1035927981531652230) (lf 14698569875) (lf 3326247) (lf 1035927981531652230)) (node (lf 837769598330101906) (lf 6510329936) (lf 131951596797976) (lf 837769598330101906))) (node (node (lf 11208417415) (lf 55530236715013) (lf 62129856897103) (lf 11208417415)) (node (lf 1677901832) (lf 1695823) (lf 1153060609606779068) (lf 1677901832)) (node (lf 3288703013) (lf 118211594469526) (lf 3211591) (lf 3288703013)) (node (lf 34088551858198) (lf 59380406698020) (lf 1867876) (lf 34088551858198))) (node (node (lf 9731907717) (lf 47833655336967) (lf 62129789829200) (lf 9731907717)) (node (lf 123705863938201) (lf 62127843434569) (lf 17249018081) (lf 123705863938201)) (node (lf 7449485359) (lf 68725987057693) (lf 3318163) (lf 7449485359)) (node (lf 16711622809) (lf 131407277777095) (lf 126457259802696) (lf 16711622809))) (node (node (lf 945853788618670227) (lf 1035945575865442438) (lf 67076786634802) (lf 945853788618670227)) (node (lf 15369281669) (lf 123709085556937) (lf 3227913) (lf 15369281669)) (node (lf 16174686383) (lf 53332690034775) (lf 1179664) (lf 16174686383)) (node (lf 4094009373) (lf 136904835915977) (lf 131956831289446) (lf 4094009373)))) (node (node (node (lf 13221568645) (lf 12819292335) (lf 13429788191944442740780) (lf 13221568645)) (node (lf 118207768879251) (lf 6241787981) (lf 2056411) (lf 118207768879251)) (node (lf 828759099600830600) (lf 14765670596) (lf 3260715) (lf 828759099600830600)) (node (lf 32988906012692) (lf 1013431976714698912) (lf 109961632350236) (lf 32988906012692))) (node (node (lf 13745036271623) (lf 125907840344261) (lf 16175194343) (lf 13745036271623)) (node (lf 87971199107208) (lf 6375989319) (lf 17248936159) (lf 87971199107208)) (node (lf 7315234853) (lf 6376104027) (lf 3195211) (lf 7315234853)) (node (lf 105015777091751) (lf 1062977070778040516) (lf 2064508) (lf 105015777091751))) (node (node (lf 10268844169) (lf 12027736546106405347334) (lf 141303419363565) (lf 10268844169)) (node (lf 123156108116120) (lf 62127843418185) (lf 3162371) (lf 123156108116120)) (node (lf 11879702695) (lf 139103322218715) (lf 3309933) (lf 11879702695)) (node (lf 4228341811) (lf 1071984270166999238) (lf 125358687682646) (lf 4228341811))) (node (node (lf 15944596496389) (lf 43985364631620) (lf 1859795) (lf 15944596496389)) (node (lf 56628540203047) (lf 123709085556881) (lf 3277077) (lf 56628540203047)) (node (lf 1466419) (lf 123710025195735) (lf 126453501706256) (lf 1466419)) (node (lf 68723570810909) (lf 16175145189) (lf 68723570810909) (lf 68723570810909))))) (node (node (node (node (lf 141838207991812) (lf 103915996946589) (lf 16175145161) (lf 141838207991812)) (node (lf 10182836931262867980292) (lf 8560226109437932765320) (lf 17181909224) (lf 10182836931262867980292)) (node (lf 11745419399) (lf 5839151123) (lf 3195173) (lf 11745419399)) (node (lf 3691405331) (lf 14967070935) (lf 98966247473176) (lf 3691405331))) (node (node (lf 2617434119) (lf 507964) (lf 139104396091565) (lf 2617434119)) (node (lf 118209782145159) (lf 14027432133) (lf 68727664902236) (lf 118209782145159)) (node (lf 1044936280432214152) (lf 52232641372183) (lf 3277117) (lf 1044936280432214152)) (node (lf 101167217918116) (lf 6913040483) (lf 131951865233436) (lf 101167217918116))) (node (node (lf 40133852274697) (lf 13758931077) (lf 16040911055) (lf 40133852274697)) (node (lf 120407060603027) (lf 14966972615) (lf 140754267390142) (lf 120407060603027)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 3277139) (lf 12684992677)) (node (lf 855785096552431766) (lf 1892455) (lf 125356540198966) (lf 855785096552431766))) (node (node (lf 44533509398537) (lf 118210990497927) (lf 9445818463007429755056) (lf 44533509398537)) (node (lf 55528894275589) (lf 62127843385361) (lf 3260675) (lf 55528894275589)) (node (lf 16040583343) (lf 15101304989) (lf 3342703) (lf 16040583343)) (node (lf 4094124085) (lf 132506789404901) (lf 125359358771296) (lf 4094124085)))) (node (node (node (lf 9798992004) (lf 851282596235411612) (lf 62129722662989) (lf 9798992004)) (node (lf 30238247673863) (lf 647245) (lf 2056315) (lf 30238247673863)) (node (lf 15503515783) (lf 1728659) (lf 3211559) (lf 15503515783)) (node (lf 12550856883) (lf 53332690051153) (lf 123155503644696) (lf 12550856883))) (node (node (lf 11208302727) (lf 1613893) (lf 1135039063399170220) (lf 11208302727)) (node (lf 13745439023113) (lf 15906480325) (lf 141304224522429) (lf 13745439023113)) (node (lf 1532077) (lf 51682885550102) (lf 3227973) (lf 1532077)) (node (lf 34638307680295) (lf 59930162520101) (lf 1638472) (lf 34638307680295))) (node (node (lf 10268778631) (lf 47834058006599) (lf 62129856946257) (lf 10268778631)) (node (lf 121508719763613) (lf 16040714383) (lf 17249050865) (lf 121508719763613)) (node (lf 1433647) (lf 68725718605853) (lf 3277149) (lf 1433647)) (node (lf 16711622839) (lf 60480052543526) (lf 117661166649416) (lf 16711622839))) (node (node (lf 1543675923) (lf 127008023044231) (lf 811091) (lf 1543675923)) (node (lf 15369347237) (lf 114912858284177) (lf 3350935) (lf 15369347237)) (node (lf 7583703085) (lf 16980353181) (lf 3309947) (lf 7583703085)) (node (lf 4094074925) (lf 136905372803303) (lf 126459138850916) (lf 4094074925)))) (node (node (node (lf 2483200005) (lf 4228309039) (lf 68726792429613) (lf 2483200005)) (node (lf 47832446984199) (lf 1794255) (lf 2072827) (lf 47832446984199)) (node (lf 12416508069) (lf 14765670596) (lf 3162411) (lf 12416508069)) (node (lf 1482805) (lf 6510313552) (lf 138548666662936) (lf 1482805))) (node (node (lf 13355901063) (lf 1459208065542299652) (lf 62129856897071) (lf 13355901063)) (node (lf 1677885448) (lf 5436465223) (lf 1139548160517701820) (lf 1677885448)) (node (lf 4094042157) (lf 122060220711062) (lf 3293511) (lf 4094042157)) (node (lf 30239925518358) (lf 55531914428452) (lf 1884262) (lf 30239925518358))) (node (node (lf 10268778629) (lf 56629748359175) (lf 62129789829168) (lf 10268778629)) (node (lf 123705863938193) (lf 62128917192783) (lf 17248952545) (lf 123705863938193)) (node (lf 4228243495) (lf 12839366271999406604316) (lf 3178861) (lf 4228243495)) (node (lf 1531963) (lf 128108608413863) (lf 131954818023496) (lf 1531963))) (node (node (lf 15944596496403) (lf 1646665) (lf 2056419) (lf 15944596496403)) (node (lf 125906229502117) (lf 132505178579145) (lf 3293449) (lf 125906229502117)) (node (lf 11879686289) (lf 53332690001999) (lf 100065222246416) (lf 11879686289)) (node (lf 8389107757) (lf 16712016103) (lf 138553901154406) (lf 8389107757)))) (node (node (node (lf 13221798021) (lf 105015844192430) (lf 139104396091621) (lf 13221798021)) (node (lf 100615582834823) (lf 7315529805) (lf 2056379) (lf 100615582834823)) (node (lf 1044936280432230564) (lf 1802436) (lf 3309867) (lf 1044936280432230564)) (node (lf 29140413874196) (lf 1153045214564941984) (lf 117658213859356) (lf 29140413874196))) (node (node (lf 40133315338247) (lf 15369576645) (lf 132507192058063) (lf 40133315338247)) (node (lf 101165808427158) (lf 7449862223) (lf 17248936127) (lf 101165808427158)) (node (lf 7315365933) (lf 6241869907) (lf 3244363) (lf 7315365933)) (node (lf 105015642742935) (lf 1062977070778040484) (lf 100067638165556) (lf 105015642742935))) (node (node (lf 110511187435657) (lf 118211393167559) (lf 9445818464107210014928) (lf 110511187435657)) (node (lf 123156108116112) (lf 62128917192781) (lf 3187075) (lf 123156108116112)) (node (lf 12819243183) (lf 16980353243) (lf 3342701) (lf 12819243183)) (node (lf 12819341499) (lf 1071984270166999206) (lf 126458199326806) (lf 12819341499))) (node (node (lf 29139004497941) (lf 40136872591368) (lf 1859763) (lf 29139004497941)) (node (lf 56628540137479) (lf 132506252353737) (lf 3293461) (lf 56628540137479)) (node (lf 3691421747) (lf 15101321435) (lf 131951059927056) (lf 3691421747)) (node (lf 95509714816837451367415836) (lf 136904835899593) (lf 95509714816837451367415836) (lf 95509714816837451367415836))))) (node (node (node (node (lf 1106053) (lf 139100905971885) (lf 16712016073) (lf 1106053)) (node (lf 1237015) (lf 1044945627757707400) (lf 140754200363192) (lf 1237015)) (node (lf 15503581351) (lf 1522266157846519826) (lf 3227941) (lf 15503581351)) (node (lf 12282405043) (lf 14967038159) (lf 100065759117336) (lf 12282405043))) (node (node (lf 4764917767) (lf 4161241136) (lf 139104127590605) (lf 4764917767)) (node (lf 819738705199775878) (lf 14832771277) (lf 68727664902204) (lf 819738705199775878)) (node (lf 483373) (lf 51682885648454) (lf 3277119) (lf 483373)) (node (lf 103366241173668) (lf 15504023779) (lf 138548935098396) (lf 103366241173668))) (node (node (lf 9739988966106397196292) (lf 15369543813) (lf 16040911023) (lf 9739988966106397196292)) (node (lf 1286173) (lf 16040714439) (lf 140753462083774) (lf 1286173)) (node (lf 15906218149) (lf 1810525) (lf 3178845) (lf 15906218149)) (node (lf 855784546461073558) (lf 56631493189671) (lf 126456051843126) (lf 855784546461073558))) (node (node (lf 7674638247921714299016) (lf 127007083520135) (lf 1007715) (lf 7674638247921714299016)) (node (lf 1315079681447600132) (lf 62128917192721) (lf 3293443) (lf 1315079681447600132)) (node (lf 1450033) (lf 139103322218701) (lf 3252619) (lf 1450033)) (node (lf 4094124061) (lf 136904835916005) (lf 126458870415456) (lf 4094124061)))) (node (node (node (lf 1409359877) (lf 1135011022429847708) (lf 68727060930637) (lf 1409359877)) (node (lf 47830433718279) (lf 181425459019852) (lf 8389615707) (lf 47830433718279)) (node (lf 127005875364007) (lf 14698602707) (lf 3227943) (lf 127005875364007)) (node (lf 12282388627) (lf 53332622934096) (lf 125354526933016) (lf 12282388627))) (node (node (lf 13355786375) (lf 55530505183301) (lf 1135037413527748780) (lf 13355786375)) (node (lf 1677901844) (lf 15906611405) (lf 1153060609606910172) (lf 1677901844)) (node (lf 12483674284) (lf 122060220809414) (lf 3293509) (lf 12483674284)) (node (lf 34638307581975) (lf 59930162274341) (lf 1753174) (lf 34638307581975))) (node (node (lf 110511187370119) (lf 56630151028807) (lf 62129856946225) (lf 110511187370119)) (node (lf 990895282853224588) (lf 1712209) (lf 17249050849) (lf 990895282853224588)) (node (lf 3288719399) (lf 68725987057741) (lf 3211615) (lf 3288719399)) (node (lf 12416622745) (lf 56631426072614) (lf 123158724870216) (lf 12416622745))) (node (node (lf 12013723795) (lf 963883583378350214) (lf 811059) (lf 12013723795)) (node (lf 12148056197) (lf 132506252353743) (lf 3178761) (lf 12148056197)) (node (lf 7583703057) (lf 9298167940976811278492) (lf 83572547584016) (lf 7583703057)) (node (lf 4094074909) (lf 132506789404873) (lf 131956697071716) (lf 4094074909)))) (node (node (node (lf 4630683653) (lf 1432179320012849198) (lf 13429734148748914294828) (lf 4630683653)) (node (lf 10256777044238822162438) (lf 14631420108) (lf 16980599003) (lf 10256777044238822162438)) (node (lf 12416508041) (lf 1802450) (lf 3195179) (lf 12416508041)) (node (lf 33538661834789) (lf 141302345474209) (lf 1277980) (lf 33538661834789))) (node (node (lf 13356032135) (lf 1459221259950268420) (lf 1648379043718479918) (lf 13356032135)) (node (lf 101715631349911) (lf 6376005711) (lf 1153060608667254972) (lf 101715631349911)) (node (lf 7315267629) (lf 999917328870719638) (lf 3342663) (lf 7315267629)) (node (lf 34088551759894) (lf 59380406452260) (lf 1966192) (lf 34088551759894))) (node (node (lf 110511187370117) (lf 56630687948871) (lf 62129789599792) (lf 110511187370117)) (node (lf 123705863905425) (lf 53331750412305) (lf 141304224751841) (lf 123705863905425)) (node (lf 7449468967) (lf 12839492372788972978204) (lf 3244397) (lf 7449468967)) (node (lf 4228358203) (lf 127008828350631) (lf 138551887888456) (lf 4228358203))) (node (node (lf 29138736029715) (lf 40136939708425) (lf 2056403) (lf 29138736029715)) (node (lf 125906229436549) (lf 114912724066449) (lf 3326217) (lf 125906229436549)) (node (lf 16174686381) (lf 1576312652513886286) (lf 117657408552976) (lf 16174686381)) (node (lf 8389107741) (lf 15638257865) (lf 138554572243056) (lf 8389107741)))) (node (node (node (lf 1543577607) (lf 4228358193) (lf 132507057823949) (lf 1543577607)) (node (lf 118207768879239) (lf 6241755205) (lf 2072701) (lf 118207768879239)) (node (lf 1044931881714614408) (lf 1761367) (lf 3326251) (lf 1044931881714614408)) (node (lf 32988905898004) (lf 1153045214564843680) (lf 123155772080156) (lf 32988905898004))) (node (node (lf 40133852209159) (lf 13490495621) (lf 132507192058031) (lf 40133852209159)) (node (lf 101165338640520) (lf 14027448519) (lf 16040845503) (lf 101165338640520)) (node (lf 11879686309) (lf 8255152219) (lf 3260747) (lf 11879686309)) (node (lf 855785096552530086) (lf 1044961022799544484) (lf 109963377180726) (lf 855785096552530086))) (node (node (lf 13490069641) (lf 127007486189767) (lf 9445818464107210014896) (lf 13490069641)) (node (lf 1351717) (lf 53331750395921) (lf 3195139) (lf 1351717)) (node (lf 12819226791) (lf 14832853149) (lf 3211631) (lf 12819226791)) (node (lf 12685107379) (lf 1044962122311188646) (lf 131955757547606) (lf 12685107379))) (node (node (lf 29138736029701) (lf 43985364631560) (lf 1728691) (lf 29138736029701)) (node (lf 1324087980348203014) (lf 123709085524113) (lf 3326229) (lf 1324087980348203014)) (node (lf 3959857203) (lf 123710025162959) (lf 138548129792016) (lf 3959857203)) (node (lf 103916399665309) (lf 16712016101) (lf 103916399665309) (lf 103916399665309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcba2fcc251064d 0x11bc0da45fb870e 0x94419645fd879e 0x180623e83dc8bff) (w 0x69c07880eb0855 0x1302301c47f055a 0xc2c18b460588ee 0x182602280b28c0f)) (q (w 0xc5a305c4710651 0x6ca306c4af08ee 0x8fc18c460f82fa 0x184e03e819a8c23) (w 0x185e238861583de 0xf2a30cc4cb0c19 0x15ac29d461b874a 0x15662b185588c3b))) (q (q (w 0x121230fc4950965 0x10041dd46218996 0x189608583de8c47 0xc52313c2630665) (w 0x133c30f46298472 0x18b6075812e8c57 0x672317c2390639 0x101c245463182fa)) (q (w 0x14742a985408c67 0x4ba31ac129051e 0x99400646378886 0x4a4276851e84cb) (w 0x18e618483168a3f 0xc5a31dc2090965 0xdac14b463d86da 0x72c2de463f86be)))) (q (q (q (w 0xa941444641839e 0x4fc0974643850e 0x8e41b5831c827f 0xdb424a863a8c8b) (w 0x191e0c7800c8c77 0x70a324c219025d 0x1474094464b88fe 0x13a609884e90a3b)) (q (w 0x19361a082ab052d 0x31618980c50689 0x193e134825f0b99 0x19460be81ef0335) (w 0x194e1a981fb0951 0x66a32ac63f062d 0xaac18c465782fa 0x12a232dc2970cb3))) (q (q (w 0xd0c240465d86a6 0x198632282968cbf 0xa2a331c6550616 0x12a2332c2cf0072) (w 0xc241984667868e 0xc6432683168cd3 0x102c1de858e8c9b 0x164c1a984ab0812)) (q (w 0x7bc26584d10b2a 0x74408a85810b0a 0x45624583090caa 0xefa335c16f0455) (w 0x19ac2c9466d847a 0xa2c17b82f50ade 0x16140fd81170472 0x19bc26585948cdf))))) (q (q (q (q (w 0x19c623584a88cdf 0x122a339c1d10915 0x1652337c4850cde 0x125e24684970ca6) (w 0x194e26482110361 0xc2c240817b0c9a 0x125c24081b90b0e 0x161433782970616)) (q (w 0x122c33185810ce6 0xf641ea80f904be 0x6ec26441b987ae 0x161c0be86528377) (w 0x122c07c81bb092f 0x193617083928377 0x1234310865d0b29 0xc7c13782c50376))) (q (q (w 0x4520ddc1ef006e 0xf640dd858b04d2 0xf5424281b907ae 0x7c425441158b0a) (w 0xc5c1a3836d0b2a 0x16042c28477091a 0x18742af41bb822a 0xc2432a43d7851e)) (q (w 0x125a329c03704de 0x6ec32982c50216 0x3e42c281150b02 0x8aa08ac1b907b2) (w 0x19cc08a41b983ee 0x5f40d8411587aa 0x125e24a84c08377 0x1428c856709c1)))) (q (q (q (w 0xefc0a3842c8b0b 0x81c097465d8776 0x91c32e466f8402 0x19de20584588ceb) (w 0x66233cc2e104f5 0x119c1d9467b82fa 0x19fe0c381a48cfb 0x80e101820b025d)) (q (w 0x1202275c4ed09d5 0x63409744ed831a 0x171420585c88d03 0x1a1617083948d07) (w 0x1a1e231814308b9 0x10ba344c3d50909 0x4ba345c45d0d0e 0x7c4115468d893a))) (q (q (w 0x1a46170827e8d1f 0x129a349c17d0369 0x21c05946958822 0x138c27080048d2f) (w 0x138e0f184a889c3 0x4ba0d0c1870341 0x16140944699820e 0x1a6e17183948b0b)) (q (w 0xec228cc5190251 0x14f4147469d88ce 0x8140ff812e8a7b 0x1a8620584aa8d3f) (w 0x1a8e26584d10bed 0x64a0a2c1450345 0x136c002407180e2 0x244195419389ba)))))) (q (q (q (q (q (w 0x137604680b289b7 0x2d2352c4950985 0x10c05a46a780fe 0x1a2626586888d53) (w 0x6d2339c3d50ce5 0x244355c32b08e2 0x1abe12383be8d5b 0x198e01b866304dd)) (q (w 0x66a358c6710335 0x7c40cd46b382f6 0xd4c33886b580fa 0x98c329467183e2) (w 0x13a434646538cc6 0xd2414781070a82 0x132424684a9069e 0x6ec10882150426))) (q (q (w 0xacc0f883d901f2 0x165c2d58653058a 0x16ac0be81f10c26 0x45634485bb022a) (w 0xc721ecc07d0169 0x7c433344e9848e 0x199c18b4613862e 0x198e10882248ca7)) (q (w 0x63c24046678992 0x4542d44689861a 0x122a08ac6730216 0x102c252467383a6) (w 0x10440fc84a68d6f 0xa3c30e854e8823 0x184060461d86f2 0x89e0b782268d73)))) (q (q (q (w 0xf5424581d30229 0xf562348326822b 0xeca35dc3090631 0xaa422f46bd88de) (w 0x11b41e546bf88c6 0x9fa361c32b0d83 0xe9c1ef46c585ca 0x1b261bf832e8d8f)) (q (w 0xf32365c3090665 0x37c0d446cd874a 0x1b4623683ce8d9f 0x122a369c3a707b9) (w 0x119c1e546d587e6 0x1b6617983a08daf 0x1b6e177837f073d 0xf8a36ec40b094d))) (q (q (w 0xd1c18e46df8496 0x1b8e12583de8dc3 0x12c2372c6d10655 0x57409f44b1883a) (w 0x1b9e01783de827f 0x692374c4750985 0x13ac00246eb88fa 0x1bb6128832a89d7)) (q (w 0x6fa324c21b0c91 0x86c261816382c6 0x5140d246ef892a 0x1bc61c08330828b) (w 0x2a600480070151 0x302367c1e30d9d 0xb9422c4397872e 0x1bd61d283ce8de7))))) (q (q (q (q (w 0x1bbc33746f784a2 0xfbc14446ef830e 0xe9c1ed46f985fa 0x1bf613386f88df7) (w 0x12340d982110989 0x78403846ff88d6 0x7860e6863280e3 0x12380c3530721)) (q (w 0x137c00244e789ce 0x16272800489bf 0x4a2272c5150251 0x146c09445158a2e) (w 0x145e29c828e8253 0xa3a28dc53b051d 0x150414745398a7e 0xa3e2a1828e8a77))) (q (q (w 0x124a183c545060d 0x15a427244938ada 0x145e2b4851689cb 0x1522282c56b0a09) (w 0x15ac26f453f8ad6 0x14562b5851489bf 0x13ca28dc56b0a35 0x159c28344f38ace)) (q (w 0x143e2b3850e8a0f 0x12296c5670a59 0x158c09440058ac6 0x14e62b185388253) (w 0x13f227ac55309e9 0x154c29744fd8aa6 0x14d62a985348a5f 0x14ea273c55309cd)))) (q (q (q (w 0x14a4285453b8aa6 0x144e29485128a17 0x13fa27bc52909ed 0x11bc0ce44ff8a52) (w 0x181422082968a53 0x12ac20483c08a83 0xc7418c834708f6 0x150e1c182968783)) (q (w 0x183418584230a82 0x322a0c363062e 0x7c42d34545847e 0x5fc2c2454983de) (w 0x8f414545538302 0x322b1c2fd07f2 0x11722b3c09d0132 0x150a2b4c41f05f2))) (q (q (w 0x524259454386fa 0x11dc2b6c42b0ad7 0xc5c18e8703855a 0x68a382c3630c1a) (w 0x11e424e8145041e 0x3c40c581a48e0f 0x1c2e32481c08e13 0x1bca386c1ef0455)) (q (w 0x872379c16f0816 0x125424b84c502ca 0xc1412984e08e1f 0x8a2388c329065a) (w 0x3bc0d2471382de 0x15b42574715830e 0xe0c17783988adb 0x1c66186800c8e2f))))))) (q (q (q (q (q (q (w 0xab42b6471b862e 0x119c252471d862a 0xb84140471f8766 0x1c8e16e83948e43) (w 0x1382392c4950989 0xb7414747278112 0x1034229472985aa 0x10c41b884c08e57)) (q (w 0x25c00285008e5b 0x14ec2ad841a812f 0x1cbe0c281b28a03 0xe1414b47318112) (w 0x1cd623881b28e67 0x149239bc4990965 0x13ea0fec1fd0252 0x9742fd4005800a))) (q (q (w 0x14961b4862889f7 0x1c9a314c07509cd 0x102c1d8408d811a 0x1ce624884a88e4f) (w 0xa7428b85550831 0x98c1974419826e 0x1cf626684968e77 0x1cfe0a8814f036d)) (q (w 0x1ce23a0c1350955 0x1a74252474383d2 0x11ca3a2c4130532 0x1404243ad875a) (w 0x9e01383ce800b 0x2160a9814f0d99 0xf2a3a3c3a50765 0x1d2e15d8749857a)))) (q (q (q (w 0x148a013c025004d 0x10ec231452389c2 0x1d3e1d283b08e9b 0xede14f82a3076d) (w 0x13842a6807506ad 0xec23a8c53d0a72 0xc2418d47538546 0x1d560f182248637)) (q (w 0x129a1d6c4a10759 0x1b400244a18d3a 0x1d6600e800c8eaf 0x13623a0c1370e81) (w 0x1d6e26284c90876 0xdba3aec43b07c1 0x125a3afc3190556 0x133430f47618882))) (q (q (w 0x14ec2ad84168ec7 0x1d9616883928ab7 0x89210bc527042d 0x1322293c1e90426) (w 0x8cc13e476788ea 0x1dae1d283b48ed3 0xa3a1b4c369052d 0xc2439d476d845e)) (q (w 0xbac17a82968e77 0x1dc626884888edf 0xc5c18c82ab0491 0x12123bac0090ee7) (w 0x196c18b44d189a2 0xde619d83788cb7 0xe523bbc3710725 0xb8c1c9477985be))))) (q (q (q (q (w 0x1df623c81a48ef7 0x1dfe043824b066d 0x89212ec25d052d 0xc24308478183ee) (w 0x1e1624784a48f07 0x11223c3c2e708b1 0xc44006444982ca 0x1e2e220868a8f13)) (q (w 0xe4a3c6c69f0345 0x18e23c7c27b0576 0xb443c74791868e 0x1e4e39f82288f1f) (w 0x1d223cac0850451 0x104c1d84749849e 0xe943a44797845e 0x1d2e3a583928f33))) (q (q (w 0x6c23cdc039023d 0x6d23cec21501f6 0x139c046879f81fa 0xf2a3d0c51d0a32) (w 0x1d2c15cc2b9056a 0x1e8e0bd84728e97 0x8aa3d2c55f086d 0x40c0df416b82d6)) (q (w 0x1ea61c2832e8f4f 0x12a23d5c13b01cd 0x7c425347ad88d2 0x1ec616382708f5f) (w 0xc723d9c4d30911 0xee42b647b586c6 0x1ede20584a08adb 0x1eda373c02d0dcd)))) (q (q (q (w 0x7c435047b983e2 0x1ef605083308f77 0x9c2027c04f0019 0x93c1e547bf858a) (w 0xac06047c18866 0xdc426247c3817a 0x1b4636885f88f8b 0x3d621080f50779)) (q (w 0x4561ed811507b9 0x1f1e1f383a70775 0x4520b1c16502c5 0x13aa08ac3e7074e) (w 0x1c443e4c08b011e 0x1c9a3e5c53d051e 0x98c14147cd874a 0x13140b1868c8f9f))) (q (q (w 0xc523e8c649098e 0x11436247d3847a 0xd241b983908d8b 0x1f5e1a786848fab) (w 0x1d060fa87410455 0x1d623ecc3a70901 0x1f6e0d481a30316 0xe623eec07d015d)) (q (w 0x8fc18e47df85fa 0x111412f83da8fc3 0x1f9621d84c08fc7 0x9f23f3c1f10449) (w 0x8f418c47e98072 0x1fb61b684b48fd7 0xf0a3f7c50701d1 0x5f430a47f1847a)))))) (q (q (q (q (q (w 0x1fce0e986328c2b 0x1fd619882c50665 0xc5a32cc659062d 0x7c40cc475f8ebe) (w 0x1fe613485fa8fef 0x190e13183f30c85 0x12123fdc4310795 0xf9c24247fd87da)) (q (w 0x20061b0831c8fff 0xcba401c4d30909 0xd419848058612 0x20261848807865e) (w 0x18343da83b90909 0x130422484c48773 0x66406f83c08893 0x149618485248783))) (q (q (w 0x201a405c2eb0515 0x8f418e480d88ee 0x204623d8316901f 0x10b2409c30d062d) (w 0xc343f548158296 0x20661d383be902f 0x1a5240dc4cf0e09 0xb9422b469583ea)) (q (w 0x52421642e582de 0x207e1878806903b 0x12aa410c3f50915 0x208e20581f10f22) (w 0x199605a86650729 0xa22412c3090fd5 0x8443f3482784be 0x20ae138832e9053)))) (q (q (q (w 0xeea416c0a10cd1 0xbf4145482f88f6 0x20ce08581209063 0x125420e84cd095d) (w 0x20de0ab8436906b 0x183241cc4cb0911 0x11a41dc363099e 0xe0c3b044f589ea)) (q (w 0x20f60e481a28ec3 0x135414882ef0f15 0x182e30581b48f17 0xcd4198826d0f11) (w 0x84c03685848f13 0x20fe0d8879d036a 0x2106151833b051d 0xf2c1e7815701fd))) (q (q (w 0x18961d386249087 0xb6c252829f04f5 0xbcc14b4845881e 0x192435242f385d2) (w 0x5240ee812e908f 0x66a424c4b3095e 0xc3c3d445538aa6 0x212e0fc84a88f53)) (q (w 0x1462312c3eb0c49 0x4ec25547ef8fde 0xcaa426c1f90332 0x213e04a81b50052) (w 0x1b4a38ac1c90e29 0xc04239410f821e 0xbfe17f828a8da7 0x692428c3630c71))))) (q (q (q (q (w 0x10ec352485388fe 0x10240f184b490ab 0xe5422c822b068e 0xc1a42bc16f05ce) (w 0xd4c1ca43078a72 0xf5e1eb843690b3 0x216e1ee82c704dd 0x182a42ec2a90775)) (q (w 0x734245460b8122 0x218616083a090bf 0xc5a431c29b06ad 0x15405f4865868e) (w 0x2056158881490cf 0x1c5a42ac4cd10a9 0xc243fa471789aa 0x1c1e24a870690d3))) (q (q (w 0x1dd22a0c4d50a81 0xa6c3a24775861a 0x21ae028800c8e8b 0x8d203dc07b0c51) (w 0x67211ac53d0a5a 0x133c24b462981ca 0xc14045832a90db 0x5c2438c25110df)) (q (w 0x7640d848738a46 0x9441e541b183ae 0x2c243ac3a503b3 0x125424048778122) (w 0x109410384b690f3 0x21f601080fe90f7 0xdda43fc08b0651 0xec2440c51b0a9e)))) (q (q (q (w 0x220e236822f081a 0x221604981850369 0x9ea443c1570871 0x12e4240488984a2) (w 0x222e20587468973 0x19f6205867d0db9 0xe723e2c4770f89 0x132c24b486190c2)) (q (w 0x53c0ab8456911b 0x115c09b8500911f 0x61c41e450188a6 0x1c263848774907b) (w 0xe4229bc53704b5 0x11923bac3930536 0x18d2448c167059e 0x1444080489385a2))) (q (q (w 0x14e42a6489589ce 0x217a44bc8630a73 0x18040e1485f87ea 0x42c1f583dc9133) (w 0x64c277489b874e 0x139c28444ef8092 0x143c07f489d81d2 0xb8422b40ff8a32)) (q (w 0x2286275828e913f 0x228e168824d04f5 0x229618880a30661 0x52e0a58149019d) (w 0x229e28b854706a9 0x6640cd80151139 0x22ae07181989153 0x436086826d07bd)))))))) (q (q (q (q (q (q (q (w 0x22b61ba83730a79 0x7140e081030d01 0x1a0632484c88383 0x22be0be80910365) (w 0xf72458c02f04dd 0xb9c22b48b387ca 0x14de2758536916b 0x22de0da847109b5)) (q (w 0x136a45cc0930651 0x88a39ac0910e6a 0x7b428f422383e2 0x21c0e348bb83ca) (w 0x94436848bd8422 0x96404a86e48da3 0x22fe28f85648dcb 0xdc13848c1886e))) (q (q (w 0x210c27385109187 0x231e06f819e918b 0x23262fc846d03b1 0x9c2465c4710bf1) (w 0x1dc3d040318062 0x2ba467c07f119b 0x3e436648d18112 0xed43d583b08d9b)) (q (w 0x1eae0bf8198876b 0x25a2aac4e50aa9 0xa7c1ca40978302 0xe52469c2d90502) (w 0x1d4e16c822f0ea6 0x5c4021803f0a45 0x123c19d84a48a47 0xe4c1a48728894b)))) (q (q (q (w 0x7ac25348d58722 0x4dc22948d78922 0x22da46dc45711b3 0x237604880230042) (w 0x237e08085150a19 0x1de2470c3730c69 0x56422b4779869e 0x239604a84e091c7)) (q (w 0x20a473c2130a31 0x1b92474c19309f2 0x5641e646e581fa 0xadc22b48eb82aa) (w 0x96419548ed857a 0x11ca477c7c909d6 0x124425348f1867e 0x23d61e3847291e7))) (q (q (w 0x23de0f680e3033d 0x15ca479c1e911e5 0x10ec37d48f981ae 0xa8c20d48fb87ca) (w 0x23fe0f587aa91fb 0x22ca480c0930655 0xeea459c3a70876 0x24c397490387ca)) (q (w 0x32606482248e5f 0x10e2481c3a71205 0x2416229845902a6 0x1472483c0870dd9) (w 0x1b3c2554909842a 0x58c34046cf8e3e 0xac40a5842a82c7 0xa0a0a5c0cf096a))))) (q (q (q (q (w 0x102c36742b187ee 0x1c7e0be884e8d9f 0x1c3a485c6ef1079 0x1c3e48581a30312) (w 0x11e40c486370991 0x243601388428c6f 0x662487c1f10955 0xfac40c491188d6)) (q (w 0x7940f6851c9033 0x245648884a89227 0xcaa1b3c367052d 0x12540b1491784a6) (w 0x245e04a891682c7 0x24662cb80d10ae5 0x19243d3491b85ce 0xee01d80b2923b))) (q (q (w 0x247e0b98177025d 0x210a490c50301d1 0xe22421c50d074a 0x1c9639286a50596) (w 0x46a0e0c6490381 0x249622c892382ce 0x15c2455c1ed1155 0x117a493c0d301ae)) (q (w 0x117e1f8843b02ee 0x24a610a81690451 0x1cbc080c1550201 0x7c13e492b910a) (w 0x662129c2530656 0x18942da492d8276 0x24c614d827a925f 0xf7242dc85b07bd)))) (q (q (q (w 0x414091443f887e 0x244057493382e6 0x1a7634e86b6926b 0x1ade02a804d0019) (w 0x18b249bc69f0351 0x18b60d181a90312 0x24e621a80fb0799 0x21b2447c88f1129)) (q (w 0x57c263493b888a 0x19bc48f84430246 0x8060e7870f0402 0xd9a387c7b30bd1) (w 0xafc139435b86b6 0xa3a1b3c2870516 0x841e7493d8f92 0x250607c81b4927f))) (q (q (w 0x122a067c815019d 0x155420b481587fe 0x250e28788ac8aab 0x228612c82571141) (w 0x20ca4a2c0fd0b09 0x5bc3c3483387ee 0x242610989088f0f 0x12224a3c011033d)) (q (w 0x80c2594949839a 0x253621e83e09297 0x90612080f7077d 0xf824a7c44707b9) (w 0x2442d5495184be 0x253612f894c92a7 0x253a22fc42508bd 0x4ba34cc12f0d32)))))) (q (q (q (q (q (w 0x110c4234425884a 0x80a105c2030416 0x211a4a7c847088e 0x5a44894847888e) (w 0x43e223810e92ab 0x1d824a6c3ef1299 0x13341054761899e 0x242e0e4890a8417)) (q (w 0x24aa0b1c12b02c5 0x11fc18b492b8006 0x255e104836d0346 0x12cc25b84990849) (w 0x11405a42038406 0x126645f8438884b 0x147a25bc37d052d 0x18b245fc16d02d2))) (q (q (w 0x117c324462d8cde 0x168a22fc4cd10aa 0x1cdc097420b8416 0x79445447378cde) (w 0x3942a94959824e 0x187a47bc8f7033e 0x15ac306461f83c6 0x2554114456b892a)) (q (w 0xaec29b4955844a 0xe9c1f4866c92b7 0x4ec099845887d3 0x4a6094821688b3) (w 0x4ba10bc35d06d1 0x5a447b415d82ba 0x2bc45e822486d3 0x2d40b3879a8cdb)))) (q (q (q (w 0x19b23cdc8c70456 0x12d2336c1ef0d66 0x37c08f8143042e 0x18040ce8699088a) (w 0x42c0bd847d031a 0x50c08f417b892a 0x165c32487ed028e 0x1254085817b038e)) (q (w 0x50c0f1879a8287 0x2bc05a80870072 0x1aba0a1c10b0cda 0x16a2079c3a701e6) (w 0x5244a741438286 0x125426784af0b2e 0x19b40a3c3630c56 0x9ea0bdc5a90216))) (q (q (w 0xcec1ba87c90eda 0x1a143268043064a 0x16cc05780b505c2 0x18ae2d885b70b5a) (w 0x1472336c91311ed 0x18aa0f3c1e703e6 0xfac1fb83f102f6 0x220c29e41438286)) (q (w 0x5ee19487110606 0x16aa0f9c2a50491 0x71a0a1c5830286 0x66a124c649031a) (w 0x8f417f42a582fe 0x4e40eb88de8c57 0x21dc32b815511ba 0x5f431888af036a))))) (q (q (q (q (w 0xf142d481d78122 0x4cc11541438286 0x195a34cc1ed033e 0x50c2c146b383da) (w 0x6d4014832c8287 0xdb44a54711812a 0xc74381860c8edb 0xa5a381c36d0c7a)) (q (w 0x8c29b479b8486 0x14ae29582368a6f 0xcaa43bc29904f9 0x1b8e180847b0dc6) (w 0x5b40b4803f0b09 0x83411580b303aa 0x133c259814903c6 0x167c24a883b06c6))) (q (q (w 0x16ac0a385b083ab 0x22520a3c14300fa 0x245c45781b5042a 0xf140ea863d0602) (w 0x50c03b807f00fa 0x51c2db817d0122 0xd8c4078704828f 0x7562cf859b099e)) (q (w 0x1c0e1b6880f0e05 0xdb42b588470ed9 0x244c1154847892a 0x231e0628296917b) (w 0x16b247bc3010c79 0x7542d884cf0e06 0x51e0a1807d028e 0x1f943b08423096d)))) (q (q (q (w 0x13342d884951076 0x21044824147828e 0x13ac19486850abe 0x228c12980ad09be) (w 0xc74180822d0e42 0x1dc03f82e10c7a 0x1f42cb41d586da 0xf140ea85b684a7)) (q (w 0x7560a1814704a6 0xca419583750a6d 0xfdc371863c8847 0x12f41ee45378b5a) (w 0x18f423f847b038e 0x42c04385ad07ee 0x7540858537108e 0x108a25ec14304a6))) (q (q (w 0x12f44a980b311ee 0x94c03b807f078a 0x51e0ea8143028e 0x1d5425941d588be) (w 0x844457859906da 0x75424a84cd10aa 0x50e0a3814300fa 0x51e14882930711)) (q (w 0xca20a1c1430b51 0xc1445c41d58606 0x50e0a1858284a7 0x54410983510c69) (w 0xe54099837506e6 0x664326822b044a 0xe26170817d03de 0x8f41fc882f0fd5))))))) (q (q (q (q (q (q (w 0x1f449a4423883a 0x12f64a987dc88bf 0x14de1948301062d 0x16b2371c46d064d) (w 0x21e2171c57305c6 0x15ac1d4820d03be 0x77e1ae830b106a 0x1c92106c0df0e8d)) (q (w 0x12cc3b6885503be 0x1c94352835d0886 0x4b410e41df892a 0x74c244412d8256) (w 0x1a96156831c8913 0x1f92381c64903bd 0xc0c2fc437d86fa 0x181e1b186068e4b))) (q (q (w 0xe641618605062d 0xd8c1dc43998706 0x1d561c1893a8773 0x1d8a39bc87b0e6d) (w 0xe44112834703c6 0x1f9442a83710422 0xe4a3b0c4950b6a 0x5340f342e385c6)) (q (w 0x20be1a883948edb 0xc34027484185b2 0x2ee3f083170176 0x1d2a2dec7030b79) (w 0x94c4744703874a 0x21e60ac8128908f 0x8ac112816d1211 0x228e16e882e90f7)))) (q (q (q (w 0x2ee05d80870a6d 0xedc29cc53906ad 0x52e1b6814a9173 0x23de21982570c35) (w 0x52a482c3050655 0x2434196491381a2 0x245e2fc825108da 0x24ee1b9834b0721)) (q (w 0x7624a5c347101d 0x3ec236830307ae 0x1ca2368c6d10bf2 0x253e1c983910696) (w 0x1d82328c0810ca1 0x1dd422582d10da2 0x84c2c246d18726 0x89400a81510266))) (q (q (w 0x5f432b81990456 0x5f4388861f0ec3 0x187e1c8834704a6 0x10143f089330e35) (w 0x16b439b81cf00c2 0xd1c368861f0b52 0x73c316461f8722 0x187e266861e8da3)) (q (w 0xc0c286853f10c5 0x77a29fc5f9122e 0x7bc39bc2250422 0x24ce0ca838b063e) (w 0x84442a820b0b8d 0x125425981e3044a 0x187c24f89330a7e 0x13341c883470726))))) (q (q (q (q (w 0x86c1b682028417 0x13342d581df0b2e 0x143c48b85c68407 0x894108853d10aa) (w 0x12cc2de81e30dde 0x190418f84950ad6 0x70431d85988967 0xca4043856b0b7a)) (q (w 0xc7c25983030696 0x13341a386410716 0xe4c1c8877505a2 0x77a0e0c61f0416) (w 0x7bc1128211099a 0x80c0ca838b063e 0x187c0efc38b063e 0x15ac2de420b832a))) (q (q (w 0x10142df44b3899a 0x1334221890b08c6 0xd1c259862d02e6 0xc7c1c98391059e) (w 0x187c10586410716 0x2ec2d641c18382 0x82e32685b68177 0x246c05d44438382)) (q (w 0x1d840f780bb8b6e 0xe4c0e0817d0e22 0x110c1298391068e 0x18b43b6887a84a7) (w 0x16a416a81cf0a76 0x24a40f344b38b6e 0x12ca2dec53b10f6 0x2ec3ba83931276)))) (q (q (q (w 0xe4c0e0844304a6 0x2fa05dc391068e 0x2763f0871b013a 0x21c05f81cb0b55) (w 0x110c2d680610a6e 0x2ee1c883470176 0xa2a0bdc24d02f5 0x70611e80610802)) (q (w 0xf5a129c09311c9 0x21d41d280fb0ea6 0x13343f285b50dee 0xdd41b885b3092a) (w 0x110e05d844b06e6 0x78c38f84f510f5 0x52c07288d31106 0x165c48c88b90a72))) (q (q (w 0xb841c48857072a 0x127c2d985b7092a 0x2ec1b983750156 0x1b442d443898886) (w 0x146c0ab87a48967 0x21ea27ac8750dee 0x14de29d81e783ce 0x255c0a685971082)) (q (w 0x16a42db84b3039e 0x18b642084f48c3f 0xdcc1c484430c3d 0x8aa1c4c0bb06ea) (w 0xd1c0f183951122 0x125441a84cd0962 0xe2420ec3fb083a 0x9ec00982368887)))))) (q (q (q (q (q (w 0x221c0da44b184fe 0x1404258832504a2 0x22b428d852d0abe 0x1406170837306ea) (w 0x3e41d383eb07bd 0xc9412881b50b6a 0xe5414f827b0496 0xeac2db850105c2)) (q (w 0x1b4610985148a03 0x5f4221849f0a01 0x187a221c0bb0712 0xdd41c48443083a) (w 0x16d21c4c0bb06e6 0xc7c2d982030c5a 0x13343f2844b0716 0x250c43e4443892a))) (q (q (w 0xe9421a827f0ea6 0xb8412888750dee 0x18d406f87aa8a03 0x59c0b4816d0236) (w 0x187e29c870d03de 0xedc20680df1249 0x14042da810b0c3e 0x215c1ca857300b6)) (q (w 0x16cc2db81cb05c2 0xdcc1ba849f0b56 0xdd41b881950886 0x12541c480bb06e6) (w 0x12cc0c38162876f 0x58e32085ab0b52 0x2ec1b88389076e 0x12c429688ac876f)))) (q (q (q (w 0x14b613d829f0887 0x14b41258251125d 0x10742db82e1072a 0xeac1c480bb0b56) (w 0x14b41ca4389876e 0x13841298904876f 0x9ec119822f115a 0x2402119c2510dca)) (q (w 0x11c27884df060a 0x1b9413d827f0026 0xbb4413404784a2 0x78c33187c485db) (w 0x10762668763062e 0x7bc1a8853b10f5 0x78c21886668a5b 0x165c206814b08a6))) (q (q (w 0x215c29685391232 0xe541a3841d0b6e 0xdcc1ba8371093e 0x52e05d85b3092a) (w 0x165c1d884190e19 0xa2c1b683a5045a 0x1f94202841d0b6a 0xdc424f844b099a)) (q (w 0x18424a837306ea 0xb3c1c480bb0b5a 0x7bc48985968763 0x15cc29d887b03c6) (w 0xec42db885705ba 0xdcc1ba85b30296 0xe520a5c0bb092a 0x52c0e082cf1296))))) (q (q (q (q (w 0x8020a5c3890b5a 0x16b42d48061080a 0x228c29b4201899a 0x73c4ab814d0b2e) (w 0xec62d484b30b6e 0xec2206c8a30b79 0xdcc1ba83710402 0x52e0a583890176)) (q (w 0x77e0a5819503bd 0x20cc08d86cd0b69 0x10c400a80df01d2 0x5fc264819b0332) (w 0x22b431a82110a0e 0x59c0b4816d044a 0xdc438681ef1146 0x1ae2100c37306ea))) (q (q (w 0x16dc42b82011232 0x16ac03081cb03be 0xe240a584950b5a 0x2ec1b881630176) (w 0xa8c29c40bb8296 0x1dc275414b88a6 0x9e4196416380fe 0x77e42088ad0726)) (q (w 0xcb415a834b0ea1 0x8061c983910eea 0x80445682df105d 0x137c27881df0092) (w 0x77e007807509c2 0xdb431e86030639 0x4cc37285848403 0x164403c82150426)))) (q (q (q (w 0x117c32b82250332 0x5f4386865103de 0x94411983b685bf 0xd2e05d85828467) (w 0xe44194830310c5 0xb8411943898726 0xdd412886c3086e 0x1b0c19088f48467)) (q (w 0x8cc2778857086e 0xe241ba83730926 0x64c273855f0a8e 0x84c46e889509be) (w 0x6d403f8077042a 0x24405788af0166 0x5f424a849f0696 0x2ec0ca814305be))) (q (q (w 0x2cc24f81de8467 0x165c266863a85bf 0x237416f85a90b6e 0xd2c04880af0166) (w 0x8043f642df8466 0x112c2d485970412 0x52e0a583948403 0x237416f81df0401)) (q (w 0xd2c04880af0166 0x77e1198495093e 0x71a100c5350a21 0x82607c83c70f46) (w 0x8ce200823d0509 0x113411581970e8d 0x2474337419788a2 0xa160c381c9040e))))))))) (q (q (q (q (q (q (q (q (w 0xb841288501076d 0x11b419083ca85bf 0xc1403f84ee8713 0x96419480af0166) (w 0x78c39b43b1865a 0xe2c18f84cd0ec6 0x17e430b853e876f 0xd1c1db85b68833)) (q (w 0x1f41b443b78722 0x225a1b4c70d03de 0x107619383030c2e 0x3fa22fc9530695) (w 0x1924114813102d2 0x65c1e682090422 0x225c19f847302fe 0x8cc2d983a506d2))) (q (q (w 0xb3c2d6857300be 0x127c191824b05aa 0x21c24a885703be 0x1dd420e834b011e) (w 0x215c1d8845f05aa 0xd2c1c983910832 0xedc24a849f03be 0x2ec0a185b50b52)) (q (w 0x44294890c832f 0x2bc05a83250f92 0x14e4287807d0413 0xdcc1ba88ad051e) (w 0xe540a588a305ab 0x8220a5c37306ea 0x1dc47742098a26 0x52a104c20900fe)))) (q (q (q (w 0xe2410483730e52 0x80e10185b68297 0xc7c24f82d506a2 0xd2c0cb81df0716) (w 0x19400888728413 0x1a640a88181011e 0x67c0cd80af016a 0x1c340f7807d044a)) (q (w 0xc7c10483950406 0x1961a581df0716 0x8f407684290785 0x16b42d986810802) (w 0xa8c3a784950b56 0xdc41ca82d5053e 0x1940a5843105be 0x127c0ef834b032e))) (q (q (w 0x114429d88bc8407 0x52c21a820305ba 0xdcc1ba81df093e 0x16a4032834b032e) (w 0x19605d81430b6a 0x20f205dc1df0b55 0x19603280bb050a 0x67c0c0808f1139)) (q (w 0x1f40cd80af0d32 0x251c05a40bb83de 0x7bc03e80bb0287 0x52e23788ea8177) (w 0x606145802f0505 0x1e7a032c0650b61 0x242428c84e704a6 0x150403241978426))))) (q (q (q (q (w 0x77c40d806483bf 0x80e021876883bf 0xcb2104c01704f9 0x21fa129c08f04b2) (w 0x1ec0f34285860a 0x21c446242d5815e 0x1e6c3da42df84a2 0xd8c26783990c0e)) (q (w 0xf42032c06503be 0x25620efc6c3035e 0x10c13e432382fe 0x22042a784df0462) (w 0xcb418182bd06ee 0x24437284db0d86 0x9ba118c87104a2 0xc961ed83dd006e))) (q (q (w 0x139a0bdc17b0659 0x15d219fc07b0d52 0x1b4474434b8d8a 0x98c1fb83de86a3) (w 0xe261c0866886d3 0x1bea1ccc3ed09a1 0xd3447443b1887a 0x1b8a1a6c4e10a7a)) (q (w 0x9fa15cc2b9056e 0x25a1dbc0b30efe 0x66c00f804302fa 0x118204bc0af016a) (w 0xafc14b43df858e 0x107600380a68833 0x10a6222826907b5 0x10d6059800f015d)))) (q (q (q (w 0x3f607e82590d59 0x9663a087430a31 0x15ca21ec4950969 0x17606085ad00ba) (w 0xde47d80371165 0x1612228c349051d 0x10d405981830042 0x1cc43c981b3036e)) (q (w 0x147c2ae841a8307 0x117e16e872a8837 0x1186361872d0659 0x1cca249c0550019) (w 0x132c24444b3870e 0xc0c19d83268913 0x13be14f8930896b 0x13c618e83470955))) (q (q (w 0x28441687bf0665 0xebc27845018612 0xafc13843af845a 0x14461b086d889e3) (w 0x1e12289c0a7066d 0x1af431445298692 0xd9418e452d81ca 0x14de24686dc8a6b)) (q (w 0xee626b83b90e09 0x197226bc3650c71 0x38c48843fd87fa 0x208229fc41103f2) (w 0xdcc1c7454183a2 0x11a4195454785c2 0x15d642e865c8abb 0x8822c2c07709bd)))))) (q (q (q (q (q (w 0x2161d288eb010a 0x88639788af0009 0x16f61d288eb0f29 0x11dc156856d0909) (w 0x15b618b831d0c1a 0x180e044833f03cd 0xb7e021803f05bd 0xb64306c34f0729)) (q (w 0xec613483b08c2f 0x187e03e81fb033d 0x19ea00ec01d0639 0xdd4196462983e2) (w 0xd04162879a8c5b 0xb1618487890666 0x18ee1ed82cb065d 0xa5a31ec2690d91))) (q (q (w 0x74320c36106b2 0x19461ac8316803b 0xf3c30d81571181 0x4dc115465d874a) (w 0xfc26e413d827a 0x198e108860e89bb 0x5c2333c30d0631 0x139c290808f0076)) (q (w 0x8940a8851d0a2a 0x3541cd403b8456 0xa6411b468186ca 0xa661af8316846f) (w 0x30418b801b0e31 0x34c1b285350f86 0x1aa626a874c8a6b 0x1af6148829506dd)))) (q (q (q (w 0xa5a362c2431001 0x5bc0dc46c986c2 0x121620384848d9b 0xa5a36cc8950361) (w 0x1b8e17782f985f2 0x1bbe05280a30019 0xe741d0837b0dc5 0x1bec36d86c88df7)) (q (w 0x1ca36dc6fb06b2 0x1bc24040738322 0xc5c18c8343058a 0x240a0c8c3a70612) (w 0x207c13842c5883e 0xfc27043438f52 0xdc13746fb8086 0x1434080426f91f6))) (q (q (w 0x1322382c1b50366 0x18142fd470d8ff6 0xff2302c2c3057e 0xff63f5823d08f6) (w 0x1cf2027c057009d 0xec202bc441070e 0xfac08643b187ca 0x9b4199410d874e)) (q (w 0x63c05181c28e37 0x1441308232831f 0x1cae09a82288467 0x60a396c49b0891) (w 0x4d61128229026a 0x13144248165092d 0x60e2668165892a 0x1612266c1d30b29))))) (q (q (q (q (w 0xad415c458580fe 0x7740a0815c8573 0x1fc008863082bb 0x1f42ce41dd8d4e) (w 0xc4c32f47338b16 0x197e357800c8627 0x3de32f80f70019 0x197e0c381450e15)) (q (w 0x4ba357c79b0775 0x206408780ed0492 0x44401a879b07d6 0xc2c18c4111801a) (w 0x1c2e0f884a08493 0xa2a09fc18d027d 0x18d20c6c23905ea 0x8942558151053a))) (q (q (w 0xa763a087430456 0x8e01180210d55 0x80612d82010201 0x1aae37a88370c35) (w 0x6dc21a80290441 0x8860488735126a 0xe441c983491125 0x4040da46f58eea)) (q (w 0x119c38641018366 0xe8c36f470d891a 0x3ce1f580f28dbf 0x18ea302c3870c09) (w 0xa4100426984d2 0x18b6126862c8403 0x1aa231dc2150f25 0x8ec162473785fa)))) (q (q (q (w 0x135424d837c858b 0x1a340ad83dc86fb 0xcec254415b88ea 0x4cc1d9473d891e) (w 0x1d461c088068e9b 0x5660aa815907a1 0x8de13f823704f9 0x1aea3b0c1170511)) (q (w 0xd643e94763848e 0x1e740cb47698616 0x8e00f8022832f 0x19423b6c8ad129d) (w 0x61c0e147758616 0x26c18886f08eff 0x1bc603d88d08623 0x836205820d0349))) (q (q (w 0xdcc14787290c19 0xf5a306c8d506ea 0xf5e15c82e105b2 0x146c37d887704fd) (w 0x10de21b855f0ac2 0x1f3a2afc4d50fbd 0x1d14140472987e6 0x91418e4281845e)) (q (w 0x100e20184d0848b 0x1962268c2c70d15 0x3b408f468b8612 0x4bc34684ec81db) (w 0xa7614e839489db 0x85a3c2c35303ee 0xf4202bc18300ae 0x564114814f02a6))))))) (q (q (q (q (q (q (w 0x54e02c886a829f 0x1cb20c1c21509c9 0x61408043d1852a 0xc616480308e5b) (w 0x8d2044c0890f41 0xf9407a42c9802e 0x8544734793874e 0x141c27e80830e5e)) (q (w 0x13f600a80e90a12 0x1c6a122c3610489 0x1c1c2d4471b813e 0xf461c283d08e0f) (w 0x9920afc15f0225 0x31624d8385018a 0x2512397c1eb0e71 0x5f430781b502aa))) (q (q (w 0x18be1b0862e82ab 0x17da39cc7db0d75 0xabc217479580ca 0x1e8609d819e8f3f) (w 0x17623d1c0650bb9 0xabc3e347a580ca 0xe9c2748675048e 0x1dc454467587ce)) (q (w 0x11ac3d747ab8336 0x1efe42f85aa8f6b 0xe821fac3f50c41 0x7d428f42fb85f6) (w 0x1ed63da819a8743 0x1f1620587c383e2 0x1ba23e3c4eb0c19 0xa9c15846e98876)))) (q (q (q (w 0x52421742b18472 0x1f3e0c581a6885f 0x7523e9c1f10cad 0x102c34e41d586e6) (w 0x1f7e4a083e08d3b 0x24444a80210165 0x22bc10a807f00ee 0xf140be8091036a)) (q (w 0x1efc04880af0f7e 0x15062a085a88043 0x74c2c147ed8042 0x25400a84e68ff7) (w 0x6640cd88ab1212 0x5f40dd81b5110a 0x1fee3fd8820812b 0x1262400c09f0019))) (q (q (w 0x20043c44499842a 0x1ce639c85a89003 0x1e26400809b0f11 0x19f214cc30b0531) (w 0x128620584a1075e 0x1dca1ccc3990b6d 0xcec29c480188f6 0x132c0b248198726)) (q (w 0x20be05387f49043 0xa1a419c0910b5d 0xbea133c2670dce 0x10c35342fb81aa) (w 0x1efc30a85408d4f 0x842d746e78ff6 0x20d63fd85410f52 0x1fb42f186b50b39))))) (q (q (q (q (w 0x15040be82990b3b 0x98c1fa87fb0f7e 0x167235ac297106a 0x1fec3df854102fa) (w 0x1f8c35a459d87ea 0xb2c3ef47e387e6 0xfcc3df854102fa 0x98c1978627010e)) (q (w 0xb2c3d482968597 0x89a165c47b04c6 0x1fec010857703e2 0x5bc34742278a82) (w 0x132410882268c4f 0x45c14482ed0582 0x122c23a844507c2 0x1ad412f82cb07e6))) (q (q (w 0xbac3b042278fc6 0x177a160c25f129a 0x122c3fd82c10fda 0x1ad43f182cb07e6) (w 0x842f14227844e 0x1f8c16582270583 0x89e1fa85410ff6 0xc5415882630581)) (q (w 0x8e41fa87fb0a82 0xc241604263844e 0xfd42a087fb04c6 0xc6c153872884c7) (w 0x45c32142a78472 0xc3432c411786d2 0x8e41338059001a 0x177a133c3f3044e)))) (q (q (q (w 0xbdc01085770c4e 0x8e4133828b05ea 0xfcc3fd8541022e 0x8636a8263044e) (w 0xa9c18a836b0b39 0x8423d82270472 0x45e4ad83288043 0x89e31e86410c71)) (q (w 0x1bc00642638612 0x12e425d88090cd2 0xe9c33a81150ffe 0x1be225830907ea) (w 0x3422d81910d5d 0x3cc08a83b1021a 0x4561f687fd074e 0x24003882f0ca9))) (q (q (w 0x1fec05587bf0356 0x843b940078612 0x17da133c0070612 0xfd4133811500de) (w 0xc6a037c3f50b4e 0x1e6c14b86af055e 0x3cc134800d0322 0x4341f383a70612)) (q (w 0x16cc4118540821b 0x1b9c086806f0732 0x45607c875c80df 0x167c18480070ee5) (w 0x1bc086802104c6 0x1c12003c5af0dce 0x2cc057803f0b0a 0x1a010c09102fa)))))) (q (q (q (q (q (w 0x14aa003c7fb0fda 0x218425b406f8a2e 0x129a086c2fb073a 0x25220c8c1f9125a) (w 0x7442d4426789a6 0x60e109818283a3 0x1072134c35d062d 0x1e6c18d40098012)) (q (w 0x125a158c217054f 0xb061c385fb058e 0x138445484130a79 0x123c03c8081109e) (w 0x12a432b84ab08d2 0x2060be81fb109a 0x20425482b507a9 0x1cfc47142b583f6))) (q (q (w 0x68e0d185a88597 0x2c2176c4770631 0x147217bc04300fe 0xfbc39b42fb80f6) (w 0x83610685a886bb 0x12aa1b4c3750ec9 0xe141a14399881e 0x62c2d44343852a)) (q (w 0xec61a483908317 0x24421eac07d0d31 0x4f411587af0266 0x8142d443e183da) (w 0x3ae07585a8840b 0x16a20d2c1a50b51 0x6a42d441a7834e 0x73e0e785a88353)))) (q (q (q (w 0x16a2077c0ef0b51 0x61c2d441c98392 0x6260c485a8830f 0x16a20ffc1ff0b51) (w 0x81c2d440f181e2 0x6860d085a8840f 0x1c21f3c69f0b51 0x5142d44071832a)) (q (w 0x65633785a8828b 0x16a21f6c6eb0b51 0x1e342d443ef8e2a 0xfd63ed85a887e7) (w 0x16a220ec67f0b51 0x1c242d4445b907a 0x12de36785a8892f 0x16a225cc6370b51))) (q (q (w 0x9042d444bb926e 0x145e32f85a88483 0x16a207bc0f70b51 0x1dfc2d440f581ea) (w 0x15063be85a88a57 0x16a22bbc8530b51 0x1e4c2d4459d8f9e 0x17ee35f82968b53)) (q (w 0xe3a040c3530101 0xd4c0408375056a 0x163c3db85928103 0xe3e1dc85ba856b) (w 0xee624e81890901 0x69a240c6cd0af1 0x1faa0ffc18903fe 0xa2c01780f708f6))))) (q (q (q (q (w 0xe8207bc6670506 0xd3c1cc43a183d2 0x189e18484fa8733 0x18e41b08359052e) (w 0x4de09b874c86c3 0xeea31bc0650b75 0x8ee11d841f07f2 0x12a43d782a3082d)) (q (w 0x1dbc14543bb83e2 0x2a43b9441787f2 0x190c23f820c8c87 0xffc35b85db017e) (w 0x1fcc2ef8673092e 0x74c00385dd0ee2 0x1dca106c1ab0bc2 0x12842ed4643861a))) (q (q (w 0x19cc3b883ff0bbe 0x19560f885e103a6 0x60c490420d841a 0x178424485e28cbf) (w 0x20e42f1420d841a 0x19562f081d30caa 0x19541f785670a2d 0x17840e9820d0b82)) (q (w 0x124420587ee841b 0x1786254884d0956 0x188c14382a90831 0xc2c23d823d0802) (w 0x13e0e08817009e 0x1faa0e0c1f10d61 0xf642c6404f809e 0xb3c17e83950b3e)))) (q (q (q (w 0x8f414382830072 0xa0e1a383f9009e 0xdbc154c30b0fd5 0x19435e8273058a) (w 0xb161c58283063e 0x209439986650b15 0xfe4027823d058a 0xd8c3d242c5868e)) (q (w 0xfa406f861e86c7 0x167c2c686bd04e6 0xd8c141804f0bd6 0x205c0064273858a) (w 0x9cc2b180590507 0x158c1b74273904a 0x108c23d80510476 0x8f413982490fd6))) (q (q (w 0xa5a124c23d063a 0x8ec028c0511016 0x204c23d830b001a 0xfe411e831509d2) (w 0x3417582328477 0xd7c3f5830d052e 0x8ce124823b06d6 0xd7c1198059082d)) (q (w 0x8ce11e82490476 0x14602882f50301 0x606120847b0c21 0x60411e80510505) (w 0x1702028c3f90466 0x1420c0c9531066 0xc2c14b40518552 0x8ee32484c28467)))))))) (q (q (q (q (q (q (q (w 0x12ac254844d0dad 0x95c36083268483 0x1f1a124c3750866 0x1c02129c253086a) (w 0x123c1ca8785056e 0x97212bc3530952 0xb04158426984d2 0x66409d845484e7)) (q (w 0x3fa141c1ed02da 0x79415242a98052 0xb1616984528563 0x23b217ac72b0449) (w 0x183a15bc2b711b2 0x2132193c1bb004a 0x1942d7436388d6 0x143410a86d086d7))) (q (q (w 0xc03681010c1e 0xc14376410182fa 0x17da1ecc197035e 0xf9c22d43e98d1e) (w 0x1e042c0821b0fce 0x111c10e43e78422 0xfe62658484843b 0x69220bc47f0345)) (q (w 0x1ec426444198316 0xbc20b83328847 0x12ba199c09f017e 0x1c2da44178e3a) (w 0x92c07c88b6888f 0xf6e04883db07ba 0x6dc08ac24b0229 0xf6c3b382110e6a)))) (q (q (q (w 0x9a20dbc43b0122 0x154a134c3090a4a 0x7c11283d502a2 0x7bc05a80af0456) (w 0x541a843d580fa 0x1136307832706a3 0x229a22ac0650b81 0x1cf41d8429b8536)) (q (w 0x1126003844888b7 0x1d6a1fec05107f9 0x3540864485800e 0x12be07883be821b) (w 0x1aac18188ef0ac9 0x130e438825109ea 0xa412882f71129 0x2c4008819c8053))) (q (q (w 0x50c1ea40b180fe 0xa220a1c07d03de 0xf0a0f7c061080a 0x8da121c41f0486) (w 0x10cc16243c38a62 0x14c416984b0858b 0xfc37d84eb0a7a 0xf1c34943d58086)) (q (w 0x107e236809109b6 0x66c275c01501d1 0x14540f5817f11fe 0x18fc3f045058a0a) (w 0x1ea41af80c48a1b 0x1ca062c6270a1a 0xffc33940738186 0x14360e888148187))))) (q (q (q (q (w 0x248a139c30904e5 0x5e4092451581be 0x159607781a88ac7 0x1aea308c02f0d95) (w 0xac308401b8036 0x125e0e784968c23 0x30230fc1f10941 0x4fc091462380aa)) (q (w 0x49209fc1c50386 0x3c420e465582ee 0x42c1f88122883b 0x6400b86308ccb) (w 0x7ae0f582a4802f 0xa9619582bb0651 0x15408c84190019 0x6b41ec4119809a))) (q (q (w 0x4fe09f8120835b 0x154a194c0530ac5 0x1bea001c00300ee 0x38c1d9432b90e2) (w 0xafc1ef43b3882a 0x4bc075812487b3 0x118a016c105005a 0x10fa082c4410c0a)) (q (w 0x5921efc3f1020e 0x5dc232416586b6 0x20aa1adc3fb0842 0x130a20ac3810ea2) (w 0x1e5c101827f0572 0x80e1d2825105be 0x56a16fc3e50ad1 0x56e21d86a90d0e)))) (q (q (q (w 0x201426382c70829 0x4721f2c3810612 0xd64179402d805a 0x14442a1839f073a) (w 0xe7607581a0823b 0x25521cfc0ef0349 0x294295442189ce 0xe72052c1c90212)) (q (w 0xa3a103c1c9040e 0x1504260439d917e 0x118e3988420887f 0x106c31a82bb0c35) (w 0x10c422988db0546 0x84410982150992 0xcba20dc33b06e2 0x131c23b880d0f62))) (q (q (w 0x141c2ab4465898a 0x1a6404444c381d2 0x8b41d184ae8113 0x23c21d1c78f0e96) (w 0x324336433d867a 0x18d429d85390426 0x3260be88ab067a 0x197c37a87990c69)) (q (w 0xf8430b845b0426 0x5f43ce81f10fce 0x12be3e98629002a 0x5cc01684930249) (w 0x10641fd84bb03fe 0x2422016c0f1039e 0xe841158225026e 0x1412092c28f0a76)))))) (q (q (q (q (q (w 0x5c4290851b0e06 0x1a3c1f0845b02a2 0x169a249c1f10fce 0x144a25dc5950286) (w 0x126c1878271118e 0x15ca14ac2950526 0x130c1dd40d581aa 0xeee0ab80fe861f)) (q (w 0x1c84008800f0c61 0x5bc45a400f802e 0x84c0b688cc8023 0x5f4112822b0cae) (w 0x1f0a00bc1dd1252 0x23fa0b6c1eb0aaa 0x1fc0948491061e 0x14840b8877902da))) (q (q (w 0x8ac11281510a0a 0x3020b6c1f107c2 0x5c606980610396 0x4a2187c413121d) (w 0x52e0f5819b0296 0x13f2209c2a506ed 0x130e3e9862907c2 0x6fc0d181030329)) (q (w 0x61c0e482070c92 0x65607586548207 0x1840e780d30181 0x6f40ae811a840f) (w 0x197c19388a882bb 0x1adc48f8664837b 0x22640df80990432 0xfc408586010396)))) (q (q (q (w 0x10a417c44fd8876 0xe043f2847502b6 0x223a17cc37d09aa 0x48a214c00f05c2) (w 0x5ce1f88173020e 0x5961c084cf02c9 0x13bc3a984310dbd 0x60c27c445f88be)) (q (w 0x60e00a8083089a 0x23b4109813d0931 0x1c4c3c380110726 0x13aa008c16f05ce) (w 0x23cc47f81eb0816 0xf840b4850b0a3e 0xb9e0f8822b0c1a 0x38e07181010305))) (q (q (w 0x60e287892b09c1 0x126630b88ad0c99 0x216c0178035027d 0x42c1d383eb0d8e) (w 0x11a438f88de805f 0x14fc36e809511ae 0x1fdc32f81f10816 0xab440e403582fa)) (q (w 0xab61dc812e812b 0x624242821d0981 0x18f414b421d88f2 0x1c8a1dcc4770936) (w 0x1ef42c84477869e 0xb7c14b44cf8b8e 0xb7e21d84d506fa 0x18e425683330e71))))) (q (q (q (q (w 0x12b643283948667 0x17242e185bf05c2 0x201c21144f98612 0x198a211c309100a) (w 0xcc42118505810e 0x125418486590966 0x108c0e783328847 0xcce24184d909f2)) (q (w 0x108e17083090959 0xc2423285050661 0x12b41b8820a895b 0x1134314420b8b62) (w 0xccc10585ac889b 0x1d6421f420b89f2 0xa5c4028807058e 0x73c15584970966))) (q (q (w 0xccc10586bb0c72 0x2012105c3090686 0x9a629284b304d2 0xf4414b82390d75) (w 0x189c134823989b2 0x82e241820b0667 0x2bc10880770841 0xcd421880870992)) (q (w 0x13bc151824b08a6 0xc241db8043007e 0x10862ac88fc87a3 0xb142a683a5027a) (w 0xf4429c83570f82 0x50c32683710676 0x16fc2c382e10d0a 0x127c2e485c30b8e)))) (q (q (q (w 0x106c231413d892a 0xb84326868509ba 0x16dc2c185b5001e 0x2ba21fc495093e) (w 0x2260be879d0112 0x22221fc43f0b61 0x7b40f281dd119a 0x174c2c480170f3a)) (q (w 0x4f421f817d0baa 0xf240d8413d8416 0x103429c81fd09de 0x10f420482c508a6) (w 0xbd411481e302d2 0xd1c19d841b044a 0x125424f864d072a 0x164c2c881b185c2))) (q (q (w 0x143c046872c83fb 0x236c484851909ce 0x84c10a84c90862 0x1b6428e43c98422) (w 0x8a417a84e702d2 0x10c1e48731044a 0xb840d883b7007e 0xcd20d8c4950612)) (q (w 0x9e612582790d2e 0x16da19ac0450a45 0x16ac09e81fd0362 0x16b4105848309b2) (w 0x16dc17085ac827b 0x16c409e83710726 0x7f622687d2827b 0x1872105c20b0b05))))))) (q (q (q (q (q (q (w 0x185c18d822d0f1e 0x242400184e68637 0x10c444f8283043e 0x118c4948211098e) (w 0x87e326837102fa 0xd1c18f831b0b75 0xe94258431b8676 0x187429787c1049e)) (q (w 0x114c46d82a31212 0xcec10884c70862 0xa341ab42a386e2 0x14640f3837903d2) (w 0x139c0b4854b0aa2 0x89411482f50df6 0xfc326833b0e62 0x14bc25841e78086))) (q (q (w 0x1874484840b0576 0x10c430b869508a6 0x131426385f5091a 0x6c40f382110546) (w 0xfc02185ab043e 0x193419d8371076e 0xc2418f868505c2 0x16b42db820b027a)) (q (w 0x7c400b413d8b62 0x120c199813c802f 0x79e4168582827b 0x7a62c9864d0b11) (w 0x2fa0f3c1e70279 0x14040e580a10c22 0x79c1b881e90417 0x4f4105858d027a)))) (q (q (q (w 0x15341d2842083cf 0x1f041628433056e 0xf440a1853906ae 0x193434282e10676) (w 0x125424f85ad0b6a 0x79c09e85b70206 0x93c20583d48207 0x25c30e8077058a)) (q (w 0x16d42dd81f10c2e 0x1a14170833b076e 0x16b418f83090c9a 0x7240a287d0812f) (w 0x13642db8097030e 0x79c09e84830206 0xdc44328390812f 0x25e2d88309012e))) (q (q (w 0x9a431384830471 0x84c2d54097812e 0x16b40a886170c6a 0x1a3c1f0822508b6) (w 0x9c415985bb03e2 0x15c1848805100e 0x6c0604103812e 0xdbc39c800d019a)) (q (w 0xd0c40384970556 0xc2435d8639039e 0x4f60fb82568037 0x15c081801b0b05) (w 0xcd200dc5b1012e 0x1e3c1db80130006 0x12bc2da401385a2 0x40e2dd85ad0b56))))) (q (q (q (q (w 0x77432b81e50111 0x15c08185b08113 0x15c2dd4103812e 0xcda0f3c097028b) (w 0x47a0f4c8c30066 0xb8a105c0f107f6 0x82c19c804b0c3a 0x7fc121891f052e)) (q (w 0x16b407883fb0746 0x1d0413c865c8097 0x4941a48743072a 0x185c2de83a50e96) (w 0xa540f4804a824b 0xc2418f829706be 0x12e07883fb0486 0xcdc019802b0415))) (q (q (w 0x9e410441e984d6 0x2cc05a83b70eae 0x32c0d342098612 0x4ac25c806700d2) (w 0x44c0af816105e2 0xe4022820b0ae6 0x247c02581e90412 0x4942d980f103fe)) (q (w 0x16b42cb861709ba 0x4f4055844b0612 0x25c0f385ab0b6a 0x6e2d881030036) (w 0xc4400687630b89 0x1d442e485870942 0x1234329404b8612 0x12c30782110992)))) (q (q (q (w 0xe24043830903e2 0x21b42dd8805058e 0x194a025c805058e 0x16541f381f10e1a) (w 0x12c0d5882d099e 0xb1c436824b0612 0x12e1848415100a 0x16742c981e30481)) (q (w 0x3c4123800d0622 0x1d4418b83470d76 0x4ec32e40cb8612 0x40e3e6874f0ed6) (w 0x3413d83110b11 0x40c2d982470196 0xd1c3a186bb045a 0x16d41848751062e))) (q (q (w 0x16ec18484150566 0x40e1f786ee8197 0x92c436804b0195 0x25c20a8805058e) (w 0x1234309404b8612 0x16ac30782110992 0x21b42dd8389010e 0xc2420a8805058e)) (q (w 0x1a042bf40cb812e 0x44e05584bb0c12 0x1a0427484a10af1 0x1f742cb412586ca) (w 0x44c0f88609024a 0x4942cd4113810e 0x175c0f887dd0cd6 0x1692089c0870226)))))) (q (q (q (q (q (w 0x18243ee857d0d02 0x32c37781130baa 0xafc1c480870096 0x105440282c710da) (w 0xb52065c0970612 0x17d42d385fd01f6 0x123c27141138b96 0x62c07883d5034e)) (q (w 0x24053877300d6 0xb6c01f81130d3a 0x21c055827b04fa 0xd1c35d822d09ae) (w 0x16b40818309062e 0xb1c43680cb0b6e 0x10543a888050496 0x12c18480970712))) (q (q (w 0x1ae33885988097 0x12e0258361012d 0xc243fc8217062d 0xbb424240978096) (w 0x183c33c8211045a 0x29e2d685b70b56 0x17a42f5861f0bc9 0x92c0798087014e)) (q (w 0xc2440287890662 0x29e04b804b0e76 0x4a400186dd0645 0x5a401f8043091a) (w 0x8ac1f083b7090a 0xb843f381f10422 0xc242e485bf0b96 0x29c025873b0b06)))) (q (q (q (w 0x137410f4003812e 0xc9c21440cb801e 0x32a089c7310376 0x18d2065c48309b2) (w 0x116c30b82130026 0x1f9c0f881510266 0x32c2fb83e90c52 0x14dc32f40cb8612)) (q (w 0x84403f83e1090a 0x18a43f381f10fa6 0xc06585d50bae 0x29c025873b0b06) (w 0x1f62001c5b1012e 0xa9c24d834500e2 0x1c2c2e240718612 0x16da053c5cb0d06))) (q (q (w 0x2dc1cd82cf08ae 0xf4c08f812102ce 0x84407c84c90862 0x8b4053860f0d26) (w 0xee414b8359063a 0x1adc12280f3003a 0x201418888510f12 0x21c02583090c7a)) (q (w 0x163a00ec0030712 0x19040f880710942 0x18f40b285950b26 0x74001804b0612) (w 0xe6c00481f2814f 0x1cec1b28071063a 0xc24001863d0712 0x16da00ec01d0096))))) (q (q (q (q (w 0x165c00e80d50cd6 0x29c30a85bb03e2 0x12c184863d02ca 0x191a001c5ab0006) (w 0x1bbc19b81c704da 0x85c31c401d8216 0x1b742d940718b76 0x121400e848d01e6)) (q (w 0xc243f381f10422 0x16dc001849f0096 0x7640c83948007 0xc2400187f900e1) (w 0x12842d940038096 0x12c113800280e3 0xe7c3c440038612 0x12c10e8583039e))) (q (q (w 0x25c001848309b2 0xc0d885aa812f 0x1cec2d885ad012e 0x193204bc5b70096) (w 0x16b42db86850636 0x180c16a40a78b62 0x12c39d80a6816f 0x40c2954097812e)) (q (w 0x25a053c10b0392 0x12c00180a704c6 0x314322825c8007 0x12a438685b48097) (w 0xd4c0fd82250422 0x12c2dd85b10b2e 0xc2400d832f0496 0xf7204bc00300ae)))) (q (q (q (w 0x1a4c10880f90ece 0xc2419880870366 0xfc421d85ab02fa 0x1a4a04bc0970006) (w 0xc4c3af408d811a 0x99402583170316 0x1443c1832f0752 0x25c00d80570612)) (q (w 0x374060401b8006 0x1d6414c80550652 0x196424b8297001a 0x1c6c35d81cf0ff2) (w 0x1a32053c3f10612 0x10ec242876707be 0x69c23c84848197 0x376075812d040a))) (q (q (w 0x1cec00180a70b05 0x1cc077800c814f 0x534136812f03fe 0x1cc40438873066e) (w 0x84409a822905ea 0x15c22583090196 0x10c02280dd0006 0x4f426e85970412)) (q (w 0x16ec2d580a70b5a 0x25c00d873b00ae 0xcfa00dc5b10006 0x41c15640458de2) (w 0x1ce45983a70b52 0x124a04bc1450005 0x4c2da861d0ef6 0xc2258309063e)))))))))) (q (q (q (q (q (w 0xf84115822502a2 0x160c30b81f108b6 0x6c04b85ad105a 0x49c2ad88d68027) (w 0x4e00985b0812f 0x29e16786e10729 0x29c2c681430b3d 0x12c11f80590516)) (q (w 0x201c19788a5001a 0xc1848013080a 0x16ea009c01b105a 0xf743b382110fce) (w 0x4c21d83f10216 0x4e00d800300ae 0x145c051839f0019 0x4c0c381c9014a))) (q (q (w 0x4b43cf40138036 0x247c08283d907f6 0x110438b84c1093a 0x15c184841507ca) (w 0x6e26a880506c2 0x19a025c3f105f1 0x3643b9806300a6 0x1924416891f06b6)) (q (w 0xf9436d801b0432 0x1d44278803109aa 0x105438b8365100a 0x4c1b083090096) (w 0x13fc29840038006 0x6e26e80448027 0xe1c1c2868b052d 0xe8411540038006)))) (q (q (q (w 0x1014030818c8063 0x13ec0628660808b 0xfac1de404b8612 0x15e1ff848680a7) (w 0xa5a02cc4cd0c65 0x58c0574063884e 0xdfc1534067807e 0xb0410b40a386f6)) (q (w 0x219c00640a5882e 0x12fc1f140a784da 0x192c23e80a7066e 0x42c0c781c50386) (w 0x292050c0a10396 0x16da052c4950612 0x1eec2c740a78846 0x32e2658272818b))) (q (q (w 0x292053c0a70b59 0x1c1a184cb0196 0x20a423240a58b72 0x1c2d8838109a6) (w 0x16e405380a50b76 0xdfc36480a2814b 0x3404f87f48147 0x32e02f82fe814f)) (q (w 0x37620386210b75 0x1f4c03e87bb0b41 0x376025882501ba 0x3742ca88250189) (w 0x2943c884070c42 0x7842e540dd8b72 0x1aa081c4070c42 0x12e08181e10096))))) (q (q (w 0x200c02581e10b85 0x7842c3404b880e 0x16e405280dd0096 0x16e405287f30b6e) (w 0x196c00488688097 0x1c1a183090ee6 0x16e4201804a8013 0xb2429682348097)) (w 0x35c40b0f9a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1761401),(2,1918587496001439842308),(3,2040039),(4,9187505487633320427672),(7,4169401049958079438853),(8,508962839495893009),(9,2662677),(11,4612194981813821022233),(13,1823997984950689817),(14,4575229423429523963932),(16,3763527644340195598361),(17,47832446869511),(19,56631425687559),(20,1764750396223819852622052211212306),(22,1085493414815014964),(23,8523427204029648142519),(24,224858516881454),(26,20771479598990587628211566027301289988),(27,132506655170695),(29,277324865150372321576421048324),(34,132504910110873),(35,31133049948873632765902864),(37,14429388853),(39,15369576601),(40,16175112393),(41,1062976521022226596),(43,140754200338616),(44,1135044008784920600),(46,828750302634639376),(49,1139541013222342862),(50,2072663),(51,15089765444205947305993),(53,2535581006038903801681976708628533),(55,3689754181594427990020),(56,125352715100220),(57,1085494519158947892),(61,1823973793681547270),(64,4612122915423690072093),(66,56631627317295),(68,463901001745899540),(70,14646962521644497838084),(74,1135039063399112893),(75,309518863434048459936100737077),(78,8117472717124656111752),(80,127008022913177),(81,1031448024693031127),(83,7933045821426577326212),(84,117659959222405),(88,238718269719232517),(91,34154847876471305999163398),(93,450407795049865241),(97,16711983257),(98,68914380091244352664674328),(100,20605082700700522951996781425762615302),(101,1044958822098567313),(103,76171182140351089174904989),(106,123705863938064),(113,252570295420543404697228345365),(117,11611185204),(118,8560320671284534231176),(119,11074052148),(120,15369281588),(121,15504023685),(122,8892375604550803234868),(123,8560320688878599569460),(126,463918594066161671),(127,2140065532221906542598),(128,3763383518156265005075),(134,1153045214430208145),(135,1044962122512392367),(136,571997517196726891597939228804),(137,279805280065893262332160024601),(138,1085495069047840807),(139,2069021205924941992424633714917380),(140,1049439878515859508),(142,140752589496480),(148,283758665985802284),(155,55531914272813),(158,8389402653),(159,8560118013149123362952),(161,3557007385),(163,123160269340877),(165,309516141985760144381446553620),(167,6912786479),(169,13490077833),(170,255033179546553311831286497284),(172,56629546967087),(173,77380513806356338425209040),(174,57733181584621353059934344),(177,1842001386330562566),(181,4026900497),(182,37783064384042965324439577),(184,1013420429359161497),(185,1085494516138762376),(189,34155881069802362142638084),(192,117659958190103),(193,14647174209519822618628),(195,12282388532),(196,12550823988),(200,563017027187785773),(201,213856219611140),(202,8892375579808234537012),(203,255041944553902433571421962244),(208,846777897297674292),(209,103366442500148),(210,101167016476724),(212,103366442385460),(214,255041944922873346591411200004),(219,72846340961485174560186393),(220,8389001245),(222,2028389529794566887804850495700996),(224,68725651185684),(228,12416639028),(231,12416393268),(232,16711622708),(234,53332421566486),(235,3763527634444456501268),(236,495452590436966473),(238,30240126738437),(239,4058747614811174461495),(240,16711753911),(245,68723436593172),(247,1085481872896082073),(254,4611965271844411637784),(255,102815344336948),(256,3763487111394867273767),(257,309518863544778468921860079641),(259,1013420427614298164),(261,8892362064610836152372),(262,117658012811350),(272,391847256132911129),(273,68723637919792),(280,3800461672582050406425),(281,14161658060),(282,3320765255824928448516),(283,11953940559863398596612),(285,1153058959533727916),(290,15101173893),(292,508963389251969103),(297,2535581006038756245748729921060882),(300,217711691661358),(307,16711950519),(311,8892371100950370828488),(320,563005483926495240),(321,508967234589573165),(322,51682885181459),(327,224306412503116),(332,1794205),(333,3542193746401039073308),(334,4612122918174818156604),(338,47834259382294),(340,2619698896935045136423),(344,3959857172),(346,72543961576791229438853144),(348,56630687965263),(354,508966138433626185),(357,4169324483266855952406),(367,1085494519159070926),(370,62129789542417),(371,563012082338553909),(377,123709689569481),(379,328791911534084101),(381,17531121683041232512786438),(387,3320801288470640820242),(391,563005484933161013),(402,71939646596776410226475208),(405,14647178713120658104329),(410,277320633504121257557170995209),(414,53882311630898),(417,126458535796936),(421,55011437963705750565339161),(422,2535531480880623379406947543465988),(424,1365185175439756402694),(430,1085494518890438832),(432,15101255881),(433,563017579560869933),(435,70126184003803232857030790),(436,53332153065545),(437,2072790),(446,132506655138011),(455,136905305628796),(459,9482639885311252045960),(460,563012082338471996),(462,4169369527510876241969),(464,224858516987950),(470,37782953708079925550268453),(471,563005483389517861),(472,68725987065947),(473,563005485335617581),(474,10773353456489376153604),(477,4095438422831675006982),(480,8449491560009442959410),(481,15052993564246603268100),(484,41542877843015911137737010903003480068),(491,274853822140283219829162844206),(493,71939646596776401702412313),(496,8389042221),(502,124806919127092),(505,828760199649271860),(506,887312493034127412),(508,16980582601),(510,1135044010664624329),(513,2040049),(520,563017031214342189),(521,105784551419033653483290646),(524,101166076813364),(526,125906430910516),(527,3800475183379724541977),(530,40133852299281),(532,2292164854299797573498757078728710),(535,1135037413527748797),(538,1677901829),(539,2271904725501417404109033662783506),(545,247617327813474940895273492550),(547,2039910),(548,9445859002551438655694),(552,15053106167432971141196),(554,139102583701558),(556,62127776047141),(559,571978472740778771667424485449),(560,9445858922276820926486),(571,68727060832333),(576,8412363884684957745181),(580,16980582553),(587,109961431638068),(588,14610384318460303433801),(592,68727060865084),(594,68726725271643),(602,51133398310982),(603,6788964831207722025012),(606,819702964494245913),(609,37782621603615311327887384),(616,5192920853160968408155732638793927),(621,391858252256043033),(622,40135865606151),(623,216055242866692),(624,218254266122244),(626,213858904293420),(629,1315106069726666773),(630,1017928976788996268),(631,51132458672198),(633,3252489),(634,277329702366427932968436203593),(635,3350793),(638,132506654793881),(643,3252517),(646,16711983156),(650,828753600028483621),(652,217707194990636),(655,224854020571180),(659,8389091383),(660,68726725288027),(663,3318085),(666,123707407442073),(669,222657145061452),(670,217709342736460),(673,15101321420),(674,110514140233862),(675,4169401060405856100425),(676,138548934582325),(686,67625804152854),(687,1085491220154384585),(690,103366442131508),(691,100615582834820),(693,140754468700333),(694,1153060609539834076),(698,76171182117838041390915780),(699,116010826104884),(706,1769943792292634630),(734,6913040431),(752,2535581002712844998079120905904132),(764,463922444504809545),(765,77380144857964064479494320),(767,463922444504735766),(771,16980386011),(772,40133852315665),(773,423386197419933721),(774,1837537375027994711),(778,30240126771225),(779,68725986926665),(780,139104932954332),(781,60480052568134),(782,427891448395448396),(783,68727060865077),(784,16980582632),(785,101165808427141),(786,127008962560183),(788,68723168157732),(789,8560320698224447987848),(790,436896997912944662),(791,15101173961),(792,30240126828564),(793,16711753912),(794,3320765255823988736044),(795,1015895),(796,1802455),(797,3691372566),(799,14832746653),(800,15101305038),(801,125357748543620),(802,13758963869),(804,12819292332),(806,62128917299273),(807,1040445326731427912),(808,15101288658),(811,32989040254996),(814,33853723433395249075404844),(821,7583793169),(824,563003283292266521),(825,16712007833),(827,563012082606932016),(829,32989040255012),(830,563012082606768164),(834,62128917282889),(836,137454121574547),(837,1761485),(839,8389042224),(840,508960089106333704),(841,30240126844950),(842,68727664943149),(845,53332488560657),(848,563012082607030332),(849,141303955292272),(850,15906603213),(851,40135731388421),(854,391851654179504153),(855,8707908163813708087502),(856,563000534983155732),(857,30240126902292),(859,10268852361),(860,110513267933337),(861,1761476),(865,495452589698629654),(866,15369773261),(870,68727060275217),(873,116006664814642),(878,563017031214735420),(881,132506252427473),(882,56630687752199),(884,1153054011262001342),(886,463918595878494230),(889,563012082606874641),(891,463926292795432998),(892,8892371098750475092104),(893,1787969185918369801),(894,8892371098750474584199),(895,1153043558652370966),(899,138001058594868),(903,1121528260959535200),(904,423386197420032007),(905,7583809553),(907,132506252443855),(908,14161068164),(914,463922444773285961),(915,563012082607079492),(919,68725651234869),(922,391851654649405465),(926,68725852823612),(928,8389361709),(930,68726255394893),(931,59380540940324),(932,463924644064911433),(933,56631426293839),(938,139103724904655),(945,15369691269),(948,125909182669001),(950,123325043930958643830816797),(952,16712081592),(953,125358420066436),(954,1843419),(955,14966071376),(956,68725986926609),(957,53332622778385),(960,8389115933),(964,1040453574142926980),(965,9298244508218461790415),(970,131949717749847),(971,563005485335814217),(974,56628540227631),(975,1135037413527888044),(976,490925348289355796),(977,139103657705574),(979,855785096552530095),(981,30225359338372845508173830),(982,68725651431484),(985,16711950520),(986,563009331076177940),(988,563012082606833717),(992,508963389319012425),(993,68726724927508),(994,563012082606710804),(996,1842020078028251140),(997,232759931426677612220204130308),(1001,68723168157716),(1002,68725987041367),(1003,563012082338472009),(1006,29139004497942),(1008,14765596805),(1010,1153058959735447774),(1011,8389115957),(1012,75321446023236),(1013,15369650377),(1016,1062977070777835684),(1017,16711753881),(1018,118211594543254),(1024,125359560917124),(1025,16712007905),(1031,15369732297),(1032,1859804),(1033,1802387),(1035,15369576595),(1037,139104328909025),(1039,122060489285767),(1040,139104932839644),(1043,8560329696078257004680),(1048,8892375602350102446216),(1052,16980582584),(1053,16980476129),(1055,255032272667680624427061526532),(1057,14462711280079942893574),(1058,4612235519709502054470),(1059,232759023551496071958751133700),(1061,563017029805056045),(1062,563000534513369133),(1063,391858251249369095),(1068,68725986951197),(1069,70126220951341722898841734),(1079,47833453633555),(1080,463918595274121235),(1082,495452590638293065),(1084,499934197147156524),(1085,222108932603959),(1090,47832447107091),(1092,463918595744276548),(1093,563012082741321764),(1094,139104932970718),(1098,3763342978061292322820),(1101,130857387729079),(1104,31133160660864922755940356),(1105,62128917159965),(1107,3542193746400837730332),(1108,30225359338372845508116486),(1109,55528894382125),(1110,1783478785128718412),(1111,391847256133115929),(1112,963883583378350217),(1117,224854221955118),(1124,495452590168531017),(1125,463922444504735795),(1127,2089231806845364757556692634509333),(1131,68726724976693),(1133,62129789599789),(1134,391843405828792327),(1135,3763397025106856566790),(1136,240189082819664412155060797484),(1143,123616465476733266517180420),(1145,8389492795),(1147,508963389520404559),(1148,123705863905296),(1151,68723436593188),(1155,680100174420918345),(1156,222105577119788),(1159,68726725247029),(1162,563000534983155748),(1164,88520953921552),(1167,16174760113),(1171,1013398437112283152),(1172,7583752239),(1178,47832447000596),(1180,508963389318815791),(1182,27204041026120535947534340),(1183,463924642386616327),(1188,17181909175),(1192,8781695141206782714022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715289,get4 s2715289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x296057807704a5 0xa3a029c3a700a5 0x1f54316827f00ce 0x58c05a406784a2) (w 0xdd4456828f0df6 0x16143e940dd8faa 0x7c439e83770a9e 0xd942af410381fa)) (q (w 0x42c40883dc820b 0x412083c4050876 0x2542082c62f0a86 0x26435b411f888a) (w 0x16e204cc0bd0182 0x1a42b940bd888e 0x1a440b3816f0072 0xb3406d82c308ae))) (q (q (w 0xdc444684490862 0xe4c17084950996 0x16bc17080bd04a2 0x1a62db804b0b72) (w 0x94424a84cb08c1 0x122403485ac81b7 0x21642dd85b10b72 0x16b42cb85b705c2)) (q (w 0x12c2d740698b62 0x4960f085b88243 0x166203862100b1 0x48403485b9097a) (w 0x1f24270876c824f 0x4ae451808f0116 0x4960348125024d 0xa4c157847b0d5d)))) (q (q (q (w 0xff43f5831d0522 0x314203849f047a 0x16e41a9863303a6 0x3143398592818b) (w 0x1a433885b9080e 0x5c2d340c5824a 0x1c2d1859907f2 0x1602092c5a503c2)) (q (w 0x16e409285b90fe6 0x1a62d880c500d2 0x1f72062c20d0b15 0x16e2092c04b0302) (w 0x4942dc84d31292 0x74c3d9412580d2 0x49403485b90b06 0x35c02d80c080d3))) (q (q (w 0x4961c5870e81af 0x165a093c4071005 0x1ddc410406980d2 0xfe42e9412d85c2) (w 0x17d41b68007025a 0x36a096c0070bce 0x16bc034812d0302 0x36e2d6804b0b72)) (q (w 0x15ac02b81470855 0x73426588210c32 0x1a4025836d01b6 0x16e202bc5bb0b72) (w 0x11ec2ba40db87f2 0x4b611e828b062a 0x15e02b80db0b75 0x162206dc36d1041))))) (q (q (q (q (w 0x4d602b85b90912 0x36e170877701b5 0x1a406d80590269 0x16ec02b85b10b72) (w 0xdb4351856c80af 0x15c2dc80690bee 0x15c1c785b880af 0xd9c130863e80af)) (q (w 0x205c0a9812d050e 0x1662038007047a 0x37206dc1f110f5 0x1f5c033808b011e) (w 0x2f42d6805705c2 0x19342d640678242 0x5c2e0406780ce 0x16e4003804b0bba))) (q (q (w 0x36c03585c48117 0xdcc0f883990a76 0x39449e406b86ea 0x17144458249014a) (w 0x16d403583b1002e 0x78402c808b0732 0x1c025806704ea 0x7c424f80690b72)) (q (w 0x5e2db85b100ae 0x174202cc2510885 0x162033c5890186 0x19c17081f10732) (w 0x12440bf86d280b3 0x8b41a3839d062a 0xe9439386a10456 0xdcc02c81f10732)))) (q (q (q (w 0x16c42dc844706ea 0x15c00b804b018a 0x1934250806680b3 0x16c402b85b903e2) (w 0x160a02cc059002e 0x5c02c84070ce6 0x13c2d940178b72 0x5e00b85b680b3)) (q (w 0x19e2d983ff1005 0xe2c03388f70205 0x244128832d088e 0x5c09085ad088e) (w 0x170202bc0570b72 0x19e2dc804b04ce 0x1ae00382670b8d 0x1ecc08681cd0695))) (q (q (w 0x1ac1b2825109a6 0x1a400b805700ce 0x99c2df40678b72 0x16e400b805700ce) (w 0x19e0e9853480af 0x1a42dc80570b06 0x49c00b4057802e 0x15f202bc0570b72)) (q (w 0x244269810d0c12 0x19c2c985d506ca 0x17240e6812480cf 0x15c02585df00ce) (w 0x49c2dc8069002e 0x16e420185b9002e 0x12e3e483c2802f 0x110a02bc157079d)))))) (q (q (q (q (q (w 0x190c0064067871a 0xdcc1ba84f480d3 0x146446f808c80d7 0xfc13f408b89ba) (w 0xf22052c255011b 0xb8432684dd06e2 0x1154089800f092a 0x232007c0170006)) (q (w 0x6d416584290052 0x44c0eb809100ee 0x3c2e585e302fa 0x3e00b82e10006) (w 0x5c014c00306d5 0x2d4021812a811b 0x17c205ac07d0fba 0x13bc22f824b0c4a))) (q (q (w 0x1a141b480b5003a 0x17d42f1810b05c2 0x5c001800f011a 0x23600185ae801f) (w 0x3c17380bd802e 0x1e8c2fa400f8b6e 0x2d4277801c8187 0x1a1417082510492)) (q (w 0x5c00780030b5e 0x743ca85de803b 0x1eaa00ec0170006 0x236c30d846f0946) (w 0x93c21987c1058a 0x193434283490c3a 0x177c17080a50c2e 0x9fc1958498814b)))) (q (q (q (w 0x2942db825105c2 0x5c0078003003a 0x151a007c5830b62 0xaa41e6401d8692) (w 0x88c0b4844f0796 0xf0a052c46f0296 0xb4c13f40b5815a 0x36e14088a7049a)) (q (w 0xd5406d86fb0a95 0x1b74117890f091e 0x36e0f887b90816 0x21e206ec6370179) (w 0xb9438981ed03ca 0x14c2e240e58cd6 0x2ec2d141038b8e 0x14c05d85a0821b))) (q (q (w 0x1b742538409021a 0x66c0cf846b01be 0x10942bd410d83e2 0x15e406f80528227) (w 0x1f0c212819f0812 0x44e08987c503e2 0x102420580df0205 0x40e0f887c3033e)) (q (w 0xc2c276817501d9 0x1114458800b0222 0x226c312885b021e 0x42c1d380f307d6) (w 0x2c3e285b28017 0x75c08985b50206 0x37405e831f04ea 0x7c4335857081db))))) (q (q (q (q (w 0x8407285728207 0x8601085aa81cb 0x16d400580db0b65 0x1f403b80e50042) (w 0x3c1c5827501da 0x2e06e80bd063e 0x12d423787c1114d 0x1f0c0e0819b081e)) (q (w 0x229a010c1f104a2 0x1cf43d68433108a 0x17fc37686c30aba 0x2b402540e584a2) (w 0x1ed420580ba8097 0x1fc05a40ad80fa 0x23c06d802102c6 0x21c40f880ad01ca))) (q (q (w 0x2f4007838b04a2 0x5a005c00b01ba 0x2c2db400f8006 0xc2ee400b8b06) (w 0x2b600185c08043 0xeb2045c1dd0115 0x85404540b5860e 0x8ac09987e70426)) (q (w 0x1762045c1f10c52 0xc8413e40bb8006 0xebc1d687cb066a 0x235c39786a700ee) (w 0x4a40bf81eb11fe 0xf8430b816d02a2 0x1f9c11587d506d2 0x112c2d881f10116)))) (q (q (q (w 0x22e05e80dd0016 0x22bc1ed82110dd1 0x5dc11d40db8876 0xf743c584750bf6) (w 0x36c2d5810b1136 0xfc421d84d506fa 0x127c005808b0b6a 0x233a045c0dd017a)) (q (w 0x2d404b40db82fa 0x23fc46b872f0692 0xfc11b409782fe 0x140c28481930a5e) (w 0x1bb401283ba816b 0x11bc23881d9079e 0x9612880e9033a 0x195c17b813902a9))) (q (q (w 0x7ac43880910c62 0x7641dd83ce81cb 0x67c0ce81f908de 0x4021827d0032) (w 0x1ed2021c1eb04a2 0x94074c1f90f42 0x3941018043016a 0x18dc438825103d6)) (q (w 0x1d2421b40258896 0x17fc36181590606 0x244457841f09b6 0x10da021c87104a2) (w 0x11b418182bd00ae 0x9442ff86ed0d86 0x1614421405790e2 0x10c02b808f0096))))))) (q (q (q (q (q (q (w 0x944225802500fe 0x160c045800b017a 0x76415e85f88017 0x13bc2338469069a) (w 0x24c426819101c2 0x5f437286b30cf6 0x1f9a012c1f904a2 0x18a400a883f035a)) (q (w 0x10e0be86e50fa6 0x1bb43d684ef00cd 0x232a025c2510bfe 0x1ac40cd805780ce) (w 0x15c48a408b84a2 0x1b412883511152 0x12aa047c04b0116 0xb641a7827b0542))) (q (q (w 0x942ae81908127 0x195a012c25102fa 0x176a05ac67b09d6 0x79406d40e18006) (w 0x3960be879d03da 0x19ec099821301b5 0x224072822b044a 0x1732044c17d0f3a)) (q (w 0xb9c01d40e58006 0x75c0ee821300ee 0xee1f087e703e2 0x16ac17381070b6d) (w 0x1cbc1a385ad0b6a 0xf840a8803b0252 0x2f40f887e70456 0x1fc201dc0dd0016)))) (q (q (q (w 0x1d2c04b40bd8802 0x2f407083a50816 0x1dc1a780df0812 0x7ac39788ff11ae) (w 0x5440728129002e 0x1f9c11583e10112 0xec06e800b03e2 0xd3c2284097802e)) (q (w 0xdd415c8392817b 0x11b449f80b281c3 0x22840b188ef0f92 0x1fc1a78349017a) (w 0x212a03fc0e100ee 0x1fc39740e186c6 0x2240a8812903d6 0x7c43f3822b07c2))) (q (q (w 0xee06e803b012e 0x16b42d883610b5d 0x1ee203fc03b0016 0x203c18e85b3045a) (w 0x2262d6859706ca 0x224063807d0219 0x203c2d940898b62 0x1004315409786ca)) (q (w 0x25c08185a100be 0x2940cd405f8942 0x7c43e182b101d2 0x1f402f85ac812f) (w 0x7c404480970b62 0x1044234884e80bf 0x8540be8035112a 0xcf4219829a806b))))) (q (q (q (q (w 0x107c06d828308b2 0x2c42f08077006a 0x1f4c10982150d26 0x18a430a88af0122) (w 0xd60f8805f02fa 0x17e2db81050b2d 0xd42d881430b5a 0x2e00580dd0076)) (q (w 0x1442af878b0c81 0x2c03f4035880a 0x20c437e85448017 0x36201dc40502a6) (w 0xa5c08e81790c8a 0xdf426a835d0f16 0x160a03bc051080a 0xdac2f1400b8016))) (q (q (w 0x1fe0ad87e480fb 0x3cc3c4837b0145 0xa2204bc00b0113 0xa5a051c64f05d2) (w 0x184051837d008a 0x17741f8800b04ea 0xc9412288008147 0xdf421d878b052e)) (q (w 0x127c2ee83f1014b 0x16c403e85df0146 0x8400b407d801e 0x187c40d85e28043) (w 0x1f42d885db0896 0xe0c03f400f801e 0x9bc26a807d85de 0x17742ef83eb0146)))) (q (q (q (w 0x25c010407f801e 0xba03fc00f00fe 0x4040de402f8396 0x54029842d0262) (w 0x195c362867b01be 0x5f41d5849f03e2 0x1d543038062812f 0x170404b85e31076)) (q (w 0x2c2ee804f005e 0x18e03f844b001e 0x2c0318089001d 0x3e00b80bb0042) (w 0x97c1868651052d 0x18437c80450076 0x13f400540218016 0xfc401080a48077))) (q (q (w 0x3c2d88065063e 0x1bcc2d640218b6e 0x18e2b985bb0b66 0x842d9861f0b75) (w 0xb7a010c00f00ca 0xfac03ec4d500fa 0x13c01785aa80ff 0x2c007831f0042)) (q (w 0x22403f80968113 0x1942dd85b10042 0x150c01a400f801e 0x3c2da4021808a) (w 0x2b405085ae801f 0x2a01ac00b002e 0xd418f85ab005e 0x16c28a8676805f)))))) (q (q (q (q (q (w 0x18c0f882e10cfa 0x16ec2d685b30b6e 0x72c01d810b0016 0xf14007800b0b56) (w 0xbe017803500ca 0x47c115863f0a91 0x48c2b381670fc2 0x16ac0e5810b027e)) (q (w 0x2c030803500ca 0x130a017c02f07ee 0x38c00580ab0102 0x2ac31480810fa6) (w 0x16ec01ac00f0016 0xbc1e280650077 0x66a017c017011a 0x2c055819906a2))) (q (q (w 0x2ac388884680ff 0x66c0cc80150016 0x2f4187408982fa 0xdd41b9851f0a76) (w 0x7f404482131212 0x1e7426188ab03e2 0x2040be800b0156 0x4cc05a4035806a)) (q (w 0x141c45d867b0456 0xb6403588ad051e 0xdd40be879d05c2 0xe94064408186e6) (w 0x9ec34d829f00ce 0x2ac1ba8081008e 0x5f43ce86e50016 0xf5c023406784a2)))) (q (q (q (w 0x17e4464877b0606 0x30c2eb879d00ce 0xbc00580ab006a 0x10a033c06502fa) (w 0x16b400580ab004a 0x19c03285bb001e 0x1c402f400f8b5e 0x65a012c00b009e)) (q (w 0x1e411587e70266 0x195c33d8015004a 0x19401d81f102fa 0x16ec00780350b62) (w 0x2a007c5af00ca 0x1fa408d40158132 0x960cc80df075e 0x8b4454803d04f9))) (q (q (w 0xd60cd83c100f2 0x1aa017c02f0b69 0x9442ff855d0dba 0x1fc0bf80fe8077) (w 0x1e5c0ab803b004e 0xe941d988750dee 0x9e09e81f10b5a 0x7c11b80130105)) (q (w 0x382000c06d0002 0x4047807f00ae 0x94402580930116 0x9c2d6800b0156) (w 0x3c017813d03e2 0x71423889068003 0x8940b38211004a 0x3e42d581cb0d1e))))) (q (q (q (q (w 0x94400581f10dee 0x4a40ed80348027 0x53c2d985970ae6 0x5406983e1044a) (w 0x4c2d581cb01ae 0x16b400581f104a2 0x3c01780010b62 0x16aa000c0650b76)) (q (w 0xd1c04e400f801e 0x4e0f8800b053a 0xdd41c982d71231 0x18409e87d50026) (w 0x4e00581cb002a 0x249c0b780210b49 0x187c240401f82e2 0x8ac00f80210b6e))) (q (q (w 0x540f8804f00ca 0x4c2d881cb01ae 0x18dc005800f0002 0x600b80030b5e) (w 0x172001c0590b59 0x125c053400b9232 0x43b18309009e 0x21c40ea8436801f)) (q (w 0x94439a821503be 0x1ca009c0910c5a 0x401b80f30e32 0x5e0e4841c802b) (w 0x5a00fc0290b75 0x428640178002 0x9600f85b90043 0xa5c0068341103d)))) (q (q (q (w 0x3c31c87630832 0x1a2c00080f1039e 0xb407a820e801f 0x2fa013c00107f6) (w 0x34026811b0066 0x62410782470282 0x69429a84190632 0x127c0e781a90aee)) (q (w 0xa600080f1004a 0x10043b482f301ed 0xefa016c001047a 0x127c1f58053012a) (w 0xbe00080f1004a 0x16da001c3ab0005 0x127c0d28189004e 0x73c07883ed0352))) (q (q (w 0x1ba019c001004a 0x11c049827f0082 0xb8412882491112 0xc019801d0b6a) (w 0x16c40f185af0756 0x9c017800f0052 0x9424f81a50312 0x73c07883ed0352)) (q (w 0x247a001c5830002 0x144105859b03fe 0x1bfa007c00101e2 0xf1c239800f09b2) (w 0xa9407c83710402 0xc14442828510de 0xe446e8005030a 0x2bc05984350442)))))))) (q (q (q (q (q (q (w 0x244012849f027a 0x3e0008003011a 0x10d401f81830a79 0x4c30b83690166) (w 0x94013c09103aa 0x3e001808d001e 0x173c00a82310bcd 0xc00785e900a2)) (q (w 0xe8443d400f811a 0xc14152860d0a76 0x2cc21a88dd000a 0x4f4057892908ee) (w 0x56000809103aa 0x3c001808d004a 0x1442d6400f8b62 0xa401685d48053))) (q (q (w 0x8c403e85b48053 0x16dc1fd80290716 0xa60078003011a 0x33a00dc01b10f5) (w 0x127c1d38053005e 0x16d400080f1004a 0x18242cb836501aa 0xb42d682310122)) (q (w 0xbe1c5808d0896 0x16b401781f70035 0x3c0148025005a 0x5c2d585b90006) (w 0xc405e40038042 0x5e00081a4801f 0x39a00dc0010345 0x40c340218002)))) (q (q (q (w 0xa60008188804b 0x1c1a016c0010341 0x4002402f8002 0xc600083f2800b) (w 0x12da019c00107e9 0x41da40358002 0xe600081d0806f 0x3ba01dc001039d)) (q (w 0x40e4403d8002 0x10600080ea807f 0x1592021c0010231 0x4103404b8002) (w 0x60008194809f 0x5a014c029025d 0x334311403d807a 0x27c04d8033001a))) (q (q (w 0x18e4184863f0fea 0x32028c03b0d76 0xc5c409823304c2 0x11602287e103de) (w 0xc2029c4d1052d 0xfc40b980010052 0xa623f87728003 0x7ba02bc03b0a69)) (q (w 0xe5c022405380a6 0x18bc02982fd00c2 0xc20282fd0eea 0x16600185b280a7) (w 0x8627285030041 0xa202ec03b0d71 0xc01d801b0096 0x7e00f85b88037))))) (q (q (q (q (w 0x14431c834306dd 0x2342dc40298d16 0x33413080328097 0xbac02281ef0516) (w 0x1740308299052e 0xce202803b0c8a 0x2f431a83a102d5 0x1d0447040458692)) (q (w 0x1d2c3bc80450722 0x1161d285270b7a 0x1462db80330b05 0x8d401082dd08b1) (w 0x24e429488f30032 0x102c47b87270e8e 0x164a028c3a500a2 0xa5c11687170e4e))) (q (q (w 0x18bc0278299063a 0xe9402885b106ca 0x16b40258059003e 0x13d4035872480a3) (w 0x11402382d105c2 0x160a023c3a50f2e 0x14402385b100ae 0x14602c804b003e)) (q (w 0x160401d80450015 0x23e2005c13d008e 0x3042db85970d9a 0x127c01d806100a6) (w 0xaf42ff40478b06 0x1e0409b81af0cba 0x78c25081b90a4e 0x76437b801b0b2e)))) (q (q (q (w 0x16b42c18251074a 0x14400585b1008e 0x16ac02c804b003e 0x13cc05e82588017) (w 0x4c022804909ee 0x1d2c2de80b3086a 0x3f404883a5002a 0x4c02f85b08027)) (q (w 0x1d144534045818e 0x1a5422c84ab091e 0x102c479802103ea 0x1d1c47b89390032) (w 0xe94022840b0e4e 0x8c42d680c70026 0x4dc17d40138026 0x6e405780850a4e))) (q (q (w 0x4c2cb83a503ee 0x2c2d5809101fa 0x2e0258059003e 0x10bc0a4879f0d49) (w 0xbc34440138006 0x86c3d3400d801a 0xb200cc03f004a 0xac324804102ba)) (q (w 0x3408481c3037e 0xfc012803d0062 0xea4005800d8032 0x9a005c003078a) (w 0x442db4015802a 0xcc2d880d10ae6 0x160c005804f00ba 0x32c2b740118b2e)))))) (q (q (q (q (q (w 0x164c15a86cd045a 0xfdc09e85b100ee 0x440fb800b0b22 0x6600180650b76) (w 0xbcc2da83f7104d 0x1843178775052e 0x7c09e85b0803f 0x16ec00580110032)) (q (w 0x4604685ab00ca 0x402a804d00d1 0x18b2000c0030076 0xd3c05c839d010e) (w 0x23cc02d80d10cee 0x18c170801d006a 0x16b42d985b70816 0x16d400080030076))) (q (q (w 0x19400885bb0016 0x165a000c597011a 0x160c00085b100ae 0x10ec371845c8003) (w 0x12842db84d507e2 0x6c00985b30b6a 0x1942dd81f70eea 0x4f42d885830006)) (q (w 0x16ec00080110016 0x802000c08d00ca 0xc144378885054a 0x10d41108023000a) (w 0x4604880af0166 0x45c26d401384ea 0x8c44a81b508e2 0x2cc31d843500ea)))) (q (q (q (w 0x9d40488013015e 0x4046800b0b56 0x182c08a832c8027 0x2441f881b706e2) (w 0xb8421c88da8033 0x60c2fb85610a32 0x18ec21a80150426 0x4426e83690442)) (q (w 0x129420940118122 0x60c0bd83050aa2 0x137449a8435000a 0x16cc2db840b0122) (w 0x442dd85ad0006 0x2c03285b50032 0x16000808d0026 0x17b405b80190bdd))) (q (q (w 0xa9412d8277006e 0x6d4237847109b6 0x137c44a85090a66 0x10d403a802300f6) (w 0x1405780b30c76 0x4046800b0122 0x62dc85ab0006 0xc002c3a90019)) (q (w 0x192402080168017 0x94005810b037e 0x312000c001007e 0x1ecc24180070052) (w 0x2e01c88390c66 0xc0437684a10ba9 0xc7c04380a90ee6 0x16d40f180590006))))) (q (q (q (w 0x6c41c85bb0016 0xe43b880070c66 0x401c80bf0002 0x2c021848a8017) (w 0x2e2c180010072 0x22006c39d001d 0x16ea004c0ab0006 0x3e00080391072)) (q (w 0x401c86330b59 0x1f5431684f48023 0x1e5c00485df0122 0x1c2f785f3074a) (w 0x22009c00304ea 0x44000800b04ea 0x3434240098b5e 0x1e5c35680fb0a4e))) (q (q (w 0x1f5431683a504a2 0x2c00780110122 0x4c00380590b6a 0x4400080390ee2) (w 0x16ac005800f0012 0xe43d985b08013 0x12004c0010012 0xc0048001000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h20 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715289 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1533,(R u84 Z2689 84),(R u1 Z3 1)⟩,⟨Z476,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R u121 Z2945 121) u122 122) u123 123),Z476⟩,⟨(R (R Z959 u17 17) u20 20),Z2064,Z3427,(R (R Z959 u17 17) u20 20)⟩,⟨(R u57 Z1245 57),(R u127 Z2414 127),Z3918,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2792,(R u1 Z91 1)⟩,⟨Z548,(R u37 Z1911 37),Z3166,Z548⟩,⟨(R u84 Z1039 84),Z2181,Z3546,(R u84 Z1039 84)⟩,⟨(R Z1336 u122 122),(R Z2487 u108 108),Z3953,(R Z1336 u122 122)⟩⟩,⟨⟨Z154,Z1754,(R u127 Z2840 127),Z154⟩,⟨(R (R Z617 u74 74) u108 108),(R u101 Z1986 101),(R u127 (R Z3258 u123 123) 127),(R (R Z617 u74 74) u108 108)⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3668,(R u85 Z1104 85)⟩,⟨(R Z1390 u123 123),(R Z2592 u122 122),Z4055,(R Z1390 u123 123)⟩⟩,⟨⟨(R u84 Z187 84),Z1798,Z2909,(R u84 Z187 84)⟩,⟨Z900,Z2028,Z3321,Z900⟩,⟨(R u85 Z1167 85),(R u106 Z2366 106),Z3821,(R u85 Z1167 85)⟩,⟨(R u85 Z1490 85),(R Z2645 u123 123),Z4130,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1545,Z2753,(R u65 Z21 65)⟩,⟨Z515,(R Z1869 u108 108),(R (R (R Z3101 u108 108) u122 122) u123 123),Z515⟩,⟨(R u84 Z970 84),(R u121 (R u106 Z2093 106) 121),Z3495,(R u84 Z970 84)⟩,⟨(R u121 Z1268 121),(R Z2430 u79 79),Z3928,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2797,(R u1 Z104 1)⟩,⟨(R Z564 u79 79),(R u101 Z1934 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z564 u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3964 u15 15) u79 79),(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1761 u97 97),(R Z2855 u117 117),(R Z164 u20 20)⟩,⟨Z690,(R u101 Z1997 101),(R u127 (R Z3263 u123 123) 127),Z690⟩,⟨(R u85 Z1111 85),Z2332,Z3743,(R u85 Z1111 85)⟩,⟨(R u84 Z1422 84),Z2613,Z4061,(R u84 Z1422 84)⟩⟩,⟨⟨Z404,Z1808,(R u57 Z2924 57),Z404⟩,⟨(R (R Z906 u17 17) u20 20),Z2042,Z3326,(R (R Z906 u17 17) u20 20)⟩,⟨(R u32 Z1191 32),(R u106 Z2372 106),Z3866,(R u32 Z1191 32)⟩,⟨(R u32 Z1504 32),Z2676,Z4137,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1553,Z2768,(R u1 Z38 1)⟩,⟨Z522,(R u101 Z1889 101),(R u57 Z3112 57),Z522⟩,⟨Z982,(R u121 Z2106 121),Z3505,Z982⟩,⟨(R u121 Z1280 121),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3933,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1725,Z2806,(R u65 Z127 65)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1941 101),(R Z3206 u122 122),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1076,(R (R Z2219 u108 108) u123 123),Z3641,Z1076⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3972 u15 15) u79 79),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z177 84),Z1773,Z2869,(R u84 Z177 84)⟩,⟨Z814,Z2016,(R u127 Z3295 127),Z814⟩,⟨(R u21 Z1131 21),Z2344,Z3753,(R u21 Z1131 21)⟩,⟨(R u84 Z1435 84),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4106,(R u84 Z1435 84)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1814 u97 97),(R u57 Z2928 57),(R u65 Z449 65)⟩,⟨(R u84 Z924 84),Z2047,Z3352,(R u84 Z924 84)⟩,⟨(R Z1205 u20 20),Z2382,Z3896,(R Z1205 u20 20)⟩,⟨(R u32 Z1513 32),(R u84 Z2680 84),Z4146,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z1592 127),(R Z2777 u53 53),(R u1 Z45 1)⟩,⟨Z541,(R u37 Z1906 37),(R u121 Z3138 121),Z541⟩,⟨(R u84 Z1031 84),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3521,(R u84 Z1031 84)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2482 u108 108),Z3945,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,(R u106 Z1749 106),(R (R Z2832 u53 53) u63 63),Z141⟩,⟨(R Z612 u74 74),(R u37 Z1961 37),(R u127 Z3239 127),(R Z612 u74 74)⟩,⟨(R u21 Z1081 21),Z2276,Z3661,(R u21 Z1081 21)⟩,⟨Z1369,Z2579,(R (R Z3978 u15 15) u79 79),Z1369⟩⟩,⟨⟨(R u84 Z183 84),Z1785,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u84 Z183 84)⟩,⟨(R (R Z824 u79 79) u96 96),Z2022,(R Z3316 u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R u21 Z1144 21),(R u106 Z2356 106),Z3814,(R u21 Z1144 21)⟩,⟨(R u21 Z1452 21),Z2639,Z4124,(R u21 Z1452 21)⟩⟩,⟨⟨Z465,Z1825,(R u121 Z2941 121),Z465⟩,⟨Z936,Z2051,Z3412,Z936⟩,⟨(R u84 Z1227 84),(R (R Z2408 u15 15) u63 63),Z3910,(R u84 Z1227 84)⟩,⟨Z1518,Z2685,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1536,(R u84 Z2691 84),(R u1 Z9 1)⟩,⟨(R Z481 u42 42),(R Z1865 u108 108),Z3052,(R Z481 u42 42)⟩,⟨(R u84 Z967 84),(R u57 Z2076 57),Z3488,(R u84 Z967 84)⟩,⟨(R u57 Z1248 57),(R u127 Z2416 127),(R (R Z3919 u15 15) u79 79),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2793,(R u1 Z92 1)⟩,⟨Z554,(R u37 Z1913 37),Z3178,Z554⟩,⟨(R u84 Z1040 84),Z2185,Z3547,(R u84 Z1040 84)⟩,⟨(R (R Z1337 u74 74) u122 122),Z2488,Z3954,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨Z156,(R u106 Z1755 106),(R u127 Z2841 127),Z156⟩,⟨Z650,(R u101 Z1987 101),(R u127 (R Z3259 u123 123) 127),Z650⟩,⟨(R u85 Z1106 85),(R u101 Z2310 101),Z3670,(R u85 Z1106 85)⟩,⟨(R Z1391 u123 123),(R Z2593 u122 122),Z4056,(R Z1391 u123 123)⟩⟩,⟨⟨Z285,Z1799,Z2910,Z285⟩,⟨Z901,Z2029,Z3322,Z901⟩,⟨(R u85 Z1168 85),(R u106 Z2367 106),Z3823,(R u85 Z1168 85)⟩,⟨Z1500,(R Z2646 u123 123),Z4131,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1546,Z2764,(R u65 Z25 65)⟩,⟨Z516,(R Z1870 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123),Z516⟩,⟨(R u84 Z971 84),(R u121 (R u106 Z2096 106) 121),Z3496,(R u84 Z971 84)⟩,⟨(R u121 Z1271 121),Z2435,Z3930,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z2802 u117 117),(R u65 Z116 65)⟩,⟨Z565,(R u101 Z1936 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z565⟩,⟨(R u85 Z1060 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632,(R u85 Z1060 85)⟩,⟨Z1341,Z2541,(R (R Z3965 u15 15) u79 79),Z1341⟩⟩,⟨⟨(R u84 Z173 84),Z1765,Z2859,(R u84 Z173 84)⟩,⟨Z711,(R u101 Z1998 101),(R u127 Z3291 127),Z711⟩,⟨(R u85 Z1112 85),Z2333,Z3745,(R u85 Z1112 85)⟩,⟨(R u84 Z1428 84),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4063,(R u84 Z1428 84)⟩⟩,⟨⟨Z406,Z1809,(R u57 Z2925 57),Z406⟩,⟨(R u84 Z920 84),Z2043,Z3327,(R u84 Z920 84)⟩,⟨(R u32 Z1196 32),(R u106 Z2373 106),Z3868,(R u32 Z1196 32)⟩,⟨Z1507,(R u84 Z2677 84),Z4139,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1554 32),Z2770,(R u1 Z39 1)⟩,⟨Z528,(R u101 Z1891 101),(R (R Z3129 u53 53) u63 63),Z528⟩,⟨(R Z988 u81 81),(R u121 Z2109 121),Z3506,(R Z988 u81 81)⟩,⟨(R Z1282 u81 81),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3936,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1728,Z2812,(R u65 Z128 65)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1958,(R Z3207 u122 122),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),(R (R Z2220 u108 108) u123 123),Z3644,(R u21 Z1077 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3973 u15 15) u79 79),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z179 84),Z1774,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u84 Z179 84)⟩,⟨Z816,Z2017,(R u127 Z3296 127),Z816⟩,⟨(R u21 Z1133 21),Z2345,Z3756,(R u21 Z1133 21)⟩,⟨(R u84 Z1440 84),Z2626,Z4107,(R u84 Z1440 84)⟩⟩,⟨⟨(R Z455 u74 74),(R Z1817 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z455 u74 74)⟩,⟨(R u84 Z925 84),Z2048,Z3353,(R u84 Z925 84)⟩,⟨(R u84 Z1215 84),Z2383,(R (R Z3897 u15 15) u79 79),(R u84 Z1215 84)⟩,⟨(R u32 Z1514 32),Z2681,Z4150,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z1597 127),(R Z2778 u53 53),(R u65 Z65 65)⟩,⟨Z542,(R u37 Z1907 37),(R u127 (R u121 Z3143 121) 127),Z542⟩,⟨(R u84 Z1036 84),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3522,(R u84 Z1036 84)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2483 u108 108),Z3949,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z146,Z1750,(R u127 Z2837 127),Z146⟩,⟨(R (R Z613 u74 74) u108 108),(R u37 Z1969 37),(R u127 Z3245 127),(R (R Z613 u74 74) u108 108)⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3663,(R u21 Z1083 21)⟩,⟨Z1372,(R Z2588 u122 122),(R (R Z3979 u15 15) u79 79),Z1372⟩⟩,⟨⟨(R u84 Z184 84),(R Z1788 u33 33),Z2887,(R u84 Z184 84)⟩,⟨(R (R Z826 u79 79) u96 96),Z2023,Z3317,(R (R Z826 u79 79) u96 96)⟩,⟨(R u85 Z1156 85),Z2358,Z3816,(R u85 Z1156 85)⟩,⟨(R u21 Z1458 21),(R Z2641 u123 123),Z4125,(R u21 Z1458 21)⟩⟩,⟨⟨Z470,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2942 121),Z470⟩,⟨Z954,Z2052,Z3417,Z954⟩,⟨Z1235,Z2409,Z3911,Z1235⟩,⟨Z1519,(R u84 Z2686 84),Z1519,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1543,(R u84 Z2692 84),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z484 u42 42),Z1867,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z484 u42 42)⟩,⟨(R u84 Z968 84),(R u57 Z2080 57),Z3489,(R u84 Z968 84)⟩,⟨(R u57 Z1251 57),(R u127 Z2420 127),Z3923,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2794,(R u1 Z102 1)⟩,⟨Z558,(R u101 Z1932 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z558⟩,⟨(R u84 Z1041 84),Z2188,Z3602,(R u84 Z1041 84)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u57 Z2490 57),Z3957,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z159,(R u106 Z1756 106),(R u127 Z2849 127),Z159⟩,⟨Z651,(R u101 Z1995 101),(R u127 (R Z3260 u123 123) 127),Z651⟩,⟨(R u85 Z1107 85),Z2325,Z3703,(R u85 Z1107 85)⟩,⟨(R Z1392 u123 123),Z2594,Z4057,(R Z1392 u123 123)⟩⟩,⟨⟨Z372,Z1800,Z2911,Z372⟩,⟨Z903,Z2030,Z3323,Z903⟩,⟨(R u85 Z1170 85),(R u106 Z2368 106),Z3825,(R u85 Z1170 85)⟩,⟨(R u32 Z1501 32),Z2674,Z4133,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1547 u96 96),Z2765,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z520,(R u37 Z1873 37),Z3105,Z520⟩,⟨(R u84 Z972 84),(R u121 (R u106 Z2100 106) 121),Z3500,(R u84 Z972 84)⟩,⟨(R u121 Z1274 121),Z2437,Z3931,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1712,(R Z2803 u117 117),(R u65 Z117 65)⟩,⟨Z567,(R u101 Z1937 101),Z3200,Z567⟩,⟨(R u85 Z1062 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3635,(R u85 Z1062 85)⟩,⟨Z1352,Z2548,(R (R Z3969 u15 15) u79 79),Z1352⟩⟩,⟨⟨(R u84 Z175 84),Z1770,Z2862,(R u84 Z175 84)⟩,⟨Z713,(R u101 Z2000 101),(R u127 Z3292 127),Z713⟩,⟨Z1129,Z2339,Z3746,Z1129⟩,⟨(R u84 Z1429 84),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4104,(R u84 Z1429 84)⟩⟩,⟨⟨(R u1 Z408 1),Z1811,(R u57 Z2926 57),(R u1 Z408 1)⟩,⟨(R u84 Z922 84),Z2044,Z3328,(R u84 Z922 84)⟩,⟨(R u32 Z1197 32),(R u106 Z2374 106),Z3871,(R u32 Z1197 32)⟩,⟨(R u32 Z1511 32),Z2678,Z4141,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1558 32),Z2771,(R u1 Z43 1)⟩,⟨Z532,(R u101 Z1895 101),(R u127 (R u121 Z3132 121) 127),Z532⟩,⟨(R u84 Z1017 84),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3517,(R u84 Z1017 84)⟩,⟨Z1288,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3938,Z1288⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1734 u33 33) u42 42),Z2813,(R u65 Z129 65)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u37 Z1959 37),(R Z3209 u122 122),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),(R (R Z2221 u108 108) u123 123),Z3649,(R u21 Z1078 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3974 u15 15) u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z181 84),Z1775,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u84 Z181 84)⟩,⟨Z818,Z2019,(R u127 Z3298 127),Z818⟩,⟨(R u21 Z1140 21),(R Z2351 u42 42),Z3810,(R u21 Z1140 21)⟩,⟨Z1447,Z2630,Z4110,Z1447⟩⟩,⟨⟨Z460,Z1818,(R u121 Z2939 121),Z460⟩,⟨Z927,Z2049,Z3357,Z927⟩,⟨(R u84 Z1220 84),Z2387,Z3902,(R u84 Z1220 84)⟩,⟨(R u32 Z1515 32),(R u84 Z2682 84),Z4152,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1600 u79 79) u96 96),Z2790,(R u65 Z71 65)⟩,⟨Z546,(R u37 Z1908 37),(R u127 (R u121 Z3144 121) 127),Z546⟩,⟨(R u84 Z1037 84),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3524,(R u84 Z1037 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2484 u108 108),Z3951,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z148,(R u106 Z1752 106),Z2838,Z148⟩,⟨(R (R Z614 u74 74) u108 108),(R u37 Z1972 37),(R u127 Z3246 127),(R (R Z614 u74 74) u108 108)⟩,⟨(R u21 Z1085 21),(R u37 Z2281 37),Z3665,(R u21 Z1085 21)⟩,⟨Z1384,(R Z2589 u122 122),Z4034,Z1384⟩⟩,⟨⟨Z185,Z1796,Z2906,Z185⟩,⟨(R (R Z827 u79 79) u96 96),Z2025,Z3318,(R (R Z827 u79 79) u96 96)⟩,⟨(R u85 Z1157 85),(R u106 Z2361 106),Z3817,(R u85 Z1157 85)⟩,⟨(R u85 Z1475 85),(R Z2642 u123 123),Z4126,(R u85 Z1475 85)⟩⟩,⟨⟨Z471,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2943 121),Z471⟩,⟨Z956,Z2054,Z3418,Z956⟩,⟨(R u57 Z1239 57),(R u127 Z2411 127),Z3914,(R u57 Z1239 57)⟩,⟨Z1525,Z2687,Z1525,Z1525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1544,(R u84 Z2693 84),(R u65 Z19 65)⟩,⟨Z512,(R Z1868 u108 108),(R (R Z3100 u122 122) u123 123),Z512⟩,⟨(R u84 Z969 84),(R (R Z2086 u33 33) u42 42),Z3491,(R u84 Z969 84)⟩,⟨(R u121 Z1265 121),(R u127 Z2425 127),Z3924,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2796,(R u1 Z103 1)⟩,⟨(R Z559 u79 79),(R u101 Z1933 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z559 u79 79)⟩,⟨(R u21 Z1046 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3610,(R u21 Z1046 21)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u121 Z2516 121),Z3959,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R Z162 u20 20),(R u106 Z1758 106),(R u127 Z2850 127),(R Z162 u20 20)⟩,⟨Z671,(R u101 Z1996 101),(R u127 (R Z3262 u123 123) 127),Z671⟩,⟨(R u85 Z1109 85),Z2329,Z3742,(R u85 Z1109 85)⟩,⟨(R Z1393 u123 123),Z2610,Z4058,(R Z1393 u123 123)⟩⟩,⟨⟨Z402,Z1801,(R u57 Z2923 57),Z402⟩,⟨(R (R Z904 u17 17) u20 20),Z2031,Z3325,(R (R Z904 u17 17) u20 20)⟩,⟨Z1182,Z2369,Z3854,Z1182⟩,⟨(R u32 Z1503 32),Z2675,Z4134,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1550 u96 96),Z2767,(R u1 Z37 1)⟩,⟨Z521,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3111 57),Z521⟩,⟨Z980,(R u121 Z2102 121),Z3501,Z980⟩,⟨(R u121 Z1277 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3932,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1724,(R Z2804 u117 117),(R u65 Z118 65)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u101 Z1939 101),(R Z3205 u122 122),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2217 u108 108) u123 123),Z3639,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1358,Z2560,(R (R Z3971 u15 15) u79 79),Z1358⟩⟩,⟨⟨Z176,Z1771,Z2863,Z176⟩,⟨(R Z723 u74 74),Z2011,(R u127 Z3293 127),(R Z723 u74 74)⟩,⟨(R u21 Z1130 21),Z2343,Z3752,(R u21 Z1130 21)⟩,⟨(R u84 Z1434 84),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4105,(R u84 Z1434 84)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1813 u97 97),(R u57 Z2927 57),(R u65 Z446 65)⟩,⟨(R u84 Z923 84),Z2045,Z3351,(R u84 Z923 84)⟩,⟨(R u32 Z1202 32),Z2379,Z3895,(R u32 Z1202 32)⟩,⟨(R u32 Z1512 32),Z2679,Z4144,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1579 u15 15) u63 63),(R Z2776 u53 53),(R u1 Z44 1)⟩,⟨(R Z538 u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3137 121),(R Z538 u15 15)⟩,⟨(R u84 Z1023 84),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3519,(R u84 Z1023 84)⟩,⟨Z1293,Z2477,(R (R Z3940 u15 15) u79 79),Z1293⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1737 u33 33) u42 42),(R (R Z2830 u53 53) u63 63),(R u65 Z130 65)⟩,⟨Z597,(R u37 Z1960 37),(R Z3210 u122 122),Z597⟩,⟨(R u21 Z1080 21),(R Z2222 u123 123),Z3651,(R u21 Z1080 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3977 u15 15) u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z182,Z1782,(R (R (R Z2884 u52 52) u64 64) u184 184),Z182⟩,⟨Z821,Z2020,Z3302,Z821⟩,⟨(R u21 Z1142 21),(R Z2354 u42 42),Z3813,(R u21 Z1142 21)⟩,⟨(R u21 Z1449 21),Z2636,Z4112,(R u21 Z1449 21)⟩⟩,⟨⟨Z462,Z1822,(R u121 Z2940 121),Z462⟩,⟨Z929,Z2050,Z3359,Z929⟩,⟨(R u84 Z1221 84),(R (R Z2406 u15 15) u63 63),Z3908,(R u84 Z1221 84)⟩,⟨(R u32 Z1516 32),(R u84 Z2683 84),Z4163,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u32 Z1608 32),Z2791,(R u1 Z90 1)⟩,⟨Z547,(R u37 Z1910 37),Z3158,Z547⟩,⟨(R u84 Z1038 84),Z2170,Z3525,(R u84 Z1038 84)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2486 u108 108),Z3952,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z150,(R u106 Z1753 106),Z2839,Z150⟩,⟨(R (R Z615 u74 74) u108 108),(R u101 Z1985 101),(R u127 Z3257 127),(R (R Z615 u74 74) u108 108)⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3666,(R u85 Z1103 85)⟩,⟨(R Z1389 u123 123),(R Z2591 u122 122),Z4053,(R Z1389 u123 123)⟩⟩,⟨⟨(R u84 Z186 84),Z1797,Z2907,(R u84 Z186 84)⟩,⟨Z883,Z2026,Z3319,Z883⟩,⟨(R u85 Z1166 85),(R u106 Z2362 106),Z3820,(R u85 Z1166 85)⟩,⟨(R u85 Z1478 85),(R Z2644 u123 123),Z4129,(R u85 Z1478 85)⟩⟩,⟨⟨Z473,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2944 121),Z473⟩,⟨(R (R Z957 u17 17) u20 20),Z2055,Z3420,(R (R Z957 u17 17) u20 20)⟩,⟨(R u57 Z1242 57),Z2413,Z3916,(R u57 Z1242 57)⟩,⟨Z1532,(R u84 Z2688 84),Z1532,Z1532⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
